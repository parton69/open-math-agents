"""Encode existing certificates as numeric prefix streams; never changes the checker."""
from pathlib import Path
import re, json, sys, collections, argparse, hashlib
sys.setrecursionlimit(30000)
sys.set_int_max_str_digits(0)
parser = argparse.ArgumentParser(description="Regenerate untrusted adaptive numeric certificates from the pinned baseline.")
parser.add_argument("baseline", type=Path, help="Path to research/weird470-refinements in the pinned baseline checkout")
args = parser.parse_args()
ROOT = Path(__file__).resolve().parent
manifest = json.loads((ROOT / "baseline_inputs.json").read_text())
for relative, expected in manifest["files"].items():
    actual = hashlib.sha256((args.baseline / relative).read_bytes()).hexdigest()
    assert actual == expected, f"Baseline input hash mismatch: {relative}"
BASE = args.baseline / "lean/OddValuation17"
OUT = ROOT / "components"
old={}
states={}
def parse(tokens,i=0):
    if tokens[i]=='D':return ('D',),i+1
    assert tokens[i]=='('
    kind=tokens[i+1];i+=2
    if kind=='S':
        assert tokens[i]=='('
        e=tokens.index(')',i)
        state=tuple([tokens[i+1].split('.')[1]]+list(map(int,tokens[i+2:e])))
        name=tokens[e+1];i=e+2
        assert tokens[i]==')'
        return ('S',state,name),i+1
    if kind=='J':
        v=int(tokens[i]);i+=1
        a,i=parse(tokens,i);result=('J',v,a)
    else:
        assert kind in ('P','E')
        a,i=parse(tokens,i);b,i=parse(tokens,i);result=(kind,a,b)
    assert tokens[i]==')'
    return result,i+1
for f in sorted(BASE.glob('Certificate*.lean')):
    text=f.read_text()
    for name,expr in re.findall(r'^private def cert_(\w+) : Certificate := (.+)$',text,re.M):
        ts=re.findall(r'\(|\)|[^\s()]+',expr)
        node,i=parse(ts);assert i==len(ts)
        old[name]=node
    for name,expr in re.findall(r'^theorem (\w+) : \((State\.[^)]+)\).Closed :=',text,re.M):
        t=expr.split(); states[name]=(t[0].split('.')[1],*map(int,t[1:]))

def next_states(st,node):
    kind=node[0]
    if kind=='P':
        tag,n,s,p,r=st;assert tag=='search' and r>0
        return [('search',n,s,p+2,r),('power',n,s,p,2 if r==1 else 1,r-1)]
    if kind=='E':
        tag,n,s,p,e,r=st;assert tag=='power'
        return [('search',n*p**e,s*sum(p**a for a in range(e+1)),p+2,r),('power',n,s,p,e+1,r)]
    if kind=='J':
        tag,n,s,p,r=st;assert tag=='search'
        return [('search',n,s,node[1]+2,r)]
    return []

chunks=[]
chunk_costs=[]
expanded_nodes=0
threshold=15000

def split(node,st):
    global expanded_nodes
    kind=node[0]
    if kind=='S':
        assert st==node[1]==states[node[2]],(st,node)
        return split(old[node[2]],st)
    expanded_nodes+=1
    if kind=='D':return node,1,1
    kids=node[2:] if kind=='J' else node[1:]
    subs=[split(c,s) for c,s in zip(kids,next_states(st,node))]
    result=(kind,node[1],subs[0][0]) if kind=='J' else (kind,*[c[0] for c in subs])
    size=1+sum(c[1] for c in subs)
    cost=1+sum(c[2] for c in subs)+(subs[0][1] if kind in ('P','E') else 0)
    if cost>threshold:
        idx=len(chunks);chunks.append((st,result,size));chunk_costs.append(cost)
        return ('R',idx),1,1
    return result,size,cost
roots=[]
for r in range(5,11):
    name=f'no_admissible{r}'
    node,size,cost=split(old[name],states[name])
    roots.append((name,states[name],node,size))

def bits_nat(n):
    assert n>0
    b=bin(n)[2:]
    return [1]*(len(b)-1)+[0]+list(map(int,b[1:]))
def refs_used(node):
    if node[0]=='R':return {node[1]}
    if node[0]=='D':return set()
    if node[0]=='J':return refs_used(node[2])
    return refs_used(node[1])|refs_used(node[2])
def encode(node,refs):
    k=node[0]
    if k=='D':return [0]
    if k=='E':return [1,1,0]+encode(node[1],refs)+encode(node[2],refs)
    if k=='P':return [1,0]+encode(node[1],refs)+encode(node[2],refs)
    if k=='J':return [1,1,1,0]+bits_nat(node[1])+encode(node[2],refs)
    if k=='R':return [1,1,1,1]+bits_nat(refs.index(node[1])+1)
    raise ValueError(k)
def state_lean(s):return '(State.'+s[0]+' '+ ' '.join(map(str,s[1:]))+')'
def read_positive(code):
    if code%2==0:return 1,code//2
    n,rest=read_positive(code//2)
    return 2*n+rest%2,rest//2
def decode_python(code,refs):
    """Independent inverse of the Lean decoder, used only to audit data."""
    if code%2==0:return ('D',),code//2
    if code//2%2==0:
        left,rest=decode_python(code//4,refs)
        right,rest=decode_python(rest,refs)
        return ('P',left,right),rest
    if code//4%2==0:
        left,rest=decode_python(code//8,refs)
        right,rest=decode_python(rest,refs)
        return ('E',left,right),rest
    if code//8%2==0:
        bound,rest=read_positive(code//16)
        child,rest=decode_python(rest,refs)
        return ('J',bound,child),rest
    index,rest=read_positive(code//16)
    return ('R',refs[index-1]),rest
def emit(name,st,node,size):
    refs=sorted(refs_used(node))
    bits=encode(node,refs)
    value=int(''.join(map(str,reversed(bits))),2)
    decoded,remainder=decode_python(value,refs)
    assert decoded==node and remainder==0, name
    args='['+','.join(f'.solved {state_lean(chunks[i][0])} c{i}' for i in refs)+']'
    return f'private noncomputable def z{name} : Certificate := (decode 4096 {hex(value)} {args}).1\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem {name} : {state_lean(st)}.Closed := checkCertificate_sound z{name} _ (by decide +kernel)\n',len(bits),len(str(value)),len(refs)
lines=['namespace OddValuation17\n']
stats=[]
for i,(st,node,size) in enumerate(chunks):
    line,*stat=emit(f'c{i}',st,node,size);lines.append(line);stats.append(stat)
for name,st,node,size in roots:
    line,*stat=emit(name,st,node,size);lines.append(line);stats.append(stat)
lines.append('end OddValuation17\n')
raw = ''.join(lines)
packed = re.sub(r"\bc(\d+)(?=\s*[\],])", r"c\1.closed", raw)
packed, count = re.subn(
    r"^theorem (c\d+) : (\(State\.[^)]+\))\.Closed := (.+)$",
    r"noncomputable def \1 : CheckedState \2 := ⟨\3⟩", packed, flags=re.M)
assert count == 414, f"Unexpected chunk count: {count}"
expected = "ca43ba5ce716f5b631e0bd7fdf4d7309bcdaf2403145b6cb0931c2b9b670f138"
actual = hashlib.sha256(packed.encode()).hexdigest()
assert actual == expected, "Recreated packed stream differs from the frozen source"
(OUT/'packed_certificate.lean').write_text(packed)
report=dict(cost_limit=threshold,max_chunk_cost=max(chunk_costs),expanded_nodes=expanded_nodes,threshold=threshold,chunks=len(chunks),roots=len(roots),max_chunk_nodes=max(c[2] for c in chunks),bits=sum(x[0] for x in stats),decimal_digits=sum(x[1] for x in stats),references=sum(x[2] for x in stats),source_bytes=(OUT/'packed_certificate.lean').stat().st_size)
(ROOT/'packed_data_audit.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
