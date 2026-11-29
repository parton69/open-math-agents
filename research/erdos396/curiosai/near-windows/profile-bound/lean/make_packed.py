from pathlib import Path
import json,sys
sys.set_int_max_str_digits(0)
p=Path(__file__).resolve().parent
for label in ['variation','near']:
    name=label.capitalize();spec=json.loads((p.parent/('dual-'+label+'-1-vectors.json')).read_text());V=spec['features'];T=spec['terms'];C=spec['counts'];N=len(C);M=len(V);B=2**72;K=2**48;D=spec['denominator'];source=[];row=[];col=[];total=[];worst=0
    assert sum(abs(y)*510 for a,b,y in T)<K and 2*K*M*255<B
    for i in range(N):
        val=[x[i] for x in V];assert max(val)<256
        source.append(sum(x<<(8*j) for j,x in enumerate(val)));col.append(sum(x<<(72*(M-j-1)) for j,x in enumerate(val)));total.append(sum(val));r=[K]*M
        for a,b,y in T:r[a]+=y*val[b];r[b]+=y*val[a]
        assert max(r)<2*K and min(r)>0;row.append(sum(x<<(72*j) for j,x in enumerate(r)))
    for i in range(N):
        for j in range(N):
            price=((row[i]*col[j])>>(72*(M-1)))%B-K*total[j]
            cost=abs(C[i]-C[j]) if label=='variation' else 2*(C[i]+C[j]<=1)
            worst=max(worst,price-D*cost)
    def array(a):return '#['+','.join(map(str,a))+']'
    ns='CurioSAI.PackedDual.'+name
    s=['import PackedDualCore','', '/-! Integer coefficient data for both profile orderings. -/', 'namespace '+ns,'set_option maxRecDepth 200000','set_option maxHeartbeats 0','def table : Table := {',f'  width := {M}', '  features := '+array(source),'  counts := '+array(C),'  envelopes := '+array(row),'  columns := '+array(col),'  totals := '+array(total),'  terms := ['+','.join(f'⟨{a},{b},{y}⟩' for a,b,y in T)+']',f'  denominator := {D}',f'  error := {worst}',f"  near := {'true' if label=='near' else 'false'}",'}','end '+ns]
    (p/('Packed'+name+'Data.lean')).write_text('\n'.join(s)+'\n');v='import Packed'+name+'Data\n\n/-! Complete finite coefficient and scalar-product verification. -/\nnamespace '+ns+'\nset_option maxRecDepth 200000\nset_option maxHeartbeats 0\n';v+='theorem sizes : sizeOK table=true := by decide +kernel\n'
    for i in range(16):v+=f'theorem p{i} : page table {i}=true := by decide +kernel\n'
    v+='theorem pages (k : Nat) (hk : k<16) : page table k=true := by\n  interval_cases k\n'+''.join(f'  · exact p{i}\n' for i in range(16));v+='theorem checked (i j : Nat) (hi : i<128) (hj : j<128) :\n    polynomial table i = (get table.envelopes i:ℤ) ∧ column table i = get table.columns i ∧\n    total table i = get table.totals i ∧ score table i j ≤ table.denominator*cost table i j+table.error :=\n  bounds_of_pages table pages i j hi hj\n#print axioms checked\nend '+ns+'\n';(p/('Packed'+name+'Verified.lean')).write_text(v)
    print(label,worst)
