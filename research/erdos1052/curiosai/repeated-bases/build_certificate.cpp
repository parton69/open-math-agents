// Outward-rounded support recursion for 3-free unitary-perfect integers.
// Each small component may belong to a successor path only if all of its
// smaller, absent odd divisors at p+1 are themselves eligible simple primes.
// Adapted from @Saevarl's signed-Euler and increasing exceptional-base tree.
#include <algorithm>
#include <cstdint>
#include <stdexcept>
#include <iomanip>
#include <fstream>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <vector>
using std::array;
using std::vector;
using Unit = std::uint64_t;
using Wide = __uint128_t;
static constexpr Unit D = Unit(1) << 46;
// All stored interval endpoints are upper endpoints, apart from explicitly
// floored subtractions from the Euler tail. All arithmetic here is integral.
static Unit upper(Wide n, Unit d){
    if(!d)throw std::overflow_error("zero denominator");
    const Wide v=(n+d-1)/d;
    if(v>UINT64_MAX)throw std::overflow_error("fixed point upper overflow");
    return Unit(v);
}
static Unit times(Unit x,Unit y){return upper(Wide(x)*y,D);}
static Unit ratio(Unit x,Unit a,Unit b){return upper(Wide(x)*a,b);}
struct Research {
    std::ofstream certificate;
    void close_node(unsigned tag){
        if(certificate.is_open()){
            certificate.put(char(tag&255));certificate.put(char(tag>>8));
            if(!certificate)throw std::runtime_error("incomplete certificate output");
        }
    }
    int count, cutoff, reach, envelope;
    Unit threshold, best=0;
    long long visited=0, alternatives=0;
    vector<int> divisor, primes, support, worst;
    vector<char> member, feasible;
    vector<Unit> capBase, cap, bound;
    vector<vector<int>> suppliers, factors;
    static constexpr int smallCount=5;
    array<vector<vector<Unit>>, 1<<smallCount> extraTables;
    Unit floor_ratio(Unit x,Unit a,Unit b){return Unit(Wide(x)*a/b);}
    const vector<vector<Unit>>& additional_table(int mask) {
        auto &table=extraTables[mask];
        if(!table.empty())return table;
        Unit zNorm=D, positiveRatio=D, negativeRatio=D;
        int included=0;
        vector<int> ys;
        for(int y=2;y<=cutoff;y*=2)ys.push_back(y);
        for(int j=0;j<smallCount;++j)if(mask>>j&1) {
            int p=primes[j];
            zNorm=ratio(zNorm,p,p-1);
            ++included;
            if(p%3==2)positiveRatio=ratio(positiveRatio,p-1,p+1);
            vector<int> next(ys);
            for(int v:ys)while(v<=cutoff/p){v*=p;next.push_back(v);}
            ys.swap(next);
        }
        for(int j=smallCount;included<count;++j,++included){
            int p=primes[j];zNorm=ratio(zNorm,p,p-1);
        }
        for(int j=0,used=0;used<count;++j)if(primes[j]%3==2){
            int p=primes[j];negativeRatio=floor_ratio(negativeRatio,p-1,p+1);++used;
        }
        vector<Unit> weights(primes.size());
        for(int j=0;j<(int)primes.size();++j) {
            int q=primes[j];
            // This table is used exclusively for q above the current prefix.
            if(j<smallCount&&(mask>>j&1))continue;
            Unit w=upper(D,q-1);
            if(q%3==1)w+=upper(positiveRatio,3*(q-1));
            else w-=negativeRatio/(3*(q+1));
            Unit rebate=0;
            for(int y:ys)while(y<=cutoff/q) {
                y*=q;
                if(y%3!=2)continue;
                int p=y-1;
                Unit cost=0;
                bool inPrefix=false;
                for(int l=0;l<smallCount;++l)if((mask>>l&1)&&primes[l]==p)inPrefix=true;
                if(possible(p)&&!inPrefix)cost=D-Unit(Wide(D)*D/capBase[p]);
                Unit crude=2*D/y;
                if(crude>cost)rebate+=crude-cost;
            }
            Unit discount=Unit(Wide(rebate)*D/zNorm);
            if(discount>w)throw std::runtime_error("inconsistent singleton discount");
            weights[j]=w-discount;
        }
        int n=primes.size();
        table.assign(count+1,vector<Unit>(n+1));
        // Unknown primes above the sieve table are independently overcharged.
        Unit unseen=upper(4*D,3*(primes.back()-1));
        for(int j=1;j<=count;++j) {
            table[j][n]=j*unseen;
            for(int i=n-1;i>=0;--i)
                table[j][i]=std::max(table[j][i+1],weights[i]+table[j-1][i+1]);
        }
        return table;
    }
    explicit Research(int h,int smooth,int path,Unit limit):count(h),cutoff(smooth),
        reach(path),envelope(std::max({smooth,path,500000})),threshold(limit),
        divisor(envelope+1),member(envelope+1),feasible(path+1),
        capBase(envelope+1),cap(path+1),bound(path+1),
        suppliers(path+1),factors(path+1) {
        for(int p=2;p<=envelope;++p)if(!divisor[p]){
            for(int k=p;k<=envelope;k+=p)if(!divisor[k])divisor[k]=p;
            if(p>=5&&p<10000)primes.push_back(p);
        }
        // The full decreasing recurrence permits every simple candidate above
        // reach; numeric tail at x>M uses the ordinary telescoping path bound.
        for(int p=envelope;p>=7;--p)if(possible(p)){
            const long long stride=6LL*p;
            long long x=2LL*p-1;
            Unit continuation=D;
            for(;x<=envelope;x+=stride){
                if(possible(x))continuation=std::max(continuation,capBase[x]);
                if(ratio(D,x+1,x-1)<=continuation){x=0;break;}
            }
            if(x)continuation=std::max(continuation,ratio(D,x+1,x-1));
            capBase[p]=ratio(continuation,p+1,p);
        }
        for(int x=7;x<=reach;++x)if(possible(x)){
            int n=x+1;
            while(n>1){int r=divisor[n];while(n%r==0)n/=r;if(r>2)factors[x].push_back(r);}
            for(int q=2*x-1;q<=reach;q+=6*x)if(possible(q))suppliers[x].push_back(q);
            long long q=2*x-1;
            while(q<=reach)q+=6*x;
            Unit hi=D;
            for(;q<=envelope;q+=6*x){
                if(possible(q))hi=std::max(hi,capBase[q]);
                if(ratio(D,q+1,q-1)<=hi){q=0;break;}
            }
            if(q)hi=std::max(hi,ratio(D,q+1,q-1));
            bound[x]=hi;
        }
    }
    bool possible(int p)const{return p>=7&&p%6==1&&divisor[p]==p;}
    void path_budget(int next){
        for(int p=7;p<=reach;p+=6)if(possible(p)){
            bool ok=!member[p];
            for(int q:factors[p])if(q<next&&!member[q]&&!feasible[q])ok=false;
            feasible[p]=ok;
        }
        for(int p=7+(reach-7)/6*6;p>=7;p-=6)if(possible(p)){
            Unit hi=bound[p];
            for(int t:suppliers[p])if(feasible[t])hi=std::max(hi,cap[t]);
            cap[p]=ratio(hi,p+1,p);
        }
    }
    Unit initial(const vector<int>& ys,int next,Unit z,Unit sig,Unit repeat){
        path_budget(std::min(next,1000));
        Unit tail=z+upper(sig,3), product=D;
        // For each small repeated z the selected simple roots containing z
        // spend at most its exponent from the full unitary balance. Assign a
        // root to its first handled z, so capacities of different z never
        // discount the same potential. At large e use all roots at once.
        static constexpr int capMax=8;
        struct Group { int z; Unit all; array<Unit,capMax> take; };
        vector<Group> groups;
        for(int z0:support){
            if(z0<=43){Group g{z0,D,{}};g.take.fill(D);groups.push_back(g);}
            else product=ratio(product,z0*z0+1,z0*z0);
        }
        (void)repeat;
        for(int y:ys)if(y%3==2){
            if(tail<2*D/y)throw std::runtime_error("negative tail");
            tail-=2*D/y;
            int p=y-1;
            if(!possible(p)||member[p])continue;
            Unit value=p<=reach?cap[p]:capBase[p];
            bool assigned=false;
            for(auto &g:groups)if(y%g.z==0){
                assigned=true;
                g.all=times(g.all,value);
                int v=0,t=y;do{++v;t/=g.z;}while(t%g.z==0);
                for(int e=capMax-1;e>=v;--e)g.take[e]=std::max(g.take[e],times(value,g.take[e-v]));
                break;
            }
            if(!assigned)product=times(product,value);
        }
        for(const auto&g:groups){
            Unit maxCost=0, power=1;
            for(int e=1;e<=capMax;++e){
                power*=g.z;
                if(e<2||(g.z%3==2&&e%2==1))continue;
                Unit base=e<capMax?g.take[e]:g.all;
                maxCost=std::max(maxCost,ratio(base,power+1,power));
            }
            product=times(product,maxCost);
        }
        if(tail>=D)throw std::runtime_error("no finite tail bound");
        return upper(Wide(product)*D,D-tail);
    }
    void record(Unit x){
        if(x>best){best=x;worst=support;}
        if(x>=threshold){++alternatives;if(alternatives<=10){
            std::cerr<<"candidate "<<x<<" / "<<D<<" roots";for(int p:support)std::cerr<<" "<<p;std::cerr<<"\n";}}
    }
    void visit(const vector<int>& ys,int index,Unit z,Unit sig,Unit repeat){
        ++visited;
        int remaining=count-(int)support.size();
        Unit current=initial(ys,primes[index],z,sig,repeat);
        if(!remaining){record(initial(ys,1000,z,sig,repeat));close_node(65535);return;}
        record(initial(ys,1000,z,sig,repeat));
        int mask=0;
        for(int j=0;j<smallCount;++j)if(member[primes[j]])mask|=1<<j;
        const auto& singleton=additional_table(mask);
        for(int i=index;i+remaining<=(int)primes.size();++i){
            Unit more=D,additional=D,linear=0;
            for(int j=0;j<remaining;++j){
                Unit p=primes[i+j];linear+=D/(p-1);more=ratio(more,p,p-1);additional=ratio(additional,p*p+1,p*p);
            }
            Unit extra=ratio(times(z,more-D-linear),4,3)+times(z,singleton[remaining][i]);
            // Recompute the old-root path bound at the new threshold only
            // when its cached looser value cannot already prune.
            if(extra<D&&Wide(current)*additional < Wide(threshold)*(D-extra)){close_node(i);return;}
            if(i!=index&&extra<D){
                current=initial(ys,primes[i],z,sig,repeat);
                if(Wide(current)*additional < Wide(threshold)*(D-extra)){close_node(i);return;}
            }
            int q=primes[i];
            vector<int> ny(ys);
            for(int v:ys)while(v<=cutoff/q){v*=q;ny.push_back(v);}
            member[q]=1;support.push_back(q);
            visit(ny,i+1,ratio(z,q,q-1),ratio(sig,q,q-(q%3==1?1:-1)),ratio(repeat,q*q+1,q*q));
            member[q]=0;support.pop_back();
        }
        throw "exhausted prime table";
    }
    void solve(){
        vector<int> ys;
        for(int y=2;y<=cutoff;y*=2)ys.push_back(y);
        visit(ys,0,D,D,D);
        std::cout<<"h "<<count<<" visited "<<visited<<" unclosed "<<alternatives
            <<" max "<<best<<" / "<<D<<" threshold "<<threshold<<" / "<<D<<" roots";
        for(int p:worst)std::cout<<" "<<p;
        std::cout<<"\n";
    }
};
int main(int argc,char**argv){
    Research r(std::atoi(argv[1]),argc>2?std::atoi(argv[2]):262144,argc>3?std::atoi(argv[3]):127,
        2*D-D/(argc>4?std::atoi(argv[4]):128));
    if(argc>5){r.certificate.open(argv[5],std::ios::binary);if(!r.certificate)throw std::runtime_error("certificate open");}
    r.solve();return r.alternatives!=0;
}
