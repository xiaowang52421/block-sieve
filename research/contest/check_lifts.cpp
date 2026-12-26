#include "outer_rank.hpp"
#include "fold_band.hpp"
#include <cmath>
#include <iostream>
#include <random>
#include <stdexcept>
using namespace carry_ring;

int main() {
    std::mt19937_64 rand(20261226);
    u64 outer=0,cycles=0,seen2=0;
    for(int l:{1,2,3,8,15,16,17,31,97,128,1001,4096})
      for(int cutoff:{1,2,4,17})
        for(int cap:{0,1,2,8}){
            std::vector<u32> F(l+1),G(l+1);
            std::vector<u64> w(l+1),mid(l+1),small,x(l+1),y(l+1);
            u32 sf=rand()%P,sg=rand()%P;
            for(int i=1;i<=l;i++){
                F[i]=rand()%P;G[i]=rand()%P;
                w[i]=(rand()%P)+((rand()%P)<<32);
                mid[i]=y[i]=rand()%P;
            }
            outer_rank::compute(l,cutoff,w.data(),F.data(),G.data(),sf,sg,mid.data(),small,cap);
            for(int a=cutoff;a<=l;a++)for(int b=cutoff;b<=l/a;b++) {
                int d=a*b,j=l+1-d;
                u64 f=u32(w[a]),g=w[b]>>32;
                x[d]=(x[d]+f*g)%P;
                y[a]=(y[a]+g*(F[j]+P-sf))%P;
                y[b]=(y[b]+f*(G[j]+P-sg))%P;
            }
            if(x!=small || y!=mid)throw std::logic_error("masked exterior mismatch");
            outer+=l;
        }

    for(int iteration=0;iteration<150;iteration++) {
        int p=8*(1+int(rand()%16)),len=1+int(rand()%32);
        std::vector<int> tag(len+1);
        std::vector<u64> w(len+1);
        for(int i=1;i<=len;i++) {
            tag[i]=int(rand()%(p*3));
            w[i]=(rand()%P)+((rand()%P)<<32);
        }
        for(int odd:{0,1}) {
            Vec rolled=folded_band::rolled_product(tag,1,len,p,odd,w.data());
            int k=p>>odd;
            Vec raw(6*k+1);
            for(int i=1;i<=len;i++)for(int j=1;j<=len;j++){
                if(odd && !(tag[i]&tag[j]&1))continue;
                int z=(tag[i]>>odd)+(tag[j]>>odd);
                raw[z]+=R(u32(w[i]))*(w[j]>>32);
            }
            for(int t=0;t<3*k;t++){
                int height=t/k;
                R value=rolled[t%k];
                for(int h=1;h<=height;++h)
                    value=sub(value,mul(raw[t-h*k]%MOD,power[height-h]));
                if(value%power[height] || (value/power[height])%P!=raw[t]%P)
                    throw std::logic_error("folded digit mismatch");
                cycles++;
                seen2+=height==2;
            }
        }
    }
    std::cout<<"OK outer_positions="<<outer<<" restored_digits="<<cycles<<" third_digits="<<seen2<<"\n";
}
