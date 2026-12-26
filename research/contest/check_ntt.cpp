#include "ntt.hpp"
#include <algorithm>
#include <chrono>
#include <iostream>
#include <random>
#include <stdexcept>
#include <vector>
using namespace short_ntt;
using Vec=std::vector<u32>;
void reference(Vec& a,bool invert) {
    const int n=int(a.size());
    for(int i=1,j=0;i<n;++i) {
        int b=n/2;
        while(j&b){j^=b;b/=2;}
        j^=b;
        if(i<j)std::swap(a[i],a[j]);
    }
    for(int h=1;h<n;h*=2) {
        auto z=power(3,(P-1)/(2*h));
        if(invert) z=power(z,P-2);
        for(int k=0;k<n;k+=2*h) {
            u32 w=1;
            for(int i=k;i<k+h;i++) {
                u32 x=a[i],y=product(w,a[i+h]);
                a[i]=(x+y)%P;a[i+h]=(x+P-y)%P;
                w=product(w,z);
            }
        }
    }
    if(invert) {
        u32 in=power(n,P-2);
        for(auto& x:a)x=product(x,in);
    }
}
int main(int argc,char** argv) {
    int high=argc==2?std::stoi(argv[1]):20;
    std::mt19937_64 rng(4244556677);
    std::cout<<"length,tests,median_ms,checksum\n";
    for(int k=6;k<=high;++k) {
        int n=1<<k, loops=k<=14?12:5;
        std::vector<double> times;
        Vec a(n),b(n),x(n),y(n),u(n),v(n);
        u64 checksum=0;
        for(int t=0;t<loops;++t) {
            if(t==0) {
                for(int i=0;i<n;++i) a[i]=rng()%P,b[i]=rng()%P;
                x=a;y=b;
                reference(x,false);reference(y,false);
                for(int i=0;i<n;i++)x[i]=product(x[i],y[i]);
                reference(x,true);
            }
            if(t==1){std::fill(a.begin(),a.end(),P-1);b=a;std::fill(x.begin(),x.end(),u32(n));}
            if(t>=2) {
                std::fill(a.begin(),a.end(),0);std::fill(x.begin(),x.end(),0);
                for(auto& i:b)i=rng()%P;
                for(int j=0;j<4;++j) {
                    int z=rng()%n;u32 f=rng()%P;
                    a[z]=(a[z]+f)%P;
                    for(int i=0;i<n;++i) x[(i+z)&(n-1)]=(x[(i+z)&(n-1)]+u64(f)*b[i])%P;
                }
            }
            u=a;v=b;
            auto t1=std::chrono::steady_clock::now();
            cyclic(u.data(),v.data(),n);
            times.push_back(std::chrono::duration<double,std::milli>(std::chrono::steady_clock::now()-t1).count());
            if(x!=u) {
                int idx=int(std::mismatch(x.begin(),x.end(),u.begin()).first-x.begin());
                throw std::runtime_error("n="+std::to_string(n)+" test="+std::to_string(t)+" idx="+
                    std::to_string(idx)+" got="+std::to_string(u[idx])+" want="+std::to_string(x[idx]));
            }
            for(auto i:u)checksum=checksum*1000003+i;
        }
        std::sort(times.begin(),times.end());
        std::cout<<n<<','<<loops<<','<<times[loops/2]<<','<<checksum<<std::endl;
    }
}
