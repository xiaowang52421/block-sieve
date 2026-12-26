#include "word_fft.hpp"
#include "fold_ring.hpp"
#include <chrono>
#include <iostream>
#include <random>
#include <string>
using namespace carry_ring;

int main(int argc,char**argv){
    int kmax=argc==2?std::stoi(argv[1]):12;
    if(kmax<1 || kmax>22)throw std::invalid_argument("kmax");
    std::mt19937_64 rng(20261226);
    auto rnd=[&](){return ((R(rng())<<64)+rng())%MOD;};
    unsigned tests=0;
    u64 slots=0;
    for(int h=1;h<=kmax;h++){
        int n=1<<h;
        for(int mode=0;mode<(h<=13?5:2);mode++) {
            Vec x(n),y(n),expected(n);
            for(int i=0;i<n;i++){x[i]=rnd();y[i]=rnd();}
            if(mode==1) {
                std::fill(x.begin(),x.end(),MOD-1);
                std::fill(y.begin(),y.end(),MOD-1);
                std::fill(expected.begin(),expected.end(),R(n));
            } else if(mode==2) {
                std::fill(y.begin(),y.end(),0);
            } else if(mode==3) {
                std::fill(x.begin(),x.end(),0);
                x[n-1]=R(P-1);
                for(int j=0;j<n;j++)expected[j]=mul(P-1,y[(j+1)%n]);
            } else if(h<=9) {
                for(int i=0;i<n;i++)for(int j=0;j<n;j++) {
                    int k=(i+j)%n;
                    expected[k]=add(expected[k],mul(x[i],y[j]));
                }
            } else {
                auto ab=carry_ring::product(x,y);
                for(int j=0;j<n;j++)expected[j]=add(ab[j],j+1<n?ab[j+n]:0);
            }
            // Force the same fallback reached above the available root order.
            if(n<=32)integer_fft::product(x,y);
            else carry_ring::cyclic_product(x,y,5);
            if(x!=expected)throw std::logic_error("fixed-point product mismatch");
            ++tests;slots+=n;
        }
    }
    std::cout<<"OK integer_FFT cases="<<tests<<" cyclic_coefficients="<<slots<<" largest="<<(1<<kmax)<<"\n";
}
