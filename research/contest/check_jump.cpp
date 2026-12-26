#include "jump.hpp"
#include <cmath>
#include <iostream>
#include <random>
#include <vector>
#include <stdexcept>

using namespace strip;
int main() {
    std::mt19937_64 rng(140227);
    I checks=0,points=0,candidates_seen=0,trues=0;
    auto verify=[&](I C,I A,I M,int h,I left,I right) {
        std::vector<int> seen(h,0);
        modular_hits(C,A,M,h,left,right,[&](int j){++seen.at(j);});
        for(int j=0;j<h;j++) {
            I x=(C+A*j)%M;
            int expect=x<=right || x>=M-left;
            if(seen[j]!=expect) throw std::runtime_error("non-exact Euclidean generator");
        }
        ++checks;
        points+=h;
    };
    for(int m=1;m<=17;m++) for(int c=0;c<m;c++) for(int a=0;a<m;a++)
        for(int l=0;l<m;l++) for(int r=0;r<m-l;r++) {
            verify(c,a,m,1+rng()%50,l,r);
        }
    for(int i=0;i<10000;i++) {
        I M=1+rng()%1000000000000ULL,A=rng()%M,C=rng()%M;
        I lo=rng()%M,hi=rng()%(M-lo);
        verify(C,A,M,1+int(rng()%256),lo,hi);
    }
    std::cout<<"modular progressions "<<checks<<" points "<<points<<'\n';
    checks=points=0;
    for(int i=0;i<30000;i++) {
        I u=1+rng()%1000000000000ULL;
        int maxb=int(std::sqrt(double(u)));
        int a=1+rng()%maxb,h=std::min(1+int(rng()%512),maxb-a+1);
        I width=1+rng()%(1+maxb/3);
        int root=std::max(1,int(std::sqrt(double(u)/width)));
        std::vector<int> seen(h,0);
        auto visit=[&](int b){++seen.at(b-a);++candidates_seen;};
        candidates(u,width,a,a+h-1,root,int(rng()%5),visit,
                   [&](int l,int r){for(int b=l;b<=r;b++)visit(b);});
        for(int j=0;j<h;j++) {
            int b=a+j;
            I x=u%b;
            int good=(x<=width || b-x<=width);
            if(seen[j]<good || seen[j]>1) throw std::runtime_error("lost or duplicate candidate");
            trues+=good;
        }
        ++checks;
        points+=h;
    }
    std::cout<<"reciprocal strips "<<checks<<" points "<<points
             <<" emitted "<<candidates_seen<<" actual "<<trues<<'\n';
}
