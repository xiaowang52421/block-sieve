// Fixed-point fallback for polynomial products outside the available root
// range. All butterfly arithmetic is integer, including root construction.
#pragma once
#include <array>
#include <bit>
#include <cstdint>
#include <stdexcept>
#include <vector>

namespace integer_fft {
using U=std::uint64_t;
using W=__uint128_t;
constexpr int frac=8, words=13, bits=64*frac;
constexpr W modulus=W(998244353)*998244353*998244353;
constexpr int max_log=28;

// Sign and magnitude, scaled by 2^512. The spare 320 integer bits cover
// the unnormalized inverse of a squared length-2^28 spectrum.
struct Number {
    std::array<U,words> d{};
    bool negative=false;

    Number()=default;
    explicit Number(W x) {d[frac]=U(x);d[frac+1]=U(x>>64);}
    static int cmp(const Number& a,const Number& b) {
        for(int i=words-1;i>=0;--i) {
            if(a.d[i]>b.d[i])return 1;
            if(a.d[i]<b.d[i])return -1;
        }
        return 0;
    }
    void subtract(const Number& b) {
        U borrow=0;
        for(int i=0;i<words;i++) {
            W v=(W(1)<<64)+d[i]-b.d[i]-borrow;
            d[i]=U(v);borrow=1-U(v>>64);
        }
        if(borrow)throw std::logic_error("magnitude subtraction underflow");
    }
    void left(int dist,U digit=0) {
        U carry=digit;
        for(auto& x:d) {
            U next=x>>(64-dist);
            x=(x<<dist)|carry;
            carry=next;
        }
        if(carry)throw std::overflow_error("radix shift");
    }
    Number half() const {
        Number y;
        for(int i=0;i<words;i++) {
            y.d[i]=d[i]>>1;
            if(i+1<words)y.d[i]|=d[i+1]<<63;
        }
        y.negative=negative;
        return y;
    }
    friend Number operator-(Number a) {a.negative=!a.negative;return a;}
    friend Number operator+(const Number& a,const Number& b) {
        if(a.negative!=b.negative) {
            if(cmp(a,b)>=0){Number r=a;r.subtract(b);return r;}
            Number r=b;r.subtract(a);return r;
        }
        Number r;
        U carry=0;
        for(int i=0;i<words;i++) {
            W t=W(a.d[i])+b.d[i]+carry;
            r.d[i]=U(t);carry=U(t>>64);
        }
        if(carry)throw std::overflow_error("radix addition");
        r.negative=a.negative;
        return r;
    }
    friend Number operator-(const Number& a,const Number& b){return a+(-b);}
    friend Number operator*(const Number& a,const Number& b){
        std::array<U,2*words> v{};
        for(int i=0;i<words;i++)if(a.d[i]){
            U carry=0;
            for(int j=0;j<words;j++) {
                W t=W(a.d[i])*b.d[j]+v[i+j]+carry;
                v[i+j]=U(t);carry=U(t>>64);
            }
            v[i+words]=carry;
        }
        Number out;
        for(int i=0;i<words;i++)out.d[i]=v[frac+i];
        for(int i=words+frac;i<2*words;i++)if(v[i])
            throw std::overflow_error("fixed-point product");
        out.negative=a.negative!=b.negative;
        return out;
    }
    // Restoring square root of a value in [0,1]. Extract two integer bits
    // per round from the radicand represented as x*2^512.
    Number sqrt_unit() const {
        Number q,rem;
        for(int i=bits;i>=0;--i) {
            int at=2*i-bits;
            U digit=at<0?0:(d[at/64]>>(at%64))&3;
            rem.left(2,digit);
            q.left(1);
            Number trial=q;
            trial.left(1,1);
            if(cmp(rem,trial)>=0){rem.subtract(trial);q.d[0]|=1;}
        }
        return q;
    }
    W rounded_mod(int shift) const {
        unsigned top=unsigned((d[frac]>>(shift-2))&3);
        if(top==1 || top==2)throw std::logic_error("ambiguous FFT rounding");
        W result=0;
        bool any=top==3;
        for(int i=words-1;i>=frac;i--) {
            U limb=d[i]>>shift;
            if(i+1<words)limb|=d[i+1]<<(64-shift);
            any=any || limb;
            result=((result<<32)+(limb>>32))%modulus;
            result=((result<<32)+std::uint32_t(limb))%modulus;
        }
        if(any && negative)throw std::logic_error("negative FFT coefficient");
        if(top==3)result=(result+1)%modulus;
        return result;
    }
};

struct Complex {
    Number re,im;
    friend Complex operator+(const Complex& x,const Complex& y){return {x.re+y.re,x.im+y.im};}
    friend Complex operator-(const Complex& x,const Complex& y){return {x.re-y.re,x.im-y.im};}
    friend Complex operator*(const Complex& x,const Complex& y) {
        Number a=x.re*y.re,b=x.im*y.im;
        return {a-b,(x.re+x.im)*(y.re+y.im)-a-b};
    }
    Complex square() const {
        Number a=re*im;
        return {(re+im)*(re-im),a+a};
    }
};

inline const std::array<Complex,max_log+1>& roots() {
    static const auto data=[](){
        std::array<Complex,max_log+1> r{};
        Number one(1);
        r[1]={-one,Number()};
        r[2]={Number(),one};
        for(int k=3;k<=max_log;k++) {
            const Number& c=r[k-1].re;
            r[k]={(one+c).half().sqrt_unit(),(one-c).half().sqrt_unit()};
        }
        return r;
    }();
    return data;
}

inline void transform(std::vector<Complex>& a,bool inverse) {
    int n=int(a.size());
    for(int i=1,j=0;i<n;i++){
        int b=n>>1;
        while(j&b){j^=b;b>>=1;}
        j^=b;
        if(i<j)std::swap(a[i],a[j]);
    }
    for(int h=1,k=1;h<n;h*=2,k++){
        Complex delta=roots()[k];
        if(inverse)delta.im=-delta.im;
        Complex w{Number(1),Number()};
        for(int j=0;j<h;++j) {
            for(int i=j;i<n;i+=2*h) {
                Complex u=a[i],v=j?w*a[i+h]:a[i+h];
                a[i]=u+v;
                a[i+h]=u-v;
            }
            if(j+1<h)w=w*delta;
        }
    }
}

// Square the transform of a+i*b. The imaginary part of the inverse
// is exactly 2*n*(a*b) before rounding, including cyclic wrap.
inline void product(std::vector<W>& a,const std::vector<W>& b) {
    int n=int(a.size());
    if(a.size()!=b.size() || n<2 || !std::has_single_bit(unsigned(n)) || n>(1<<max_log))
        throw std::invalid_argument("invalid fixed-point transform length");
    std::vector<Complex> x(n);
    for(int i=0;i<n;i++) {
        if(a[i]>=modulus || b[i]>=modulus)throw std::invalid_argument("invalid lifted residue");
        x[i]={Number(a[i]),Number(b[i])};
    }
    transform(x,false);
    for(auto& z:x)z=z.square();
    transform(x,true);
    int shift=1+std::countr_zero(unsigned(n));
    for(int i=0;i<n;i++)a[i]=x[i].im.rounded_mod(shift);
}
}
