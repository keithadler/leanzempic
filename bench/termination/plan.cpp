// Untrusted bounded proposal generator. Every output is rechecked exactly.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>
#include <sstream>
#include <vector>

using Nat = std::uint64_t;
struct Mat { Nat a,b,u,c,d,v; };
using Word = std::vector<int>;
using Rules = std::vector<std::pair<Word,Word>>;
using Table = std::vector<Mat>;

bool eval(const Word& w, const Table& t, bool rev, Mat& x) {
    x = {1,0,0,0,1,0};
    for (size_t i=0; i<w.size(); ++i) {
        Mat y = t[w[rev ? w.size()-1-i : i]];
        // Each coefficient is <= 16. Refuse products that might overflow.
        if ((x.a|x.b|x.u|x.c|x.d|x.v) >> 58) return false;
        x = {x.a*y.a+x.b*y.c, x.a*y.b+x.b*y.d, x.a*y.u+x.b*y.v+x.u,
             x.c*y.a+x.d*y.c, x.c*y.b+x.d*y.d, x.c*y.u+x.d*y.v+x.v};
    }
    return true;
}

bool orient(const Rules& rs, const Table& t, bool rev, Rules& next) {
    next.clear();
    for (const auto& [l,r] : rs) {
        Mat x,y;
        if (!eval(l,t,rev,x) || !eval(r,t,rev,y) ||
            x.a<y.a || x.b<y.b || x.u<y.u || x.c<y.c || x.d<y.d || x.v<y.v)
            return false;
        if (x.u==y.u) next.emplace_back(l,r);
    }
    return next.size() < rs.size();
}

Word parse(std::string s, int& width) {
    std::replace(s.begin(),s.end(),',',' ');
    std::istringstream stream(s);
    Word w;
    for (int i; stream>>i;) { w.push_back(i); width=std::max(width,i+1); }
    return w;
}

int main() {
    int index=0;
    for (std::string line; std::getline(std::cin,line); ++index) {
        std::mt19937 gen(453+index);
        std::istringstream stream(line);
        Rules rs, next;
        int n=0;
        for (std::string token; stream>>token;) {
            auto sep=token.find('>');
            auto left=parse(token.substr(0,sep),n);
            rs.emplace_back(left,parse(token.substr(sep+1),n));
        }
        Table t(n);
        bool flipped=false;
        std::ostringstream out;
        int limit=n<=3 ? 90000 : 8000;
        for (int k=0; k<limit && !rs.empty(); ++k) {
            for (int i=0;i<n;i++) {
                auto pick=[&]()->Nat {return gen()%(2+k%4);};
                if (k<n) t[i]={1,0,Nat(i==k),0,1,0};
                else if (k<4096+n && n==2) {
                    unsigned j=(k-n)>>(6*i);
                    t[i]={1+(j&1),(j>>1)&1,(j>>2)&1,(j>>3)&1,(j>>4)&1,(j>>5)&1};
                } else if (k%7==0) t[i]={1,0,pick(),0,1,0};
                else if (k%7==1) t[i]={1+pick(),0,pick(),0,1,0};
                else if (k%7==2) t[i]={1,pick(),pick(),0,1,pick()};
                else if (k%7==3) t[i]={1,pick(),pick(),pick(),pick(),pick()};
                else t[i]={1+pick(),pick(),pick(),pick(),pick(),pick()};
            }
            for (bool rev : {false,true}) {
                if (!orient(rs,t,rev,next)) continue;
                out << (flipped!=rev ? "R" : "F");
                for (Mat m:t)
                    out << " " << m.a-1 << "," << m.b << "," << m.u << ","
                        << m.v << "," << m.c << "," << m.d;
                out << ";";
                flipped=rev;
                rs.swap(next);
                k=-1; // A smaller residual may admit an earlier table.
                break;
            }
        }
        std::cout << out.str() << (rs.empty() ? "Y" : "N") << '\n';
    }
}
