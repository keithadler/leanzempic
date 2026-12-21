// Bounded 3D affine rule removal proposals. The checkers use exact arithmetic.
#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>
#include <sstream>
#include <vector>

using N = std::uint64_t;
using Mat = std::array<N,12>;
using Table = std::vector<Mat>;
using Word = std::vector<int>;
using Rules = std::vector<std::pair<Word,Word>>;

bool eval(const Word& w, const Table& t, bool rev, Mat& x) {
    x={1,0,0,0,0,1,0,0,0,0,1,0};
    for (size_t i=0;i<w.size();i++) {
        const Mat& y=t[w[rev ? w.size()-i-1 : i]];
        N mask=0;
        for(int j=0;j<12;j+=4) {
            N p=x[j],q=x[j+1],r=x[j+2];
            for(int k=0;k<4;k++) {
                x[j+k]=p*y[k]+q*y[4+k]+r*y[8+k]+(k==3?x[j+k]:0);
                mask|=x[j+k];
            }
        }
        if(mask>>59) return false; // next factor has entries <= 5
    }
    return true;
}

int main() {
    int index=0;
    for(std::string line;std::getline(std::cin,line);index++) {
        std::mt19937 gen(771+index);
        Rules rs;
        int n=0;
        std::istringstream ss(line);
        for(std::string s;ss>>s;) {
            rs.emplace_back();
            std::replace(s.begin(),s.end(),',',' ');
            auto sep=s.find('>');
            for(int side=0;side<2;side++) {
                std::istringstream w(side?s.substr(sep+1):s.substr(0,sep));
                for(int i;w>>i;) {
                    (side?rs.back().second:rs.back().first).push_back(i);
                    n=std::max(n,i+1);
                }
            }
        }
        Table t(n);
        bool flipped=false;
        int limit=n<=3?70000:3000;
        Rules keep;
        for(int i=0;i<limit && !rs.empty();i++) {
            for(auto &m:t) {
                unsigned z=gen();
                for(auto &v:m) { v=(z&3)<(i%3+1); z>>=2; }
                m[0]=1;
                if(i%5==0) {m[4]=m[8]=m[9]=0;m[5]=m[10]=1;}
                if(i%5==1) {m[4]=m[8]=0;}
                if(i%5==2) m[0]=1+(z&1);
                if(i%5==3) for(auto &v:m) if(v) v+=gen()%3;
            }
            for(bool rev:{false,true}) {
                keep.clear();
                bool ok=true;
                for(const auto &rule:rs) {
                    Mat l,r;
                    if(!eval(rule.first,t,rev,l)||!eval(rule.second,t,rev,r)){ok=false;break;}
                    for(int j=0;j<12;j++) if(l[j]<r[j]) {ok=false;break;}
                    if(!ok) break;
                    if(l[3]==r[3]) keep.push_back(rule);
                }
                if(!ok||keep.size()==rs.size()) continue;
                std::cout<<(flipped!=rev?"R":"F");
                for(auto &m:t) for(int j=0;j<12;j++) std::cout<<(j?',':' ')<<m[j]-(j==0);
                std::cout<<";";
                rs.swap(keep);
                flipped=rev;
                i=-1;
                break;
            }
        }
        std::cout<<(rs.empty()?"Y":"N")<<'\n';
    }
}
