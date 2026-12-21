// Search small multiplicative matrices by minimizing normalized inequality
// violations. Floating-point scores are heuristic. Only exact replay counts.
#include <algorithm>
#include <array>
#include <cmath>
#include <iostream>
#include <random>
#include <sstream>
#include <vector>
using Word=std::vector<int>;
using Rules=std::vector<std::pair<Word,Word>>;
using Matrix=std::array<double,4>;
using Table=std::vector<Matrix>;

Matrix eval(const Word& w,const Table& t) {
    Matrix m{1,0,0,1};
    for (int j:w) {
        auto [a,b,c,d]=m;
        auto [p,q,r,s]=t[j];
        m={a*p+b*r,a*q+b*s,c*p+d*r,c*q+d*s};
    }
    return m;
}

double loss(const Rules& rs, const Table& t, double cutoff) {
    double score=0;
    for (const auto& rule:rs) {
        auto l=eval(rule.first,t), r=eval(rule.second,t);
        for(int i=0;i<4;i++) {
            if(l[i]<r[i] || (i==0 && l[i]==r[i]))
                score+=0.001+(r[i]-l[i]+(i==0))/(1+r[i]+l[i]);
        }
        if(score>cutoff) break;
    }
    return score;
}

int main(){
    int idx=0;
    for(std::string line;std::getline(std::cin,line);idx++) {
        std::mt19937 gen(idx+121);
        std::istringstream text(line);
        Rules rs;
        int n=0,len=0;
        for(std::string s;text>>s;){
            std::replace(s.begin(),s.end(),',',' ');
            auto sep=s.find('>');
            rs.emplace_back();
            for(int side=0;side<2;side++) {
                std::istringstream w(side?s.substr(sep+1):s.substr(0,sep));
                auto& word=side?rs.back().second:rs.back().first;
                for(int i;w>>i;){word.push_back(i);n=std::max(n,i+1);}
                len=std::max(len,int(word.size()));
            }
        }
        bool solved=false;
        Table t(n);
        // Bound the largest product below 2^53, keeping integer comparisons exact.
        for(int trial=0;trial<16 && !solved;trial++) {
            int bound=1+(trial%5);
            if(len*std::log2(2*bound)>52) continue;
            for(auto& m:t) for(int i=0;i<4;i++) m[i]=i ? gen()%(bound+1) : 1+gen()%bound;
            double score=loss(rs,t,1e20);
            int steps=120*n;
            for(int k=0;k<steps && score>0;k++) {
                int j=gen()%n,i=gen()%4;
                double save=t[j][i];
                t[j][i]=i?gen()%(bound+1):1+gen()%bound;
                if(save==t[j][i]) continue;
                double temp=0.04*std::pow(0.001,double(k)/steps);
                double limit=score-temp*std::log((1.+gen())/(1.+gen.max()));
                double next=loss(rs,t,limit);
                if(next<=limit) score=next; else t[j][i]=save;
            }
            solved=score==0;
        }
        if(solved) {
            // Translate the origin by (1,0). For each matrix M, use
            // x ↦ Mx + M(1,0) - (1,0) in the affine checker.
            std::cout<<"F";
            for(auto [a,b,c,d]:t)
                std::cout<<" "<<int(a-1)<<","<<int(b)<<","<<int(a-1)<<","<<int(c)<<","<<int(c)<<","<<int(d);
        } else std::cout<<"-";
        std::cout<<'\n';
    }
}
