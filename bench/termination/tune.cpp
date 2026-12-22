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
constexpr int dim=3;
using Matrix=std::array<double,dim*dim>;
using Table=std::vector<Matrix>;

Matrix eval(const Word& w,const Table& t) {
    Matrix m{};
    for(int i=0;i<dim;i++) m[i*dim+i]=1;
    for(int j:w) {
        Matrix old=m;
        for(int i=0;i<dim;i++) for(int k=0;k<dim;k++){
            double sum=0;
            for(int h=0;h<dim;h++) sum+=old[i*dim+h]*t[j][h*dim+k];
            m[i*dim+k]=sum;
        }
    }
    return m;
}

double loss(const Rules& rs, const Table& t, double cutoff) {
    double score=0;
    for (const auto& rule:rs) {
        auto l=eval(rule.first,t), r=eval(rule.second,t);
        for(int i=0;i<dim*dim;i++) {
            if(l[i]<r[i] || (i==0 && l[i]==r[i]))
                score+=0.00001+(r[i]-l[i]+(i==0))/(1+r[i]+l[i]);
        }
        if(score>cutoff) break;
    }
    return score;
}

int main(int argc, char** argv){
    bool retry=argc>3 && std::string(argv[3])=="retry";
    bool deep=argc>1;
    bool focus=argc>2;
    int idx=0;
    for(std::string line;std::getline(std::cin,line);idx++) {
        std::mt19937 gen(idx+(retry?198247:focus?77731:deep?10091:121));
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
        if(rs.empty()) {std::cout<<"-\n";continue;}
        bool solved=false,rev=false;
        Table t(n);
        // Bound the product exponent. Rounding is checked by independent exact replay.
        for(int trial=0;trial<(retry?100:focus?180:deep?60:36) && !solved;trial++) {
            int bound=retry?1+trial%3:focus?1+trial%7:deep?1+trial%4:1+trial%6;
            if (focus && trial%5==0) {
                rev=!rev;
                for(auto &rule:rs) {
                    std::reverse(rule.first.begin(),rule.first.end());
                    std::reverse(rule.second.begin(),rule.second.end());
                }
            }
            if(len*std::log2(dim*bound)>800) continue;
            for(auto& m:t) for(int i=0;i<dim*dim;i++) m[i]=i ? gen()%(bound+1) : 1+gen()%bound;
            double score=loss(rs,t,1e20);
            int steps=(retry?270:focus?420:deep?320:200)*n;
            for(int k=0;k<steps && score>0;k++) {
                int j=gen()%n,i=gen()%(dim*dim);
                double save=t[j][i];
                t[j][i]=i?gen()%(bound+1):1+gen()%bound;
                if(save==t[j][i]) continue;
                double temp=(focus?((trial%3==0)?0.002:trial%3==1?0.05:0.4):deep?0.3:0.04)*std::pow(0.001,double(k)/steps);
                double limit=score-temp*std::log((1.+gen())/(1.+gen.max()));
                double next=loss(rs,t,limit);
                if(next<=limit) score=next; else t[j][i]=save;
            }
            solved=score==0;
        }
        if(solved) {
            // Translate the origin by (1,0). For each matrix M, use
            // x ↦ Mx + M(1,0) - (1,0) in the affine checker.
            std::cout<<(rev?"B":"C");
            for(auto &m:t) {
                for(int i=0;i<dim;i++) {
                    for(int k=0;k<dim;k++)
                        std::cout<<(i+k?',':' ')<<int(m[i*dim+k]-(i+k==0));
                    std::cout<<","<<int(m[i*dim]-(i==0));
                }
            }
        } else std::cout<<"-";
        std::cout<<'\n';
    }
}
