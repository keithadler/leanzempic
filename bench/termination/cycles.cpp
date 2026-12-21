// Color DFS on the entire graph of binary strings of a specified length.
// Only back edges yield certificates. Exhaustion gives no global verdict.
#include <algorithm>
#include <iostream>
#include <vector>
#include <sstream>
#include <string>
#include <utility>
using namespace std;
struct Pattern {unsigned mask, lhs, change; int rule,pos;};
struct Frame {unsigned x; int next;};
int main(int argc,char **argv){
    int n=argc>1?stoi(argv[1]):21;
    if(n<1||n>25) return 1;
    for(string line;getline(cin,line);){
        if(line.empty()){cout<<"-\n";continue;}
        vector<Pattern> patterns;
        istringstream row(line);
        int k=0;
        for(string pair;row>>pair;k++){
            auto sep=pair.find('>');
            auto lhs=pair.substr(0,sep),rhs=pair.substr(sep+1);
            if(lhs.size()!=rhs.size()||pair.find_first_not_of("01,>")!=string::npos)return 2;
            unsigned l=0,r=0;int size=0;
            for(size_t j=0;j<lhs.size();j+=2,size++){
                l|=unsigned(lhs[j]-'0')<<size;
                r|=unsigned(rhs[j]-'0')<<size;
            }
            for(int i=0;i+size<=n;i++)patterns.push_back({((1u<<size)-1)<<i,l<<i,(l^r)<<i,k,i});
        }
        vector<unsigned char> color(1u<<n);
        vector<Frame> stack;
        bool found=false;
        for(unsigned start=0;start<color.size()&&!found;start++){
            if(color[start])continue;
            color[start]=1;
            stack.push_back({start,0});
            while(!stack.empty()&&!found){
                auto &frame=stack.back();
                if(frame.next==int(patterns.size())){color[frame.x]=2;stack.pop_back();continue;}
                auto &pat=patterns[frame.next++];
                if((frame.x&pat.mask)!=pat.lhs)continue;
                unsigned y=frame.x^pat.change;
                if(!color[y]){color[y]=1;stack.push_back({y,0});continue;}
                if(color[y]!=1)continue;
                found=true;
                for(int i=0;i<n;i++)cout<<char('a'+((y>>i)&1));
                cout<<" 0";
                auto it=find_if(stack.begin(),stack.end(),[y](Frame f){return f.x==y;});
                for(;it!=stack.end();it++){
                    auto &step=patterns[it->next-1];
                    cout<<" "<<step.rule<<","<<step.pos;
                }
            }
        }
        if(!found)cout<<"-";
        cout<<'\n';
    }
}
