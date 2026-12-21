// Fast untrusted filter. Only exact Python/Lean/Haskell checks certify a rule.
#include <algorithm>
#include <iostream>
#include <string>
#include <vector>
using namespace std;

struct Edge { int q; double cost,scale; };
using Letter=vector<Edge>;

bool passes(const string &l,const string &r,const Letter *letters[],int m) {
    auto run=[&](const string &w,int q){
        Edge state{q,0,1};
        for(char c:w){
            auto e=(*letters[c-'0'])[state.q];
            state.q=e.q;
            state.cost+=state.scale*e.cost;
            state.scale*=e.scale;
        }
        return state;
    };
    for(int q=0;q<m;q++){
        Edge a=run(l,q),b=run(r,q);
        if(a.q!=b.q || a.cost<=b.cost || a.scale<b.scale)return false;
    }
    return true;
}

int main(){
    int m,size,count;
    while(cin>>m>>size>>count){
        if(m<1 || size<1 || count<0)return 2;
        vector<Letter> ts(size,Letter(m));
        for(auto &letter:ts)for(auto &e:letter){
            if(!(cin>>e.q>>e.cost>>e.scale) || e.q<0 || e.q>=m)return 2;
        }
        for(int i=0;i<count;i++){
            string l,r;
            if(!(cin>>l>>r) || (l+r).find_first_not_of("012")!=string::npos)return 2;
            string u(l.rbegin(),l.rend()),v(r.rbegin(),r.rend());
            int n=max(*max_element(l.begin(),l.end()),*max_element(r.begin(),r.end()))-'0'+1;
            bool found=false;
            for(int a=0;a<size&&!found;a++)
            for(int b=0;b<size&&!found;b++)
            for(int c=0;c<(n==3?size:1)&&!found;c++){
                const Letter *letters[]={&ts[a],&ts[b],&ts[c]};
                bool forward=passes(l,r,letters,m);
                if(forward||passes(u,v,letters,m)){
                    cout<<(forward?"U ":"V ")<<a<<" "<<b<<" "<<c<<"\n";
                    found=true;
                }
            }
            if(!found)cout<<"-\n";
        }
    }
}
