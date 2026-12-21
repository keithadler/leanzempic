// Enumerate context-dependent substitutions into a known affine machine.
// Floating-point screening only. contextual.py rebuilds exact product tables.
#include <algorithm>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
struct E{int q;double v,p;};
int main(){
 int m,b,n,s;
 while(cin>>m>>b>>n>>s){
  if(m<1 || m>256 || b<1 || b>256 || n<2 || n>3 || s<2 || s>10)return 2;
  vector<E> map(b*m);
  for(auto &e:map)if(!(cin>>e.q>>e.v>>e.p)||e.q<0||e.q>=m)return 2;
  string l,r;
  int count; if(!(cin>>count)||count<0)return 2;
  while(count--){
   if(!(cin>>l>>r))return 2;
   for(char c:l+r)if(c<'0'||c>='0'+n)return 2;
   bool found=false;
   for(int rev=0;rev<2&&!found;rev++){
    if(rev){reverse(l.begin(),l.end());reverse(r.begin(),r.end());}
    int d=n*s;
    vector<int> next(d),code(d);
    auto path=[&](const string&w,int q){
      for(char c:w)q=next[q*n+c-'0'];
      return q;
    };
    auto run=[&](const string&w,int q,int i){
      E a{i,0,1};
      for(char c:w){
        int h=q*n+c-'0';q=next[h];
        E e=map[code[h]*m+a.q];
        a.v+=a.p*e.v;a.p*=e.p;a.q=e.q;
      }
      return a;
    };
    auto inc=[](vector<int>&v,int k){
      for(auto &a:v){if(++a<k)return true;a=0;}
      return false;
    };
    // Reject unequal final parser states before assigning outputs.
    int chain=0;
    auto advance=[&](){
      if(s==2)return inc(next,s);
      return ++chain<2*s;
    };
    do{
      if(s>2){
        // Run length counter. The other symbol resets the chain.
        int c=chain/s;
        for(int j=0;j<s;j++){
          next[2*j+c]=(j+1<s)?j+1:chain%s;
          next[2*j+1-c]=0;
        }
      }
      bool ok=true;
      for(int i=0;i<s;i++)if(path(l,i)!=path(r,i)){ok=false;break;}
      if(!ok)continue;
      do{
        ok=true;
        for(int q=0;q<s&&ok;q++)for(int i=0;i<m;i++){
          E a=run(l,q,i),z=run(r,q,i);
          if(a.q!=z.q||a.v<=z.v||a.p<z.p){ok=false;break;}
        }
        if(ok){
          cout<<(rev?"V":"U");
          for(int i:next)cout<<" "<<i;
          for(int i:code)cout<<" "<<i;
          cout<<endl;
          found=true;break;
        }
      }while(inc(code,b));
    }while(!found&&advance());
   }
   if(!found)cout<<"-"<<endl;
  }
 }
}
