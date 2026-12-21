// Search for affine automata. Every candidate is checked independently.
#include <algorithm>
#include <iostream>
#include <random>
#include <cmath>
#include <string>
#include <vector>
using namespace std;
using I=long long;
struct Machine {int e[64]={}; bool hit[64]={},cost[64]={};};
int n,m;
vector<int> l,r;
mt19937 rng;
bool wide;
int pick(int k){return rng()%k;}
// Words have at most 15 letters. The score is bounded by 15*16^14.
// A zero penalty suffices to propose a table for independent replay.
int score(const Machine &a){
 int s=0;
 for(int i=0;i<m;i++){
  int q=i,j=i,p=0,t=0;
  I x=0,y=0;
  for(int c:l){
   int k=q*n+c; q=a.e[k];
   if(a.cost[k])x+=1LL<<(4*p);
   p+=a.hit[k];
  }
  for(int c:r){
   int k=j*n+c; j=a.e[k];
   if(a.cost[k])y+=1LL<<(4*t);
   t+=a.hit[k];
  }
  s+=(wide?3:5)*(q!=j)+5*max(0,t-p)+5*(x<=y)+2*(x<y)+(x==0);
 }
 return s;
}
void emit(Machine &a,bool rev){
 cout<<(rev?"V ":"U ")<<m<<" "<<n;
 for(int u=0;u<3;u++){
  cout<<" ";
  for(int k=0;k<n*m;k++)cout<<(k?",":"")<<(u==0?a.e[k]:u==1?int(a.cost[k]):15*int(a.hit[k]));
 }
 cout<<endl;
}
bool search(int rounds){
 for(int it=0;it<rounds;it++){
  bool rev=it%2;
  if(rev){reverse(l.begin(),l.end());reverse(r.begin(),r.end());}
  m=wide ? 4+pick(12) : 2+pick(11);
  Machine a;
  for(int k=0;k<m*n;k++)a.e[k]=pick(m);
  a.hit[pick(m*n)]=true; for(int k=0;k<n*m;k++)a.cost[k]=pick(2);
  if(it%3==0){
    int c=pick(n);
    for(int i=0;i<m;i++)a.e[i*n+c]=(i+1)%m;
    a.hit[(m-1)*n+c]=true;
  }
  int best=score(a);
  int steps=wide ? 5500 : 3500;
  for(int z=0;z<steps;z++){
   if(!best){emit(a,rev);return true;}
   Machine b=a;
   for(int h=1+pick(2);h;h--){
    int k=pick(m*n*2);
    if(k<m*n)b.e[k]=pick(m);
    else if(pick(2))b.hit[k-m*n]^=1;
    else b.cost[k-m*n]^=1;
   }
   int d=score(b);
   if(d<=best || pick(10000)<10000*exp((best-d)/(3.0-2.95*z/steps))){
    a=b;best=d;
   }
  }
  if(rev){reverse(l.begin(),l.end());reverse(r.begin(),r.end());}
 }
 return false;
}
int main(int argc,char**argv){
 if(argc!=2 || (string(argv[1])!="small" && string(argv[1])!="wide"))return 2;
 wide=string(argv[1])=="wide";
 rng.seed(wide?25431:79017);
 for(string line;getline(cin,line);){
  l.clear();r.clear();n=0;
  bool side=false;
  for(char c:line){
   if(c=='>' && !side)side=true;
   else if(c>='0'&&c<='2'){(side?r:l).push_back(c-'0');n=max(n,c-'0'+1);}
   else if(c!=',')return 2;
  }
  if(l.empty()||r.empty()||max(l.size(),r.size())>15||!search(wide?650:500))cout<<"-"<<endl;
 }
}
