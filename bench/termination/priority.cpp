// Search forward closures, extending both endpoints by matching contexts.
#include <algorithm>
#include <iostream>
#include <sstream>
#include <queue>
#include <string>
#include <vector>
#include <unordered_set>
using namespace std;
struct Node{string l,r;int prev,rule,left,pos;};
int main(int argc,char**argv){
 int weight=argc>2?stoi(argv[2]):3;
 int cap=argc>1?stoi(argv[1]):4000;
 for(string line;getline(cin,line);){
  vector<pair<string,string>> rs;
  istringstream ss(line);
  for(string token;ss>>token;){
   replace(token.begin(),token.end(),',',' ');
   auto k=token.find('>');
   rs.emplace_back();
   for(int side=0;side<2;side++){
    istringstream w(side?token.substr(k+1):token.substr(0,k));
    for(int i;w>>i;)(side?rs.back().second:rs.back().first)+=char('a'+i);
   }
  }
  vector<Node> q;
  int lim=rs.size()>12?min(cap,600):cap;
  if(rs.size()>45)lim=0;
  q.reserve(lim+rs.size()+1);
  unordered_set<string> seen;
  for(int k=0;k<int(rs.size());k++)q.push_back({rs[k].first,rs[k].second,-1,k,0,0});
  bool found=false;
  using P=pair<int,int>;
  priority_queue<P,vector<P>,greater<P>> heap;
  for(int i=0;i<int(q.size());i++) heap.emplace(0,i);
  while(!heap.empty()) {
   int i=heap.top().second;
   heap.pop();
   auto &v=q[i];
   size_t offset=v.r.find(v.l);
   if(offset!=string::npos){
    vector<pair<int,int>> trace;
    int left=0;
    for(int u=i;u>=0;u=q[u].prev){
     trace.emplace_back(q[u].rule,q[u].pos+left);
     left+=q[u].left;
    }
    cout<<v.l<<" "<<offset;
    for(auto j=trace.rbegin();j!=trace.rend();++j)cout<<" "<<j->first<<","<<j->second;
    found=true;
    break;
   }
   if(int(q.size())>=lim) continue;
   for(int j=0;j<int(rs.size()) && int(q.size())<lim;j++){
    auto &[a,b]=rs[j];
    int n=v.r.size(),m=a.size();
    for(int p=1-m;p<n && int(q.size())<lim;p++){
     int start=max(0,p),end=min(n,p+m);
     if(start>=end||v.r.compare(start,end-start,a,start-p,end-start))continue;
     string pre=a.substr(0,start-p),post=a.substr(end-p);
     string l=pre+v.l+post;
     string r=v.r.substr(0,start)+b+v.r.substr(end);
     if(l.size()>46||r.size()>75||!seen.insert(l+"#"+r).second)continue;

     int key=int(l.size())*weight+int(r.size());
     if(r.find(l)!=string::npos) key=-1;
     heap.emplace(key,q.size());
     q.push_back({l,r,i,j,int(pre.size()),start});
    }
   }
  }
  if(!found)cout<<"-";
  cout<<'\n';
 }
}
