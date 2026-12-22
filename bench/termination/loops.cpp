// Search forward closures, extending both endpoints by matching contexts.
#include <algorithm>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
#include <functional>
using namespace std;
struct Node{string l,r;int prev,rule,left,pos;};
int main(int argc,char**argv){
 int cap=argc>1?stoi(argv[1]):4000;
 if(cap<0)return 2;
 // Limit context growth to leave more of the queue for deep derivations.
 const size_t maxLeft=argc>2?stoul(argv[2]):65;
 const size_t maxRight=argc>3?stoul(argv[3]):120;
 const bool ordered=argc>4 && string(argv[4])=="ordered";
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
  if(rs.empty()){cout<<"-\n";continue;}
  vector<Node> q;
  int lim=rs.size()>12?min(cap,600):cap;
  if(rs.size()>45)lim=0;
  q.reserve(lim+rs.size()+1);
  // Open addressing stores only indexes into the append-only queue.
  // Keep at least one third of the slots empty, and compare both words
  // on collisions so hashing cannot discard a distinct derivation.
  size_t size=1;
  while(size<size_t(lim)*3/2+1) size*=2;
  vector<int> seen(size,-1);
  auto duplicate=[&](const string& l,const string& r){
    size_t slot=(hash<string>{}(l) ^ (hash<string>{}(r)<<1)) & (size-1);
    while(seen[slot]>=0){
      auto &old=q[seen[slot]];
      if(old.l==l && old.r==r)return true;
      slot=(slot+1)&(size-1);
    }
    seen[slot]=int(q.size());
    return false;
  };
  for(int k=0;k<int(rs.size());k++)q.push_back({rs[k].first,rs[k].second,-1,k,0,0});
  bool found=false;
  for(int i=0;i<int(q.size());++i){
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
     // Optional heuristic: skip independent rewrites left of the last edit.
     if(ordered && p+m<=v.pos) continue;
     if(start>=end||v.r.compare(start,end-start,a,start-p,end-start))continue;
     string pre=a.substr(0,start-p),post=a.substr(end-p);
     string l=pre+v.l+post;
     string r=v.r.substr(0,start)+b+v.r.substr(end);
     if(l.size()>maxLeft||r.size()>maxRight||duplicate(l,r))continue;
     q.push_back({l,r,i,j,int(pre.size()),start});
    }
   }
  }
  if(!found)cout<<"-";
  cout<<'\n';
 }
}
