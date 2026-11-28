#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
using namespace std;
struct Mask {
  array<unsigned long long,4> a{};
  void set(int v) { a[v/64]|=1ULL<<(v%64); }
  void del(int v) { a[v/64]&=~(1ULL<<(v%64)); }
  bool has(int v) const { return (a[v/64]>>(v%64))&1; }
  bool any() const {return a[0]|a[1]|a[2]|a[3];}
  int pop() const {int n=0;for(auto w:a)n+=popcount(w);return n;}
  Mask operator&(Mask b) const {Mask r; for(int i=0;i<4;i++)r.a[i]=a[i]&b.a[i];return r;}
  Mask without(Mask b) const {Mask r; for(int i=0;i<4;i++)r.a[i]=a[i]&~b.a[i];return r;}
  void add(Mask b){for(int i=0;i<4;i++)a[i]|=b.a[i];}
  template<typename F>void each(F f)const{for(int i=0;i<4;i++)for(auto w=a[i];w;w&=w-1)f(i*64+countr_zero(w));}
};
using Graph=array<Mask,213>;
Mask edge[213][213];
unsigned long long nodes=0,leaf=0,depthmax=0;
ofstream out;
bool search(Mask P, Mask R, Graph const &G) {
 ++nodes;
 int need=44-P.pop();
 if(need==0){cout<<"SAT";P.each([](int v){cout<<" "<<v;});cout<<endl;return true;}
 if(R.pop()<need){++leaf; if(out)out.put(0); return false;}
 Mask un=R;
 int col[213],vv[213],n=0,c=0;
 while(un.any()){
  c++;Mask cand=un;
  while(cand.any()){
   int best=-1,score=-1;
   cand.each([&](int x){int w=(cand&G[x]).pop();if(w>score){best=x;score=w;}});
   vv[n]=best;col[n++]=c;un.del(best);cand=cand&G[best];
  }
 }
 if(out){out.put(n);for(int j=0;j<n;j++){out.put(vv[j]);out.put(col[j]);}}
 for(int j=n-1;j>=0 && col[j]>=need;j--){
  int x=vv[j];R.del(x);
  Mask R1=R.without(G[x]);Mask P1=P;P1.set(x);
  Graph G1;R1.each([&](int v){G1[v]=G[v];G1[v].add(edge[v][x]);});
  if(search(P1,R1,G1))return true;
 }
 if(c<need)++leaf;
 return false;
}
int main(int argc,char**argv){
 if(argc<2)return 2;
 if(argc==3)out.open(argv[2],ios::binary);
 Mask P,E,R;Graph G; for(int v=1;v<=212;v++)R.set(v);
 ifstream input(argv[1]);string s;
 for(auto ptr:{&P,&E}){getline(input,s);istringstream ss(s);int x;while(ss>>x)ptr->set(x);}
 for(int a=1;a<=212;a++)for(int b=a+1;b<=212;b++)for(int c:{2*a-b,2*b-a,(a+b)%2?0:(a+b)/2})if(c>=1&&c<=212){edge[a][b].set(c);edge[b][a].set(c);}
 R=R.without(P).without(E);P.each([&](int u){P.each([&](int v){R=R.without(edge[u][v]);});});
 R.each([&](int v){P.each([&](int u){G[v].add(edge[u][v]);});});
 bool ans=search(P,R,G);cout<<(ans?"found":"UNSAT")<<" nodes "<<nodes<<" terminal "<<leaf<<endl;
}
