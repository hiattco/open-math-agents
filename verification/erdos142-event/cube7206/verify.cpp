// Independent verifier for the color-cover trace. It does not run the search heuristic.
#include <bitset>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
using Set = std::bitset<213>;
static std::uint64_t nodes=0;
static int byte(FILE* f){int x=std::getc(f);if(x==EOF)throw std::runtime_error("premature EOF");return x;}
static bool blocked(const Set& pins,int x,int y){
  int z=2*x-y;if(z>=1 && z<=212 && pins[z])return true;
  z=2*y-x;if(z>=1 && z<=212 && pins[z])return true;
  return (x+y)%2==0 && pins[(x+y)/2];
}
static void verify(FILE* f,Set pins,Set available){
  nodes++;
  const int need=44-int(pins.count());
  if(need<=0)throw std::runtime_error("44-point extension");
  int n=byte(f);
  if(!n){if(int(available.count())>=need)throw std::runtime_error("invalid cardinality leaf");return;}
  if(n!=int(available.count()))throw std::runtime_error("wrong number of vertices");
  int vertex[213],color[213],start=0,c=0;
  Set seen;
  for(int i=0;i<n;i++){
    vertex[i]=byte(f);color[i]=byte(f);
    int v=vertex[i];
    if(v<1||v>212||seen[v]||!available[v])throw std::runtime_error("invalid vertex");
    seen.set(v);
    if(color[i]==c+1){c++;start=i;}
    else if(!c||color[i]!=c)throw std::runtime_error("invalid clique number");
    for(int j=start;j<i;j++)if(!blocked(pins,v,vertex[j]))throw std::runtime_error("compatible clique pair");
  }
  if(seen!=available)throw std::runtime_error("incomplete cover");
  for(int i=n-1;i>=0 && color[i]>=need;i--){
    int x=vertex[i]; available.reset(x);Set child=available;
    for(int j=0;j<i;j++)if(blocked(pins,x,vertex[j]))child.reset(vertex[j]);
    auto both=pins;both.set(x);verify(f,both,child);
  }
}
int main(int argc,char**argv){
 try{
  if(argc!=3)throw std::runtime_error("usage: verify PINS TRACE");
  std::ifstream input(argv[1]);Set in,out;std::string str;
  for(auto part:{&in,&out}){
   if(!std::getline(input,str))throw std::runtime_error("absent pin line");
   std::istringstream nums(str);int p;
   while(nums>>p){if(p<1||p>212||(*part)[p])throw std::runtime_error("invalid pin");part->set(p);}
  }
  if((in&out).any())throw std::runtime_error("contradictory pins");
  Set avail;
  for(int x=1;x<=212;x++)if(!in[x]&&!out[x]){
   bool ok=true;for(int p=1;p<=212;p++)if(in[p]&&blocked(in,x,p))ok=false;
   if(ok)avail.set(x);
  }
  FILE* f=std::fopen(argv[2],"rb");if(!f)throw std::runtime_error("missing trace");
  verify(f,in,avail);if(std::getc(f)!=EOF)throw std::runtime_error("trailing bytes");
  std::fclose(f);std::cout<<"verified upper bound 43; checked "<<nodes<<" nodes\n";
 }catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
}
