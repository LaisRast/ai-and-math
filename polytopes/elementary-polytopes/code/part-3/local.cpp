// local TOP TRIANG: checks of the local criteria on all elementary types of level <= TOP.
//  stars:    the number of bars of the star of v is 4|W_v| - 10 - delta(v), for every vertex v
//  Kalai:    the statement on two adjacent vertices of Kalai type
//  delta:    u, v related, delta(v) = 0, and every vertex of a facet through u and not v lies on a 2-face of it through u
//            => some section contains u or v
//  for levels <= TRIANG: for each related pair u, v search a local triangulation with the edge uv at the facets that contain
//            u or v, by going through the triangulations of the 2-faces; the statements of the theorem on two triangulated stars
#include "polytope.h"
typedef array<int,3> Tri;
static long viol=0;static map<string,long>cnt;
#define REQ(c) do{if(!(c)){printf("VIOLATION line %d\n",__LINE__);if(++viol>20)exit(1);}}while(0)
struct Face2{u64 V;vector<int>cyc;int g,h;};
static vector<Face2> faces2(const Poly&P,const vector<u64>&A){vector<Face2>R;for(size_t g=0;g<P.F.size();g++)for(size_t h=g+1;h<P.F.size();h++){u64 V=P.F[g]&P.F[h];if(pc(V)<3)continue;int c=0;for(u64 x:P.F)c+=(V&~x)==0;if(c!=2)continue;
    Face2 f;f.V=V;f.g=g;f.h=h;int s=__builtin_ctzll(V),p=-1,x=s;do{f.cyc.push_back(x);u64 nb=0;int w;FORB(w,V)if(w!=x&&(A[x]>>w&1)){u64 e=B(x)|B(w);int k=0;u64 m=~0ull;for(u64 q:P.F)if((e&~q)==0){k++;m&=q;}if(m==e)nb|=B(w);}if(p>=0)nb&=~B(p);p=x;x=__builtin_ctzll(nb);}while(x!=s);R.push_back(f);}return R;}
// all triangulations of a polygon
static vector<vector<Tri>> polyTri(const vector<int>&c){vector<vector<Tri>>R;int n=c.size();if(n==2){R.push_back({});return R;}for(int k=1;k<n-1;k++){vector<int>a(c.begin(),c.begin()+k+1),b(c.begin()+k,c.end());for(auto&x:polyTri(a))for(auto&y:polyTri(b)){auto z=x;z.insert(z.end(),y.begin(),y.end());Tri t{c[0],c[k],c[n-1]};sort(t.begin(),t.end());z.push_back(t);R.push_back(z);}}return R;}
// the stacked triangulation with a given boundary sphere; false if the sphere is not stacked
static bool stacked(vector<Tri>T,vector<u64>&tets){while(true){map<int,vector<int>>at;for(size_t i=0;i<T.size();i++)for(int v:T[i])at[v].push_back(i);if(at.size()==4){u64 s=0;for(auto&x:at)s|=B(x.first);tets.push_back(s);return true;}
    int w=-1;for(auto&x:at)if(x.second.size()==3){w=x.first;break;}if(w<0)return false;u64 s=0;for(int i:at[w])for(int v:T[i])s|=B(v);tets.push_back(s);vector<Tri>N;for(auto&t:T)if(t[0]!=w&&t[1]!=w&&t[2]!=w)N.push_back(t);s&=~B(w);Tri t;int k=0,v;FORB(v,s)t[k++]=v;N.push_back(t);T.swap(N);}}
struct Search{const Poly&P;const vector<Face2>&F2;const vector<vector<vector<Tri>>>&TR;int u,v;vector<int>fac;vector<vector<int>>ff;vector<int>choice;vector<vector<u64>>tets;bool needDiag;
  bool go(size_t i){if(i==fac.size())return true;vector<int>op;for(int f:ff[i])if(choice[f]<0)op.push_back(f);return assign(i,op,0);}
  bool assign(size_t i,const vector<int>&op,size_t j){if(j==op.size()){vector<Tri>T;for(int f:ff[i])for(auto&t:TR[f][choice[f]])T.push_back(t);vector<u64>q;if(!stacked(T,q))return false;tets[i]=q;return go(i+1);}
    int f=op[j];bool both=(F2[f].V>>u&1)&&(F2[f].V>>v&1);for(size_t c=0;c<TR[f].size();c++){if(both&&needDiag){bool has=false;for(auto&t:TR[f][c]){bool a=false,b=false;for(int x:t){a|=x==u;b|=x==v;}has|=a&&b;}if(!has)continue;}choice[f]=c;if(assign(i,op,j+1))return true;}choice[f]=-1;return false;}};
int main(int c,char**argv){int top=atoi(argv[1]),tt=atoi(argv[2]);auto L=allLevels(top);
  for(int l=2;l<=top;l++)for(auto&P:L[l]){cnt["types"]++;auto st=star(P);auto A=graph(P,st);auto F2=faces2(P,A);auto S=sections(P,st);int n=P.n;u64 inSec=0;set<u64>sec;map<u64,int>secm;for(auto&s:S){inSec|=s.S;sec.insert(s.S);secm[s.S]=s.m;}
    vector<u64>rel(A);for(auto&f:F2)for(int x:f.cyc)rel[x]|=f.V&~B(x);
    vector<u64>W2(n,0);for(auto&f:F2)for(int x:f.cyc)W2[x]|=f.V;vector<int>del(n,0);
    for(int v=0;v<n;v++){u64 W=0;int j;FORB(j,st[v]){W|=P.F[j];del[v]+=pc(P.F[j]&~W2[v]);}long b=0;for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)if(A[x]>>y&1&&(st[x]&st[y]&st[v]))b++;for(auto&f:F2)if((B(f.g)|B(f.h))&st[v])b+=pc(f.V)-3;REQ(b==4*pc(W)-10-del[v]);cnt["stars"]++;if(!del[v])cnt["stars with delta=0"]++;}
    vector<char>kt(n,1);for(int v=0;v<n;v++){int j;FORB(j,st[v])if(pc(A[v]&P.F[j])!=3)kt[v]=0;for(auto&f:F2)if((f.V>>v&1)&&pc(f.V)>3)kt[v]=0;}
    auto two=[&](u64 t){for(auto&f:F2)if(f.V==t)return true;return false;};
    for(int u=0;u<n;u++)for(int v=u+1;v<n;v++)if(kt[u]&&kt[v]&&(A[u]>>v&1)){cnt["edges with two ends of Kalai type"]++;int r=pc(st[u]&st[v]);u64 cn=A[u]&A[v];REQ(pc(cn)==r);int m0=0;int x,y;FORB(x,cn)FORB(y,cn)if(x<y){u64 s=B(u)|B(v)|B(x)|B(y);if(secm.count(s)&&secm[s]==0)m0++;}REQ(m0==r-3);if(r==3){u64 a=B(u)|cn,b=B(v)|cn;REQ((secm.count(a)&&secm[a]<=1)||(secm.count(b)&&secm[b]<=1));}}
    vector<vector<vector<Tri>>>TR;if(l<=tt)for(auto&f:F2)TR.push_back(polyTri(f.cyc));bool any=false;
    for(int u=0;u<n;u++)for(int v=0;v<n;v++)if(u!=v&&(rel[u]>>v&1)){bool conc=(inSec>>u&1)||(inSec>>v&1);if(u<v){cnt["related pairs"]++;if(conc)cnt["related pairs with a section through u or v"]++;}
      bool h=del[v]==0;u64 o=st[u]&~st[v];int j;FORB(j,o)if(P.F[j]&~W2[u])h=false;if(h){cnt["ordered pairs with the condition on delta"]++;REQ(conc);}
      if(l<=tt&&u<v){Search s{P,F2,TR,u,v,{},{},vector<int>(F2.size(),-1),{},!(A[u]>>v&1)};u64 fs=st[u]|st[v];FORB(j,fs){s.fac.push_back(j);vector<int>q;for(size_t f=0;f<F2.size();f++)if(F2[f].g==j||F2[f].h==j)q.push_back(f);s.ff.push_back(q);}s.tets.resize(s.fac.size());
        cnt["related pairs searched"]++;if(!s.go(0))continue;any=true;cnt["related pairs with a local triangulation"]++;set<u64>T,tri;for(auto&q:s.tets)for(u64 t:q){T.insert(t);int w;FORB(w,t)tri.insert(t&~B(w));}
        u64 uv=B(u)|B(v);vector<u64>ed;u64 lk=0;for(u64 t:T)if((uv&~t)==0){ed.push_back(t&~uv);lk|=t&~uv;}int r=pc(lk);REQ((int)ed.size()==r);int ch=0,prop=0,x,y;FORB(x,lk)FORB(y,lk)if(x<y&&tri.count(B(u)|B(x)|B(y))&&tri.count(B(v)|B(x)|B(y))){u64 e=B(x)|B(y);if(find(ed.begin(),ed.end(),e)!=ed.end())continue;ch++;REQ(sec.count(e|uv));if(sec.count(e|uv)){auto sd=sides(P,A,e|uv);if(pc(sd.first)>1&&pc(sd.second)>1)prop++;}}
        REQ(ch==(r>3?r-3:0));if(r==3)REQ(sec.count(lk|B(u))||sec.count(lk|B(v)));if(r>=7)REQ(prop>0);cnt["  link of length "+to_string(r)]++;}}
    if(l<=tt){cnt[any?"types with such a pair":"types without such a pair"]++;if(!any&&!isPyr(P)){bool d=false;(void)d;cnt["  not a pyramid, without such a pair"]++;}}}
  printf("violations %ld\n",viol);for(auto&x:cnt)printf("%s: %ld\n",x.first.c_str(),x.second);printf("(%.0f s)\n",clock()/1e6);}
