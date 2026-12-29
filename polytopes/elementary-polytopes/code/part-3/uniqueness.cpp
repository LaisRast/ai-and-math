// uniqueness SOURCE MODE...   Checks of the statements on the uniqueness of decompositions.
//  SOURCE  levels:TOP             all elementary types of level <= TOP
//          rand:SEED:COUNT:MAXV   random gluings with at most MAXV vertices, most of them with g_2 > 0
//          FILE                   a list written by read_enumeration.py
//          Every polytope and its polar are used.
//  MODE    lemmas        crossing sections, the two cases, compatible and incompatible pairs, common refinement, sections with m <= 2
//          ends I J      is the final multiset unique for cuts with m <= I in P and m <= J in P* (J = -1: only P is cut)?
//          proper M      the same for cuts along proper sections of P and P* with m <= M
#include "three.h"
static u64 VV(const Poly&P){u64 v=0;for(u64 x:P.F)v|=x;return v;}
static Poly norm(const Poly&P){return canon(relabel(VV(P),P.F));}
#define REQ(c) do{if(!(c)){printf("VIOLATION line %d\n",__LINE__);viol++;if(cur){printf("  P n=%d:",cur->n);for(u64 q:cur->F)printf(" %llx",(unsigned long long)q);puts("");}if(viol>20)exit(1);}}while(0)
static long viol=0;static const Poly*cur=0;static map<string,long>cnt;
// labelled polytopes may have holes in the vertex labels
static pair<u64,u64> sidesL(const Poly&P,u64 S){auto st=star(P);auto A=graph(P,st);u64 all=VV(P)&~S;u64 a=sideOf(P,A,S,__builtin_ctzll(all));u64 r=all&~a;if(!r)abort();u64 b=sideOf(P,A,S,__builtin_ctzll(r));if((a|b)!=all)abort();return{a,b};}
static Poly pieceL(const Poly&P,u64 S,u64 side){Poly Q;Q.n=P.n;Q.F=pieceFacets(P,S,side);sort(Q.F.begin(),Q.F.end());return Q;}
static int secm(const Poly&P,u64 S){for(u64 x:P.F)if((S&~x)==0)return -1;int m=0,v;FORB(v,S){u64 t=S&~B(v);int c=0;for(u64 x:P.F)if((t&~x)==0)c++;if(!c)return -2;if(c==1)m++;}return m;}   // -1 cofacial, -2 not a section
static vector<Poly> cutFam(const Poly&P,const vector<u64>&fam,int bound){vector<Poly>L{P};for(u64 S:fam){bool done=false;for(size_t i=0;i<L.size()&&!done;i++){if(S&~VV(L[i]))continue;int m=secm(L[i],S);if(m<0)continue;REQ(m<=bound);auto s=sidesL(L[i],S);Poly a=pieceL(L[i],S,s.first),b=pieceL(L[i],S,s.second);L[i]=a;L.push_back(b);done=true;}REQ(done);}sort(L.begin(),L.end());return L;}
static bool isFace2(const Poly&P,u64 t){int c=0;u64 m=~0ull;for(u64 x:P.F)if((t&~x)==0){c++;m&=x;}return c==2&&m==t;}
static void crossing(const Poly&P,const vector<Sec>&S){
  auto st=star(P);vector<pair<u64,u64>>sd;for(auto&s:S)sd.push_back(sidesL(P,s.S));
  for(size_t i=0;i<S.size();i++)for(size_t j=0;j<S.size();j++)if(i!=j){bool c=(S[i].S&sd[j].first)&&(S[i].S&sd[j].second);bool c2=(S[j].S&sd[i].first)&&(S[j].S&sd[i].second);REQ(c==c2);if(!c)continue;cnt["crossing pairs (ordered)"]++;
    u64 X=S[i].S&~S[j].S&sd[j].first,Y=S[i].S&~S[j].S&sd[j].second;REQ(pc(X)>=1&&pc(Y)>=1);
    int x,y;bool found=false;FORB(x,X){FORB(y,Y){if(found)break;u64 com=st[x]&st[y];if(pc(com)!=2)continue;u64 R=~0ull;int k;FORB(k,com)R&=P.F[k];if(pc(R&S[j].S)!=2||pc(R&S[i].S)!=2)continue;found=true;
      int g=__builtin_ctzll(com),h=63-__builtin_clzll(com);u64 G=P.F[g],G1=P.F[h];u64 uv=S[j].S&R;int u=__builtin_ctzll(uv),v=63-__builtin_clzll(uv);
      u64 a_=S[i].S&G&~G1,b_=S[i].S&G1&~G,c_=S[j].S&G&~G1,d_=S[j].S&G1&~G;REQ(pc(a_)==1&&pc(b_)==1&&pc(c_)==1&&pc(d_)==1);int a=__builtin_ctzll(a_),b=__builtin_ctzll(b_),cc=__builtin_ctzll(c_),d=__builtin_ctzll(d_);
      REQ(S[i].m>=2&&S[j].m>=2);
      if(S[i].m<=2&&S[j].m<=2)REQ(a==cc&&b==d);
      if(S[i].m>3||S[j].m>3)continue;int X1=x,Y1=y;if(!isFace2(P,B(X1)|a_|b_))swap(X1,Y1);REQ(isFace2(P,B(X1)|a_|b_));if(!isFace2(P,B(u)|c_|d_))swap(u,v);REQ(isFace2(P,B(u)|c_|d_));
      if(a==cc&&b==d){cnt["case a=c,b=d"]++;vector<u64>f1{S[i].S},f2{S[j].S};vector<Poly>want1,want2;auto sx=[&](u64 V){Poly Q;Q.n=P.n;int w;FORB(w,V)Q.F.push_back(V&~B(w));sort(Q.F.begin(),Q.F.end());return Q;};
        want1={sx(S[i].S|B(u)),sx(S[i].S|B(v))};want2={sx(S[j].S|B(X1)),sx(S[j].S|B(Y1))};
        for(int p:{X1,Y1})for(int q:{u,v}){u64 W=a_|b_|B(p)|B(q);int m=secm(P,W);REQ(m!=-2);if(m<0)continue;f1.push_back(W);f2.push_back(W);auto s=sidesL(P,W);u64 rest=(B(X1)|B(Y1)|uv)&~W;REQ((rest&s.first)==rest||(rest&s.second)==rest);u64 far=(rest&s.first)?s.second:s.first;Poly Q=pieceL(P,W,far);want1.push_back(Q);want2.push_back(Q);}
        sort(want1.begin(),want1.end());sort(want2.begin(),want2.end());REQ(cutFam(P,f1,3)==want1);REQ(cutFam(P,f2,3)==want2);
        if(f1.size()==1)cnt["case a=c,b=d, no W"]++;}
      else{cnt["case edge yv"]++;x=X1;y=Y1;u64 com3=st[y]&st[v];REQ(pc(com3)==3);u64 e=~0ull;int k3;FORB(k3,com3)e&=P.F[k3];REQ(e==(B(y)|B(v)));int g2_=__builtin_ctzll(com3&~B(g)&~B(h));u64 G2=P.F[g2_];REQ((G&G2&a_)&&(G&G2&c_)&&(G1&G2&b_)&&(G1&G2&d_));
        u64 Wv=B(v)|B(x)|a_|b_,Wy=B(y)|B(u)|c_|d_;vector<u64>f1{S[i].S},f2{S[j].S};int nw=0;for(u64 W:{Wv,Wy}){int m=secm(P,W);if(m<0){REQ(m==-1);REQ(find(P.F.begin(),P.F.end(),W)!=P.F.end());}else{REQ(m<=3);f1.push_back(W);f2.push_back(W);nw++;}}
        cnt[string("  edge case, sections among W_v,W_y: ")+char('0'+nw)]++;if(a==cc||b==d)cnt["  edge case, a=c or b=d"]++;
        auto L1=cutFam(P,f1,3),L2=cutFam(P,f2,3);REQ(L1.size()==f1.size()+1&&L2.size()==f2.size()+1);vector<Poly>o1,o2;set_difference(L1.begin(),L1.end(),L2.begin(),L2.end(),back_inserter(o1));set_difference(L2.begin(),L2.end(),L1.begin(),L1.end(),back_inserter(o2));
        auto drop=[&](vector<Poly>&o,u64 V){for(size_t k=0;k<o.size();k++)if(VV(o[k])==V){o.erase(o.begin()+k);return true;}return false;};
        REQ(drop(o1,S[i].S|B(v)));REQ(drop(o2,S[j].S|B(y)));REQ(o1.size()==1&&o2.size()==1);if(o1.size()==1&&o2.size()==1){Poly M=o1[0];for(u64&q:M.F)if(q>>y&1)q=(q&~B(y))|B(v);sort(M.F.begin(),M.F.end());REQ(M==o2[0]);
          bool has=!sections(o1[0],star(o1[0])).empty();if(!has)cnt["  edge case, B_1 has no section"]++;}}
    }if(found)break;}REQ(found);}
}
static Poly polarPiece(const Poly&P,u64 Fs,u64 side){return dual(piece(dual(P),Fs,side));}
// pairs of a section S of P and a section T of P*, both m<=2. returns after S the refined multiset, or for compatible pairs the three polytopes
static vector<Poly> afterS(const Poly&P,const Sec&S,const Sec&T,bool&incompat,bool rec){
  auto st=star(P);auto A=graph(P,st);auto sd=sides(P,A,S.S);Poly D=dual(P);auto Dst=star(D);auto DA=graph(D,Dst);auto sf=sides(D,DA,T.S);u64 V[2]={sd.first,sd.second},GG[2]={sf.first,sf.second};
  auto kind=[&](int f){bool a=P.F[f]&V[0],b=P.F[f]&V[1];return a&&b?2:(a?0:1);};auto vk=[&](int v){bool a=st[v]&GG[0],b=st[v]&GG[1];return a&&b?2:(a?0:1);};
  bool h0=false,h1=false;int F1=-1,F2=-1,f;FORB(f,T.S){int k=kind(f);if(k==0){h0=true;F1=f;}if(k==1){h1=true;F2=f;}}bool t0=false,t1=false;int v;FORB(v,S.S){int k=vk(v);if(k==0)t0=true;if(k==1)t1=true;}
  incompat=h0&&h1;REQ(incompat==(t0&&t1));vector<Poly>out;
  if(!incompat){cnt["compatible pairs"]++;for(int s=0;s<2;s++){Poly Q;Facets fs{S.S};vector<int>id{-1};for(int j=0;j<(int)P.F.size();j++)if(P.F[j]&V[s]){fs.push_back(P.F[j]&(V[s]|S.S));id.push_back(j);}Q=relabel(V[s]|S.S,fs);u64 TT=0;int c=0;for(size_t k=1;k<id.size();k++)if(T.S>>id[k]&1){TT|=B(k);c++;}
      Poly QD=dual(Q);int m=c==4?secm(QD,TT):-2;bool here=c==4&&m>=0&&!( (s==0?h1:h0));if(here&&out.empty()){REQ(m<=T.m);auto x=sides(QD,graph(QD,star(QD)),TT);out.push_back(canon(dual(piece(QD,TT,x.first))));out.push_back(canon(dual(piece(QD,TT,x.second))));out.push_back(canon(piece(P,S.S,V[1-s])));}}
    REQ(out.size()==3);sort(out.begin(),out.end());return out;}
  cnt["incompatible pairs"]++;REQ(S.m==2&&T.m==2);u64 F34=T.S&~B(F1)&~B(F2);int F3=__builtin_ctzll(F34),F4=63-__builtin_clzll(F34);u64 ab=P.F[F1]&P.F[F2];REQ(pc(ab)==2&&(ab&~S.S)==0);REQ(kind(F3)==2&&kind(F4)==2);
  u64 a_=ab&P.F[F3],b_=ab&P.F[F4];REQ(pc(a_)==1&&pc(b_)==1&&a_!=b_);FORB(v,S.S)REQ((vk(v)==2)==((ab>>v&1)!=0));{int nc=0;for(int w=0;w<P.n;w++)nc+=vk(w)==2;REQ(nc==2);}
  u64 xy=S.S&~ab;int x=__builtin_ctzll(xy),y=63-__builtin_clzll(xy);if(vk(x)!=0)swap(x,y);REQ(vk(x)==0&&vk(y)==1);u64 R=P.F[F3]&P.F[F4];REQ((R&S.S)==xy);REQ(isFace2(P,ab|B(x))&&isFace2(P,ab|B(y)));for(int Fi:{F1,F2}){u64 e=P.F[Fi]&R;REQ(pc(e)==2);int c=0;for(u64 q:P.F)if((e&~q)==0)c++;REQ(c==3);}
  for(int s=0;s<2;s++){int Fi=s?F2:F1;vector<Poly>want;for(int X=0;X<2;X++){int z=X?y:x;if(P.F[Fi]>>z&1){cnt["  void index"]++;// V_(iX) and G_(iX) must be empty
          for(int w=0;w<P.n;w++)if(V[s]>>w&1)REQ(vk(w)!=X);for(int j=0;j<(int)P.F.size();j++)if(!(T.S>>j&1)&&kind(j)==s)REQ(!(GG[X]>>j&1));continue;}
        u64 vs=ab|B(z);for(int w=0;w<P.n;w++)if((V[s]>>w&1)&&vk(w)==X)vs|=B(w);int w=P.n;Facets fs;for(int j=0;j<(int)P.F.size();j++)if(!(T.S>>j&1)&&kind(j)==s&&(GG[X]>>j&1))fs.push_back(P.F[j]&vs);fs.push_back(ab|B(z)|B(w));for(int j:{Fi,F3,F4})fs.push_back((P.F[j]&vs)|B(w));want.push_back(canon(relabel(vs|B(w),fs)));}
      Facets fs{S.S};vector<int>id{-1};for(int j=0;j<(int)P.F.size();j++)if(P.F[j]&V[s]){fs.push_back(P.F[j]&(V[s]|S.S));id.push_back(j);}Poly Q=relabel(V[s]|S.S,fs);
      if(want.size()==2){Poly QD=dual(Q);u64 TT=1;for(size_t k=1;k<id.size();k++)if(id[k]==Fi||id[k]==F3||id[k]==F4)TT|=B(k);REQ(secm(QD,TT)==2);auto q=sides(QD,graph(QD,star(QD)),TT);vector<Poly>got{canon(dual(piece(QD,TT,q.first))),canon(dual(piece(QD,TT,q.second)))};sort(got.begin(),got.end());auto w2=want;sort(w2.begin(),w2.end());REQ(got==w2);}
      else{REQ(want.size()==1);if(want.size()==1)REQ(canon(Q)==want[0]);}
      out.insert(out.end(),want.begin(),want.end());}
  sort(out.begin(),out.end());return out;}
static void mixed(const Poly&P,const vector<Sec>&S){Poly D=dual(P);auto T=sections(D,star(D));for(auto&s:S)if(s.m<=2)for(auto&t:T)if(t.m<=2){bool i1,i2;auto a=afterS(P,s,t,i1,false);auto b=afterS(D,t,s,i2,false);REQ(i1==i2);vector<Poly>c;for(auto&q:b)c.push_back(canon(dual(q)));sort(c.begin(),c.end());REQ(a==c);if(i1)cnt["  incompatible, number of pieces "+to_string(a.size())]++;}}
// Prop. on m<=2, part (3): the uncrossed members cut out the 2-fold pyramids
static void small(const Poly&P,const vector<Sec>&S){auto st=star(P);int n=P.n;for(size_t g=0;g<P.F.size();g++)for(size_t h=g+1;h<P.F.size();h++){u64 R=P.F[g]&P.F[h];if(pc(R)<4)continue;int k=0;for(u64 q:P.F)if((R&~q)==0)k++;if(k!=2)continue;
    int a,b;u64 ga=P.F[g]&~P.F[h],gb=P.F[h]&~P.F[g];FORB(a,ga)FORB(b,gb){u64 V=0;int x;FORB(x,R)if(isFace2(P,B(a)|B(b)|B(x)))V|=B(x);if(pc(V)<4)continue;cnt["pairs (R,ab) with k>=4"]++;
      vector<u64>un;vector<pair<u64,u64>>sd;vector<u64>L;for(auto&s:S)if(s.m<=2){L.push_back(s.S);sd.push_back(sidesL(P,s.S));}for(size_t i=0;i<L.size();i++){bool c=false;for(size_t j=0;j<L.size();j++)if((L[i]&sd[j].first)&&(L[i]&sd[j].second))c=true;if(!c)un.push_back(L[i]);}
      auto pcs=cutFam(P,un,2);bool ok=false;for(auto&q:pcs)if(VV(q)==(V|B(a)|B(b))&&(int)q.F.size()==pc(V)+2)ok=true;REQ(ok);}}}
struct Ends{int I,J;bool proper=false;map<Poly,int>id;vector<vector<vector<int>>>res;vector<Poly>ty;bool full;
  int get(const Poly&P0){Poly P=canon(P0);auto it=id.find(P);if(it!=id.end())return it->second;set<vector<int>>R;bool any=false;
    for(int s=0;s<(J>=0?2:1);s++){Poly Q=s?dual(P):P;auto st=star(Q);auto A=graph(Q,st);for(auto&x:sections(Q,st))if(x.m<=(s?J:I)){auto sd=sides(Q,A,x.S);if(proper&&(pc(sd.first)<2||pc(sd.second)<2))continue;any=true;Poly a=piece(Q,x.S,sd.first),b=piece(Q,x.S,sd.second);if(s){a=dual(a);b=dual(b);}int ia=get(a),ib=get(b);
        for(auto&p:res[ia])for(auto&q:res[ib]){vector<int>r(p);r.insert(r.end(),q.begin(),q.end());sort(r.begin(),r.end());R.insert(r);}
        if(!full)while(R.size()>2)R.erase(prev(R.end()));}}
    int k=ty.size();ty.push_back(P);id[P]=k;if(!any)R.insert(vector<int>{k});res.push_back(vector<vector<int>>(R.begin(),R.end()));return k;}};
static bool glue(const Poly&P,int t,const Poly&Q,int s,const int*pm,int M,Poly&R){auto sp=star(P),sq=star(Q);int a[4],b[4],k=0,v;FORB(v,P.F[t])a[k++]=v;k=0;FORB(v,Q.F[s])b[k++]=v;vector<int>mp(Q.n,-1);for(int i=0;i<4;i++)mp[b[pm[i]]]=a[i];
  for(int i=0;i<4;i++)if((M|(1<<i))==15&&pc(sp[a[i]])==4&&pc(sq[b[pm[i]]])==4)return false;int n=P.n;for(int i=0;i<Q.n;i++)if(mp[i]<0)mp[i]=n++;if(n>40)return false;R.n=n;R.F.clear();auto im=[&](u64 x){u64 y=0;int w;FORB(w,x)y|=B(mp[w]);return y;};
  vector<u64>add(P.F.size(),0);vector<char>gone(Q.F.size(),0);gone[s]=1;for(int i=0;i<4;i++)if(M>>i&1){u64 c=~0ull;int j;u64 t1=P.F[t]&~B(a[i]);FORB(j,t1)c&=sp[j];c&=~B(t);u64 d=~0ull;u64 t2=Q.F[s]&~B(b[pm[i]]);FORB(j,t2)d&=sq[j];d&=~B(s);add[__builtin_ctzll(c)]=im(Q.F[__builtin_ctzll(d)]);gone[__builtin_ctzll(d)]=1;}
  for(size_t j=0;j<P.F.size();j++)if((int)j!=t)R.F.push_back(P.F[j]|add[j]);for(size_t j=0;j<Q.F.size();j++)if(!gone[j])R.F.push_back(im(Q.F[j]));return true;}
int main(int c,char**v){vector<Poly>L;vector<string>nm;string src=v[1];int sides_=src.rfind("levels:",0)==0?1:2;/* the lists by level are closed under polarity */if(src.rfind("levels:",0)==0){int top=atoi(src.c_str()+7),i=0;for(auto&l:allLevels(top))for(auto&P:l){L.push_back(P);nm.push_back("L"+to_string(++i));}}
  else if(src.rfind("rand:",0)==0){int seed,N,mx;sscanf(src.c_str(),"rand:%d:%d:%d",&seed,&N,&mx);mt19937 r(seed);vector<Poly>base;for(auto&l:allLevels(5))for(auto&P:l)base.push_back(P);int el=base.size();
    auto poly=[](int n){Poly Q;Q.n=n;for(int i=0;i<n;i++)Q.F.push_back(B(i)|B((i+1)%n));return Q;};auto prod=[](const Poly&X,const Poly&Y){Poly R;R.n=X.n*Y.n;for(u64 f:X.F){u64 z=0;int i;FORB(i,f)for(int j=0;j<Y.n;j++)z|=B(i*Y.n+j);R.F.push_back(z);}for(u64 f:Y.F){u64 z=0;int j;FORB(j,f)for(int i=0;i<X.n;i++)z|=B(i*Y.n+j);R.F.push_back(z);}return R;};
    Poly I;I.n=2;I.F={1,2};for(auto&l:all3(11))for(auto&K:l){base.push_back(prod(K,I));base.push_back(dual(prod(K,I)));}for(int i=3;i<=5;i++)for(int j=3;j<=i;j++){base.push_back(prod(poly(i),poly(j)));base.push_back(dual(prod(poly(i),poly(j))));}
    set<Poly>seen;long tries=0;while((int)L.size()<N&&tries++<100000000){Poly P=base[r()%(r()%2?el:base.size())];if(r()%2)P=dual(P);int steps=1+r()%5;for(int k=0;k<steps;k++){Poly Q=base[r()%(r()%3?el:base.size())];if(r()%2)Q=dual(Q);vector<int>tp,tq;for(size_t j=0;j<P.F.size();j++)if(pc(P.F[j])==4)tp.push_back(j);for(size_t j=0;j<Q.F.size();j++)if(pc(Q.F[j])==4)tq.push_back(j);if(tp.empty()||tq.empty())continue;int pm[4]={0,1,2,3};shuffle(pm,pm+4,r);Poly R;int M=r()%16;if(glue(P,tp[r()%tp.size()],Q,tq[r()%tq.size()],pm,M,R)&&R.n<=mx&&(int)R.F.size()<=mx+4)P=R;if(r()%2)P=dual(P);}if(P.n<8)continue;Poly C=canon(P);if(seen.insert(C).second){L.push_back(C);nm.push_back("r"+to_string(L.size()));}}long s=0,g=0;for(auto&P:L){s+=P.n;g+=g2(P)>0;}printf("random gluings: %zu types, mean f0 %.1f, %ld with g2>0\n",L.size(),double(s)/L.size(),g);}
  else{ifstream f(src);string l;while(getline(f,l)){istringstream s(l);string a;Poly P;s>>a>>P.n;string x;while(s>>x)P.F.push_back(stoull(x,0,16));L.push_back(P);nm.push_back(a);}}
  for(int k=2;k<c;k++){string m=v[k];if(m=="ends"||m=="proper"){Ends E;E.I=atoi(v[k+1]);E.proper=m=="proper";E.J=E.proper?E.I:atoi(v[k+2]);E.full=false;k+=E.proper?1:2;long tot=0,bad=0;map<int,vector<string>>ex;for(size_t i=0;i<L.size();i++)for(int d=0;d<sides_;d++){tot++;Poly P=d?dual(L[i]):L[i];int t=E.get(P);if(E.res[t].size()>1){bad++;ex[lev(P)].push_back(nm[i]+(d?"*":""));}}
      printf("%s(%d,%d): %ld of %ld not unique",E.proper?"proper sections ":"",E.I,E.J,bad,tot);if(!ex.empty()){printf("; lowest level %d:",ex.begin()->first);int q=0;for(auto&s:ex.begin()->second)if(q++<8)printf(" %s",s.c_str());}printf("   types seen %zu  t=%.0fs\n",E.ty.size(),clock()/1e6);fflush(stdout);}
    else if(m=="lemmas"){cnt.clear();for(size_t i=0;i<L.size();i++)for(int d=0;d<sides_;d++){Poly P=d?dual(L[i]):L[i];cur=&P;auto S=sections(P,star(P));cnt["structures"]++;crossing(P,S);small(P,S);if(!d)mixed(P,S);cur=0;}printf("lemmas: violations %ld\n",viol);for(auto&x:cnt)printf("   %s: %ld\n",x.first.c_str(),x.second);printf("   t=%.0fs\n",clock()/1e6);fflush(stdout);}}
}
