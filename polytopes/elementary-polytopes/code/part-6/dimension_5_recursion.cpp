// The 3-simplicial elementary 5-polytopes (Computation on the numbers M(N) and g_H(n)).
// Compile: g++ -O2 -std=c++17 -o dimension_5_recursion dimension_5_recursion.cpp      Usage: dimension_5_recursion 620
//
// M(N) = largest number of merged ridges of a 3-simplicial elementary 5-polytope with N gluings, by the recursion of the text.
// A graph H on the five elements of a seam T is a 10-bit set of pairs. For every H the program enumerates all sets J, all
// black sets that meet J, and all ways to satisfy the conditions; the result is a list of rules. Then it evaluates the
// rules for all n <= NM and compares with the theorem.
#include <bits/stdc++.h>
using namespace std;
const int NI=-1000000;
int pi_[5][5];
int can[1024];
int main(int c,char**v) {
  int NM=c>1?atoi(v[1]):620;
  auto t0=chrono::steady_clock::now();
  int e=0;
  for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)pi_[i][j]=pi_[j][i]=e++;
  {
    vector<int> p={0,1,2,3,4};
    for(int H=0;H<1024;H++)can[H]=H;
    do {
      int im[10];
      for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)im[pi_[i][j]]=pi_[p[i]][p[j]];
      for(int H=0;H<1024;H++) {
        int G=0;
        for(int b=0;b<10;b++)if(H>>b&1)G|=1<<im[b];
        can[H]=min(can[H],G);
      }
    }while(next_permutation(p.begin(),p.end()));
  }
  map<int,map<vector<int>,int>> rule; // H -> children (sorted avoid-classes) -> best gain
  for(int H=0;H<1024;H++) if(can[H]==H) for(int J=1;J<32;J++) {
    // T = {0..4}; the vertex v takes the place of a in the facet of the child at a
    bool ok=true;
    vector<int> free;
    for(int i=0;i<5;i++)for(int j=i+1;j<5;j++) {
      bool a=J>>i&1,b=J>>j&1;
      if(!a&&!b) {
        if(H>>pi_[i][j]&1)ok=false;
      } else free.push_back(pi_[i][j]);
    }
    if(!ok)continue;
    for(int s=0;s<(1<<free.size());s++) {
      int Bk=0;
      for(size_t k=0;k<free.size();k++)if(s>>k&1)Bk|=1<<free[k];
      auto bl=[&](int i,int j) {
        return Bk>>pi_[i][j]&1;
      };
      array<int,5> av{};
      vector<array<int,4>> ch; // child, pair ; other child, pair
      for(int a=0;a<5;a++)if(J>>a&1)for(int i=0;i<5;i++)if(!(J>>i&1)&&(H>>pi_[a][i]&1)&&bl(a,i)) av[a]|=1<<pi_[i][a]; // pair {i,v}: v stands at place a
      for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)for(int k=j+1;k<5;k++) {
        int t[3]={i,j,k};
        vector<int> in,out;
        for(int x:t)(J>>x&1?in:out).push_back(x);
        if(in.size()==1&&bl(in[0],out[0])&&bl(in[0],out[1])) av[in[0]]|=1<<pi_[out[0]][out[1]];
        if(in.size()==2&&bl(in[0],in[1])&&bl(in[0],out[0])&&bl(in[1],out[0])) ch.push_back({in[0],1<<pi_[in[1]][out[0]],in[1],1<<pi_[in[0]][out[0]]});
      }
      for(int w=0;w<(1<<ch.size());w++) {
        auto A=av;
        for(size_t k=0;k<ch.size();k++) if(w>>k&1)A[ch[k][2]]|=ch[k][3];
        else A[ch[k][0]]|=ch[k][1];
        vector<int> K;
        for(int a=0;a<5;a++)if(J>>a&1)K.push_back(can[A[a]]);
        sort(K.begin(),K.end());
        int g=__builtin_popcount(Bk);
        auto it=rule[H].emplace(K,g).first;
        it->second=max(it->second,g);
      }
    }
  }
  size_t nr=0;
  map<vector<int>,int> id;
  vector<array<int,2>> dec;
  vector<int> cls;
  map<int,int> ci;
  for(int H=0;H<1024;H++)if(can[H]==H) {
    ci[H]=cls.size();
    cls.push_back(H);
  }
  function<int(vector<int>)> get=[&](vector<int> K) {
    auto it=id.find(K);
    if(it!=id.end())return it->second;
    int sub=K.size()>1?get(vector<int>(K.begin()+1,K.end())):-1;
    int k=dec.size();
    dec.push_back({ci[K[0]],sub});
    id[K]=k;
    return k;
  };
  struct R {
    int H,t,g;
  };
  vector<R> rs;
  for(auto&x:rule)for(auto&y:x.second) {
    rs.push_back({ci[x.first],get(y.first),y.second});
    nr++;
  }
  printf("rules %zu tuples %zu time %.1f\n",nr,dec.size(),chrono::duration<double>(chrono::steady_clock::now()-t0).count());
  fflush(stdout);
  vector<vector<int>> g(cls.size(),vector<int>(NM+1,NI)),C(dec.size(),vector<int>(NM+1,NI));
  g[ci[0]][0]=0;
  vector<int> M(NM+1,0);
  vector<array<int,3>> fin;
  for(int k=0;k<=5;k++) {
    int A=(1<<k)-1;
    vector<int> pr;
    for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)if((A>>i&1)&&(A>>j&1))pr.push_back(pi_[i][j]);
    for(int s=0;s<(1<<pr.size());s++) {
      int X=0,Y=0;
      for(size_t q=0;q<pr.size();q++)(s>>q&1?X:Y)|=1<<pr[q];
      fin.push_back({k,ci[can[X]],ci[can[Y]]});
    }
  }
  sort(fin.begin(),fin.end());
  fin.erase(unique(fin.begin(),fin.end()),fin.end());
  int done=0;
  for(int n=1;n<=NM;n++) {
    for(auto&f:fin)for(int k=0;k<n;k++)M[n]=max(M[n],f[0]+g[f[1]][k]+g[f[2]][n-1-k]);
    done=n;
    for(size_t t=0;t<dec.size();t++) {
      int a=dec[t][0],b=dec[t][1],x=NI;
      if(b<0)x=g[a][n-1];
      else for(int k=0;k<n;k++)x=max(x,g[a][k]+C[b][n-1-k]);
      C[t][n]=x<0?NI:x;
    }
    for(auto&r:rs)if(C[r.t][n]>=0)g[r.H][n]=max(g[r.H][n],C[r.t][n]+r.g);
  }
  int bad=0;
  for(int n=13;n+77<=done;n++)bad+=M[n+77]!=M[n]+191;
  int bg=0;
  for(auto&h:g)for(int n=24;n+77<=done;n++)bg+=h[n+77]!=h[n]+191;
  printf("done up to N=%d; places with M(N+77) != M(N)+191, N >= 13: %d; places with g_H(n+77) != g_H(n)+191, n >= 24: %d\n",done,bad,bg);
  // comparison with the theorem: m <= M(N) if and only if 191 N - 77 m - 72 = 4 a + 9 b with a, b >= 0, or (N, m) is one of four pairs
  auto semi=[](int k) {
    for(int b=0;9*b<=k;b++)if((k-9*b)%4==0)return true;
    return false;
  };
  set<pair<int,int>> extra={{0,0},{6,14},{6,15},{12,29}};
  int wrong=0;
  for(int n=0;n<=done;n++)for(int m=0;m<=10*n;m++) {
    bool t=semi(191*n-77*m-72)||extra.count({n,m});
    if(t!=(m<=M[n]))wrong++;
  }
  printf("pairs (N,m) with N <= %d for which theorem and recursion differ: %d\nM(0), ..., M(16):",done,wrong);
  for(int n=0;n<=16;n++)printf(" %d",M[n]);
  puts("");
  // the argument for all N needs finite values for n >= 24
  int inf=0;
  for(auto&h:g)for(int n=24;n<=done;n++)inf+=h[n]<0;
  printf("classes of graphs: %zu; infinite values for n >= 24: %d\n",g.size(),inf);
  return bad||bg||wrong||inf||done<NM;
}
