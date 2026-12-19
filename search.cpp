// A constructive search, not a proof of exhaustion. See README for the seam.
// Research direction: Steve Altes and Remy Altes. Code: Perplexity Computer.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>
#if defined(__AVX512VPOPCNTDQ__) && !defined(SCALAR)
#include <immintrin.h>
#define USE_AVX512
#endif
using namespace std;
using Tri = array<int,3>;
constexpr int N=300, V=152, K=32;
using Tris=vector<Tri>;
using Bag=array<vector<Tris>,V>;

// On a cyclic front, r denotes how many incident edges still have to be
// attached on the unfilled side. A zero forces an ear. When no ear is
// available we add a fresh vertex, deliberately not branching over chords.
struct Builder {
    struct Site { int id,r; };
    struct Rim { int len; Site a[V]; };
    Rim stack[2*V+1];
    Tri faces[N];
    Bag bags;
    int k,limit,first,initial;
    bool counting=false;
    array<uint64_t,V> by_size{};
    uint64_t calls=0,ncaps=0;
    void place(int t,int v,int p) {
        ++calls;
        Rim& src=stack[t]; int n=src.len, ear=-1;
        for(int i=0;i<n;i++) if(src.a[i].r==0) {ear=i;break;}
        if(n==3 && ear!=-1){
            if(src.a[0].r||src.a[1].r||src.a[2].r||p!=0) return;
            faces[t]={src.a[0].id,src.a[1].id,src.a[2].id};
            assert(t+1==2*v-k-2);
            if(!counting)bags[v-k].emplace_back(faces,faces+t+1);
            ++by_size[v-k];
            ++ncaps;
            return;
        }
        if(v+p>limit+k || (v>=k+first && p==initial && first!=0))return;
        Rim& dst=stack[t+1];
        if(ear!=-1) {
            int l=(ear+n-1)%n,r=(ear+1)%n;
            if(!src.a[l].r || !src.a[r].r)return;
            if(src.a[l].id<k && src.a[r].id<k)return; // no rim chord
            faces[t]={src.a[l].id,src.a[ear].id,src.a[r].id};
            dst.len=n-1;
            for(int j=0;j<n-1;j++)dst.a[j]=src.a[(r+j)%n];
            --dst.a[0].r;--dst.a[n-2].r;
            place(t+1,v,p);
        } else {
            if(v==limit+k)return;
            // Start a triangle at a most constrained boundary edge.
            int a=0,b=1,best=100;
            for(int i=0;i<n;i++){
                int j=(i+1)%n;
                int val=src.a[i].r+src.a[j].r;
                if(val<best){a=i;b=j;best=val;}
            }
            faces[t]={src.a[a].id,src.a[b].id,v};
            dst.len=n+1;
            for(int j=0;j<n;j++)dst.a[j]=src.a[(b+j)%n];
            --dst.a[0].r;--dst.a[n-1].r;
            if(p>0){dst.a[n]={v,3}; place(t+1,v+1,p-1);}
            if(v+p<limit+k){dst.a[n]={v,4}; place(t+1,v+1,p);}
        }
    }
    void run(int length,int m,int bound,int anchor,bool cone=false){
        k=length;limit=bound;first=anchor;
        assert(k>=5 && k<=K && m<k && m>=0 && bound>0 && bound+k<V);
        stack[0].len=k;
        // For the second construction each cap has one missing spoke
        // at 0. After gluing this gives pentagons at 0 and m on the rim.
        initial=cone?5:6;
        for(int i=0;i<k;i++)stack[0].a[i]={i,2+(!cone&&i==m)-(i==0)};
        place(0,k,initial);
    }
};

// Triangle adjacency is the cubic cage. For a disk, missing neighbors
// are called ports. Opposite disks are joined in reverse boundary order.
struct Adjacency {
    int n;
    int at[N][3],port[K],degree[N];
    void init(const Tris&f,int k,int m,bool reverse){
        static int edge[V*V];
        static bool started=false;
        if(!started){fill(edge,edge+V*V,-1);started=true;}
        n=(int)f.size();
        fill(degree,degree+n,0); fill(port,port+k,-1);
        for(int t=0;t<n;t++)for(int j=0;j<3;j++){
            int a=f[t][j],b=f[t][(j+1)%3];
            assert(a!=b && a>=0 && a<V && b>=0 && b<V);
            if(a<k&&b<k){
                assert(b==(a+1)%k);
                int c=reverse?(m+k-a-1)%k:a;
                assert(port[c]<0);
                port[c]=t;
            }else{
                int &op=edge[b*V+a];assert(edge[a*V+b]==-1);
                if(op!=-1){
                    at[t][degree[t]++]=op;at[op][degree[op]++]=t;
                    op=-1;
                }else edge[a*V+b]=t;
            }
        }
        int left=3*n;
        for(int j=0;j<k;j++)assert(port[j]!=-1 && degree[port[j]]==2);
        for(int i=0;i<n;i++){assert(degree[i]>=2 && degree[i]<=3);left-=degree[i];}
        assert(left==k);
    }
    void distances(int x,int *d)const{
        int q[N];q[0]=x;
        fill(d,d+n,-1); d[x]=0;
        int tail=1;
        for(int h=0;h<tail;h++){
            int u=q[h];
            for(int j=0;j<degree[u];j++){
                int v=at[u][j];
                if(d[v]==-1){d[v]=d[u]+1;q[tail++]=v;}
            }
        }
        assert(tail==n);
    }
};

// Direct distance sums on a complete cubic graph, with no assumption
// about its seam. U_r(v) is the set of vertices at distance > r from v.
// U_0(v)=V\{v}, U_{r+1}(v) is the intersection over the CLOSED neighborhood
// of v of U_r. The sum over r of |U_r(v)| is exactly the transmission.
// In the vectorized path 212 unused high bits stay zero. The scalar
// version is the same recurrence and can be forced with -DSCALAR.
void direct(const int adj[N][3],int *ts){
    constexpr int words=5;
    static_assert(64*(words-1)<N && N<64*words);
    alignas(64) static uint64_t start[N][8]{};
    static bool ready=false;
    if(!ready){
        for(int v=0;v<N;v++)for(int t=0;t<N;t++)if(t!=v)
            start[v][t/64]|=uint64_t(1)<<(t%64);
        ready=true;
    }
    bool finished=false;
#ifdef USE_AVX512
    __m512i space[2][N],tally[N];
    auto cur=space[0],next=space[1];
    memcpy(cur,start,sizeof(start));memset(tally,0,sizeof(tally));
    for(int r=1;r<N;r++){
        __m512i pending=_mm512_setzero_si512();
        for(int v=0;v<N;v++){
            auto x=_mm512_ternarylogic_epi64(cur[adj[v][0]],cur[adj[v][1]],
                                             cur[adj[v][2]],0x80);
            x=_mm512_and_si512(x,cur[v]);
            next[v]=x;
            tally[v]=_mm512_add_epi64(tally[v],_mm512_popcnt_epi64(x));
            pending=_mm512_or_si512(pending,x);
        }
        if(!_mm512_test_epi64_mask(pending,pending)){finished=true;break;}
        swap(cur,next);
    }
    for(int v=0;v<N;v++){
        alignas(64) uint64_t x[8];_mm512_store_si512(x,tally[v]);
        ts[v]=N-1+accumulate(x,x+words,0);
    }
#else
    uint64_t space[2][N][8];auto cur=space[0],next=space[1];
    memcpy(cur,start,sizeof(start));fill_n(ts,N,N-1);
    for(int r=1;r<N;r++){
        uint64_t pending=0;
        for(int v=0;v<N;v++)for(int j=0;j<words;j++){
            auto x=cur[v][j]&cur[adj[v][0]][j]&cur[adj[v][1]][j]&cur[adj[v][2]][j];
            next[v][j]=x;ts[v]+=__builtin_popcountll(x);pending|=x;
        }
        if(!pending){finished=true;break;}
        swap(cur,next);
    }
#endif
    assert(finished);
}

using Byte=unsigned char;
using Profile=array<Byte,K>;
using PortTable=array<array<int,K>,K>;

// A coordinatewise worst-case bound on port-to-port distances among
// the caps in one bag. No assumption that one cap realizes all maxima.
PortTable envelope(const vector<Tris>&caps,int k,int m,bool reverse){
    PortTable b{};
    for(const auto& f:caps){
        Adjacency a; a.init(f,k,m,reverse);
        int d[N];
        for(int i=0;i<k;i++){
            a.distances(a.port[i],d);
            for(int j=0;j<k;j++)b[i][j]=max(b[i][j],d[a.port[j]]);
        }
    }
    return b;
}
struct Hash {
    size_t operator()(const Profile& p)const{
        uint64_t h=123456789;
        for(int i=0;i<K;i+=8){uint64_t x;memcpy(&x,&p[i],8);h=(h^x)*1099511628211ull;}
        return h;
    }
};
struct Profiles {
    unordered_map<Profile,int,Hash> id;
    vector<Profile> p;
    int use(const Profile& x) {
        auto r=id.emplace(x,p.size());
        if(r.second)p.push_back(x);
        return r.first->second;
    }
};
constexpr int PAD=320;
struct Cap {
    int n,base[N],idx[N];
    int rim[K][K];
    alignas(64) Byte column[K][PAD];
    vector<int> impact;
    bool close_rim(int k,const PortTable&other){
        bool changed=false;
        for(int i=0;i<k;i++)for(int j=0;j<k;j++){
            int& d=rim[i][j];
            if(other[i][j]+2<d){d=other[i][j]+2;changed=true;}
        }
        if(changed){
            for(int p=0;p<k;p++)for(int i=0;i<k;i++)for(int j=0;j<k;j++)
                rim[i][j]=min(rim[i][j],rim[i][p]+rim[p][j]);
        }
        return changed;
    }
    void build(const Tris&f,int k,int m,bool reverse,Profiles&profiles,
               const PortTable& other){
        Adjacency a; a.init(f,k,m,reverse);n=a.n;
        assert(n<N);
        int dist[N][N];
        for(int i=0;i<n;i++)a.distances(i,dist[i]);
        // Shortcut weights overestimate or equal a real excursion through
        // EVERY possible opposite cap. They cannot lower a true distance.
        // Close their metric on the ports, then extend to all vertices.
        for(int i=0;i<k;i++)for(int j=0;j<k;j++)
            rim[i][j]=dist[a.port[i]][a.port[j]];
        bool changed=close_rim(k,other);
        for(int i=0;i<n;i++){
            int d[N];copy_n(dist[i],n,d);
            if(changed)for(int j=0;j<k;j++){
                int best=d[a.port[j]];
                for(int p=0;p<k;p++)best=min(best,dist[i][a.port[p]]+rim[p][j]);
                if(best<d[a.port[j]])for(int v=0;v<n;v++)
                    d[v]=min(d[v],best+dist[a.port[j]][v]);
            }
            int depth=N;
            for(int j=0;j<k;j++){
                int v=d[a.port[j]];
                assert(v<210);
                column[j][i]=v;
                depth=min(depth,v);
            }
            Profile h{};
            for(int j=0;j<k;j++){
                h[j]=column[j][i]-depth;
                assert(h[j]<=45); // 209+45 fits in an unsigned byte
            }
            idx[i]=profiles.use(h);
            base[i]=accumulate(d,d+n,0)+(1+depth)*(N-n);
        }
        for(int i=0;i<k;i++){
            for(int j=0;j<k;j++)assert(rim[i][j]==column[i][a.port[j]]);
            fill(column[i]+n,column[i]+PAD,0);
        }
    }
    // For a vertex x in the opposite cap with normalized distance profile
    // p, sum_y min_j(p[j]+d(port_j,y)). Padded entries contribute zero.
    void tabulate(const Profiles& opposite,int k) {
        impact.resize(opposite.p.size());
        int blocks=(n+63)/64;
        for(size_t r=0;r<opposite.p.size();r++){
            const auto& p=opposite.p[r];
            int total=0;
            for(int g=0;g<blocks;g++){
                alignas(64) Byte acc[64];int offset=64*g;
                for(int t=0;t<64;t++)acc[t]=column[0][offset+t]+p[0];
                for(int j=1;j<k;j++)
                    for(int t=0;t<64;t++)
                        acc[t]=min(acc[t],Byte(column[j][offset+t]+p[j]));
                for(int t=0;t<64;t++)total+=acc[t];
            }
            impact[r]=total;
        }
    }
};

Tris combine(const Tris& l,const Tris&r,int k,int m){
    Tris F=l;
    int inner=(int(l.size())-k+2)/2;
    for(auto a:r){
        for(auto& x:a)x=x<k?(k+m-x)%k:x+inner;
        // The boundary correspondence already reverses its orientation.
        F.push_back(a);
    }
    assert(F.size()==N);return F;
}

uint64_t mix(uint64_t x){
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x=(x^(x>>27))*0x94d049bb133111ebULL;
    return x^(x>>31);
}
// Signature uses only the multiset of scores. A difference proves distinct
// graphs; equality need not prove isomorphism.
struct Scan {
    uint32_t mark[N*N]={};
    uint64_t h[N*N],tried=0,skips=0,crosschecks=0;
    array<uint64_t,N+1> hist{};
    int top=-1,diag=0;
    uint64_t topW=0;
    string prefix;
    ofstream fingerprints,peaks;
    int k,m;
    int bestI=0,bestL=0,bestR=0;
    int Aorder=1;
    Scan(string root,int length,int turn,bool keep):prefix(root),k(length),m(turn){
        for(int i=0;i<N*N;i++)h[i]=mix(i+42);
        if(keep){fingerprints.open(prefix+".u64",ios::binary);assert(fingerprints);}
    }
    bool compatible(const Cap& l,const Cap&r){
        for(int a=0;a<k;a++)for(int b=0;b<a;b++)
            if(abs(l.rim[a][b]-r.rim[a][b])>2)return false;
        return true;
    }
    int check(const Tris& f,const int *scores){
        Adjacency a;a.init(f,0,0,false);
        int d[N],diam=0;
        for(int i=0;i<N;i++){
            a.distances(i,d);int sum=accumulate(d,d+N,0);
            if(scores[i]!=sum){cerr<<"inconsistent distance at "<<i<<"\n";abort();}
            diam=max(diam,*max_element(d,d+N));
        }
        crosschecks++;
        return diam;
    }
    void score_it(const int *ts,const Tris&left,const Tris&right,int i,int u,int v){
        ++tried;
        uint32_t id=tried;
        if(!id)abort(); // one parameter job is limited to 2^32-1 scores
        int def=0;
        uint64_t hash=0;
        for(int j=0;j<N;j++) {
            int t=ts[j];
            assert(t>=N-1&&t<=N*(N-1)/2);
            def+=mark[t]==id;mark[t]=id;
            hash+=h[t];
        }
        if(fingerprints.is_open())fingerprints.write((const char*)&hash,sizeof(hash));
        int score=N-def;
        hist[score]++;
        if(score>=288){
            // This archive is not a certificate. The external auditor
            // reconstructs every such graph and compares all its scores.
            if(!peaks.is_open()){peaks.open(prefix+".peaks");assert(peaks);}
            peaks<<tried<<" "<<i<<" "<<u<<" "<<v<<" "<<score<<"\n";
            for(const auto& t:combine(left,right,k,m))
                peaks<<t[0]<<" "<<t[1]<<" "<<t[2]<<"\n";
        }
        bool win=score>top;
        if(win || tried%10007==0 || score>=295){
            Tris f=combine(left,right,k,m);
            int diam=check(f,ts);
            if(win){
                top=score;topW=accumulate(ts,ts+N,0)/2;diag=diam;
                bestI=i;bestL=u;bestR=v;
                cout<<"record "<<top<<" count "<<tried<<" W "<<topW<<" diam "<<diam
                    <<" index "<<i<<" "<<u<<" "<<v<<endl;
                ofstream out(prefix+".tri");
                for(auto& t:f)out<<t[0]<<" "<<t[1]<<" "<<t[2]<<"\n";
                assert(out.good());
            }
        }
    }
    void visit(const Cap& l,const Cap&r,const Tris&left,const Tris&right,int i,int u,int v){
        if(!compatible(l,r)){skips++;return;}
        int ts[N];
        for(int j=0;j<l.n;j++)ts[j]=l.base[j]+r.impact[l.idx[j]];
        for(int j=0;j<r.n;j++)ts[l.n+j]=r.base[j]+l.impact[r.idx[j]];
        score_it(ts,left,right,i,u,v);
    }
    // Same port metric test as mode 0. For the complementary scan we
    // only need k BFS rows per cap rather than every internal score.
    PortTable prep(const vector<Tris>& disks,vector<Cap>& c,vector<Adjacency>& maps,
                   bool reverse,int offset){
        PortTable out{};
        for(size_t u=0;u<disks.size();u++){
            auto& a=maps[u];a.init(disks[u],k,m,reverse);
            int d[N];c[u].n=a.n;
            for(int i=0;i<k;i++){
                a.distances(a.port[i],d);
                for(int j=0;j<k;j++){
                    int x=d[a.port[j]];
                    c[u].rim[i][j]=x;
                    out[i][j]=max(out[i][j],x);
                }
            }
            for(int v=0;v<a.n;v++)
                for(int j=0;j<a.degree[v];j++)a.at[v][j]+=offset;
        }
        return out;
    }
    void fallback(const vector<Tris>& l,const vector<Tris>& r,int i,bool all){
        vector<Cap> a(l.size()),b(r.size());
        vector<Adjacency> ma(l.size()),mb(r.size());
        int boundary=l.front().size();
        auto dl=prep(l,a,ma,false,0),dr=prep(r,b,mb,true,boundary);
        for(auto& x:a)x.close_rim(k,dr);
        for(auto& x:b)x.close_rim(k,dl);
        int adj[N][3],ts[N];
        for(size_t u=0;u<a.size();u++){
            const auto& A=ma[u];
            assert(A.n==boundary);
            memcpy(adj,A.at,A.n*sizeof(adj[0]));
            for(size_t v=0;v<b.size();v++){
                if(!all && compatible(a[u],b[v])){skips++;continue;}
                const auto& B=mb[v];assert(A.n+B.n==N);
                memcpy(adj+A.n,B.at,B.n*sizeof(adj[0]));
                for(int j=0;j<k;j++){
                    int x=A.port[j],y=A.n+B.port[j];
                    adj[x][2]=y;adj[y][2]=x;
                }
                direct(adj,ts);score_it(ts,l[u],r[v],i,u,v);
            }
        }
    }
    void scan(int anchor,int lo,int hi,int detail,bool cone,int phase) {
        Aorder=anchor;
        Builder L,R;
        L.run(k,m,hi,anchor,cone);
        int imin=lo,imax=hi;
        while(imin<=imax && L.bags[imin].empty())imin++;
        while(imax>=imin && L.bags[imax].empty())imax--;
        if(imin>imax) {cerr<<"no first caps\n";return;}
        R.run(k,m,V-k-imin,0,cone);
        uint64_t total=0;
        for(int i=imin;i<=imax;i++)total+=L.bags[i].size()*R.bags[V-k-i].size();
        cout<<"seam "<<k<<" "<<m<<" anchor "<<anchor<<" range "<<lo<<" "<<hi
            <<" caps "<<L.ncaps<<" "<<R.ncaps<<" pairs "<<total;
        if(cone)cout<<" cone";
        if(phase)cout<<(phase==1?" complement":" direct");
        cout<<endl;
        for(int i=imin;i<=imax;i++){
            auto& l=L.bags[i];auto& r=R.bags[V-k-i];
            if(l.empty()||r.empty())continue;
            if(phase){
                fallback(l,r,i,phase==2);
                if(detail)cout<<"size "<<i<<" caps "<<l.size()<<" "<<r.size()
                    <<" done "<<tried<<" skipped "<<skips<<" best "<<top<<endl;
                vector<Tris>().swap(r);
                continue;
            }
            Profiles P,Q;
            vector<Cap> a(l.size()),b(r.size());
            PortTable dl=envelope(l,k,m,false),dr=envelope(r,k,m,true);
            for(size_t u=0;u<a.size();u++)a[u].build(l[u],k,m,false,P,dr);
            for(size_t v=0;v<b.size();v++)b[v].build(r[v],k,m,true,Q,dl);
            for(auto& x:a)x.tabulate(Q,k);
            for(auto& x:b)x.tabulate(P,k);
            for(size_t u=0;u<a.size();u++)
                for(size_t v=0;v<b.size();v++)
                    visit(a[u],b[v],l[u],r[v],i,u,v);
            if(detail)cout<<"size "<<i<<" caps "<<a.size()<<" "<<b.size()
                <<" profiles "<<P.p.size()<<" "<<Q.p.size()
                <<" done "<<tried<<" skipped "<<skips<<" best "<<top<<endl;
            vector<Tris>().swap(r);
        }
        assert(tried+skips==total);
        if(fingerprints.is_open()){fingerprints.flush();assert(fingerprints.good());}
        if(peaks.is_open()){peaks.flush();assert(peaks.good());}
        cout<<"hist";for(int i=0;i<=N;i++)if(hist[i])cout<<" "<<i<<":"<<hist[i];cout<<"\n";
        cout<<"done "<<k<<" "<<m<<" scored "<<tried<<" skipped "<<skips<<" bfs "<<crosschecks
            <<" top "<<top<<" W "<<topW<<" diam "<<diag
            <<" index "<<bestI<<" "<<bestL<<" "<<bestR<<endl;
    }
};
// Export the two lists separately, BEFORE the compatibility filter.
// Their Cartesian products, not a C++ answer bit, define the Coq subsearch.
static void write_caps(const vector<Tris>& caps){
    cout<<"[";bool first=true;
    for(const auto& disk:caps){
        if(!first)cout<<",";
        first=false;cout<<"[";
        for(size_t u=0;u<disk.size();u++){
            if(u)cout<<",";
            const auto& t=disk[u];
            cout<<"["<<t[0]<<","<<t[1]<<","<<t[2]<<"]";
        }
        cout<<"]";
    }
    cout<<"]";
}
static void export93(){
    constexpr int k=9,m=3;
    Builder a,b;
    a.run(k,m,108,1);
    int first=1;
    while(first<=108 && a.bags[first].empty())++first;
    assert(first<=108);
    b.run(k,m,V-k-first,0);
    cout<<"[\n";bool comma=false;
    for(int i=first;i<=108;i++){
        if(a.bags[i].empty()||b.bags[V-k-i].empty())continue;
        if(comma)cout<<",\n";
        comma=true;
        cout<<"{\"inner\":"<<i<<",\"left\":";
        write_caps(a.bags[i]);
        cout<<",\"right\":";
        write_caps(b.bags[V-k-i]);cout<<"}";
    }
    cout<<"\n]\n";
}
int main(int argc,char**argv) {
    if(argc==2 && string(argv[1])=="--caps93"){export93();return 0;}
    if(argc==3 && string(argv[1])=="--count-cone"){
        int k=atoi(argv[2]); if(k<5||k>20)return 1;
        Builder a; a.counting=true;a.run(k,1,V-k-1,0,true);
        uint64_t n=0;
        for(int i=1;i<=(V-k)/2;i++){
            auto u=a.by_size[i],v=a.by_size[V-k-i];
            if(u&&v)cout<<i<<" "<<u<<" "<<v<<" "<<u*v<<"\n";
            n+=u*v;
        }
        cout<<"cone "<<k<<" caps "<<a.ncaps<<" pairs "<<n<<endl;return 0;
    }
    if(argc<4){cerr<<"usage: search k m output_prefix [anchor=1] [lo=1] [hi=108] [detail=0] [signatures=1] [cone=0] [phase=0]\n";return 1;}
    int k=atoi(argv[1]),m=atoi(argv[2]),anchor=argc>4?atoi(argv[4]):1;
    int lo=argc>5?atoi(argv[5]):1,hi=argc>6?atoi(argv[6]):108;
    bool cone=argc>9&&atoi(argv[9]);
    int phase=argc>10?atoi(argv[10]):0;
    if(phase<0||phase>2)return 1;
    if(k<5||k>20||m<0||m>=k||anchor<0||lo<1||lo>hi||hi>=V-k||(cone&&!m))return 1;
    Scan s(argv[3],k,m,argc<=8||atoi(argv[8]));
    s.scan(anchor,lo,hi,argc>7 && atoi(argv[7]),cone,phase);
}
