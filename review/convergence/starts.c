/* Suche nach Gegenbeispielen: laeuft jede Startbelegung in einen der acht
   bekannten Endverlaeufe? Nur Originalrekursion mit exaktem Blocksprung.
   Zustaende (relative Tripel an Grenzen n = m^2, m = 24+6j) aus
   A372983Families.md, Tabelle in Abschnitt 4. */
extern int printf(const char*,...);
extern int atoi(const char*);
extern long long atoll(const char*);
typedef long long I;
typedef unsigned long long U;
typedef struct {I w[6]; I n;} State; /* w = f+1, Slot n%6 */
static void go(State*s,I limit){
    /* bis genau n == limit (naechster zu berechnender Index) */
    while(s->n<limit){
        I skip=(limit-s->n)/6,n=s->n; int hit=0;
        int top=limit-n<6?(int)(limit-n):6;
        for(int k=0;k<top;k++){
            I i=n+k; int j=(int)(i%6);
            I M=i-2+s->w[(j+5)%6]+s->w[(j+4)%6],D=s->w[(j+3)%6];
            I v=1+M/D;
            if(v!=s->w[j]){s->w[j]=v;s->n=i+1;hit=1;break;}
            I r=(v*D-M+5)/6; if(r<skip)skip=r;
        }
        if(hit)continue;
        if(top<6){s->n=limit;return;}
        if(skip<1)skip=1;
        s->n=n+6*skip;
    }
}
static const int T[8][3]={{1,2,0},{0,0,-1},{-1,-2,-1},{1,-1,0},{-1,-1,1},{-1,0,0},{-1,-1,-1},{1,0,2}};
static int which(State*s,I m){ /* s->n == m*m */
    I n=s->n;
    I a=s->w[(n-3)%6]-1-m,b=s->w[(n-2)%6]-1-m,c=s->w[(n-1)%6]-1-m;
    for(int i=0;i<8;i++)if(a==T[i][0]&&b==T[i][1]&&c==T[i][2])return i;
    return -1;
}
static I solve(I x,I y,I z,I cap,int*state){
    State s; I f[10]; f[1]=x+1;f[2]=y+1;f[3]=z+1;
    for(int n=4;n<10;n++)f[n]=1+(n-2+f[n-1]+f[n-2])/f[n-3];
    for(int n=4;n<10;n++)s.w[n%6]=f[n];
    s.n=10;
    I m=24;
    while(m*m<=cap){
        go(&s,m*m);
        int q=which(&s,m); if(q>=0){*state=q;return m;}
        m+= 6;
    }
    *state=-1; return -1;
}
static U seed;
static U rnd(void){seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;return seed;}
int main(int ac,char**av){
    int mode=atoi(av[1]);
    I count[9]={0}; I worst=0,wx=0,wy=0,wz=0,bad=0,total=0;
    if(mode==0){ /* alle Tripel x0<=x<x1, 0<=y,z<=B */
        I x0=atoll(av[2]),x1=atoll(av[3]),B=atoll(av[4]),cap=atoll(av[5]);
        for(I x=x0;x<x1;x++)for(I y=0;y<=B;y++)for(I z=0;z<=B;z++){
            int q; I m=solve(x,y,z,cap,&q); ++total;
            if(q<0){if(++bad<10)printf("OFFEN %lld %lld %lld\n",x,y,z);continue;}
            ++count[q]; if(m>worst){worst=m;wx=x;wy=y;wz=z;}
        }
    }else{ /* log-gleichverteilte grosse Starts */
        seed=(U)atoll(av[2])*0x9E3779B97F4A7C15ULL+1; I N=atoll(av[3]); int bits=atoi(av[4]); I cap=atoll(av[5]);
        for(I r=0;r<N;r++){
            I v[3]; for(int i=0;i<3;i++){int b=(int)(rnd()%(U)(bits+1));v[i]=(I)(rnd()&((1ULL<<b)-1ULL));}
            int q; I m=solve(v[0],v[1],v[2],cap,&q); ++total;
            if(q<0){if(++bad<10)printf("OFFEN %lld %lld %lld\n",v[0],v[1],v[2]);continue;}
            ++count[q]; if(m>worst){worst=m;wx=v[0];wy=v[1];wz=v[2];}
        }
    }
    printf("total %lld offen %lld worst m %lld at %lld %lld %lld counts",total,bad,worst,wx,wy,wz);
    for(int i=0;i<8;i++)printf(" %lld",count[i]);
    printf("\n");
    return bad!=0;
}
