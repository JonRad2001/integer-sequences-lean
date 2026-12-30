/* Eigene Kontrolle zu A372983TailClassification.md mit der Originalrekursion bei sehr grossem s.
 * endlauf 1 seed anzahl      Phasenuebergang: Original gegen half() aus test372983Tails.c, |D|<=1500
 * endlauf 2 seed anzahl      gerade Zufallstripel in [-280,280]^3, s=0 mod 12: Endet jede Bahn in den acht Zustaenden?
 * endlauf 3 seed anzahl      Zustaende mit max|D|>=220: Tritt spaetestens nach 9 Phasen ein kleineres Q auf?
 */
#define main original_tails_main
#include "../../tests/convergence/test372983Tails.c"
#undef main
extern int atoi(const char*);
typedef long long I; typedef unsigned long long U;
static U x_; static U rnd(void){x_^=x_<<13;x_^=x_>>7;x_^=x_<<17;return x_;}
static int zuf(int a,int b){return a+(int)(rnd()%(U)(b-a+1));}
static I rand_n(I s){I k=2*s-5;return k*k/16;}
static int phase(I s,I*D){                      /* D = (D_A,D_B,D_C) unmittelbar vor n_s -> vor n_{s+1} */
    I w[6]={(s+D[0])/2,(s-D[2])/2,(s+D[1])/2,(s-D[0])/2,(s+D[2])/2,(s-D[1])/2},n=rand_n(s),end=rand_n(s+1);
    while(n<end){
        I skip=(end-n)/6; int hit=0;
        for(int k=0;k<6&&n+k<end;k++){ I i=n+k; int j=(int)(i%6); I M=i-2+w[(j+5)%6]+w[(j+4)%6],N=w[(j+3)%6],v=1+M/N;
            if(v!=w[j]){w[j]=v;n=i+1;hit=1;break;} I r=(v*N-M+5)/6; if(r<skip)skip=r; }
        if(hit)continue; if(skip<1){n=end;break;} n+=6*skip;
    }
    for(int j=0;j<3;j++)if(w[2*j]+w[(2*j+3)%6]!=s+1)return 0;
    D[0]=w[0]-w[3];D[1]=w[2]-w[5];D[2]=w[4]-w[1]; return 1;
}
static I ab(I a){return a<0?-a:a;}
int main(int ac,char**av){
    int mode=atoi(av[1]); x_=(U)atoi(av[2])*0x9E3779B97F4A7C15ULL+99; int cnt=atoi(av[3]); const I S=12LL*50000000; I bad=0,cont=0,mx=0; I hist[40]={0};
    for(int r=0;r<cnt;r++){
        if(mode==1){ int s=zuf(0,11),g=zuf(0,3)==0?1500:zuf(1,300); int c=zuf(0,2)?0:zuf(-g,g); I D[3]; Triple t; int v[3];
            for(int j=0;j<3;j++){v[j]=c+zuf(-g,g)/(c?8:1);v[j]=v[j]/2*2+(s&1);} for(int j=0;j<3;j++)D[j]=v[j]; t=(Triple){v[0],v[1],v[2]};
            int o=half(&t,s),e=phase(S+s,D); if(!e||!o||D[0]!=t.a||D[1]!=t.b||D[2]!=t.c)bad++; else cont++;
        }else if(mode==2){ static const int P[8][3]={{0,-2,0},{0,0,0},{2,6,2},{4,-2,-2},{0,-2,2},{2,-4,0},{-4,0,2},{4,0,0}};
            I D[3]={2*zuf(-140,140),2*zuf(-140,140),2*zuf(-140,140)},s=S; if(r%4==0){D[1]=D[0]+2*zuf(-6,6);D[2]=D[0]+2*zuf(-6,6);} int k,f=0;
            for(k=0;k<=40&&!f;k++){ for(int p=0;p<8;p++)if(D[0]==P[p][0]&&D[1]==P[p][1]&&D[2]==P[p][2])f=1; if(f)break; for(int q=0;q<12;q++,s++)if(!phase(s,D)){k=99;break;} }
            if(!f)bad++; else {cont++; if(k>mx)mx=k;}
        }else{ int G=r%3==0?zuf(220,240):r%3==1?zuf(220,1000):zuf(1000,6000),s0=zuf(0,11),typ=zuf(0,4); I D[3]; if((G^s0)&1)G++;
            I b=typ==0?2*zuf(0,8):typ==1?2*zuf(0,60):typ==2?2*zuf(0,G):typ==3?G+(G&1)+2*zuf(-10,10):2*zuf(0,8), c=typ==4?2*zuf(0,G):typ==0?2*zuf(0,8):typ==1?2*zuf(0,60):typ==3?G+(G&1)+2*zuf(-10,10):2*zuf(0,G);
            I base[3]={G,G-b,G-c}; int rot=zuf(0,2),sg=zuf(0,1)?1:-1; for(int j=0;j<3;j++)D[(j+rot)%3]=sg*base[j]; if(ab(D[0])>G+1||ab(D[1])>G+1||ab(D[2])>G+1){continue;}
            I Q=D[0]*D[0]+D[1]*D[1]+D[2]*D[2],s=S+s0; int k; for(k=1;k<=12;k++,s++){ if(!phase(s,D)){k=99;break;} if(D[0]*D[0]+D[1]*D[1]+D[2]*D[2]<Q)break; }
            if(k>9)bad++; else {cont++;hist[k]++; if(k>mx)mx=k;}
        }
    }
    printf("art %d: geprueft %lld, Abweichungen %lld, laengster Weg %lld",mode,cont+bad,bad,mx); if(mode==3)for(int k=1;k<=9;k++)printf(" %lld",hist[k]); printf("\n"); return bad!=0;
}
