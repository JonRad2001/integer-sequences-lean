/* Direkter Test der lokalen Aussagen, die Abschnitt 6 von A372983Convergence.md aus A372983Rotation.md uebernimmt.
 * Zufaellige spaete Zustaende nahe an einem Dreifachkontakt (kleine Werte D+O(W), grosse nahe lambda*D), Originalrekursion.
 * umgebung seed laeufe art log2D W ereignisse
 * art 1: 1<lambda<2    Rueckfall max(#H-2#L) ueber ALLE Teilabschnitte (<=13), Spannweite vor drei H in Folge (<=3)
 * art 2: lambda=2+z/D  Bilanz (n2-n1)/D-1.26 q ueber alle Teilabschnitte ab einem L, Spannweite in Luecken >1.1D (<=2)
 * art 3: lambda>2      groesste Luecke zwischen kleinen Anstiegen geteilt durch D (<=1.1), lambda bis 40, log2D<=26 wegen 64 Bit
 * art 4: lambda=2+-eta (7. Angabe eta), feste Umgebung von 2, Bilanz mit 1.27 wie in (18)
 */
typedef long long I; typedef unsigned long long U;
extern int printf(const char*,...); extern int atoi(const char*); extern double atof(const char*);
static U x_; static U rnd(void){x_^=x_<<13;x_^=x_>>7;x_^=x_<<17;return x_;}
static double uni(void){return (double)(rnd()>>11)/9007199254740992.0;}
typedef struct {I w[6]; I n; int s;} Z6;
static int next(Z6*z,I*when,int*slot){
    for(;;){ I skip=1LL<<62;
        for(int k=0;k<6;k++){ int j=(z->s+k)%6; I i=z->n+k,M=i-2+z->w[(j+5)%6]+z->w[(j+4)%6],D=z->w[(j+3)%6],v=1+M/D;
            if(v!=z->w[j]){int d=(int)(v-z->w[j]);z->w[j]=v;z->n=i+1;z->s=(j+1)%6;*when=i;*slot=j;return d;}
            I r=(v*D-M+5)/6; if(r<skip)skip=r; }
        z->n+=6*skip; }
}
int main(int ac,char**av){
    x_=(U)atoi(av[1])*0x9E3779B97F4A7C15ULL+7; int runs=atoi(av[2]),art=atoi(av[3]); double lD=atof(av[4]),W=atof(av[5]); int N=atoi(av[6]); double eta=ac>7?atof(av[7]):0,C0=art==4?1.27:1.26;
    double maxrb=-1e9,maxgap=0; I spm=0,hhh=0,anom=0,longgap=0,lsp=0,ev=0; double lamin=1e9,lamax=0,relmax=0;
    for(int r=0;r<runs;r++){
        double p=lD+uni(); I D=(I)__builtin_pow(2.0,p); double lam;
        if(art==1)lam=1.02+0.96*uni(); else if(art==2)lam=2+((double)(I)(rnd()%2001)-1000)*(rnd()%2?1.0:0.05)/D; else if(art==4)lam=2+eta*(2*uni()-1); else lam=2.02*__builtin_pow(10.0,uni()*1.3);
        if(art==1&&rnd()%2){int q=2+rnd()%9,u=1+rnd()%(q-1);lam=1+(double)u/q+((double)(rnd()%41)-20)/D;} /* nahe Bruechen */
        I H=(I)(lam*D); Z6 z; z.w[0]=D+(I)(W*uni());z.w[2]=D+(I)(W*uni());z.w[4]=D+(I)(W*uni()); z.n=D*H; z.s=3;
        z.w[1]=1+(z.n-4+z.w[0]+H)/z.w[4]; z.w[3]=H; z.w[5]=H;
        I when,lastL[6]={0},tl=0; int slot; for(int e=0;e<200+(int)(3*W);e++){int d=next(&z,&when,&slot);if(slot%2==0&&d>0){lastL[slot]=when;tl=when;}}
        I n0=when; int def=0,mind=0,run=0; double psi_min=0; int have=0; I q=0; I spstart=0;
        for(int e=0;e<N;e++){
            I s0=z.w[0]<z.w[2]?z.w[0]:z.w[2]; if(z.w[4]<s0)s0=z.w[4]; I s1=z.w[0]>z.w[2]?z.w[0]:z.w[2]; if(z.w[4]>s1)s1=z.w[4]; I sp=s1-s0;
            int d=next(&z,&when,&slot),part=(slot+3)%6; ev++;
            if((double)sp/D>relmax)relmax=(double)sp/D;
            if(slot%2==0){ if(d!=1)anom++;
                double psi=(double)(when-n0)/D-C0*(q+1); double gap=(double)(when-tl)/D; if(tl&&gap>maxgap)maxgap=gap;
                if(tl&&gap>1.1){longgap++; if(sp>lsp)lsp=sp;}
                /* Bilanz: Abschnitte duerfen kurz vor diesem L enden */
                if(have&&psi+C0-psi_min>maxrb&&art!=1)maxrb=psi+C0-psi_min;
                if(!have||psi<psi_min){psi_min=psi;have=1;}
                q++; tl=when;lastL[slot]=when; def-=2; run=0;
            }else{
                int fall=lastL[part]==when-3;
                if(art==3){ if(d>1)anom++; }
                else if(fall){ if(!(d==-1||(art!=1&&d==-2)))anom++; }
                else if(d==1){ if(run==0)spstart=sp; run++; def++; if(run==3){hhh++; if(spstart>spm)spm=spstart;} }
                else anom++;
            }
            if(art==1){ if(def<mind)mind=def; if(def-mind>maxrb)maxrb=def-mind; }
        }
        double la=(double)z.w[3]/z.w[0]; if(la<lamin)lamin=la; if(la>lamax)lamax=la;
    }
    printf("art %d 2^%.0f W %.0f: Ereignisse %lld lambda %.3f..%.3f rel.Spannweite<=%.1e Regelbrueche %lld | ",art,lD,W,ev,lamin,lamax,relmax,anom);
    if(art==1)printf("groesster Rueckfall %.0f, drei H in Folge %lld mal, Spannweite davor <=%lld\n",maxrb,hhh,spm);
    else if(art==2||art==4)printf("groesste Bilanz %.2f, Luecken>1.1D %lld mal, Spannweite darin <=%lld, groesste Luecke %.4f\n",maxrb,longgap,lsp,maxgap);
    else printf("groesste Luecke %.4f, groesste Bilanz %.2f\n",maxgap,maxrb);
    return 0;
}
