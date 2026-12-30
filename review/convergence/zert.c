/* Unabhaengige Kontrolle der beiden endlichen Zertifikate aus A372983Rotation.md.
 *
 * Anderer Weg als test372983Rotation.py: keine symbolischen Fristen, keine Annahme D->unendlich,
 * keine vorgemerkten Abfaelle. Fuer festes D werden ALLE Sechserzustaende
 *     b[t-6..t-1] = (a, C, b, A, c, B)
 * aufgezaehlt, die die exakten Divisionsgleichungen der Rekursion an t-3, t-2, t-1 erfuellen und bei t
 * einen grossen Anstieg a -> a+1 haben. Danach laeuft die Originalrekursion mit echten Zahlen.
 *
 * zert 1 D0 D1 schritt [L]      1<lambda<2, alle H in (D,2D), Spannweite der kleinen Werte <= L (3)
 * zert 2 D0 D1 schritt Z [L] [z0]  lambda=2, alle H=2D+z mit |z-z0|<=Z, Spannweite <= L (2)
 * zert 3 D0 D1 schritt G Z       Quarter: D>>G>>1, grosse Werte ab D+G..D+G+Z, Spannweite <= 5, bis Punktsumme < 0
 */
typedef long long I;
extern int printf(const char*,...); extern int atoi(const char*); extern long long atoll(const char*);
typedef struct {I w[6]; I n; int s;} Z6;   /* letzte Werte je Platz A,c,B,a,C,b; naechster Index; dessen Platz */

static int next(Z6*z,I*when,int*slot){     /* naechste Aenderung gegen den Wert sechs Stellen frueher */
    for(;;){
        I skip=1LL<<62;
        for(int k=0;k<6;k++){
            int j=(z->s+k)%6; I i=z->n+k,M=i-2+z->w[(j+5)%6]+z->w[(j+4)%6],D=z->w[(j+3)%6],v=1+M/D;
            if(v!=z->w[j]){int d=(int)(v-z->w[j]);z->w[j]=v;z->n=i+1;z->s=(j+1)%6;*when=i;*slot=j;return d;}
            I r=(v*D-M+5)/6; if(r<skip)skip=r;
        }
        z->n+=6*skip;
    }
}
static I states,ausn,anomal,maxdepth,maxdef,maxdepth3,maxdist,maxdistA; static int mode;

static void lauf(Z6 z,I D,I H){
    I ts=z.n,when,lastL[6]={0,0,0,0,0,0}; int slot,nh=0,nl=0,def=0,ano=0,first3=0,top=0; states++;
    for(;;){
        int d=next(&z,&when,&slot);
        if(slot%2==0){ if(d!=1){ano=1;break;} nl++; lastL[slot]=when; }
        else{
            int p=(slot+3)%6;
            if(d==1){ if(lastL[p]==when-3){ano=1;break;} nh++; if(nl==0&&nh==3)first3=1; }
            else if(d==-1||(mode==2&&d==-2)){ if(lastL[p]!=when-3&&when!=ts+2){ano=1;break;} continue; }
            else {ano=1;break;}
        }
        if(mode!=2)def=nh-2*nl;
        else {double e=4.0*(1.0+(double)(when-ts)/D)-5.0*nl; def=(int)(e>=0?e+0.5:-((-e)+0.5));}
        if(def>top)top=def;
        if((mode==3?def<0:def<=0)&&nl>0)break;
        if(nh+nl>400)break;
    }
    int depth=nh+nl; I dist=mode==1?(H-D<2*D-H?H-D:2*D-H):0;
    int limit=mode==1?51:mode==2?44:41,dl=mode==2?21:13;
    if(ano){anomal++;if(dist>maxdistA)maxdistA=dist;return;}
    if(depth>limit||top>dl){ausn++;if(dist>maxdist)maxdist=dist; if(mode==2&&ausn<4)printf("Ausnahme D=%lld H-2D=%lld Tiefe %d hoechst %d\n",D,H-2*D,depth,top);
        if(mode==1)return;}
    if(depth>maxdepth)maxdepth=depth; if(top>maxdef)maxdef=top; if(first3&&depth>maxdepth3)maxdepth3=depth;
}
static void tupel(I D,I a,int L){
    for(int l0=0;l0<=L;l0++)for(int l1=0;l1<=L;l1++)for(int l2=0;l2<=L;l2++){
        if(l0&&l1&&l2)continue;
        I A=D+l0,B=D+l1,C=D+l2;
        for(I b=a-14;b<=a+14;b++)for(I c=a-14;c<=a+14;c++){
            if((C-B)+(b-c)>2)continue;
            /* a waechst bei t um genau eins, A stammt aus der Division bei t-3 */
            I lo=A*a+2-B-c,hi=A*a+4-b-C,x;
            x=C*(c-1)+4-A-b; if(x>lo)lo=x; x=C*c+3-A-b; if(x<hi)hi=x;      /* c bei t-2 */
            x=b*(B-1)+3-c-A; if(x>lo)lo=x; x=b*B+2-c-A; if(x<hi)hi=x;      /* B bei t-1 */
            x=a*(A-1)+5-b-C; if(x>lo)lo=x;                                  /* A bei t-3 */
            for(I t=lo;t<=hi;t++){
                Z6 z={{A,c,B,a,C,b},t,3}; I H=a<b?a:b; if(c<H)H=c;
                if(1+(t-2+B+c)/A!=a+1)continue;
                lauf(z,D,H);
            }
        }
    }
}
int main(int ac,char**av){
    mode=atoi(av[1]);I D0=atoll(av[2]),D1=atoll(av[3]),st=atoll(av[4]);
    for(I D=D0;D<=D1;D+=st){
        states=ausn=anomal=maxdepth=maxdef=maxdepth3=maxdist=maxdistA=0;
        if(mode==1){int L=ac>5?atoi(av[5]):3;for(I a=D+1;a<2*D;a++)tupel(D,a,L);
            printf("D %lld Zustaende %lld | ausserhalb des Randes: Tiefe %lld (nach HHH %lld) hoechst %lld | Ausnahmen %lld, weitester Abstand von D oder 2D: %lld | Regelbrueche %lld, Abstand %lld\n",
                   D,states,maxdepth,maxdepth3,maxdef,ausn,maxdist,anomal,maxdistA);
        }else if(mode==3){I G=atoll(av[5]),Z=atoll(av[6]);for(I a=D+G;a<=D+G+Z;a++)tupel(D,a,5);
            printf("D %lld G %lld Zustaende %lld | Laenge %lld hoechst %lld | Ausnahmen %lld | Regelbrueche %lld\n",D,G,states,maxdepth,maxdef,ausn,anomal);
        }else{I Z=atoll(av[5]);int L=ac>6?atoi(av[6]):2;I m0=ac>7?atoll(av[7]):0;for(I a=2*D+m0-Z;a<=2*D+m0+Z;a++)tupel(D,a,L);
            printf("D %lld Zustaende %lld | Tiefe %lld hoechst %lld | Ausnahmen %lld | Regelbrueche %lld\n",D,states,maxdepth,maxdef,ausn,anomal);}
    }
    return 0;
}
