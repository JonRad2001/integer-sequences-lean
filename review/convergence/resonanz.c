/* Resonanzstellen X^2 rational: ein Platz mit 0<beta<X findet dort keine stabile
   Lage. Behauptung des Grenzuebergangs: seine Verschiebung in einer schnellen
   Phase verschwindet trotzdem fuer m -> unendlich. Messung der Verschiebung von z,
   waehrend y von 1.0 faellt, Start genau in der Resonanz. Gemessen wird nur,
   solange beta_z = x-y unter 0.85*X(z) bleibt. Ohne diese Bedingung wird der
   Platz am Ende regulaer schnell und die Verschiebung verschwindet nicht. */
extern int printf(const char*,...);
typedef long long I;
static double sq(double x){return __builtin_sqrt(x);}
static double X(double u){return u>=0?(u+sq(u*u+4))/2:2/(sq(u*u+4)-u);}
int main(void){
    double th[]={2,3,1.5,4.0/3,2.5,5.0/3}; /* theta = 1/X^2 */
    for(int k=0;k<6;k++){
        double Xz=1/sq(th[k]),z=Xz-1/Xz,x=1+0.5*Xz,y=1.0;
        printf("theta %.4f z %.5f:",th[k],z);
        double old=0;
        for(I m=3000;m<=300000000;m*=10){
            I mm=m-m%6,N=mm*mm; I w[6]; w[0]=(I)(mm*X(x));w[1]=(I)(mm*X(-y));w[2]=(I)(mm*X(z));
            for(int j=3;j<6;j++){I i=N+j;w[j]=1+(i-2+w[j-1]+w[j-2])/w[j-3];}
            I b0=w[2],n=N+6;
            double bm=0;while((bm=(double)((w[0]-w[3])-(w[4]-w[1]))/mm)<0.85*Xz){for(int j=0;j<6;j++,n++)w[j]=1+(n-2+w[(j+5)%6]+w[(j+4)%6])/w[(j+3)%6];}
            double disp=(double)(w[2]-b0)/mm; printf("  %.6f",disp); if(old>0)printf(" (Faktor %.2f)",old/disp); old=disp;
        }
        printf("\n");
    }
    printf("Erwartet bei Verschiebung ~ m^(-1/2): Faktor 3.16 je Zehnerstufe\n");
    return 0;
}
