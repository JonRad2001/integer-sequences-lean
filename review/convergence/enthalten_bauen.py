"""Baut aus huelle.c und ../../tests/convergence/test372983Crossings.c zwei Kopfdateien fuer enthalten.c.
Beide Rechnungen bleiben unveraendert, nur der letzte Energievergleich wird durch die Ausgabe der Endkontakte ersetzt."""
import re
h=open('huelle.c').read()
h=h.replace("int main(int ac,char**av){","int huelle_main(int ac,char**av){")
a=h.index("            int parts=8;"); b=h.index("            }\n        }\n        s+=D;")
h=h[:a]+"            got_c.l=mn(got_c.l,a0+c0);got_c.h=mx(got_c.h,a1+c1);got_d.l=mn(got_d.l,a0-d1);got_d.h=mx(got_d.h,a1-d0);{\n"+h[b:]
h=h.replace("static double worst=1e300;","static V got_c,got_d;\nstatic double worst=1e300;")
open('bau/huelle_teil.h','w').write(h)
o=open('../../tests/convergence/test372983Crossings.c').read()
o=o.replace("int main(void){","int original_main(void){").replace("extern int printf(const char *,...);","")
assert "    I bound=maximum(L,H,A,B);" in o
o=o.replace("    I bound=maximum(L,H,A,B);","    out_L=L;out_H=H;out_A=A;out_B=B;return 1;\n    I bound=maximum(L,H,A,B);")
o=o.replace("static int prove(","static I out_L,out_H,out_A,out_B;\nstatic int prove(")
for n in ["mn","mx","slow","fast","INF","prove","cover","tested","passed","unmet","iv","Interval","Data","Box","Units","units","data","ratio","possible","contact","minimum","maximum","I","S","BITS","PMAX","up","down","rt","rtup","ceil_pos","weighted","largeratio","parent_x","parent_y","fast_count","slow_count","failure","least_gap","depth_max","out_L","out_H","out_A","out_B"]:
    o=re.sub(r'\b'+n+r'\b','o_'+n,o)
open('bau/original_teil.h','w').write(o)
