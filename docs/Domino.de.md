# Wie viele Zahlen stehen an ihrer eigenen Position?

Schreibe $F(X)$ für die Zahl der positiven ganzen $i\le X$ mit $a(i)=i$ in
[OEIS A382822](https://oeis.org/A382822). Die [Blockformel](A382822.de.md)
führt zu einer exakten Zählung mit [A098482](https://oeis.org/A098482).
Die [Grenzwertrechnung](Density.de.md) baut auf dieser Identität auf. Die Matrix, die Rekursion und die zugehörigen Binomialsummen für die Ziffernsummen sind bereits bei [Stolarsky (1980)](../SOURCES.md#binary-digit-sums) zu finden. Hier wenden wir sie auf die Fixpunkte dieser konkreten Folge an.

## 1. Ein Automat mit drei Zuständen

Es sei $w(x)$ die Anzahl der Einsen von $x$ im Binärsystem und

$$
D(x)=w(x)-w(\lfloor x/3\rfloor).
$$

Die einzigen ungeraden Fixpunkte sind 1 und 3. Ein positiver gerader Wert $e$ ist genau dann Fixpunkt, wenn $3\nmid e$ und $D(e)+\nu_2(e)=2$. Diese beiden Voraussetzungen der Rechnung wurden in A382822Blocks.lean als odd_fixed und even_fixed bewiesen.

Schreibe $e=2^u(2p+1)$ mit $u\ge1$ und $p\ge0$. Wir führen die schriftliche Division durch 3 binär von links nach rechts aus. Hat das bisher gelesene Präfix den Rest $j$ und lautet das nächste Bit $b$, so sind das neue Quotientenbit $c$ und der neue Rest $j'$ durch

$$
2j+b=3c+j',\qquad 0\le j'\le2
$$

bestimmt. Dabei ändert sich $D$ um $b-c$. Für einen Übergang schreiben wir das Gewicht $z^{b-c}$ in Zeile $j$, Spalte $j'$. So entsteht die Matrix

$$
M(z)=
\begin{pmatrix}
1&z&0\\
1&0&1\\
0&z^{-1}&1
\end{pmatrix}.
$$

Führende Nullen ändern weder den Anfangszustand 0 noch den Anfangswert von $D$. Der Koeffizient $[z^r](M(z)^L)_{ij}$ zählt daher alle Fortsetzungen durch $L$ Bits, die von Zustand $i$ nach $j$ führen und $D$ um $r$ verändern.

Ist $p\equiv1\pmod3$, ist $2p+1$ durch 3 teilbar. Für $p\equiv0\pmod3$ fügt das nächste Bit 1 zu $D$ hinzu. Der Rest wechselt zu 1. Die nachfolgenden $u$ Nullen ziehen insgesamt $\lfloor u/2\rfloor$ ab, da die Reste 1 und 2 abwechseln. Für $p\equiv2\pmod3$ bleibt $D$ beim Bit 1 unverändert, der Rest ist 2 und die Nullen ziehen $\lceil u/2\rceil$ ab. Es bleiben genau die Möglichkeiten

$$
\begin{array}{c|c}
p\bmod3 & D(p) \\
\hline
0 & r_0(u)=1-\lceil u/2\rceil\\
2 & r_2(u)=2-\lfloor u/2\rfloor .
\end{array}
$$

## 2. Eine exakte Verbindung zur Folge A098482

Sei $B_n$ die bekannte [OEIS-Folge A098482](https://oeis.org/A098482) mit erzeugender Funktion

$$
\sum_{n\ge0}B_nt^n=\frac1{\Delta},\qquad \Delta=\sqrt{(1-t)^2-4t^4}.
$$

Sie zählt unter anderem Pflasterungen eines Streifens der Länge $n$ mit Einheitsquadraten sowie gleich vielen roten und blauen Dominosteinen der Länge 2. Bei $k$ Steinen jeder Farbe gibt es $n-2k$ Teile, darunter $2k$ Dominosteine. Es folgt die bei A098482 von Greg Dresden und Leo Zhang am 8. Juli 2025 ergänzte Binomialformel

$$
B_n=\sum_{0\le k\le n/4}\binom{n-2k}{2k}\binom{2k}{k}.
$$

Für die Fixpunkte von A382822 gilt die exakte Identität

$$
\boxed{2F(2^N-1)=B_{N-1}+2B_{N-2}+5,\qquad N\ge3.}
$$

Zum Beweis arbeiten wir mit formalen Potenzreihen in $t$, deren Koeffizienten Laurentpolynome in $z$ sind. Seien

$$
R=(I-tM(z))^{-1}=\sum_{L\ge0}t^LM(z)^L,\qquad
H=1-t-t^2(z+z^{-1}).
$$

Aus der Inversion der kleinen Matrix erhält man

$$
R_{00}=\frac1{1-t}+\frac{t^2z}{(1-t)H},\qquad
R_{02}=\frac{t^2z}{(1-t)H}.
$$

Setze $h=(1-t-\Delta)/(2t^2)$. Die Reihe beginnt mit $t^2$ und erfüllt $t^2h^2-(1-t)h+t^2=0$. Daher gilt

$$
[z^k]\frac1H=\frac{h^{|k|}}{\Delta}.
$$

Tatsächlich ergibt die Multiplikation der zugehörigen Laurentreihe mit $H$ für alle $k\ne0$ den Koeffizienten null und für $k=0$ den Koeffizienten $(1-t-2t^2h)/\Delta=1$.

Schreibe $G(t)=\sum_{N\ge0}F(2^N-1)t^N$. Die ungeraden Fixpunkte 1 und 3 liefern $(t+t^2)/(1-t)$. Beim Exponenten $u$ bleiben für $p$ genau $L=N-u-1$ freie Binärstellen. Deshalb hat die entsprechende Koeffizientenauswahl in $R$ das zusätzliche Gewicht $t^{u+1}$. Das Glied $1/(1-t)$ in $R_{00}$ trägt nur für $r_0(u)=0$ bei, also für $u=1,2$. Daraus folgt

$$
G(t)=\frac{t(1+t)^2}{1-t}+
\frac{t^2}{(1-t)\Delta}
\sum_{u\ge1}t^{u+1}
\left(h^{\lceil u/2\rceil}+h^{|1-\lfloor u/2\rfloor|}\right).
$$

Durch Aufspalten in gerade und ungerade $u$ summiert sich die Reihe rechts zu

$$
t^2\left(h+\frac{(1+t)(h+t)}{1-t^2h}\right)
=t(1+2t)h.
$$

Die Vereinfachung benutzt $t(h+t)=h(1-t^2h)$. Einsetzen von $h$ ergibt

$$
G(t)=\frac{t(1+2t)}{2\Delta}
+\frac{t(1+2t+2t^2)}{2(1-t)}.
$$

Der Koeffizientenvergleich liefert für $N\ge3$ die angegebene Formel. Die Verbindung zu den Fixpunkten ist hier hergeleitet. Die erzeugende Funktion von $B_n$, ihre Binomialdarstellung und die Deutung durch Dominosteine sind bereits bei A098482 dokumentiert.

### Zweiter Beweis ohne erzeugende Funktionen

Die Lean-Datei A382822Domino.lean verwendet eine direkte Rekursion. Als Referenz dient die Fassung Nr. 53 von A098482 vom 27. Juli 2026 mit Anfangsindex 0. Sei $U_n(j,r)$ die Zahl der $0\le p<2^n$ mit $p\bmod3=j$ und $D(p)=r$, und sei $Y_n(k)=U_n(2,1+k)$. Schreibe $[P]$ für 1 bei wahrer Aussage $P$ und 0 sonst. Die drei Zustandsübergänge liefern

$$
\begin{aligned}
U_{n+1}(0,r)&=U_n(0,r)+U_n(1,r),\\
U_{n+1}(2,r)&=U_n(2,r)+U_n(1,r),\\
U_{n+1}(1,r)&=U_n(0,r-1)+U_n(2,r+1).
\end{aligned}
$$

Insbesondere ist $U_n(0,r)-U_n(2,r)=[r=0]$. Elimination der beiden ersten Zustände ergibt $Y_0(k)=Y_1(k)=0$ und

$$
Y_{n+2}(k)=Y_{n+1}(k)+Y_n(k-1)+Y_n(k+1)+[k=0].
$$

Daraus folgt die Symmetrie $Y_n(k)=Y_n(-k)$. Außerdem erfüllt $U_{n+1}(1,1+k)$ in der Variablen $n$ dieselbe Rekursion ohne den letzten Summanden, bei Anfangswerten $[k=0]$ für $n=0,1$. Das ist die Rekursion für Pflasterungen der Länge $n$ mit Farbunterschied $k$, nach dem letzten Teil unterschieden. Für $k=0$ folgt also $B_n=1+2Y_n(1)$.

Für $H(n,u)$ zähle nun die positiven Fixpunkte der Form $2^u p$ mit $0\le p<2^n$. Durch Unterscheiden gerader und ungerader $p$ und Anwenden der Tabelle in Abschnitt 1 auf den ungeraden Teil erhalten wir für $k\ge0$

$$
\begin{aligned}
H(n+1,2k+1)&=H(n,2k+2)+Y_n(k+1)+Y_n(k-1)+[k=0],\\
H(n+1,2k+2)&=H(n,2k+3)+Y_n(k+1)+Y_n(k)+[k=0].
\end{aligned}
$$

Diese beiden Formeln ergeben

$$
H(n+1,2k+1)=Y_{n+1}(k+1)+Y_n(k+1)+Y_n(k-1)
+[k=0]\min(n+1,2).
$$

Für $n=0,1$ ist das direkt mit $H(0,u)=0$ nachzuprüfen. Im Schritt von $n$ auf $n+2$ wendet man die beiden Formeln nacheinander an und benutzt die Induktionsannahme mit $k+1$. Die drei Terme $Y_{n+1}(k+1)+Y_n(k)+Y_n(k+2)$ ergeben $Y_{n+2}(k+1)$. Mit $Y_{n+1}(k)+Y_{n+1}(k+2)$ ergibt dieser Wert wiederum $Y_{n+3}(k+1)$. Die verbleibenden Terme sind genau die übrigen Summanden der Behauptung.

Setzt man $k=0$, $n=N-2$ und zählt die zwei ungeraden Fixpunkte hinzu, erhält man $F(2^N-1)=4+Y_{N-1}(1)+2Y_{N-2}(1)$ für $N\ge3$. Wegen $B_n=1+2Y_n(1)$ ist das die behauptete Identität.

Der letzte Übergang ist in Lean ebenfalls bewiesen. Für Farbunterschied $k$ und $d$ Dominosteine gibt es $C_d(k)$ mögliche Färbungen. Es gelten $C_0(k)=[k=0]$ und $C_{d+1}(k)=C_d(k-1)+C_d(k+1)$. Daraus folgen $C_{2j}(0)=\binom{2j}{j}$ und $C_{2j+1}(0)=0$. Die Gesamtzahl der Pflasterungen mit Farbunterschied $k$ ist

$$
\sum_{d=0}^{\lfloor n/2\rfloor}\binom{n-d}{d}C_d(k).
$$

Die Pascal-Rekursion für den Binomialkoeffizienten belegt diese Formel unmittelbar aus der Rekursion nach dem letzten Teil. Bei $k=0$ bleiben nur die geraden $d=2j$ und die Obergrenze ist $\lfloor n/4\rfloor$. Das ist die in A098482 angegebene Binomialformel. Durch die Identität

$$
\binom{n-2j}{2j}\binom{2j}{j}
=\binom{n-2j}{j}\binom{n-3j}{j}
$$

ergibt sich auch die zweite dort angegebene Formel. Beide Versionen und ihre Gleichheit zur Domino-Rekursion sind in A382822Domino.lean formalisiert.

### Rückkehr zur Definition über die erzeugende Funktion

Die OEIS definiert A098482 im Titel durch die Potenzreihenentwicklung $1/\sqrt{(1-t)^2-4t^4}$. Die Datei A382822Series.lean prüft genau diese Definition über dem Ring $\mathbb Z[[t]]$. Dazu sei $T_k$ die erzeugende Funktion der Pflasterungen mit Farbunterschied $k\in\mathbb Z$. Die Rekursion nach dem letzten Teil ergibt

$$
(1-t)T_k=[k=0]+t^2(T_{k-1}+T_{k+1}).
$$

Wegen $T_{-1}=T_1$ gilt $(1-t)T_0-2t^2T_1=1$. Für $k\ge0$ setze $R_k=T_0 T_{k+1}-T_1 T_k$. Dann ist $R_0=0$ und $(1-t)R_{k+1}=t^2(R_k+R_{k+2})$. Induktion über den Koeffizientenindex zeigt für alle $k$ gleichzeitig $R_k=0$. Der konstante Koeffizient verschwindet und jeder weitere wird durch Koeffizienten niedrigerer Ordnung bestimmt. Bei $k=1$ folgt $T_0T_2=T_1^2$.

Quadrieren von $(1-t)T_0-2t^2T_1=1$ und Einsetzen von $(1-t)T_1=t^2(T_0+T_2)$ liefert damit

$$
\big((1-t)^2-4t^4\big)T_0^2=1.
$$

Der konstante Term von $T_0$ ist 1. Diese beiden Bedingungen bestimmen die Reihe eindeutig. Zwei Lösungen hätten gleiche Quadrate, und ihre Summe hätte den konstanten Term 2. Da der Potenzreihenring keine Nullteiler hat, wäre ihre Differenz null. So ist die Identität für die Fixpunkte auch direkt für die im Titel angegebene erzeugende Funktion bewiesen.
