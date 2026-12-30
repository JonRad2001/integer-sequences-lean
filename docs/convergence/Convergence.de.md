# Die Quadratwurzelgrenze für jede Folge der Rekursion A372983

**Satz.** Seien $`f(1),f(2),f(3)`$ beliebige nichtnegative ganze Zahlen und

```math
 f(n)=\left\lfloor \frac{n+f(n-1)+f(n-2)}{1+f(n-3)}\right\rfloor
 \quad(n\ge4).
```

Dann gilt $`f(n)/\sqrt n\longrightarrow1`$.

Mit dem Klassifikationssatz aus [TailClassification.de.md](TailClassification.de.md) folgt sogar, dass jede dieser Folgen von einem gewissen Index an mit genau einem der dortigen acht Endverläufe übereinstimmt. Die Einsatzstelle hängt von den Startwerten ab. Die [OEIS-Frage A372983](https://oeis.org/A372983) selbst betrifft nur $`(1,2,4)`$, wofür bereits der unabhängige direkte Beweis vorliegt.

**Beweisstatus.** Der folgende Text ist ein zusätzlicher Papierbeweis mit reproduzierbarer, endlicher Ganzzahlrechnung. Er baut auf der in Lean bewiesenen Quadratwurzelordnung für beliebige Startwerte auf. Für die Untersuchung nahe gleich großer Werte benötigt er [Basin.de.md](Basin.de.md) und die lokalen Fallprüfungen in [Rotation.de.md](Rotation.de.md). Die neue Rechnung in [test372983Crossings.c](../../tests/convergence/test372983Crossings.c) verwendet keine Daten der Startfolgen. Sie schließt mit Intervallabschätzungen eine ganze kontinuierliche Menge möglicher Übergänge ein. Diese Erweiterung ist nicht in Lean formalisiert.

## 1. Die drei Größen, deren Reihenfolge sich ändert

Schreibe $`b_n=f(n)+1`$. Wir verwenden

```math
 b_n=1+\left\lfloor \frac{n-2+b_{n-1}+b_{n-2}}{b_{n-3}}\right\rfloor,\qquad
 b_i b_{i+3}=i+1+b_{i+1}+b_{i+2}+r_i,\quad 1\le r_i\le b_i. \tag{1}
```

Nach [A372983OrderMain.lean](../../A372983OrderMain.lean) ist $`b_n=\Theta(\sqrt n)`$. Aus (1) folgen

```math
 b_i b_{i+3}=i+O(\sqrt i),\qquad b_{i+6}-b_i=O(1). \tag{2}
```

Für die zweite Aussage subtrahiert man die Produkte mit gemeinsamem Faktor $`b_{i+3}`$.

Verwende unmittelbar vor Index $`n`$ die letzten sechs tatsächlichen Werte in der zyklischen Reihenfolge $`(A,c,B,a,C,b)`$ ihrer Restklassen modulo sechs. Der Kleinbuchstabe ohne Index bezeichnet den sechsten Platz. Schreibe

```math
 u_A=\frac{A-a}{\sqrt n},\qquad u_B=\frac{B-b}{\sqrt n},\qquad
 u_C=\frac{C-c}{\sqrt n}.
```

Die drei Größen sind beschränkt. Wir interpolieren zwischen benachbarten Indizes linear. Wegen (2) macht die Interpolation nur einen Fehler $`O(1/\sqrt n)`$. Für eine Differenz $`u`$ sind die beiden normierten Werte ihres Paares bis auf diesen Fehler gleich

```math
 X(u)=\frac{u+\sqrt{u^2+4}}2,\qquad
 Y(u)=X(-u)=1/X(u),\qquad
 R(u)=X(u)+Y(u)=\sqrt{u^2+4}. \tag{3}
```

Wir nehmen zum Widerspruch an, dass die Quotienten nicht gegen eins streben. Nach [Basin.de.md](Basin.de.md) muss dann an jedem Teilgrenzwert der drei Größen

```math
 \sum_i (R(u_i)-2)\ge 1/1000 \tag{4}
```

gelten. Insbesondere können sie nicht alle gegen null gehen.

Ein **Kontakt** ist eine Stelle, an der mindestens zwei der drei Größen übereinstimmen. Ihre Spannweite ist die Differenz zwischen der größten und kleinsten Größe. Zur Beschreibung eines Abschnitts ohne Kontakt darf man die sechs Plätze zyklisch verschieben. Die Verschiebungen um zwei Stellen permutieren die drei Paare zyklisch. Die Verschiebung um drei negiert alle drei Differenzen. Man kann damit stets

```math
 x=u_A>y=u_C>z=u_B \tag{5}
```

erreichen, wobei gegebenenfalls die negierten Größen verwendet werden. Die drei Richtungsgrößen sind dann

```math
 \beta_x=y-z,\qquad \beta_y=x-z,\qquad \beta_z=x-y.
```

Alle drei sind positiv. Die aktiven Plätze sind $`A,c,B`$, mit gerichteten Differenzen $`x,-y,z`$. Ein aktiver Platz bedeutet im Folgenden, dass die Summe seiner beiden vorausgehenden Plätze die entsprechende Summe der Gegenposition um $`\beta\sqrt n+O(1)`$ übersteigt. Dies ergibt sich direkt durch Subtraktion der beiden Summen.

Die Idee ist, die Übergänge von einer Gleichheit $`x=y`$ zur nächsten Gleichheit $`y=z`$ zu untersuchen. Nicht jeder einzelne Schritt muss die gewünschte Größe verkleinern. Wir vergleichen nur die beiden Enden eines solchen Übergangs.

## 2. Ein einzelnes Paar und zwei Zeitskalen

Wir betrachten stets eine feste Ausgangsfolge und Indizes $`N\to\infty`$. Setze $`m=\sqrt N`$. Bezeichne bei einem aktiven Besuch an $`i`$ den aktiven Platz vor seiner Aktualisierung mit $`U`$, den Partner mit $`V`$, die neuen Werte an $`i`$ und $`i+3`$ mit $`U',V'`$. Setze

```math
 M_i=i-2+b_{i-1}+b_{i-2},\qquad L_i=i+1+b_{i+1}+b_{i+2}.
```

Exakt gilt

```math
 U'=1+\lfloor M_i/V\rfloor,\qquad
 V'=1+\lfloor L_i/U'\rfloor . \tag{6}
```

In einem schrumpfenden Umfeld eines normierten Grenzzustands und bei $`i/N\to1`$ schreiben wir

```math
 U/m=X+o(1),\quad V/m=Y+o(1),\quad
 M_i=i+C+o(m),\quad L_i=i+C-\beta m+o(m), \tag{7}
```

wobei $`X=X(u),Y=Y(u),XY=1`$. Hier ist $`C`$ die mit $`m`$ multiplizierte normierte Grenzsumme der beiden Nachbarn des aktiven Platzes. Die Fehler sind gleichmäßig, wenn alle drei normierten Differenzen in dem schrumpfenden Umfeld bleiben. Bei einem festen hinreichend kleinen Umfeld kann man die Fehler ebenso durch eine beliebig kleine feste Zahl mal $`m`$ abschätzen.

Solange $`\beta`$ von null nach unten getrennt ist, steigt $`V`$ nie an. Tatsächlich ist $`U'V>M_i>L_i`$. Daher ist die gerichtete Größe $`u`$ bis auf einen gleichmäßig verschwindenden Fehler monoton. Genauer ist

```math
 \log X(u)=\tfrac12\log n-\log V+O(1/\sqrt n). \tag{8}
```

Bei einer Verschiebung um höchstens sechs Stellen ist der Unterschied harmlos. Für Grenzkurven ist der Zuwachs von $`\log X(u)`$ somit mindestens die Hälfte des Zuwachses von $`\log n`$.

### 2.1. Eine Schranke bei $`\beta<X`$

Nehmen wir zunächst an, dass $`X^2`$ irrational und $`\beta<X`$ ist. Für diesen Absatz muss $`\beta`$ nicht positiv sein. Es gibt eine Zahl $`e>0`$ mit folgender Eigenschaft. Beim Durchlaufen von $`e m`$ aufeinanderfolgenden Stellen in einem genügend kleinen Umfeld aus (7) kann $`U`$ nach oben und $`V`$ nach unten jeweils nur um eine feste Konstante abweichen.

Zum Beweis sind $`UV-M_i=O(m)`$ und die Vielfachen von $`Y`$ modulo $`X`$ dicht, da $`Y/X`$ irrational ist. Wähle $`e`$ mit $`6e<\min(Y,X-\beta)`$. Es gibt feste, gleichmäßig beschränkte nichtnegative ganze Zahlen $`p,q`$, für die

```math
 2em<(U+p)(V-q)-M_i<4em .
```

Tatsächlich genügen dafür endlich viele Werte von $`pY-qX`$, weil der zu überdeckende Bereich von $`(M_i-UV)/m`$ kompakt ist. Die Reihenfolge der Wahl ist dabei wichtig. Zuerst steht der irrationale Wert $`X^2`$ fest, dann $`e`$, dann die endliche Liste der Paare $`(p,q)`$ mit offenen Intervallen, die etwas Abstand von den Grenzen halten. Danach wird das Umfeld so klein gewählt, dass alle strikten Ungleichungen bestehen bleiben, und erst zuletzt geht $`m`$ gegen unendlich. Die Konstanten hängen von $`X`$ ab und sind in der Nähe rationaler Werte von $`X^2`$ nicht gleichmäßig. Das wird auch nicht benötigt.

Setze $`U_*=U+p,V_*=V-q`$. Während der nächsten $`em`$ Stellen gelten für die Besuche $`j`$ dieses Platzes

```math
 M_j<U_*V_*,\qquad L_j\ge U_*(V_*-1).
```

Wenn der alte Partner mindestens $`V_*`$ ist, folgt aus der ersten Ungleichung $`U'\le U_*`$. Die zweite ergibt $`V'\ge V_*`$. Dies beweist die Behauptung durch Induktion, auch wenn $`V`$ zwischenzeitlich steigt.

Bei $`\beta=0`$ lässt sich dieselbe Schranke mit vertauschten Plätzen anwenden. Insbesondere ist eine nichtverschwindende Änderung von $`u`$ bei $`\log(n_2/n_1)\to0`$ unmöglich, wenn gleichzeitig $`\beta=o(1)`$ gleichmäßig gilt und die beiden anderen Größen sich um $`o(1)`$ ändern. Andernfalls würde $`u`$ ein kleines, aber festes Intervall durchlaufen. Darin wählt man zuerst einen Wert mit irrationalem $`X^2`$ und erst danach $`e`$ und das Umfeld dieses Wertes. Während des Durchlaufs wendet man die zweiseitige Schranke auf aufeinanderfolgende Stücke von $`em`$ Stellen an. Der normierte Gesamtunterschied ist $`O((n_2-n_1)/m^2+1/m)=o(1)`$. Damit ist auch der Fall rationaler Anfangs- oder Endwerte erfasst.

### 2.2. Die genauen Raten bei $`0<\beta<X`$

Im Folgenden sei $`X^2`$ irrational. Betrachte alle Paare ganzer Zahlen $`P\ge1,Q\ge0`$, für die

```math
 0<D=P Y-Q X\le X-\beta . \tag{9}
```

Für die Obergrenze von $`P`$ verwenden wir den kleinsten positiven Wert $`P_*`$, für den ein $`Q_*`$ mit beiden Ungleichungen strikt existiert. Er existiert nach der Dichtheit wie oben. Wir lassen alle Möglichkeiten in (9) mit $`P\le P_*`$ zu, auch einen Gleichheitsfall an der oberen Grenze. Die möglichen Änderungsraten von $`\log X(u)`$ pro Zuwachs von $`\log n`$ liegen in der konvexen Hülle der endlich vielen Zahlen

```math
 v(P,Q)=\frac{P Y}{P Y-Q X}-\frac12
       =\frac12+\frac{Q X}{P Y-Q X}. \tag{10}
```

Hier und im Weiteren bedeutet eine Ratenbehauptung die entsprechende lokale Abschätzung für Grenzkurven. Wir begründen sie zuerst für Intervalle mit $`n_2-n_1`$ groß gegenüber $`m`$, $`n_2-n_1=o(N)`$ und den gleichmäßigen Näherungen (7). Die Endstücke der Rechnung liefern nur $`O(m)`$ Zeit und $`O(1)`$ Wertänderung. Bei kürzeren Intervallen liefert Abschnitt 2.1 eine gleichmäßige Schranke.

#### Ein stabiler Ausgangspunkt

Abschnitt 2.1 garantiert über $`em`$ Stellen nur beschränkt viele Änderungen des nicht steigenden Partners $`V`$. Deshalb gibt es darin ein Teilstück der Länge mindestens $`e' m`$ mit konstantem Partner, wobei $`e'>0`$ fest ist. Für diesen festen Nenner nehmen auch die Zähler $`M_i`$ auf dem Teilstück die Form $`i+C+o(m)`$ an. Es gibt nur beschränkt viele Vielfache des Nenners in ihrer Nähe. Nach Entfernung kleiner Umfelder der zugehörigen Schwellen bleibt ein Teilstück positiver relativer Länge mit konstantem $`U`$ und $`V`$. An einer inneren Stelle dieses Teilstücks kann man die zwei Ungleichungen

```math
 M_i<UV,\qquad L_i\ge U(V-1)
```

mit einem Spielraum von mindestens $`e''m`$ auf beiden Seiten erreichen. Denn beide Zähler durchlaufen im Maßstab $`m`$ ein Intervall positiver Länge, mit Fehler $`o(m)`$. Man kann ebenso die Schwellen für $`M_i=(U-1)V`$ und $`L_i=UV`$ meiden. In der Restzeit bis

```math
 T=UV-C
```

bleibt dieses Paar bis auf einen Bereich der Breite $`o(m)`$ um $`T`$ konstant. Das folgt direkt aus (6). Der Abstand des Ausgangspunkts von $`T`$ ist $`O(m)`$. Endet der betrachtete Abschnitt früher, bleibt es bei der Schranke aus Abschnitt 2.1.

#### Übergang zur nächsten Schwelle

Ab der Nähe von $`T`$ liegt eine obere Schranke für $`U`$ bei $`U+P_*`$, eine untere für $`V`$ bei $`V-Q_*`$, wobei $`U,V`$ rechts die gerade festgehaltenen alten Werte sind. In der Tat liegt das Produkt dieser beiden Grenzwerte über $`UV`$ um

```math
 (P_*Y-Q_*X)m+o(m).
```

Die strikten Ungleichungen für $`P_*,Q_*`$ erlauben exakt dieselbe Induktion wie in Abschnitt 2.1, beginnend knapp vor $`T`$ und fortgesetzt bis $`T+\delta m`$ für eine hinreichend kleine feste Zahl $`\delta>0`$.

Betrachte das Intervall $`[T+\delta m/2,T+\delta m]`$. Dort ist $`V`$ nicht steigend und ändert sich nur beschränkt oft. Es gibt wieder ein Teilstück mit konstantem Paar $`U+P,V-Q`$. Da die Zähler nun den alten Schwellenwert um einen festen positiven Bruchteil von $`m`$ überschritten haben und der Nenner nicht gestiegen ist, gilt $`1\le P\le P_*,\ 0\le Q\le Q_*`$. Die Ungleichungen der Division liefern

```math
 \delta/2+o(1) \ \le\ P Y-Q X\ \le\ X-\beta+\delta+o(1).
```

Die Kandidaten sind endlich. Wähle $`\delta`$ so klein, dass jeder positive Kandidat größer als $`3\delta`$ ist und jede strikte Überschreitung der rechten Grenze $`X-\beta`$ größer als $`3\delta`$ ist. Damit gilt (9). Die Bedingung $`P\le P_*`$ sichert zusätzlich $`D\le Y`$. Wäre $`D>Y`$, ergäbe schon $`P-1`$ mit demselben $`Q`$ einen strikt zulässigen Wert, und $`P=1`$ kann $`D>Y`$ nicht liefern.

Ab einem inneren Besuch des konstanten Teilstücks bleibt das Paar bis auf $`o(m)`$ Stellen vor seiner neuen Schwelle

```math
 T'=(U+P)(V-Q)-C=T+D m+o(m)
```

erhalten. Dafür sind $`M_i\ge (U+P-1)(V-Q)`$ und $`L_i\ge(U+P)(V-Q-1)`$ bereits mit positivem Spielraum erfüllt, weil $`D\le Y,\ D\le X-\beta`$ und $`i-T\ge\delta m/2`$. Die verbleibenden oberen Ungleichungen gelten bis kurz vor $`T'`$ wegen (7) und $`\beta>0`$. Dies rechtfertigt den nächsten Übergang auch dann, wenn der Zähler nahe einer Schwelle einzelne kleine Rücksprünge macht. Eine Annahme über die Monotonie jedes Zählers ist nicht erforderlich.

Die Abstände der Schwellen sind zwischen zwei festen positiven Vielfachen von $`m`$. Alle Fehler können in genügend kleinen Umfeldern gleichzeitig beliebig klein relativ zu $`m`$ gemacht werden. Die Endstücke fallen bei der Mittelung über viele Schwellen weg. Ein vollständiger Übergang gibt die Zeit $`Dm+o(m)`$ und den Zuwachs $`P`$ des aktiven Platzes. Wegen $`U/m=X+o(1)`$ und $`\log X(u)=\log U-\frac12\log n+O(1/m)`$ ergibt sich (10) durch Division der gesamten Zuwächse, mit den Zeitanteilen als Gewichten. Für die Endpunkte benutzt man den Fehler $`O(1/m)`$ nur einmal.

Zwei grobe Konsequenzen werden wichtig. Wenn $`\beta<u=X-Y`$ gilt, ist $`P_*=1,Q=0`$, also $`v=1/2`$. Falls $`\beta>u`$, erfordert (9) dagegen $`Q\ge1`$. Dann gilt $`v\ge3/2`$. Für $`u<0`$ gilt zusätzlich

```math
 v\ge \frac{R(u)}{2|u|}.
 \tag{11}
```

Dazu ist $`Q\ge P`$, weil $`P Y-Q X<X`$ und $`Y>X`$. Also $`D\le P(Y-X)`$, woraus (11) folgt.

### 2.3. Schnelle Bewegung bei $`\beta\ge X`$

Hier ist in einem genügend kleinen Umfeld $`U`$ nicht fallend und $`V`$ nicht steigend. Für die erste Aussage gilt vor dem aktiven Besuch

```math
 UV\le L_{i-6}+U,\qquad
 M_i-UV\ge (\beta-X)m+o(m)>-V .
```

Die zweite Aussage wurde schon nach (7) bewiesen. Ist $`\beta>X`$ strikt, so wachsen $`U`$ und $`-V`$ bei jedem Besuch des Paares um mindestens eins.

Auch im Grenzfall $`\beta=X`$ kann in einer Grenzkurve bei endlicher Änderung der normierten Größen pro Kurvenparameter an einer solchen Stelle die logarithmische Zeit keine positive Ableitung haben. Denn nach jedem Partnerbesuch ist das Produkt $`U'V'\le L_i+U'\le M_i+o(m)`$. Bis zum nächsten Wechsel eines der zwei Werte können nach (7) nur $`o(m)`$ Stellen vergehen. Auf einem Abschnitt der Länge $`T`$ gilt also

```math
 T\le o(m)\,(1+\Delta U-\Delta V).
```

Hier wird die Konstante vor $`m`$ im schrumpfenden Umfeld beliebig klein. Nach Division durch $`m^2`$ ergibt das die Behauptung, weil $`U/m,V/m`$ nach (3) lokal Lipschitzfunktionen der Kurvengrößen und der logarithmischen Zeit sind, bis auf verschwindende Fehler.

Für die Vergleichsrechnung benötigen wir Schranken für die Zuwächse je Sechserperiode. Schreibe

```math
 d=U'-U,\qquad e=V-V'.
```

Dann ist $`0<U'V-M_i\le V`$, ferner $`0<U'V'-L_i\le U'`$. Zusammen mit den entsprechenden Informationen der vorherigen Periode gibt dies

```math
 \beta-X-o(1)\le dY\le\beta+Y+o(1),\qquad
 \beta-X-o(1)\le eX\le\beta+Y+o(1).
 \tag{12}
```

Bei $`\beta>X`$ benutzt man außerdem $`d,e\ge1`$. Bei $`\beta=X`$ sind beide nichtnegativ. Über viele Perioden mit $`T=o(N)`$ stimmen die Mittel von $`dY`$ und $`eX`$ bis auf einen verschwindenden Fehler überein, sofern die Anzahl der Perioden groß ist und das Umfeld schrumpft. Dazu summiert man die Produktänderungen

```math
 U'V'-UV=dV-eU'.
```

Das Produkt ändert sich insgesamt um $`T+O(m)`$. Nach Division durch $`m`$ und die Anzahl der Perioden verschwindet dieser Beitrag.

Somit darf man für die gemeinsame mittlere Rate $`W`$ die Einschränkungen aus (12) für beide ganzzahligen Schritte gleichzeitig verwenden. Ein ganzzahliger Rand muss bei einem Grenzübergang zugelassen werden. Beispielsweise sind für eine strikte untere Schranke $`a>X_{\max}`$ für $`\beta`$ die schwächeren, geschlossenen Schranken

```math
 d\ge\left\lceil\frac{a-X_{\max}}{Y_{\max}}\right\rceil,\qquad
 e\ge\left\lceil\frac a{X_{\max}}\right\rceil-1
```

zulässig. Entsprechend darf man die oberen Schranken $`\lfloor b/Y_{\min}\rfloor+1`$ bzw. $`\lfloor(b+Y_{\max})/X_{\min}\rfloor`$ für $`\beta\le b`$ verwenden, soweit die Nenner positiv sind.

## 3. Grenzkurven zwischen zwei Kontakten

Wir machen präzise, wie die lokalen Raten benutzt werden. Alle folgenden Grenzübergänge lassen Teilfolgen zu.

### 3.1. Abschnitte mit strikter Ordnung

Auf einem zusammenhängenden Abschnitt mit $`x-y,y-z\ge\varepsilon>0`$ verwende für die drei gerichteten Differenzen die genauen Vergleichswerte aus (8),

```math
 \widetilde u=\frac{\sqrt n}{V}-\frac V{\sqrt n}.
```

Sie weichen von $`x,-y,z`$ jeweils nur um $`O(1/\sqrt n)`$ ab. Die drei Vergleichswerte sind monoton wachsend, und ihre Summe wächst mindestens um den Zuwachs von $`\log n`$. Dies folgt aus (8) ohne Fehler für die Vergleichswerte und aus der Ableitung $`R(u)\ge2`$ nach $`\log X(u)`$. Als Parameter nehmen wir die Summe der drei Vergleichswerte und interpolieren linear. Die drei Koordinaten und die logarithmische Zeit relativ zum Ausgangspunkt sind dann gleichmäßig Lipschitz mit Konstante eins. Die Parameterintervalle haben beschränkte Länge, da alle normierten Größen beschränkt sind. Wir erhalten durch Teilfolgenwahl eine Grenzkurve mit Parameter

```math
 s=x-y+z,\qquad dx/ds\ge0,\quad -dy/ds\ge0,\quad dz/ds\ge0 .
```

Ihre drei gerichteten Ableitungen summieren sich fast überall zu eins. Dies gilt ebenso bei der Erschöpfung der strikten Ordnung durch $`\varepsilon\downarrow0`$ im Inneren der Ordnung.

An fast jeder Stelle existieren die Ableitungen aller Koordinaten und der logarithmischen Zeit $`\ell=\log n-\log N`$. Wir schreiben

```math
 (p_x,p_y,p_z)=(x',-y',z').
```

Die folgenden zwei Möglichkeiten reichen zur Beschreibung der Geschwindigkeitsverhältnisse aus.

1. Bei $`\ell'>0`$ gilt an allen drei Plätzen $`\beta<X`$. Für die gerichtete Differenz $`u`$ des jeweiligen Platzes gilt $`p=R(u)v\ell'`$ mit den in (9) und (10) beschriebenen Raten.
2. Bei $`\ell'=0`$ sind die Geschwindigkeiten aller Stellen mit $`\beta<X`$ null. Die übrigen Geschwindigkeiten sind bis auf einen gemeinsamen nichtnegativen Faktor von der Form $`p=R(u)W`$ mit den Schranken aus Abschnitt 2.3. Bei ausschließlichen Gleichheitsfällen $`\beta=X`$ kann man beliebige nichtnegative Verhältnisse zulassen.

Zur Rechtfertigung betrachten wir Differenzenquotienten an einer Stelle der Grenzkurve. Wir wählen zuerst ein kleines Parameterintervall und lassen die Indizes in den darstellenden diskreten Kurven gegen unendlich gehen. Anschließend verkürzen wir das Parameterintervall. Die beiden Grenzübergänge können durch diagonale Auswahl ausgeführt werden, sodass die Fehler der diskreten Endwerte klein gegenüber der Parameterlänge sind und $`1/m`$ ebenfalls klein gegenüber dieser Länge ist. Dann gelten (7) und die lokalen Schranken mit beliebig kleinen relativen Fehlern. Ist $`\ell'>0`$, übersteigt die physische Zeit jede feste Zahl mal $`m`$. Somit gilt die Mittelung aus Abschnitt 2.2. Bei $`\ell'=0`$ und $`\beta<X`$ liefert Abschnitt 2.1 wegen der beschränkten Änderung je $`em`$ Stellen die Geschwindigkeit null. Die Irrationalitätsvoraussetzung dieser Argumente ist unschädlich. An fast allen Parameterstellen, wo eine Koordinate einen vorgegebenen Wert annimmt, hat sie Ableitung null. Die Ausnahmewerte $`X^2\in\mathbb Q`$ sind abzählbar. Die Ratengesetze gelten also nur für fast jeden Parameter der Grenzkurve, und mehr wird nicht benutzt. An den Ausnahmewerten selbst können sie versagen. Ist $`X^2=q/p`$ gekürzt, so sind alle Zahlen $`PY-QX`$ ganze Vielfache von $`X/q`$, und für $`\beta>X(1-1/q)`$ hat (9) keine Lösung. Bei $`\ell'>0`$ sind alle drei gerichteten Ableitungen bereits nach (8) positiv.

Ist mindestens eine Ungleichung $`\beta>X`$ strikt, so sind an diesem Platz beide Schritte je Besuch mindestens eins. Damit ist die Anzahl der Perioden geteilt durch $`m`$ und die Parameterlänge beschränkt. Wegen der Summe eins der Geschwindigkeiten und der globalen Schrittbeschränkung (2) kann sie nicht gegen null gehen. Nach weiterer Teilfolgenwahl gibt ihr Grenzwert den gemeinsamen Faktor aus Möglichkeit 2. Der Übergang vom Mittel von $`dY`$ zur Geschwindigkeit der Differenz folgt wieder aus $`d u=R(u)\,d\log X`$ und $`Y=1/X`$. Gibt es nur Gleichheitsfälle, so umfasst das in der Rechnung benutzte Intervall für jeden solchen Platz null und eine positive obere Grenze. Nach gemeinsamer Skalierung lässt dies alle erwähnten Verhältnisse zu.

### 3.2. Weshalb nichttriviale Übergänge genau an den angegebenen Kontakten enden

Wir geben die Einzelheiten für die Ränder an, da die Ordnung im endlichen Zustand dicht an einem Kontakt kurzfristig mehrfach wechseln kann.

In der Nähe eines Grenzkontakts $`x=y>z`$ bleiben die Richtungen von $`x,-y`$ strikt positiv, unabhängig vom Vorzeichen von $`x-y`$. Ihre Vergleichswerte steigen dort nach Abschnitt 3.1. Der Unterschied $`x-y`$ durchläuft deshalb die Schicht $`|x-y|\le\varepsilon`$ nur von der negativen zur positiven Seite, bis auf Fehler $`O(1/\sqrt n)`$. Solange er darin bleibt, sind die Änderungen von $`x,y,\log n`$ höchstens $`O(\varepsilon)+o(1)`$. Auch $`z`$ kann in einer solchen Schicht keine feste Strecke zurücklegen, wenn $`\varepsilon\to0`$. Dies folgt aus der zweiseitigen Schranke am Ende von Abschnitt 2.1 für seine gegen null gehende Richtungsgröße. Diese Argumentation darf bis zum ersten Austritt aus einer festen kleinen Umgebung des Kontakts verwendet werden. Ein solcher Austritt innerhalb der schrumpfenden Schicht ist damit ausgeschlossen. Entsprechend durchläuft man an $`x>y=z`$ die Schicht um $`y=z`$ in Richtung der abnehmenden Differenz $`y-z`$.

Betrachte nun eine Folge später Stellen mit einer strikt geordneten Grenzlage. Für jedes kleine feste $`\varepsilon>0`$ endet das nach beiden Seiten maximal fortgesetzte zusammenhängende Stück mit $`x-y,y-z\ge\varepsilon`$ rückwärts an $`x-y=\varepsilon`$, vorwärts an $`y-z=\varepsilon`$, bis auf verschwindende Rundungsfehler. Die Enden werden erreicht, weil die logarithmische Zeit im Stück beschränkt ist und die beiden Differenzen nach (8) in entgegengesetzte Richtungen laufen. Die jeweils andere Differenz ist an diesen Enden von null getrennt. Durch Erschöpfung mit $`\varepsilon\downarrow0`$ und die gerade bewiesene Randaussage erhält man die Kontakte an beiden Enden. Im Grenzübergang sind Anfang und Ende

```math
 (x,y,z)=(a,a,b),\quad a>b,\qquad
 (x,y,z)=(c,d,d),\quad c>d. \tag{13}
```

Der mittlere Teil der Grenzkurve liegt im strikten Bereich. Ein zusätzliches Stück in einer der einfachen Gleichheitsebenen hätte in der Kontaktbetrachtung verschwindende Änderung aller Größen und somit keine Länge im gewählten Parameter.

Dasselbe Verfahren ist von einer Folge später einfacher Kontakte aus vorwärts oder rückwärts anwendbar. Bis zur jeweils angrenzenden strikten Ordnung bleiben alle wiederholten Kontakte in einer schrumpfenden Schicht bei demselben Grenzkontakt. Man kann den letzten solchen Kontakt vor dem ausgehenden Abschnitt bzw. den ersten nach dem eingehenden Abschnitt wählen. Um dabei ein Stück mit strikter Grenzordnung zu erhalten, verlässt man eine hinreichend kleine feste Schicht auf der vorgeschriebenen Seite. Dass dies noch bei einer von null getrennten anderen Differenz geschieht, folgt durch den eben benutzten Widerspruch mit schrumpfender Schicht.

Wir halten drei Konsequenzen fest.

* Jede Folge von Stellen mit von null getrennter Spannweite führt nach Teilfolgenwahl zu späten Kontakten mit von null getrennter Spannweite.
* Jeder einfache Grenzkontakt ist, gegebenenfalls nach einer in den normierten Koordinaten verschwindenden Verschiebung unter benachbarten Kontakten, sowohl Anfang als auch Ende eines Übergangs (13).
* Zwischen Kontakten, deren Spannweiten sämtlich gegen null gehen, geht auch die größte zwischenzeitliche Spannweite gegen null. Andernfalls läge im Inneren ein einfacher Grenzkontakt oder eine strikt geordnete Grenzlage. Im zweiten Fall müsste schon einer der begrenzenden Kontakte eine nichtverschwindende Spannweite haben.

Für die letzte Behauptung betrachtet man jedes offene Teilintervall ohne Kontakt zwischen den beiden gegebenen Kontakten. Die Randargumente finden die Enden genau dieses Teilintervalls, da die Erschöpfung im strikt geordneten Stück beginnt und bis zum jeweils nächsten Kontakt fortgeführt wird.

## 4. Eine streng fallende Größe an den Kontakten

Bei einem Kontakt ordnen wir die Vorzeichen so, dass die beiden gleichen Werte $`a`$ mindestens so groß sind wie der dritte $`b`$. Verwende

```math
 F(a,b)=2a^2+b^2-\frac7{10}\max(a,0)
             \min\bigl(\max(a,0),\max(-b,0)\bigr). \tag{14}
```

Bei einem Dreifachkontakt ist der Wert $`3a^2`$ unabhängig von der Wahl des Vorzeichens. Beim Übergang (13) hat die am Ende wieder nach diesem Schema geordnete Kontaktgröße den Wert $`F(-d,-c)`$.

Wir beweisen jetzt

```math
 F(-d,-c)<F(a,b). \tag{15}
```

Bei von null getrennter Anfangsspannweite gilt ein gleichmäßiger strikter Abstand. Für kleine Anfangsspannweite in der Nähe eines festen nichtverschwindenden Dreifachkontakts ist der Verlust mindestens eine positive Konstante mal $`a-b`$.

### 4.1. Nichtnegative Anfangswerte $`a\ge b\ge0`$

Hier bleiben $`x\ge y\ge z\ge0`$. Der Platz $`x`$ hat $`\beta_x=y-z<x`$ im Inneren und damit nur die langsame Rate $`1/2`$, falls die logarithmische Zeit fortschreitet. Bei stillstehender logarithmischer Zeit bewegt er sich gar nicht. Wir zeigen fast überall

```math
 p_x\le p_y/3. \tag{16}
```

Es genügt, $`\ell'>0`$ anzunehmen. Setze $`J=X(y)`$. Beim gerichteten Platz $`-y`$ ist der aktive Wert $`1/J`$ und die Richtungsgröße $`x-z`$. Aus (9) folgt

```math
 D\le 1/J-x+z\le J-x .
```

Somit gilt $`x<J`$ und nach (10), (11)

```math
 \frac{p_x}{p_y}\le
 \frac{R(x)}{R(y)}
 \min\left(\frac y{R(y)},\frac{J-x}{J+x}\right).
```

Für festes $`y`$ wächst der Ausdruck unter Verwendung des ersten Terms mit $`x`$, unter Verwendung des zweiten Terms fällt er. Letzteres sieht man aus

```math
 \frac{x}{x^2+4}<\frac{2J}{J^2-x^2},
```

denn $`J=y+1/J\le x+1`$. Die beiden Terme schneiden sich bei $`x=1/J`$. Falls $`J^2\ge2`$, liegt der Schnitt bei oder vor $`y`$, und die obere Grenze bei $`x=y`$ ist $`1/(2J^2-1)\le1/3`$. Für $`1\le t=J^2\le2`$ ergibt sich am Schnittpunkt

```math
 \frac{(t-1)\sqrt{4t+1}}{(t+1)^2}\le\frac13 .
```

Der Ausdruck wächst in diesem Bereich, wie durch Ableiten folgt. Dies beweist (16).

Schreibe $`\delta=a-d`$. Dann ist $`c-a\le\delta/3`$. Falls $`d\le c/2`$, folgt $`d\le4a/7`$ und

```math
 c^2+2d^2\le ((4a-d)/3)^2+2d^2\le (96/49)a^2<2a^2 .
```

Für die zweite Abschätzung genügt die Kontrolle der beiden Endpunkte des Intervalls $`0\le d\le4a/7`$, da der Ausdruck konvex ist.

Falls $`d>c/2`$, ist $`z-x+y`$ am Ende positiv. Wo diese Größe positiv ist, gilt $`\beta_z=x-y<z`$. Dann ist $`p_z\le p_x`$, da beide Plätze nur mit der Rate $`1/2`$ wachsen und $`R(z)\le R(x)`$. Daher ist der positive Teil von $`z-x+y`$ nicht steigend. Er war also überall positiv. Wir erhalten $`d-b\le c-a\le\delta/3`$, insbesondere $`\delta\ge3(a-b)/4`$. Damit

```math
 \begin{aligned}
 c^2+2d^2-2a^2-b^2
 &=(c^2-a^2)+(d^2-b^2)-(a^2-d^2)\\
 &\le \tfrac23(a+d)\delta+\delta^2/9-(a+d)\delta\\
 &\le-\tfrac29(a+d)\delta<0.
 \end{aligned}
```

Dies beweist die behaupteten Schranken in beiden Fällen.

### 4.2. Negative Anfangswerte mit kleiner relativer Spannweite

Seien $`a=-p,\ b=-p-g,\ p>0,\ 0<g\le p/4`$. Dann sind $`y,z\le-p`$ und $`0\le y-z\le g`$. Schreibe $`d=-q`$ mit $`p\le q\le p+g`$.

Ist $`c<-g`$, so bleibt stets $`x<-g`$ und damit $`\beta_y=x-z<-y`$. Der gerichtete Platz $`-y`$ hat nur die Rate $`1/2`$, der Platz $`z`$ als negativer gerichteter Wert bei fortschreitender logarithmischer Zeit mindestens die Rate $`3/2`$. Da $`R(y)\le R(z)`$, folgt

```math
 q-p\le(p+g-q)/3,\qquad q\le p+g/4 .
```

Hier ist $`|c|\le p`$, also

```math
 F(-d,-c)\le2(p+g/4)^2+p^2\le F(a,b)-p g .
```

Ist $`c\ge-g`$, so gilt $`|c|\le4g/3`$. Dazu muss man nur den Teil mit $`x>g`$ behandeln. Dort ist $`\beta_x\le g<x`$ und somit $`p_x\le p_z/3`$, solange $`x\le p`$. Der Platz $`z`$ kann insgesamt um höchstens $`g`$ wachsen. Daher erreicht $`x`$ von $`g`$ aus höchstens $`4g/3<p`$. Folglich

```math
 F(a,b)-F(-d,-c)\ge 2p^2+(p+g)^2-2(p+g)^2-16g^2/9
 =p^2-2pg-25g^2/9\ge p^2/4.
```

Damit gilt (15) auch hier mit den geforderten Abständen.

## 5. Alle übrigen Anfangskontakte durch endliche Intervalle

Setze $`g_0=a-b>0`$. In den noch offenen Fällen gilt

```math
 -4\le\alpha=a/g_0\le1,\qquad b/g_0=\alpha-1.
```

Wäre $`g_0\le1/256`$, dann wären alle drei Beträge höchstens $`5/256`$. Das widerspricht (4), da $`R(u)-2\le u^2/4`$. Der gesamte verbleibende Parameterraum wird somit von

```math
 \alpha\in[-4,1],\qquad \rho\in[1/256,2]
```

erfasst. Für $`g_0\le1`$ setze $`\rho=g_0`$, für $`g_0\ge1`$ setze $`\rho=2-1/g_0`$. Die obere Grenze 2 wird zur Einschließung mitgenommen.

### 5.1. Maßstäbe und Richtungsschranken

Für die Ortskoordinaten dividieren wir $`x,y,z`$ durch $`g_0`$. In diesen Koordinaten beginnt die Kurve bei $`(\alpha,\alpha,\alpha-1)`$, und $`g=y-z`$ fällt von eins auf null. Für die Geschwindigkeitsvergleiche teilen wir die in den Abschnitten 2 und 3 unskalierten Größen $`X,Y,R,\beta`$ durch $`T=\max(1,g_0)`$. Die Verhältnisse der drei Geschwindigkeiten bleiben dabei dieselben. Tatsächlich werden bei den langsamen Raten alle drei Werte $`R v`$ durch $`T`$ geteilt, bei den schnellen Raten alle drei Werte $`R W`$ durch $`T^2`$.

Für eine gerichtete Ortskoordinate $`w`$ und die entsprechende Nachbardifferenz $`k`$ im neuen Ortsmaßstab setze

```math
 h_0=\min(\rho,1),\qquad t=\min(1,2-\rho),\qquad
 u=h_0 w,\quad \beta=h_0 k .
```

Im Maßstab der Geschwindigkeitsrechnung sind

```math
 R=\sqrt{u^2+4t^2},\qquad X=(R+u)/2,\qquad Y=(R-u)/2 .
```

Die Funktion „data“ in [test372983Crossings.c](../../tests/convergence/test372983Crossings.c) schließt diese Größen durch Auswertung ihrer monotonen Grenzen ein. In den folgenden Vergleichen sind jeweils alle möglichen Werte innerhalb der Intervalle gemeint.

* „fast“ benutzt (12) und die ganzzahligen Schranken dort. Bei $`\beta_{\max}<X_{\min}`$ ist die schnelle Rate null. Solange $`\beta_{\min}\le X_{\max}`$ wird als untere Grenze null zugelassen. Bei strikter Überschreitung gilt zusätzlich $`W\ge \max(X,Y)`$.
* „slow“ berechnet die Intervalle aus (9) und (10). Bei $`\beta_{\max}<u_{\min}`$ genügt $`v=1/2`$. Sonst durchläuft die Rechnung $`P=1,\ldots,16`$ und alle möglicherweise zulässigen $`Q`$. Die Schranken für $`Q`$ folgen aus

```math
 (P Y_{\min}+\beta_{\min}-X_{\max})/X_{\max}
 \le Q\le P Y_{\max}/X_{\min}.
```

  Der Code schneidet die Intervallschranken aus den drei gleichen Darstellungen

```math
 D=P Y-Q X=(P-Q)X-Pu=(P-Q)Y-Qu .
```

  Ergibt ein $`Q`$ im ganzen Intervall $`0<D<X-\beta`$, so brauchen spätere $`P`$ wegen Abschnitt 2.2 nicht mehr betrachtet zu werden. Andernfalls bleiben beide Randfälle an jeder Vergleichsstelle zugelassen. Bei Erreichen der Suchgrenze oder einem zu breiten Bereich von $`Q`$ wird für alle nicht untersuchten $`P`$ ab dem ersten ausgelassenen Wert $`p`$ nach unten

```math
 v\ge\max\{1/2,\ pY_{\min}/(X_{\max}-\beta_{\min})-1/2\}
```

  benutzt und nach oben jede Rate zugelassen. Bei $`\beta_{\min}>u_{\max}`$ darf man zusätzlich die Untergrenze $`3/2`$ anwenden. Somit stellt die endliche Suchtiefe keine Einschränkung der möglichen Rückkehrzeiten dar.
* „possible“ lässt die langsamen Raten zu, solange keine der drei Richtungen zwingend $`\beta>X`$ erfüllt. Die schnellen Raten werden zugelassen, sobald wenigstens eine der drei Richtungen $`\beta\ge X`$ erfüllen könnte. Sind beide Fälle denkbar, enthält die endgültige Grenze beide.

### 5.2. Fortsetzung der Intervalle bis $`g=0`$

Die Rechnung hält am Anfang eines Schritts die Einschließungen $`L\le x\le H,\ A\le y\le B`$ bei $`g=y-z`$. Sie verringert $`g`$ um eine feste Schrittweite $`h`$ und aktualisiert beide Intervalle. Die Zeichen der Geschwindigkeiten ergeben während des Schritts

```math
 A-h\le y\le B,\qquad A-g\le z\le B-g+h .
```

Denn $`x,z`$ wachsen und $`y`$ fällt, wobei stets auch Gleichheit erlaubt ist. Für $`g`$ gilt $`-g'=p_y+p_z`$. Die zwei gesuchten lokalen Verhältnisse sind

```math
 \frac{p_x}{p_y+p_z},\qquad \frac{p_y}{p_y+p_z}. \tag{16a}
```

Die Funktion `ratio` bildet aus den Intervallen der Geschwindigkeiten sichere untere oder obere Grenzen. Beim zweiten Verhältnis setzt sie für eine obere Grenze $`p_y`$ so groß und $`p_z`$ so klein wie erlaubt ein und umgekehrt. Bei der Möglichkeit von $`p_y+p_z=0,\ p_x>0`$ wird für das erste Verhältnis die obere Grenze unendlich zugelassen. Für das zweite Verhältnis darf man Stellen mit $`p_y+p_z=0`$ außer Betracht lassen, da dann sowohl $`g`$ als auch $`y`$ dort Ableitung null haben.

Die Funktion „parent_x“ berechnet die obere Grenze des neuen $`x`$, indem sie ab $`H`$ senkrechte Streifen von Breite $`h`$ durchläuft. Gilt im Streifen $`p_x\le V(p_y+p_z)`$, so erfordert eine Durchquerung einen Rückgang von $`g`$ um mindestens $`h/V`$. Dies folgt durch Integration der Ableitungsungleichung. Eine unendliche obere Grenze setzt diesen Mindestverbrauch auf null. Der Code zieht den Mindestverbrauch vom noch verfügbaren Rückgang von $`g`$ ab und benutzt im letzten Streifen die entsprechende Schranke für die restliche Strecke. Die untere Grenze ab $`L`$ benutzt die umgekehrte Ungleichung. Wenn $`p_x\ge v(p_y+p_z)`$, ist spätestens nach einem Rückgang von $`h/v`$ der nächste Streifen erreicht. Bei $`v=0`$ bleibt die bisherige Untergrenze bestehen. Die Streifen müssen nicht alle durchlaufen werden. Bleibt am Ende der eingebauten Rechengrenze eine Unsicherheit bei der Obergrenze, so scheitert die Zertifizierung dieses Rechtecks.

Die Funktion „parent_y“ berechnet die neue untere Grenze ab $`A`$. Nur der Teil eines Wegs mit $`y\le A`$ ist dafür von Bedeutung. Dort ist $`A-h\le y\le A`$ und $`A-g\le z\le A-g+h`$. Multipliziert man die obere Grenze für das zweite Verhältnis aus (16a) mit $`h`$, erhält man den größten abzuziehenden Betrag. Für die neue obere Grenze ab $`B`$ genügt die Betrachtung von Wegen, die am Schluss noch $`y\ge B-h`$ haben. Ein solcher Weg bleibt im ganzen Schritt in $`B-h\le y\le B`$ und $`B-g-h\le z\le B-g+h`$. Daher darf man die untere Grenze des zweiten Verhältnisses mal $`h`$ von $`B`$ abziehen. In beiden Richtungen werden die zuvor berechneten äußeren Schranken für $`x`$ benutzt.

Diese Herleitung ist auch auf Kurven mit Teilstücken konstanten $`g`$ anwendbar. Sie benötigt keine Umkehrfunktion für $`g`$. Die Rechnung benutzt ausschließlich integrierte Ungleichungen für die Lipschitzkurven aus Abschnitt 3.

### 5.3. Vergleich der Kontaktgrößen und vollständige Fallabdeckung

Am Anfang benötigt man eine untere Grenze von $`F(\alpha,\alpha-1)`$ auf einem Intervall für $`\alpha`$. Diese Funktion fällt bis $`10/23`$ und steigt danach. Ihr kleinster Wert ist $`13/23`$. Das folgt abschnittsweise aus (14).

Am Ende ist eine obere Grenze von $`F(-y,-x)`$ auf einem Rechteck nötig. Es genügt, die vier Ecken zu prüfen. Für festes $`x`$ fällt der Ausdruck als Funktion von $`y`$ bis null und wächst danach. Für festes $`y`$ ist die Funktion in $`x`$ auf der negativen Halbachse fallend und auf der positiven Halbachse konvex. Der mögliche Knick bei null ist kein zusätzliches Maximum, da die Funktion von links fällt. Dies erklärt die Funktionen `minimum` und `maximum`.

Die Rechnung verwendet ganzzahlige Ortskoordinaten mit Nenner $`S=2^{23}`$. Untere Grenzen werden nach unten, obere nach oben gerundet. Die gemeinsame Energieeinheit ist $`1/(10S^2)`$. Die einzige Gleitkommaoperation liefert einen Startwert für die ganzzahlige Quadratwurzel. Beide Seiten der gesuchten Wurzelgrenze werden danach ganzzahlig kontrolliert. Zu große Raten werden nach unten auf 2048 begrenzt und nach oben als unendlich behandelt. Eingrenzungen der Suche nach Rückkehrzeiten vergrößern die zulässigen Intervalle nur.

Die Startrechtecke haben Seitenlänge $`1/8`$, am unteren Rand von $`\rho`$ bis zur Grenze $`1/256`$ verkürzt. Jedes nicht bereits zertifizierte Rechteck wird in vier gleiche Teilrechtecke zerlegt. Alle benutzten Teilungspunkte sind mit dem angegebenen Nenner exakt darstellbar. Auf Stufe $`j`$ werden $`32\cdot 2^{\max(0,j-2)}`$ gleich lange Schritte für $`g`$ benutzt. Ein Rechteck gilt erst als geprüft, wenn die obere Energiegrenze am Ende strikt unter der unteren Grenze am Anfang liegt.

Die vollständige Rechnung endet auf Stufe sieben. Die kleinste nachgewiesene Differenz der Energiegrenzen beträgt $`6145492014/(10S^2)`$ in den durch $`g_0`$ geteilten Koordinaten. Im ursprünglichen Maßstab ist dieser Wert mit $`g_0^2`$ zu multiplizieren. Er misst nur die Reserve eines einzelnen Rechtecks, denn die Zerlegung hört beim ersten Erfolg auf. In direkten Rechnungen mit der ursprünglichen Rekursion lag das größte Verhältnis der Energien am Ende und am Anfang bei etwa $`0{,}954`$. Damit gilt (15) gleichmäßig auf dem gesamten hier betrachteten Bereich. Zusammen mit Abschnitt 4 sind die behaupteten Verlustschranken in allen Fällen bewiesen.

## 6. Die Umgebung eines Dreifachkontakts

Es bleibt auszuschließen, dass sich bei beliebig vielen sehr kleinen Übergängen ein Zuwachs ansammelt. Hier verwenden wir gezielt die lokalen Aussagen aus [Rotation.de.md](Rotation.de.md). Die in jener Datei betrachtete Konvergenz auf unendlichen Restklassen wird dafür nicht vorausgesetzt.

Sei $`u_A=u_B=u_C=u_0\ne0`$ eine feste Grenzlage. Nach eventueller Vertauschung der Paritäten seien die drei kleinen normierten Werte dort $`\gamma<1`$, die drei großen $`1/\gamma`$. Setze $`\lambda=1/\gamma^2`$. Die Wahl, welche Parität klein ist, ist in einer genügend kleinen Umgebung fest.

In einer solchen Umgebung gibt es eine positive, stetige Vergleichsgröße $`J`$, deren Wert auf der Diagonalen $`u_A=u_B=u_C=u`$ gleich $`3u^2`$ ist. Sie erfüllt für beliebige späte Abschnitte $`[n_1,n_2]`$, die vollständig in der Umgebung liegen,

```math
 J(n_2)\le J(n_1)+o(1). \tag{17}
```

Außerdem kann kein beliebig später Abschnitt mit einem festen, hinreichend großen Verhältnis $`n_2/n_1>1`$ ganz in dieser Umgebung bleiben. Der Fehler in (17) geht gleichmäßig mit dem Anfangsindex gegen null.

### 6.1. Der Fall $`1<\lambda<2`$

Verwende

```math
 J=\frac13\left(\sum_i u_i\right)^2.
```

Nach den Abschnitten 2 bis 5 von [Rotation.de.md](Rotation.de.md) können wir die Differenz der Summe der drei großen und der drei kleinen **unnormierten** Werte bei einem kleinen Anstieg um zwei vermindern und bei einem großen Anstieg um eins erhöhen. Dazu wird der nach einem kleinen Anstieg fällige Abfall des Partners vorgezogen. Dies verändert die tatsächliche Summe nur um $`O(1)`$. Die dortige erste endliche Fallprüfung zerlegt die Ereignisse in Gruppen von höchstens 51 Ereignissen mit nichtpositiver Änderung dieser Differenz. Bei höchstens zwei großen Anstiegen vor dem nächsten kleinen genügt die Gruppe bis einschließlich dieses kleinen Anstiegs. Bei drei großen Anstiegen zu Beginn greift die Fallprüfung. Eine unvollständige letzte Gruppe kostet höchstens einen festen Betrag.

Für die hier benötigte lokale Fassung erklären wir den Umgang mit den Rändern. Nach der Produktschranke (3) in [Rotation.de.md](Rotation.de.md) hat jedes Paar in Abständen von höchstens einem festen Vielfachen von $`\sqrt n`$ ein Ereignis. Ein Ereignis desselben Paares ist nach einem großen Anstieg mindestens $`(\gamma-o(1))\sqrt n`$, nach einem kleinen mindestens $`(\gamma(\lambda-1)-o(1))\sqrt n`$ Stellen entfernt, wenn die normierten Werte gegen die festgelegte Lage streben. Somit kann man am Rand jeweils eine feste Zahl solcher Längen ausnehmen und bezahlt dafür nur $`O(1)`$ Ereignisse. Wären die benötigten Aussagen in keiner festen Umgebung für alle genügend großen Indizes richtig, gäbe es Gegenbeispiele in schrumpfenden Umgebungen. Die dortigen endlichen Fenster erfüllten dann alle Grenzvoraussetzungen der ersten Fallprüfung mit dem festen $`\lambda`$. Genau die dort ausgeschlossenen Pfade wären möglich. Das ist ein Widerspruch. Bei kurzen Abschnitten genügt die Schranke für die Zahl der Ereignisse allein.

Zwei Punkte werden dabei benutzt. In einem Fenster der Länge $`O(\sqrt n)`$ gibt es nur beschränkt viele Ereignisse, und jedes ändert einen Wert um einen beschränkten Betrag. Die normierte Lage ändert sich auf dem Fenster deshalb nur um $`o(1)`$ und darf als fest behandelt werden. Gezählt wird außerdem mit vorgemerkten Werten, die einen fälligen Abfall schon enthalten. Sie weichen von den tatsächlichen Werten nur um $`O(1)`$ ab. Beides gilt ebenso in Abschnitt 6.2.

Daher gilt für die unnormierte Differenz $`G`$ durchgehend $`G(n_2)\le G(n_1)+O(1)`$. Nach Division durch $`\sqrt{n_2}`$ ergibt sich sogar

```math
 \sqrt{J(n_2)}\le\sqrt{J(n_1)}\,\sqrt{n_1/n_2}+o(1).
```

Da die Vergleichsgröße in der Umgebung positiv und von null getrennt ist, folgt auch die behauptete Beschränkung der Verweildauer.

### 6.2. Der Fall $`\lambda\ge2`$

Für die drei gerichteten Differenzen mit gemeinsamem Vorzeichen sei

```math
 L=\tfrac13\sum_i X(-|u_i|),\qquad J=3(1/L-L)^2 .
```

Die Zahl $`L`$ ist nach (3) bis auf einen Fehler $`O(1/\sqrt n)`$ der Mittelwert der drei kleinen Werte, normiert mit $`\sqrt n`$. In einer hinreichend kleinen Umgebung steigen die kleinen unnormierten Werte nur um null oder eins. Nach der zweiten Fallprüfung und dem anschließenden Fall $`\lambda>2`$ in [Rotation.de.md](Rotation.de.md) erhält man auf jedem solchen Abschnitt für die Anzahl $`q`$ kleiner Anstiege

```math
 n_2-n_1\le 1{,}27\gamma\sqrt{n_2}\,q+O(\sqrt{n_2}). \tag{18}
```

Wir erläutern die gleichmäßige lokale Anwendung. Bei $`\lambda>2`$ ist bereits der Abstand zweier kleiner Anstiege höchstens $`(1{,}1+o(1))\gamma\sqrt n`$, wie dort durch Betrachtung eines unveränderten kleinen Tripels bewiesen. Dieser Ausschluss langer Lücken gilt ebenso an den Rändern, indem man nur das unveränderte Teilintervall verwendet. Bei $`\lambda=2`$ liefert eine Lücke länger als $`1{,}1\gamma\sqrt n`$ nach Beginn mit einem großen Anstieg eine Gruppe von höchstens 44 kleinen Anstiegen mit Gesamtlänge höchstens $`(1{,}25+o(1))\gamma\sqrt n`$ je kleinem Anstieg, einschließlich der Wartezeit bis zum ersten großen Anstieg. Die dortige Rechnung benutzt nur beschränkte Fenster von Ereignissen. Die Dauer eines solchen Fensters ist $`O(\sqrt n)`$, weil ein unverändertes Paar nach der Produktabschätzung nicht länger als ein festes Vielfaches von $`\sqrt n`$ stillstehen kann. Daher kosten die unvollständigen Randgruppen in (18) nur $`O(\sqrt{n_2})`$. Durch dieselbe Teilfolgenwahl wie in Abschnitt 6.1 gelten diese Aussagen mit der angegebenen Reserve bis 1,27 gleichmäßig in einer hinreichend kleinen festen Umgebung, auch wenn am Grenzwert $`\lambda=2`$ die einzelnen Quotienten auf beiden Seiten dieser Grenze liegen.

Schreibe $`r=\sqrt{n_1/n_2}`$. Die Summe der drei kleinen Werte wächst um $`q+O(1)`$. Daher folgt aus (18)

```math
 L(n_2)-L(n_1)\ \ge\
 (1-r)\left(\frac{1+r}{3\cdot1{,}27\gamma}-L(n_1)\right)-O(1/\sqrt{n_2}). \tag{19}
```

Für $`r=1,\ L(n_1)=\gamma`$ ist die Klammer strikt positiv, da $`3\cdot1{,}27\gamma^2\le1{,}905<2`$. Wähle $`r_0<1`$ genügend nahe bei eins und die Umgebung so klein, dass die Klammer für $`r\in[r_0,1]`$ nach unten durch eine feste positive Zahl getrennt ist. Verkleinere die Umgebung nochmals so, dass bei $`r=r_0`$ der erzwungene Zuwachs größer als die gesamte Schwankungsbreite von $`L`$ darin wäre. Folglich kann kein später Abschnitt mit $`r\le r_0`$ ganz darin liegen, denn sonst könnte man ihn bei $`r=r_0+o(1)`$ abschneiden. Für die verbleibenden Abschnitte folgt $`L(n_2)\ge L(n_1)-o(1)`$. Wegen $`L<1`$ ergibt das (17).

### 6.3. Vergleich mit der Kontaktgröße

An einem Kontakt in der betrachteten Umgebung haben die drei Differenzen dasselbe Vorzeichen. Dort ist

```math
 F=2a^2+b^2=\sum_i u_i^2 .
```

In beiden Fällen der Definition von $`J`$ gilt

```math
 |F-J|\le C\,(\text{Spannweite})^2 \tag{20}
```

mit einer festen Konstante in der Umgebung. Im ersten Fall ist die Differenz die Summe der Quadrate der Abweichungen vom Mittelwert. Im zweiten Fall verwendet man die Taylorformel für die glatte Funktion $`u\mapsto X(-|u|)`$ auf dem betrachteten Intervall ohne null. Die linearen Abweichungen vom Mittelwert heben sich in der Summe auf, und die anschließende Funktion von $`L`$ besitzt dort beschränkte Ableitung. Damit folgt wiederum (20).

## 7. Abschluss des Widerspruchs

Wenn die Spannweite der drei Größen im ganzen weiteren Verlauf gegen null ginge, hätten die drei schließlich dasselbe Vorzeichen, nach (4) von null getrennt. Wähle eine Teilfolge, auf der $`\sum_i u_i^2`$ ihren oberen Grenzwert erreicht. Nach weiterer Auswahl konvergiert das Tripel auf dieser Teilfolge zu $`(u_0,u_0,u_0)`$, $`u_0\ne0`$. Verwende die Umgebung aus Abschnitt 6. Vor dem jeweils gewählten Zeitpunkt muss es einen letzten Eintritt in diese Umgebung geben, weil die Verweildauer beschränkt ist. Die Eintrittsindizes gehen ebenfalls gegen unendlich. Auf dem Rand liegt die gemeinsame absolute Größe der drei Werte dann im Grenzübergang strikt unter $`|u_0|`$. Die Alternative eines größeren Betrags ist wegen der Wahl des oberen Grenzwerts ausgeschlossen. Hier und unten kann man die Umgebung als offenen Würfel um die Grenzlage wählen. Die Randwerte von $`J`$ liegen folglich um einen festen Betrag unter $`3u_0^2`$. Dies widerspricht (17).

Somit gibt es beliebig späte Zustände mit einer von null getrennten Spannweite. Nach Abschnitt 3.2 gibt es dann beliebig späte Kontakte mit einer von null getrennten Spannweite. Sei $`M`$ der obere Grenzwert von $`F`$ auf allen Kontakten. Wähle Kontaktzeiten $`t_j\to\infty`$ mit $`F(t_j)\to M`$ und konvergentem Tripel. Wegen (4) und der positiven Definitheit von (14) ist $`M>0`$.

Wäre der Grenzkontakt einfach, also die Spannweite positiv, so gäbe es nach Abschnitt 3.2 einen eingehenden Übergang mit diesem Endkontakt. Wegen (15) hätte der vorangehende Kontakt im Grenzübergang eine strikt größere Energie als $`M`$. Folglich ist der Grenzkontakt dreifach. Wir schreiben ihn $`(u_0,u_0,u_0)`$ und haben $`M=3u_0^2`$.

Wähle die Umgebung dieses Punktes nach Abschnitt 6. Für eine kleine feste Zahl $`\delta>0`$ sei $`s_j`$ der letzte Kontakt vor $`t_j`$ mit Spannweite mindestens $`\delta`$. Solche Kontakte existieren für alle hinreichend großen $`j`$, und $`s_j\to\infty`$, wenn $`\delta`$ genügend klein ist. Nach Teilfolgenwahl erhält man aus $`s_j`$ einen ausgehenden Übergang gemäß Abschnitt 3.2. Sein Anfangskontakt stimmt im Grenzwert mit dem Grenzkontakt von $`s_j`$ überein. Sein Endkontakt $`v_j`$ liegt spätestens bei $`t_j`$. Tatsächlich bleiben etwaige Kontakte in der anfänglichen Randschicht beim einfachen Grenzkontakt, und das Innere des Übergangs enthält keinen Kontakt. Alle Kontakte von $`v_j`$ bis $`t_j`$ haben Spannweite kleiner als $`\delta`$.

Die Verlustschranken aus den Abschnitten 4 und 5 ergeben mit einer festen, für alle genügend kleinen $`\delta`$ passenden Zahl $`k>0`$

```math
 \limsup_j F(v_j)\le M-k\delta . \tag{21}
```

Zur Gleichmäßigkeit genügt (4). Sie liefert für die gleichgerichteten Fälle der Abschnitte 4.1 und 4.2 eine feste positive Untergrenze für $`a`$ bzw. $`p`$. Dort sind die Verluste mindestens ein festes Vielfaches der Spannweite oder von vornherein durch eine positive Konstante begrenzt. Im verbleibenden Bereich ist $`g_0\ge1/256`$, sodass auch dort eine feste positive Untergrenze gilt.

Die größte Spannweite in den Abschnitten $`[v_j,t_j]`$ wird bei kleiner Wahl von $`\delta`$ für alle hinreichend großen $`j`$ beliebig klein. Andernfalls widerspräche eine diagonale Auswahl $`\delta\downarrow0`$ der dritten Konsequenz aus Abschnitt 3.2. Wir unterscheiden nun zwei Möglichkeiten.

Liegen die Abschnitte ganz in der gewählten Umgebung, so ergeben (17), (20) und (21)

```math
 M\le M-k\delta+2C\delta^2,
```

was für hinreichend kleine $`\delta`$ unmöglich ist.

Andernfalls betrachten wir den letzten Eintritt nach $`v_j`$ vor $`t_j`$. Für genügend kleine $`\delta`$ kann dies nur auf der Seite kleinerer absoluter Werte geschehen. Um den Ausschluss der anderen Seite zu sehen, nehme man sonst eine Folge $`\delta\downarrow0`$ und Grenzlagen am Eintritt mit verschwindender Spannweite. Ein Randpunkt mit größerem Betrag hätte Energie $`>M`$. Liegt der Eintritt bei einem Kontakt oder bei beliebig nahen normierten Kontaktwerten, ist dies sofort ausgeschlossen. Liegt er in einem Abschnitt ohne Kontakt, so muss auch der vorhergehende Kontakt nahe an der Diagonalen denselben oder einen größeren Betrag haben, bis auf einen verschwindenden Fehler. Der folgende Absatz begründet diese letzte Aussage.

In einem Abschnitt ohne Kontakt und mit gleichmäßig gegen null gehender Spannweite können die drei Werte dem Betrage nach nicht um eine feste Strecke gemeinsam wachsen. Andernfalls wähle man im Weg zum größeren Betrag ein festes nichtverschwindendes Diagonalniveau und die Umgebung aus Abschnitt 6 für dieses Niveau. Der Weg muss beim Durchqueren eines hinreichend kleinen festen Teilintervalls um dieses Niveau ganz in der Umgebung liegen, da die Spannweite verschwindet. An den beiden Enden konvergiert $`J`$ gegen das Dreifache des jeweiligen Betragsquadrats. Ein fester Zuwachs widerspricht (17). Dies gilt unabhängig von der Länge des kontaktfreien Abschnitts.

Damit hat der betrachtete letzte Eintritt in die Umgebung von $`(u_0,u_0,u_0)`$ eine Vergleichsgröße $`J`$, die für alle genügend kleinen $`\delta`$ um einen festen Betrag unter $`M`$ liegt. Wieder widerspricht (17) dem Wert am Ende. Somit sind alle Möglichkeiten ausgeschlossen.

Es folgt, dass die anfängliche Annahme der Nichtkonvergenz falsch ist. Also gilt für jede Wahl der drei nichtnegativen ganzen Anfangswerte

```math
 \boxed{\displaystyle\lim_{n\to\infty}\frac{f(n)}{\sqrt n}=1.}
```

## 8. Reproduktion der endlichen Prüfung

Ein C99-Compiler mit Unterstützung von `__builtin_sqrt`, beispielsweise Clang, reicht für die neue Prüfung. Die verwendeten Koordinaten und Zähler benötigen vorzeichenbehaftete 64-Bit-Ganzzahlen. Der dokumentierte Lauf nutzt zusätzlich die Überlaufkontrolle des Compilers.

```sh
clang -std=c99 -O3 -Wall -Wextra -ftrapv test372983Crossings.c -o crossings
./crossings
```

Die vollständige Ausgabe mit Rückgabewert null lautet

```text
level 0 checked 640 passed 341
level 1 checked 1196 passed 507
level 2 checked 2756 passed 1409
level 3 checked 5388 passed 3518
level 4 checked 7480 passed 5628
level 5 checked 7408 passed 5771
level 6 checked 6548 passed 5981
level 7 checked 2268 passed 2268
fast 8955027 slow 37736561 unmet 0 inverted 0
least scaled margin 6145492014
```

Die beiden Zeilen zu schnellen und langsamen Raten zählen Intervallauswertungen, keine beobachteten Folgen. Die übrigen verwendeten Resultate sind in [A372983OrderMain.lean](../../A372983OrderMain.lean), [Rotation.de.md](Rotation.de.md), [Basin.de.md](Basin.de.md) sowie für den zusätzlichen Schluss auf die acht Endverläufe in [Bounded.de.md](Bounded.de.md) und [TailClassification.de.md](TailClassification.de.md) mit ihren jeweiligen Prüfungen beschrieben.
