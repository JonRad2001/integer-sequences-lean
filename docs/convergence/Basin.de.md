# Ein lokaler Konvergenzsatz für alle Startwerte von A372983

Sei $`f`$ eine Folge mit beliebigen nichtnegativen ganzzahligen Anfangswerten und der Rekursion aus [OEIS A372983](https://oeis.org/A372983). Schreibe

```math
 T_n=\sum_{j=1}^6 f(n-j).
```

**Satz.** Genau eine der beiden folgenden Möglichkeiten tritt ein.

1. $`f(n)/\sqrt n\to1`$.
2. $`\displaystyle\liminf_{n\to\infty} T_n/\sqrt n\ \ge 6{,}001`$.

Die Existenz einer einzigen beliebig späten Teilfolge von Sechserfenstern mit Grenzwert unter dieser Schwelle erzwingt somit die Konvergenz der gesamten normierten Folge. Diese Datei allein schließt die zweite Möglichkeit nicht aus. Das geschieht in [Convergence.de.md](Convergence.de.md). Der Zahlenwert der Schwelle dient nur dazu, den Anziehungsbereich explizit zu machen.

Diese Aussage verwendet die in Lean geprüfte Quadratwurzelordnung und die Fallprüfung für $`1<\lambda<2`$ aus [Rotation.de.md](Rotation.de.md). Die folgende Zusatzargumentation selbst ist ein Papierbeweis.

## 1. Paare und Abweichungen

Wie in [Rotation.de.md](Rotation.de.md) setzen wir $`b_i=f(i)+1`$. Es gilt

```math
 b_i b_{i+3}=i+1+b_{i+1}+b_{i+2}+r_i,\qquad 1\le r_i\le b_i.
```

Die Größenordnung $`b_i=\Theta(\sqrt i)`$ liefert $`b_i b_{i+3}=i+O(\sqrt i)`$. Durch Vergleich zweier Produkte mit gemeinsamem Faktor folgt global

```math
 |b_{i+6}-b_i|=O(1).
```

Für jedes gegen unendlich gehende $`n`$ kann man eine Teilfolge wählen, auf der alle sechs zuletzt geschriebenen Werte nach Division durch $`m=\sqrt n`$ konvergieren. Gegenüberliegende Grenzwerte haben Produkt 1. Daher ist jeder Teilgrenzwert von $`T_n/m`$ von der Form

```math
 6+\sum_{j=1}^3(x_j+x_j^{-1}-2),\qquad x_j>0. \tag{1}
```

Die Summe ist nichtnegativ. Ist sie höchstens $`1/1000`$, so liegen alle sechs Grenzwerte strikt zwischen $`0{,}96`$ und $`1{,}04`$. Das folgt aus $`x+x^{-1}-2=(x-1)^2/x`$.

## 2. Buchführung in der Nähe der Diagonalen

Wir ordnen die sechs Positionen wieder zyklisch als $`(A,c,B,a,C,b)`$, mit Paaren $`A,a`$, $`B,b`$, $`C,c`$. Hier bezeichnen Großbuchstaben nur eine der beiden Paritäten. Sie müssen keine kleineren Werte sein.

Betrachte ein Fenster der Länge $`O(m)`$, in dem die Werte im Bereich $`[0{,}96m,1{,}04m]`$ liegen. Die Differenzformel (2) aus [Rotation.de.md](Rotation.de.md) zeigt, dass jede Änderung nach sechs Schritten zu $`\{-1,0,1\}`$ gehört. Beispielsweise beträgt der Betrag des Zählers in jener Formel höchstens $`3+0{,}16m+1{,}04m`$, der Nenner mindestens $`0{,}96m`$.

Ein Abfall setzt drei Stellen zuvor einen Anstieg der Gegenposition voraus. Denn bei nicht größerem Nenner ist der Zähler um mindestens $`6-2=4`$ gewachsen. Umgekehrt kann drei Stellen nach einem Anstieg kein weiterer Anstieg der Gegenposition stattfinden. Der Zähler hat um höchstens 8 zugenommen, der Nenner um eins. War der alte Quotient nach Abrundung und Addition von eins gleich $`H`$, so wäre für einen Anstieg ein Zuwachs des Zählers um mehr als $`H`$ nötig.

Wir verbuchen einen etwaigen Abfall der Gegenposition schon beim auslösenden Anstieg. Das ist wie in [Rotation.de.md](Rotation.de.md) zulässig, weil die in drei Schritten fällige Gegenposition bei den zwei Zwischenrechnungen nicht gebraucht wird. Die vorgemerkten Werte weichen insgesamt um höchstens eine feste Konstante von den zuletzt geschriebenen Werten ab. Wir betrachten die sechs verbuchten Werte unmittelbar vor dem Schritt $`t`$ und bezeichnen ihre Summe mit $`S(t)`$. Ein einzelner Anstieg erhöht $`S`$ um eins, ein Anstieg mit Abfall der Gegenposition erhält $`S`$. Die Summe ist im betrachteten Bereich nicht fallend.

Für eine globale Definition von $`S`$ genügt es, von jeder Position den zuletzt geschriebenen Wert zu nehmen und ihn um eins zu verringern, falls der zuletzt geschriebene Gegenwert später geschrieben wurde, um eins gewachsen ist und die nächste Berechnung der Position ihren Wert um eins verringern wird. Diese Definition ändert die Summe außerhalb des betrachteten Bereichs ebenfalls nur um $`O(1)`$ und gibt innerhalb exakt die angegebene Buchführung. Insbesondere $`S(t)=T_t+O(1)`$.

### Abstand nach einem einzelnen Anstieg

Wächst ein Wert zur Zeit $`t`$ ohne Abfall seines Partners, so lag das alte Produkt des Paares nach der Berechnung an $`t-3`$ über $`t-5+2\cdot0{,}96m`$. Es nimmt um mindestens $`0{,}96m`$ zu. Bei einem neuen Anstieg an einer der beiden Positionen zur Zeit $`u`$ müsste der Zähler mindestens dieses Produkt erreichen. Er ist höchstens $`u-2+2\cdot1{,}04m`$. Der Abstand beträgt also mindestens $`0{,}80m-3`$.

Folglich verzeichnet jedes Paar auf einem Teilfenster der Länge $`Z`$ höchstens

```math
 1+\frac{Z}{0{,}80m-3} \tag{2}
```

einzelne Anstiege. Für festes $`K`$ ändert sich jede Paarsumme auf $`Km`$ Stellen um $`O_K(1)`$. Jedes Paarprodukt ändert sich nach der Produktgleichung um $`O_K(m)`$. Das gilt auch für vorgemerkte Werte, weil die Produkte dadurch nur um $`O(m)`$ verändert werden.

### Das normierte Tupel bleibt lokal konstant

Für jede Paardifferenz $`D`$ gilt

```math
 D^2=(\text{Paarsumme})^2-4\,\text{Paarprodukt}.
```

Also verändert sich $`D^2`$ um höchstens $`O_K(m)`$. Da $`D`$ in einem einzelnen Schritt höchstens um zwei springt, folgt $`|D(t)-D(n)|=O_K(\sqrt m)`$. Ohne Vorzeichenwechsel folgt das direkt durch Wurzelziehen, bei einem Vorzeichenwechsel betrachtet man die Stelle mit Betrag höchstens zwei. Die sechs normierten Werte verändern sich also um $`o(1)`$.

Damit gilt das Gesagte auf dem gesamten Fenster $`[n-Km,n+Km]`$, sobald die sechs Anfangsgrenzwerte strikt zwischen $`0{,}96`$ und $`1{,}04`$ liegen. Andernfalls betrachtet man den ersten Austritt in der jeweiligen Richtung. Die Argumentation bis kurz vor den Austritt hält alle Werte im Inneren. Eine feste Anzahl ausgelassener Randstellen verändert sie wegen der globalen Sechserschranke nur um $`O(1)`$. Das widerspricht dem Austritt.

## 3. Richtungen einzelner Anstiege

Setze $`D_A=A-a,\ D_B=B-b,\ D_C=C-c`$ und

```math
 \beta_A=D_C-D_B,\qquad \beta_B=D_A-D_C,\qquad \beta_C=D_B-D_A .
```

Anstieg von $`A`$ ist nur bei $`\beta_A\ge-2`$ möglich, Anstieg von $`a`$ nur bei $`\beta_A\le2`$. Für die zweite Aussage vergleicht man wie in (4) von [Rotation.de.md](Rotation.de.md) das alte Produkt mit den Zählern zur Zeit $`t-3`$ und $`t`$. Dabei können die schon früher geschriebenen beiden Nachbarn der Gegenposition inzwischen um eins abwärts vorgemerkt sein. Ihre Summe wird dadurch nur kleiner. Die erste Aussage folgt durch Vertauschung der Paritäten. Beide gelten zyklisch für die anderen Paare.

Ferner kann ein einzelner Anstieg nur stattfinden, wenn der wachsende Wert mindestens so groß ist wie sein Partner minus acht. Sind die alten Werte $`X,Y`$, so folgt für $`X`$ mit unverändertem Partner $`Y`$

```math
 XY>t-5+b_{t-5}+b_{t-4},\qquad
 (X+1)Y\le t+1+b_{t+1}+b_{t+2}+X+1 .
```

Die beiden addierten Nachbarwerte wachsen jeweils höchstens um eins. Also $`Y-X<9`$.

## 4. Ein Paar bleibt gesperrt oder die drei Differenzen gleichen sich an

Wir betrachten eine Teilfolge von Fenstern um $`n`$, mit festen normierten Anfangsgrenzwerten wie in Abschnitt 2. Sei $`u_i`$ der Grenzwert von $`D_i/m`$, für $`i=A,B,C`$, und $`v_i`$ der von $`\beta_i/m`$. Es gilt

```math
 \sum_i u_i v_i=0.
```

Ist ein Produkt $`u_i v_i<0`$, so ist in diesem Paar im gesamten Fenster kein einzelner Anstieg möglich. Die Richtungsregel lässt nur den Anstieg der kleineren Position zu, und diese liegt mehr als acht unter ihrem Partner. Auf $`\lfloor Km\rfloor`$ Stellen folgt aus (2) deshalb

```math
 S(n+\lfloor Km\rfloor)-S(n)\le 2{,}5K+2+o(1). \tag{3}
```

Andernfalls verschwinden alle drei Produkte. Entweder sind die drei $`u_i`$ gleich oder nur eines ist ungleich null. Ein gemeinsamer Wert null entspricht bereits dem Minimum in (1).

### Nur eine abweichende Differenz

Durch zyklische Drehung und nötigenfalls Vertauschen der beiden Paritäten sei $`u_A>0`$, $`u_B=u_C=0`$. Dann gilt $`\beta_B>2`$, $`\beta_C<-2`$ im ganzen Fenster. Also ist $`D_B`$ nicht fallend, $`D_C`$ nicht steigend. Bei jedem Ereignis des jeweiligen Paares bewegen sie sich um mindestens eins in der entsprechenden Richtung.

Teile das Fenster danach, ob $`D_B`$ und $`D_C`$ jeweils unter $`-8`$, im Bereich $`[-8,8]`$ oder über 8 liegen. Es entstehen höchstens fünf Teilfenster. Solange $`D_B<-8`$ gilt, hat das Paar $`B,b`$ keine einzelnen Anstiege. Dasselbe gilt für $`C,c`$ bei $`D_C>8`$. Bei $`D_B>8`$, $`D_C<-8`$ und $`D_A>8`$ kann das Paar $`A,a`$ keinen einzelnen Anstieg haben. In jedem noch nicht erfassten Teilfenster bleibt mindestens eine der beiden monotonen Differenzen in $`[-8,8]`$. Das entsprechende Paar hat dort höchstens 17 Ereignisse.

Auf jedem Teilfenster wenden wir (2) für die beiden anderen Paare an. Insgesamt ist der Zuwachs von $`S`$ höchstens $`2{,}5K+95+o(1)`$.

### Drei gleiche, von null verschiedene Grenzdifferenzen

Hier können die kleinen Werte so benannt werden, dass sie alle asymptotisch $`\gamma m`$ und die großen asymptotisch $`m/\gamma`$ betragen, mit $`0{,}96<\gamma<1`$. Es gilt $`1<\lambda=1/\gamma^2<2`$.

Wir brauchen nur die erste Fallprüfung aus Abschnitt 4 von [Rotation.de.md](Rotation.de.md). Die Anwendung dortiger lokaler Regeln erfordert keine Konvergenz außerhalb des betrachteten Fensters. Alle sechs Werte sind gleichmäßig um $`o(m)`$ von den genannten Referenzwerten entfernt. Nach Gleichung (3) von [Rotation.de.md](Rotation.de.md) muss jedes Paar innerhalb von höchstens $`2m`$ Stellen ein Ereignis haben. Die Prüfung umfasst höchstens 51 Ereignisse und benötigt für die Anfangsschranken nur den vorangehenden Abstand der Paare. Wir können das Fenster aus Abschnitt 2 auf beiden Seiten um $`200m`$ Stellen erweitern. Ein Gegenbeispiel zur Fallprüfung entlang der gewählten Teilfolge würde daher genau wie dort einen unmöglichen endlichen Pfad liefern.

Bezeichne die Differenz der Summe der drei großen und der Summe der drei kleinen Werte mit $`G`$. Ein kleines Ereignis verändert $`G`$ um $`-2`$, ein großes um $`+1`$. Wir zerlegen das Fenster wie in Abschnitt 5 von [Rotation.de.md](Rotation.de.md) in Gruppen mit nichtpositiver Änderung. Die letzte unvollständige Gruppe enthält höchstens 50 Ereignisse. Es folgt $`\Delta G\le50`$.

Die Änderungen der einzelnen Werte sind in diesem Fall $`O_{K,\gamma}(1)`$, weil jede Paardifferenz einen von null verschiedenen normierten Grenzwert hat und ihr Quadrat sich nur um $`O_K(m)`$ ändert. Summiert man die Änderungen der drei Paarprodukte $`P_i`$, ergibt sich

```math
 \sum_i\Delta P_i/m=
 \frac{\gamma+\gamma^{-1}}2\Delta S
 -\frac{\gamma^{-1}-\gamma}2\Delta G+o(1).
```

Die linke Seite beträgt nach (3) in [Rotation.de.md](Rotation.de.md) höchstens $`3K+3\gamma+o(1)`$. Damit

```math
 \Delta S\le \frac{6K}{\gamma+\gamma^{-1}}+10+o(1).
```

Der Koeffizient von $`K`$ ist strikt kleiner als 3.

## 5. Ausschluss jeder kleinen positiven Grenzabweichung

Setze $`E(n)=S(n)/\sqrt n-6`$. Wähle eine beliebige feste Zahl $`0<\varepsilon<1/1000`$ und betrachte

```math
 \varepsilon\le E(n)\le1/1000 .
```

Für die drei gleichen normierten Differenzen ist dann im Grenzübergang $`\gamma+\gamma^{-1}\ge2+\varepsilon/3`$. Wähle eine feste ganze Zahl $`K`$ so groß, dass

```math
 2{,}5K+96\le3K-2,\qquad
 \frac{6K}{2+\varepsilon/3}+11\le3K-2 .
```

Für alle genügend großen $`n`$ im angezeigten Bereich gilt mit $`n'=n+\lfloor K\sqrt n\rfloor`$

```math
 S(n')-S(n)\le3K-1.
```

Denn jede unendliche Folge von Gegenbeispielen ließe sich durch Teilfolgenwahl auf einen der vollständig behandelten Grenzfälle zurückführen. Ebenso ist $`E(j)=E(n)+o(1)`$ gleichmäßig für $`n\le j\le n'`$. Wegen $`6(\sqrt{n'}-\sqrt n)=3K+o(1)`$ folgt insbesondere

```math
 E(n')\le E(n)-\frac{1}{2\sqrt n}
```

für hinreichend große Indizes dieses Bereichs.

Ist nun $`\liminf E(n)<1/1000`$, wähle eine Zahl $`\delta`$ strikt zwischen diesem unteren Grenzwert und $`1/1000`$. Beginne für $`0<\varepsilon<\delta`$ an einer beliebig späten Stelle $`n`$ mit $`E(n)<\delta`$. Solange $`E(n)\ge\varepsilon`$, verwende die großen Schritte $`n\mapsto n'`$. Dabei sind die Endwerte strikt fallend und die Zwischenwerte bleiben unter $`1/1000`$. Ein unendlicher Abstieg ist ausgeschlossen, da $`\sqrt{n'}\le\sqrt n+K`$ und damit die Summe der Verbesserungen divergieren würde. Nach endlich vielen Schritten ist $`E(n)<\varepsilon`$.

Von dort an verwende bei $`E(n)<\varepsilon`$ jeweils nur einen Einzelschritt und sonst wieder einen großen Schritt. Da global $`E(n+1)-E(n)=O(1/\sqrt n)`$ gilt, können die Startwerte der großen Schritte höchstens $`\varepsilon+o(1)`$ betragen. Dies gilt auch für alle Zwischenwerte. Es folgt $`\limsup E(n)\le\varepsilon`$. Wegen der Beliebigkeit von $`\varepsilon`$ und (1) gilt $`E(n)\to0`$. Dann ist nach (1) jeder normierte Teilgrenzwert eins. Dies beweist die behauptete Alternative.
