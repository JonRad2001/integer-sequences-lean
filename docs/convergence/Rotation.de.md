# Die sechs möglichen Teilgrenzwerte bei A372983

## Aussage und Reichweite

Seien $`f(1),f(2),f(3)`$ beliebige nichtnegative ganze Zahlen und

```math
f(n)=\left\lfloor\frac{n+f(n-1)+f(n-2)}{1+f(n-3)}\right\rfloor
\qquad(n\ge4).
```

**Satz.** Konvergiert $`f(n)/\sqrt n`$ auf jeder der sechs Restklassen von $`n`$ modulo 6, so konvergiert die ganze Folge der Quotienten gegen 1.

Ein eventuell von 1 verschiedenes asymptotisches Wechselmuster zwischen geraden und ungeraden Stellen ist damit ausgeschlossen. Die Existenz der sechs Teilgrenzwerte wird hier vorausgesetzt. [Convergence.de.md](Convergence.de.md) beweist die Konvergenz für alle Anfangstripel ohne diese Voraussetzung und benutzt dafür nur die lokalen Fallprüfungen dieser Datei. Der Satz ist eine eigene Ergänzung zur [Rekursion aus OEIS A372983](https://oeis.org/A372983). Für die originalen Anfangswerte gibt es schon einen wesentlich genaueren unbedingten Beweis in [A372983.de.md](../A372983.de.md).

Der Beweis verwendet die in Lean geprüfte Quadratwurzelordnung aus [InitialValues.md](../InitialValues.md#1-unrestricted-starting-values). Die folgende Zusatzargumentation ist ein Papierbeweis mit einer endlichen, exakt rationalen Fallprüfung in [test372983Rotation.py](../../tests/convergence/test372983Rotation.py). Sie ist nicht in Lean formalisiert.

## 1. Weshalb nur ein alternierendes Paar übrig bleibt

Setze $`b_n=f(n)+1`$. Es gilt

```math
 b_i b_{i+3}=i+1+b_{i+1}+b_{i+2}+r_i,\qquad
 1\le r_i\le b_i. \tag{1}
```

Die Quadratwurzelordnung sichert positive endliche Grenzwerte $`x_i`$ auf den sechs Restklassen, sobald diese Grenzwerte existieren. In dieser Schreibweise werden die Indizes der $`x_i`$ zyklisch gelesen. Aus (1) folgt $`x_i x_{i+3}=1`$. Subtraktion zweier Produkte mit gemeinsamem Faktor ergibt

```math
 b_{i+3}(b_{i+6}-b_i)=3+b_{i+4}+b_{i+5}-b_{i+1}-b_{i+2}
                         +r_{i+3}-r_i . \tag{2}
```

Wäre $`x_{i+4}+x_{i+5}-x_{i+1}-x_{i+2}<0`$, so lieferte $`r_{i+3}\le b_{i+3}`$ schließlich $`b_{i+6}-b_i<1`$. Eine ganzzahlige Teilfolge wäre von da an nicht steigend, im Widerspruch zu $`b_i\to\infty`$. Alle sechs Differenzen der $`x`$-Summen sind also nichtnegativ. Ihre Summe ist null. Wegen $`x_i x_{i+3}=1`$ bedeuten die Gleichheiten

```math
 x_{i+4}-1/x_{i+4}=x_{i+2}-1/x_{i+2}.
```

Die linke Abbildung $`u\mapsto u-1/u`$ ist strikt steigend. Somit teilen sich die drei Klassen einer Parität je einen Grenzwert. Sind diese beiden Grenzwerte verschieden, bezeichne den kleineren mit $`\gamma<1`$, den anderen mit $`1/\gamma`$ und setze

```math
 d(t)=\gamma\sqrt t,\qquad \lambda=1/\gamma^2>1 .
```

An einer Stelle $`t`$ sind die drei kleinen Werte asymptotisch $`d(t)`$, die drei großen asymptotisch $`\lambda d(t)`$. Im Folgenden heißen die entsprechenden drei Positionen klein bzw. groß. Die Abweichungen $`o(d(t))`$ gelten gleichmäßig in jedem Intervall $`[t-Kd(t),t+Kd(t)]`$ mit festem $`K`$.

## 2. Die Änderung eines Wertepaares

Die sechs Positionen in zyklischer Reihenfolge heißen

```math
 (A,c,B,a,C,b).
```

Großbuchstaben bezeichnen kleine Werte. Die Paare $`A,a`$, $`B,b`$ und $`C,c`$ liegen jeweils drei Schritte auseinander. Ein Ereignis ist eine Erhöhung in einer Position gegenüber dem Wert sechs Schritte früher. Bei einem Ereignis an einer kleinen Position sprechen wir von einem L-Ereignis, an einer großen Position von einem H-Ereignis.

Aus (2) und den Grenzen für $`r_i`$ folgt für jede Änderung an einer kleinen Position die untere Schranke $`-1/\lambda+o(1)`$ und die obere Schranke $`1+o(1)`$. Also sind dort nur die Änderungen 0 und 1 möglich. Auf großen Positionen gilt entsprechend $`-\lambda+o(1)\le b_{i+6}-b_i\le1+o(1)`$. Diese Aussagen und alle folgenden lokalen Regeln gelten ab einem genügend großen Index.

Vorerst sei $`1<\lambda\le2`$. Dann ist jede Änderung an einer großen Position mindestens $`-2`$. Bleibt der kleine Nenner bei zwei Berechnungen derselben großen Position gleich, so ist der Zähler beim zweiten Mal um mindestens $`6-2-2>0`$ größer. Ohne vorangehende Erhöhung des zugehörigen kleinen Werts ändert sich ein großer Wert also nur um 0 oder 1.

Wächst ein kleiner Wert $`L`$ zur Zeit $`t`$ um eins, so ist das bisherige Produkt $`LH`$ des zugehörigen Paares gleich $`t+(1+\lambda)d(t)+o(d(t))`$. Tatsächlich ist es höchstens der aktuelle Zähler $`t-2+b_{t-1}+b_{t-2}`$, und es ist nach (1) mindestens der Zähler der vorherigen großen Position bei $`t-3`$. Für die Berechnung drei Stellen nach dem kleinen Anstieg ist der Zähler daher $`LH+o(d(t))`$. Der neue große Wert ist

```math
 H+\lfloor-\lambda+o(1)\rfloor+1.
```

Er fällt also um $`k=1`$ für $`1<\lambda<2`$, bei $`\lambda=2`$ um $`k=1`$ oder $`k=2`$.

Wir tragen den Abfall des großen Werts gedanklich bereits beim Anstieg des kleinen ein. Dazu darf man den tatsächlichen Wert drei Stellen später benutzen. Während der beiden Zwischenrechnungen wird der alte große Wert nicht mehr gebraucht. An der dritten Stelle wird genau der vorgemerkte Wert geschrieben. Bis auf diesen Eintrag entsteht dort kein Ereignis. So haben wir eine Folge von Sechsertupeln, bei der ein L-Ereignis $`(L,H)`$ durch $`(L+1,H-k)`$ und ein H-Ereignis das Paar durch $`(L,H+1)`$ ersetzt.

Für jedes Paar im so geführten Tupel gilt vor jedem Schritt $`t`$

```math
 t+(1+\lambda)d(t)+o(d(t))
 \ \le LH\le\
 t+(2+\lambda)d(t)+o(d(t)). \tag{3}
```

Man verwendet (1) an der letzten großen Position des Paares oder, bei einem vorgemerkten Abfall, an der bereits festgelegten nächsten großen Position. Der zugehörige Rest liegt zwischen 1 und $`L`$. Vor einem Ereignis seines Paares liegt $`LH`$ am unteren Rand von (3), bis auf $`o(d(t))`$, denn der neue Zähler erreicht das alte Produkt. Ein H-Ereignis erhöht das Produkt um $`d(t)+o(d(t))`$, ein L-Ereignis um $`(\lambda-k)d(t)+o(d(t))`$. Bei $`1<\lambda<2`$ ist zwischen zwei Ereignissen desselben Paares der Abstand daher $`(1+o(1))d(t)`$ nach einem H-Ereignis und $`(\lambda-1+o(1))d(t)`$ nach einem L-Ereignis. Dass das nächste Ereignis in einem Intervall der Länge $`O(d(t))`$ eintreffen muss, folgt bereits aus (3) für ein unverändertes Produkt.

## 3. Welche Hochsprünge möglich sind

Ein H-Ereignis bei $`a`$ zur Zeit $`t`$ setzt

```math
 (C-B)+(b-c)\le2 \tag{4}
```

voraus. In der Tat liefert die Berechnung von $`A`$ drei Schritte zuvor $`Aa\ge t-4+C+b_{\rm alt}`$. Das H-Ereignis verlangt $`Aa\le t-2+c+B`$. Der bei uns eingetragene Wert von $`b`$ ist höchstens der tatsächlich bei $`t-4`$ verwendete, weil bereits ein Abfall vorgemerkt sein kann. Die Rechnung ist zyklisch gültig.

Wenn $`C>B`$, muss $`b-c\ge C-B`$ gelten. Andernfalls wäre

```math
 Cc-Bb=(C-B)c-B(b-c)\ge (C-B)(c-B)+B\ge\lambda\,d(t)+o(d(t)),
```

im Widerspruch zu (3). Also ist bei einem H-Ereignis an $`a`$ stets $`C-B\le1`$. Für $`\lambda>2`$ wird die gleiche Überlegung später nur innerhalb eines Abschnitts unveränderter kleiner Werte verwendet. Dort gilt (3) ohne vorgemerkte Einträge und schon $`C-B=1`$ erzwingt $`b-c\ge2`$.

### Drei H-Ereignisse hintereinander bei $`1<\lambda<2`$

Für die endliche Prüfung genügt eine Schranke für die Spannweite der drei kleinen Werte zu Beginn eines solchen Abschnitts. Treten alle drei großen Positionen auf, so gilt $`C-B,A-C,B-A\le1`$, also ist die Spannweite höchstens 2.

Fehlt eine Position, muss eine andere wiederholt auftreten. Zwischen dem ersten und dritten Ereignis liegen dann mindestens $`(1-o(1))d(t)`$ Schritte. Zweimaliges Wiederholen derselben Position ist unmöglich, weil der fehlende Partner nach (3) höchstens $`(1+o(1))d(t)`$ lang stillstehen kann. Es fehlt also genau eine Position. Das letzte Ereignis dort war selbst ein H-Ereignis und fand nur $`o(d(t))`$ Schritte vor dem ersten der drei statt. Denn der Abstand nach einem L-Ereignis ist mit $`(\lambda-1+o(1))d(t)`$ strikt kürzer. In den $`o(d(t))`$ Zwischenstellen kann sich jeder der anderen Partner höchstens einmal ändern. Die zugehörige gerichtete Differenz der kleinen Werte ist deshalb höchstens 2 statt 1. Alle drei gerichteten Differenzen summieren sich zu null. Ihre größte positive Teilsumme ist höchstens 3. Die Spannweite ist also höchstens 3.

### Lange Abschnitte ohne L-Ereignis bei $`\lambda=2`$

Dauert ein solcher Abschnitt länger als $`1{,}1d(t)`$, so muss wegen (3) jede große Position darin ansteigen. Diesmal beträgt die Spannweite der kleinen Werte höchstens 2. Die erste große Erhöhung erfolgt innerhalb von $`(1+o(1))d(t)`$ Schritten ab Beginn.

## 4. Endliche Prüfung der Ereignisfolgen

Die Funktion „Certificate.verify“ in [test372983Rotation.py](../../tests/convergence/test372983Rotation.py) überprüft die folgenden beiden Aussagen. Es handelt sich um eine Prüfung aller zulässigen ganzzahligen Schwellenvergleiche in einem festen, endlichen Fenster von Ereignissen. Die Anfangswerte der ursprünglichen Rekursion werden nicht beschränkt.

* Bei $`1<\lambda<2`$ enthält jeder genügend späte Start mit drei H-Ereignissen hintereinander einen Anfangsabschnitt aus höchstens 51 Ereignissen, in dem $`\#H\le2\#L`$ gilt.
* Bei $`\lambda=2`$ beginne man mit dem ersten H-Ereignis in einem Abschnitt ohne kleine Erhöhungen von Länge über $`1{,}1d(t)`$. Es gibt einen Anfangsabschnitt von höchstens 44 Ereignissen mit $`q\ge1`$ kleinen Erhöhungen. Der Abstand vom ersten bis zum letzten Ereignis im Anfangsabschnitt ist höchstens $`(5q/4-1+o(1))d(t)`$.

Hier ist die genaue Anleitung zur Fallprüfung, einschließlich des Übergangs von den asymptotischen Schranken zu ganzzahligen Vergleichen.

### Anfangszustände

Sollte eine Aussage für beliebig späte Fenster scheitern, wähle eine solche Folge von Fenstern. Wir bezeichnen das Minimum der drei kleinen Werte unmittelbar vor dem ersten H-Ereignis mit $`D`$ und das der großen mit $`H`$. Dann $`D/d(t)\to1`$, $`H/D\to\lambda`$. Die sechs Werte sind $`D+l_i`$ und $`H+h_i`$ mit nichtnegativen ganzzahligen Verschiebungen. Nach zyklischer Drehung erfolge das erste H-Ereignis an $`a`$, also gegenüber dem ersten kleinen Wert. Nach Abschnitt 3 sind die $`l_i`$ durch $`M=3`$ bzw. $`M=2`$ beschränkt. Wegen (3) sind auch die $`h_i`$ beschränkt. Dazu subtrahiert man die Produkte zweier Paare und benutzt $`H/D\to\lambda`$. Es folgt $`|h_i-h_j|\le 1+2M+o(1)`$, also $`h_i\le1+2M`$.

Nach Übergang zu einer Teilfolge sind die sechs Verschiebungen, $`D,H`$ modulo 6 und die Zuordnung $`\theta`$ von Position 0 zu ihrem Index modulo 6 fest. Weil das Produkt des ersten Paares am unteren Rand von (3) liegt, ergibt sich für die zwei anderen Paare

```math
 0\le \lambda(l_i-l_0)+(h_i-h_0)\le1 .
```

Genau diese Bedingungen, die Schranken und (4) werden in „configs“ verwendet. Jedes der betrachteten Fenster enthält nur endlich viele Ereignisse. Ihre Anzahl ist durch 64 begrenzt. Daher bleiben alle hinzugekommenen Verschiebungen beschränkt.

### Fristen und ihre Reihenfolge

Schreibe $`w_j`$ für die sechs eingetragenen Werte und verwende Indizes modulo 6. Solange sich die Einträge nicht ändern, wird ein Anstieg an Position $`j`$ genau dann fällig, wenn der aktuelle Index mindestens

```math
 N_j=w_j w_{j+3}-w_{j-1}-w_{j-2}+2
```

beträgt. Wir runden $`N_j`$ auf die kleinste Zahl $`T_j\ge N_j`$ mit $`T_j\equiv j+\theta\pmod6`$ auf. Ein vorgemerkter Abfall ist damit vereinbar. Solange die Einträge in den vorigen Stellen zutreffen, ist die nächste Berechnung entweder gleich dem eingetragenen Wert oder eine Erhöhung. Auch an der Stelle eines vorgemerkten Abfalls wird gerade der eingetragene Wert berechnet.

Beim ersten H-Ereignis zur Zeit $`t`$ ist $`T_3`$ entweder $`t`$ oder $`t-6`$. Denn die Berechnung sechs Schritte zuvor lieferte das eingetragene Produkt als strikt größer als den damaligen Zähler. Der kleine Partner hat sich seither nicht erhöht, sonst läge ein Abfall vor. Jeder der beiden Summanden neben dem Index hat seitdem höchstens um eins zugenommen. Daher $`t-7\le N_3\le t`$. Für die Berechnung dieses $`N_3`$ sind die beiden vorherigen Einträge tatsächlich die gerade geschriebenen Werte.

Nach einem Ereignis wird in „next_events“ zunächst jeder der nächsten sechs Zeitpunkte in zeitlicher Reihenfolge geprüft. Ein noch offener Vergleich wird in seine beiden ganzzahligen Fälle geteilt. Ist in diesen sechs Positionen nichts fällig, so folgt das Ereignis am kleinsten der sechs $`T_j`$. Sie sind wegen ihrer verschiedenen Reste eindeutig geordnet. Das erfasst auch Fristen, die sich infolge einer Änderung der Nachbarwerte verschoben haben.

Bei $`\lambda=2`$ und einem L-Ereignis an Position $`j`$ zur Zeit $`t`$ wird der Abfall $`k`$ eingegrenzt. Mit den bisherigen Werten $`L,H'`$ dieses Paares bilde

```math
 v=(L+1)(H'-2)-t-1-w_{j+1}-w_{j+2}.
```

In den nächsten beiden Schritten können die beiden eingetragenen Werte zusammen um 0, 1 oder 2 steigen. Etwaige bereits vorgemerkte Abfälle sind im Tupel berücksichtigt. Also ist $`k=2`$ nur bei $`v\ge1`$ möglich, $`k=1`$ nur bei $`v\le2`$. Im Überschneidungsbereich werden beide Zweige verfolgt. Eine große Erhöhung drei Stellen nach dem zugehörigen L-Ereignis ist ausgeschlossen. Die letzten drei L-Ereignisse reichen für diesen Test aus.

### Exakte Vergleiche

Jede Frist und jeder tatsächlich verfolgte Ereigniszeitpunkt ist von der Form

```math
 DH-D-H+\alpha D+\beta H+\nu
```

mit ganzzahligen Koeffizienten. Nach Fixierung der Reste von $`D,H`$ ergibt die Aufrundung um höchstens 5 eine bekannte ganzzahlige Korrektur. Jeder Vergleich einschließlich der Schranken für $`v`$ hat daher die Form

```math
 sD+tH+u\ge0 .
```

Strikte Vergleiche enthalten die zusätzliche ganzzahlige Eins. In „restrict“ werden alle bekannten unteren und oberen Schranken für $`H`$ als affine Funktionen von $`D`$ gesammelt. Für $`D\to\infty`$ entscheidet zuerst die Steigung, bei Gleichheit der konstante Term. Für $`t=0`$ wird der endgültige Wahrheitswert direkt bestimmt.

Lassen die Schranken nur eine gemeinsame Steigung $`p/q`$ in gekürzter Form zu, so muss $`qH-pD`$ im entsprechenden Intervall liegen und zu den schon festgelegten Resten modulo 6 passen. Ist eine Seite des Intervalls unbeschränkt, bleibt der Zweig erhalten. Im offenen Fall werden die beiden Steigungen 1 und 2 als allein mögliche Steigung ausgeschlossen. Beim gesonderten Grenzfall 2 wird von Anfang an genau diese Steigung verwendet. Als Ordnungsmarken für unendliche Intervallenden dienen die Python-Werte „inf“ und „-inf“. Alle endlichen Berechnungen verwenden ganze Zahlen und exakte Brüche.

### Abbruch und Ergebnis

Für $`1<\lambda<2`$ endet ein Zweig, sobald $`\#H-2\#L\le0`$. Für $`\lambda=2`$ gilt zwischen zwei Ereigniszeiten

```math
 (t_{\rm Ende}-t_{\rm Anfang})/D
 =(\alpha_{\rm Ende}-\alpha_{\rm Anfang})
 +2(\beta_{\rm Ende}-\beta_{\rm Anfang})+o(1).
```

Nenne die beiden ersten Terme zusammen $`e`$. Verwendet wird die Bedingung $`4(1+e)\le5\#L`$. Da die Zeit nicht abnimmt und $`e`$ anfangs null ist, tritt die Bedingung erstmals bei einem L-Ereignis ein. Die genannten zeitlichen Schranken folgen aus $`D/d(t)\to1`$.

Das Programm bricht mit einem Fehler ab, falls ein unentschiedener Pfad von 64 Ereignissen übrig bleibt. Die vollständige Ausführung mit `python -B test372983Rotation.py` ergibt

| Fall | Anfangstupel | Mit Resten und Anfangszeit | Geprüfte Knoten | Maximale Länge | Größter Zwischenwert der Abbruchgröße |
|---|---:|---:|---:|---:|---:|
| $`1<\lambda<2`$ | 83 | 35.856 | 223.246 | 51 | 13 |
| $`\lambda=2`$ | 52 | 22.464 | 267.822 | 44 | 21 |

Bei einem hypothetischen Gegenbeispiel an beliebig späten Startstellen kann man durch wiederholte Teilfolgenwahl die endlich vielen diskreten Entscheidungen eines Pfades festhalten. Kein auf diese Weise tatsächlich auftretender Pfad kann an einer der genannten Bedingungen verworfen werden. Die Prüfung deckt damit alle hinreichend späten Fenster ab.

## 5. Ausschluss aller Verhältnisse $`\lambda>1`$

### Das offene Intervall $`1<\lambda<2`$

Ein L-Ereignis ändert die Differenz „Summe der drei großen Werte minus Summe der drei kleinen Werte“ um $`-2`$. Ein H-Ereignis ändert sie um $`+1`$. Beginnt ein Abschnitt mit höchstens zwei großen Erhöhungen vor der nächsten kleinen, so hat er bis einschließlich dieser kleinen Erhöhung einen nichtpositiven Gesamteffekt. Bei drei großen Erhöhungen am Anfang liefert Abschnitt 4 einen Abschnitt von höchstens 51 Ereignissen mit dem gleichen Ergebnis.

Wiederholt man dies, zerlegt man die Folge der hinreichend späten Ereignisse in Abschnitte mit nichtpositivem Gesamteffekt und gleichmäßig beschränkter Länge. Die Differenz bleibt dann nach oben beschränkt. Tatsächlich ist sie aber asymptotisch $`3(\lambda-1)d(t)`$. Das ist ein Widerspruch.

### Der Grenzfall $`\lambda=2`$

Beginne unmittelbar nach einem L-Ereignis. Ist der Abstand zum nächsten höchstens $`1{,}1d(t)`$, betrachten wir nur diesen Abstand. Andernfalls liegt das erste H-Ereignis im Abstand höchstens $`(1+o(1))d(t)`$ und Abschnitt 4 liefert einen Endpunkt am $`q`$-ten L-Ereignis mit $`1\le q\le44`$. Der Gesamtabstand bis dorthin ist höchstens $`(5q/4+o(1))d(t)`$. Damit gibt es für alle genügend späten Startstellen eine Zerlegung in Gruppen von höchstens 44 kleinen Erhöhungen, deren Länge jeweils höchstens $`1{,}26q\,d(t)`$ ist.

### Verhältnisse $`\lambda>2`$

In diesem Fall genügt ein einzelner Abstand zwischen zwei kleinen Erhöhungen. Könnte er länger als $`1{,}1d(t)`$ sein, blieben die drei kleinen Werte in seinem Inneren unverändert. Dort wendet man (3) auf die tatsächlich eingetragenen Werte an und lässt an beiden Rändern eine feste Zahl von Stellen weg. Jedes der drei großen Glieder muss im betrachteten Abschnitt mindestens einmal ansteigen, da ein unverändertes oder fallendes Produkt der Schranke (3) widerspräche.

Sind die drei kleinen Werte verschieden oder nur zwei von ihnen gleich, wähle eine zyklische Drehung mit $`C>B`$. Wegen $`\lambda>2`$ gilt wie in Abschnitt 3 dann $`b-c\ge2`$. Das verbietet nach (4) den Anstieg bei $`a`$. Sind dagegen alle kleinen Werte gleich $`K`$, so können zwei aufeinanderfolgende große Werte $`h_j,h_{j+1}`$ nicht wachsen. Denn (1) liefert für einen Indexparameter $`s`$

```math
 Kh_{j+1}\le s+h_j+2K,\qquad
 Kh_j>s+1+K+h_{j+1}.
```

Bei $`h_{j+1}\ge h_j+1`$ widersprechen sich diese beiden Ungleichungen. Also beträgt hier jeder Abstand höchstens $`1{,}1d(t)`$ für alle hinreichend späten Stellen.

### Gemeinsamer Widerspruch für $`\lambda\ge2`$

In einem Intervall von $`N`$ bis $`(1+\delta)N`$ mit festem $`\delta>0`$ ist die Zahl der L-Ereignisse wegen der Größen der drei kleinen Werte und ihrer nichtnegativen Einheitsschritte

```math
 3\gamma\big(\sqrt{1+\delta}-1\big)\sqrt N+o(\sqrt N).
```

Andererseits ist die Intervalllänge durch die Gruppenabschätzung höchstens diese Ereigniszahl mal $`1{,}26\gamma\sqrt{(1+\delta)N}`$, zuzüglich $`O(\sqrt N)`$ für die Randgruppen. Division durch $`N`$ und Grenzübergang ergeben

```math
 \delta \le \frac{3\cdot1{,}26}{\lambda}
 \sqrt{1+\delta}\big(\sqrt{1+\delta}-1\big).
```

Dividiert man durch $`\delta`$ und lässt es gegen null gehen, folgt $`1\le 3\cdot1{,}26/(2\lambda)<1`$. Das ist der letzte Widerspruch. Somit müssen beide Grenzwerte eins sein.
