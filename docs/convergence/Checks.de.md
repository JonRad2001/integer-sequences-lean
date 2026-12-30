# Ergänzungen zur Prüfung des allgemeinen Satzes für A372983

Diese Notizen beziehen sich auf [Convergence.de.md](Convergence.de.md) und [test372983Crossings.c](../../tests/convergence/test372983Crossings.c). Sie präzisieren insbesondere die Wahl der Grenzkurven und den Umgang mit Stellen, an denen die Differenz $`g=y-z`$ vorübergehend konstant ist.

## 1. Feste Ordnung und gerichtete Vergleichsgrößen

Wählt man eine der beiden Stellen eines Paares als aktiven Platz, sei sein alter Wert $`U`$, der andere $`V`$. Bei einem Besuch ist die tatsächlich verwendete Reihenfolge immer zuerst der aktive Platz, dann drei Stellen später der Partner. In einem Intervall mit strikt positiver Richtung sind die Partnerwerte deshalb bei jedem vollständigen Paarbesuch nicht steigend. Bei den höchstens sechs Randstellen darf man den Abschnitt entsprechend abschneiden. Nach (2) hat das in den normierten Koordinaten verschwindenden Einfluss. Insbesondere wird bei der Erschöpfung durch $`x-y,y-z\ge\varepsilon`$ zuerst $`\varepsilon`$ festgehalten und der Startindex nach unendlich geschickt. Nur danach wird $`\varepsilon`$ verkleinert.

Die drei gerichteten Vergleichsgrößen der Form $`\sqrt n/V-V/\sqrt n`$ stimmen nicht genau mit den gerichteten Differenzen der zuletzt geschriebenen Werte überein. Nach (2) ist ihr Unterschied aber gleichmäßig $`O(n^{-1/2})`$. Die Interpolation im Parameter der Summe der Vergleichsgrößen verändert die Grenzlagen daher nicht. Auf jeder strikten Teilkurve werden alle drei Größen gleichzeitig mit demselben Parameter beschrieben.

Beim Grenzübergang an einer Stelle $`s`$ der Kurve kann man die Differenzenquotienten auf $`[s,s+\eta_j]`$ mit $`\eta_j\downarrow0`$ bilden. Die darstellende Kurve wird für jedes $`j`$ so spät gewählt, dass sie die Grenzkurve auf diesem Abschnitt mit Fehler höchstens $`\eta_j^2`$ trifft und $`m_j\eta_j\to\infty`$, $`m_j=\sqrt{N_j}`$ am Anfang des Abschnitts. Über der ganzen Strecke sind dann alle Fehler in (7) von der Größe $`o(m_j)`$. Bis auf je eine unvollständige Periode kann man an beiden Enden denselben aktiven Platz ablesen. Die abgeschnittene Änderung ist $`O(1/m_j)=o(\eta_j)`$.

Ist die logarithmische Zeitableitung null und ein Platz hat $`\beta<X`$ mit irrationalem $`X^2`$, so folgt aus Abschnitt 2.1 wegen der Nichtzunahme seines Partners zunächst

```math
 0\le V_{\rm Anfang}-V_{\rm Ende}\le C(1+T/m_j)
```

für $`T`$ tatsächliche Schritte im Abschnitt. Durch (8) ist damit auch die gerichtete Abweichung $`O(1/m_j+T/m_j^2)=o(\eta_j)`$. Im Fall $`X^2\in\mathbb Q`$ benutzt man, dass eine reelle Lipschitzfunktion auf jeder ihrer Niveaumengen fast überall Ableitung null hat. Das folgt schon aus der Ableitungsdefinition an Häufungspunkten der Niveaumenge, die übrigen Punkte sind isoliert. Die Vereinigung über alle positiven rationalen Quadrate ist abzählbar.

## 2. Wie ein einzelner Übergang über die ganze Schrittweite eingeschlossen wird

Für die Intervallrechnung wird jeder neue Wert von $`g=y-z`$ beim **ersten Erreichen** abgelesen. Ein Abschnitt, in dem $`g`$ genau an einer Gittergrenze konstant bleibt und $`x`$ weiterläuft, gehört somit zum nächsten Schritt. Ein solches Stück beim Start $`g=1`$ gehört zum ersten Schritt. Die Kurve endet beim ersten Kontakt $`g=0`$. Diese Wahl sichert insbesondere den Gleichheitsfall beim Vergleich `v*left <= step*S` in der Obergrenze für $`x`$.

Nehmen wir etwa an, die aktuelle obere Schranke für $`x`$ sei $`H`$, die Breite des nächsten senkrechten Streifens $`h`$ und der noch verfügbare Rückgang von $`g`$ höchstens $`b`$. Gilt im Streifen $`p_x\le V(p_y+p_z)`$, so muss vor Überschreitung der rechten Grenze $`g`$ um mindestens $`h/V`$ fallen. Bei $`Vb=h`$ kann also die rechte Grenze frühestens beim Erreichen des Zielwerts von $`g`$ getroffen werden. Bei $`Vb<h`$ ist $`H+Vb`$ bereits eine gültige obere Schranke. Wenn man die Kosten eines ganz durchquerten Streifens abrundet, kann das verbleibende Budget nur zu groß werden. Für die untere Schranke ist die Rolle der Rundungen umgekehrt. Bei konstantem $`g`$ kann eine streng positive $`x`$-Bewegung nur in einem Streifen vorkommen, in dem die obere Rate unendlich zugelassen ist.

In der Funktion `ratio` sind die Fälle $`p_y=p_z=0`$ bei den Schranken für den Abfall von $`y`$ beliebig bewertbar. Die zugrunde liegenden Ungleichungen sind

```math
 L(p_y+p_z)\le p_y\le H(p_y+p_z).
```

Beide gelten an einer solchen Stelle unabhängig von $`L,H`$. Es wird keine Differenz durch null dividiert.

## 3. Abbruchgrenzen und Überlauf

Bei der Suche nach Rückkehrzahlen ist eine Obergrenze von 16 für die expliziten $`P`$ eingestellt. Wenn ein größeres $`P`$ noch möglich wäre, verwendet das Programm die allgemeine Ungleichung aus Abschnitt 5.1 des Beweises und setzt die obere Geschwindigkeit auf unendlich. Dasselbe geschieht bei einem zu breiten Bereich von $`Q`$ oder einer möglichen Null in einer skalierenden Untergrenze. Ein einzelner aktiver Platz mit eindeutig $`\beta<u`$ benötigt diese Suche nicht.

Die Eingabegebiete werden durch exakte dyadische Halbierungen unterteilt. Alle tatsächlich erreichten Stufen sind kleiner als die maximal zugelassene Stufe. Die Prüfung kontrolliert beim Compilerlauf mit `-ftrapv` auch die ganzzahligen Überläufe der vorzeichenbehafteten Addition, Subtraktion und Multiplikation. Die Quadrate und Produktvergleiche benutzen 64-Bit-Ganzzahlen. In allen Teilrechnungen sind die Divisoren entweder feste positive Größen oder vor der Division als positiv bekannt. Besonders wichtig ist das bei den zum Unendlichen hin abgeschlossenen Eingabeintervallen mit $`1/\max(1,g_0)=0`$ als zulässiger Grenze.

## 4. Zweite Rechnung mit der ursprünglichen ganzzahligen Division

Das getrennte Skript [verify372983Crossings.py](../../tests/convergence/verify372983Crossings.py) benötigt nur Python 3. Es importiert keine Daten oder Routinen der C-Prüfung. Sein Ausgangspunkt sind künstlich gewählte Fenster bei $`N=m^2`$, in denen die drei Werte $`b_N,b_{N+1},b_{N+2}`$ auf die gewünschte normierte Grenzlage gesetzt werden. Von dort an werden alle späteren Werte mit der ursprünglichen Division aus (1) berechnet.

Die Beschleunigung überspringt nur vollständige Sechserblöcke, deren Werte nach der Division unverändert bleiben. Wenn der Quotient $`w-1`$ bei Zähler $`Z`$ und Nenner $`D`$ vorliegt, bleibt er bei Zähler $`Z+6j`$ für genau die nichtnegativen $`j`$ mit $`Z+6j<wD`$ erhalten. Das Minimum über alle sechs Positionen ist daher eine sichere Sprungweite.

Die Ausführung mit `python -B verify372983Crossings.py` lieferte

```text
Ordinary iteration and block skipping agree over 486000 positions.
Local active-slot rates checked 591 return types [(1, 0), (1, 1), (2, 1), (3, 2), (3, 4), (4, 3), (4, 5), (5, 4), (6, 5), (7, 6)] largest relative discrepancy 0.001537
Direct contact transitions 160 largest final/initial ratio 0.936902
```

Die zweite Zeile vergleicht den gemessenen absoluten Zuwachs des aktiven Platzes pro $`m`$ Indizes mit $`P/(PY-QX)`$ bei strikt getrennten Schwellen. Die dritte Zeile prüft die fallende Kontaktgröße für 80 gewählte Eingangslagen bei zwei verschiedenen Größen $`m`$. Diese Stichproben dienen der unabhängigen Fehlererkennung. Die Aussage über sämtliche Eingaben stützt sich auf die analytischen Grenzübergänge und die vollständige Intervallrechnung.

## 5. Einordnung

Am 29. Dezember 2026 war die [öffentliche OEIS-Fassung](https://oeis.org/A372983) weiterhin auf die Startwerte $`(1,2,4)`$ bezogen. Ergänzende Suchen nach der Kennung, dem Autor, den Nachbarfolgen und der Rekursion mit frei gewählten Startwerten zeigten keinen bereits veröffentlichten vergleichbaren Satz. Das ist keine Gewähr für weltweite Priorität. Die allgemeine Behauptung über sämtliche Anfangstripel sowie die genaue Zahl der Endverläufe sind eigene Fortsetzungen der dort gestellten Fragen. Die Abstufung zwischen dem in Lean geprüften festen Start, der allgemeinen in Lean geprüften Quadratwurzelordnung und dem zusätzlichen rechnungsgestützten Papierbeweis ist bei jeder Weitergabe beizubehalten.
