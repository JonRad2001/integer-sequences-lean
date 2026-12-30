# Gutachten: Konvergenz für alle Startwerte von A372983

Geprüft am 30.12.2026 von Claude, unabhängig von Astra. Gegenstand ist [Convergence](../../docs/convergence/Convergence.de.md) mit den Dateien, auf die es sich stützt. Der Bericht bezieht sich auf die Fassung vom 29.12.2026 und deren Zeilennummern. Die Punkte K1 bis K6 sind in den hier veröffentlichten Texten eingearbeitet.

## 1. Ergebnis

**Der Beweis hält der Prüfung stand.** Ich habe keine Lücke, keinen logischen Zirkel und kein Gegenbeispiel gefunden. Nach meiner Prüfung ist bewiesen:

1. Für alle nichtnegativen ganzen Startwerte gilt `f(n)/√n → 1`.
2. Jede solche Folge läuft am Ende in genau einen der acht bekannten Endverläufe.

**Eine Aussage in einer Begleitdatei ist wörtlich falsch**, aber ohne Folgen für den Beweis (Punkt K1). Dazu kommen veraltete Hinweise in sechs Dateien (K2) und vier Stellen, die ein Fachgutachter klarer haben will (K3 bis K6).

**Der Status bleibt: Papierbeweis mit Rechnung.** In Lean ist nur die Quadratwurzelordnung bewiesen, nicht dieser Satz.

## 2. Korrekturen

**K1. Falsche Formulierung, [TailClassification](../../docs/convergence/TailClassification.de.md), Zeile 18.** Dort steht, nach Eintritt in einen Endverlauf gelte stets `⌊√n⌋−2 ≤ f(n) ≤ ⌊√n⌋+4`. Das stimmt für kleine `n` nicht. `(1,1,11)` ist selbst einer der acht Repräsentanten und hat `f(104)=7` (erlaubt wäre mindestens 8) und `f(107)=15` (erlaubt wäre höchstens 14).
Vorschlag: „Für alle `n ≥ 108`, ab denen die Folge in einem dieser Endverläufe liegt, gilt …“. Bis 200.000 habe ich nachgerechnet, dass kein Repräsentant ab 108 mehr verletzt. Ab 196 gilt es nach [InitialValues](../../docs/InitialValues.md) ohnehin. Der Beweis benutzt die Schranken nur für große `n`.

**K2. Fehlende Verweise zur Reichweite.** [Rotation](../../docs/convergence/Rotation.de.md) Zeile 14, [Basin](../../docs/convergence/Basin.de.md) Zeile 14 und [InitialValues](../../docs/InitialValues.md) Zeile 31 nennen den allgemeinen Fall noch offen. [Bounded](../../docs/convergence/Bounded.de.md) Zeile 9, [TailClassification](../../docs/convergence/TailClassification.de.md) Zeile 38 und `A372983AllStarts.md` (hier nicht enthalten) Zeile 16 sagen, dass ihr Satz ihn nicht entscheidet. Letzteres stimmt, führt Leser jetzt aber in die Irre.
Vorschlag für alle sechs: „Diese Datei allein entscheidet das nicht. Siehe A372983Convergence.md.“

**K3. Rationale Werte von `X²`, [Convergence](../../docs/convergence/Convergence.de.md), Zeilen 85 und 219.** Der Text sollte offen sagen, dass die Ratengesetze nur für fast jeden Kurvenparameter gelten. Bei `X²=q/p` (gekürzt) sind alle `PY−QX` Vielfache von `X/q`. Für `β > X(1−1/q)` hat (9) dann gar keine Lösung. Bei `Y/X=2` ist das für jedes `β>0` so. Auch die Konstante aus 2.1 ist nahe an solchen Werten nicht gleichmäßig. Das ist keine Lücke, denn Abschnitt 3.1 behandelt diese Werte als Nullmenge. An sechs rationalen Verhältnissen habe ich nachgemessen, dass die Restbewegung ungefähr wie `m^(−1/2)` verschwindet.

**K4. Reihenfolge der Wahl, Zeilen 99 und 227.** Klarer wäre: erst einen irrationalen Wert im durchlaufenen Stück wählen, dann `e` und die endliche Liste der `(p,q)`, dann die Umgebung so klein, dass alle strikten Ungleichungen bleiben, zuletzt `n→∞`.

**K5. „Kleinste nachgewiesene Differenz“, Zeile 397.** Der Wert `6145492014/(10S²)` ist nur etwa `8,7·10⁻⁶`. Das wirkt, als hinge der Beweis an einem Haar. Es ist aber nur die Reserve eines einzelnen Kastens, weil die Zerlegung beim ersten Erfolg aufhört. In direkten Rechnungen liegt das größte Verhältnis `F(Ende)/F(Anfang)` bei etwa 0,954. Ein Satz dazu hilft.

**K6. Feste Lage im Fenster, Abschnitte 6.1 und 6.2.** Bitte ausdrücklich sagen: In einem Fenster der Länge `O(√n)` gibt es nur beschränkt viele Ereignisse, also ändert sich die normierte Lage nur um `o(1)`. Die Zählung läuft mit vorgemerkten Werten, die von den echten nur um `O(1)` abweichen.

## 3. Was ich von Hand nachgerechnet habe

| Teil | Kern der Prüfung | Befund |
|---|---|---|
| Convergence 1 und 2 | Rollen der sechs Plätze, Existenz von `(p,q)`, Rückkehrregel (9) und (10), Schranken (12), Grenzfall `β=X` | richtig |
| Convergence 3 | gemeinsamer Kurvenparameter, doppelter Grenzübergang, Ableitungen fast überall, Verhalten in der Kontaktschicht, Endkontakte | richtig |
| Convergence 4 | Faktor 1/3, 96/49, 2/9, beide negativen Fälle, lückenloser Anschluss an Abschnitt 5 | richtig |
| Convergence 5 | Bedeutung der Intervalle, Programm Zeile für Zeile, Rückfall bei `P>16`, Ecken und Minimum, Überlauf, Randkästen `α=−4`, `α=1`, `ρ=2` | richtig und vollständig |
| Convergence 6 und 7 | gekoppelte Skalierung nahe dem Dreifachkontakt, `λ=2` von beiden Seiten, (17) bis (21), Eintritt in die Umgebung von innen und außen | richtig |
| Basin, Rotation | Anziehungsbereich, lokale Regeln, Spannweiten, Fristen, `restrict` verwirft keinen möglichen Pfad | richtig |
| Quarter, Bounded, TailClassification | alle Ungleichungen, Übergang der Phasen, Schranke 220, Schranke 280 | richtig, außer K1 |

**Kein Zirkel.** Die Kette lautet: Quadratwurzelordnung (Lean), dann Basin mit dem ersten Zertifikat aus Rotation, dann Convergence. Aus Rotation werden nur Aussagen über endliche Fenster benutzt, nicht der dortige Satz über konvergente Restklassen. Quarter, Bounded und TailClassification setzen die Konvergenz voraus und werden nur für die Folgerung der acht Endverläufe gebraucht.

**Der Beweis beweist nicht zu viel.** Ohne Abrundung schwankt `b_n/√n` in vier Proben bis `n=10⁶` weiter stark, im weitesten Fall zwischen 0,2 und 4,9. Der Beweis benutzt die Ganzzahligkeit an jeder entscheidenden Stelle.

## 4. Eigene Rechnungen

Alle Programme sind neu geschrieben und gehen, wo möglich, einen anderen Weg als das Original. Nur `enthalten.c` und `endlauf.c` binden Originalcode ein, um ihn direkt zu vergleichen.

| Kontrolle | Umfang | Ergebnis |
|---|---|---|
| `huelle.c`, eigene Einschließung mit anderem Kurvenparameter und anderen Koordinaten | ganzer Bereich `α∈[−4,1]`, `g0≥1/256` | 17.496 Kästen, 0 offen |
| `bogen.c`, ganze Übergänge mit der Originalrekursion | 126.976 Übergänge | kein Fehlschlag, größtes Verhältnis 0,9543 |
| `enthalten.c`, liegt der echte Endkontakt in beiden Einschließungen? | 1.200 Übergänge | Abweichung höchstens 0,029 bei Größe 20.000, höchstens 0,0008 bei 2 Millionen |
| `abschnitt4.c`, Schranken aus Abschnitt 4 | 2.400 Übergänge | `(c−a)/(a−d)` höchstens 0,3207 statt 1/3, Verlust mindestens 2,2-mal so groß wie behauptet |
| `tempo.c`, Ratengesetze | 29.050 langsame, 126.983 schnelle Fenster | 0 Verstöße |
| `zert.c`, Rotation `1<λ<2` | 362.585.456 echte Zustände | längste Gruppe 50 (Zertifikat 51), höchster Wert 12 (13) |
| `zert.c`, Rotation `λ=2` | 3.636.168 echte Zustände | längste Gruppe 39 (44), höchster Wert 17 (21) |
| `umgebung.c`, lokale Aussagen für Abschnitt 6 | 198 Millionen Ereignisse | alle Schranken eingehalten, auch für `λ=2±0,02` |
| `zert.c`, Quarter | 202.176 echte Zustände | längste Gruppe 38 (41), höchster Wert 12 (13) |
| `endlauf.c`, Phasenübergang gegen die Originalrekursion | 180.000 Vergleiche | 0 Abweichungen |
| `endlauf.c`, Ausschluss großer Zustände | 180.000 Zustände | kleineres `Q` nach höchstens 9 Phasen (Zertifikat 9) |
| `kleinkontrollen.py`, Konstanten | 20 Prüfungen, fast alle exakt | alle bestanden |

Bei `zert.c` für `1<λ<2` brechen die lokalen Regeln nur in Zuständen, deren `H` höchstens 7 von `D` oder `2D` entfernt ist. Dort behauptet der Text nichts, denn er gilt für festes `λ` und große `D`.

Die Originalprogramme habe ich ebenfalls laufen lassen. Alle liefern genau die Zahlen aus den Texten: `Crossings` (Stufe 7 mit 2268 von 2268, Überlaufkontrolle an), `Rotation`, `Quarter`, `Tails` (22.188.041 Starts), `LargeTails` (15.552 Starts) und die drei `verify`-Skripte.

## 5. Suche nach Gegenbeispielen

* Alle 27.270.901 Startwerte von 0 bis 300: jeder ist vor `n=576` in einem der acht Endverläufe.
* 1,2 Millionen zufällige Startwerte bis `2⁴⁴`: jeder spätestens vor `n=1296`.
* 75.900 künstliche späte Fenster mit stark ungleichen Werten: jedes endet in einem der acht Endverläufe.

## 6. Vorarbeiten

Einen Beweis oder einen Satz für beliebige Startwerte habe ich nicht gefunden.

* [OEIS A372983](https://oeis.org/A372983) stellt die Frage nur für `(1,2,4)`. [A372984](https://oeis.org/A372984) hat andere Startwerte und keine Aussage zum Wachstum.
* [Cima, Gasull, Mañosa 2006](https://arxiv.org/abs/math/0612407) untersuchen `x(k+3)=(a+x(k+1)+x(k+2))/x(k)` mit festem `a` und ohne Abrundung.
* [Grammaticos, Ramani, Willox 2026](https://arxiv.org/abs/2603.24871) zeigen, dass die Lyness-Abbildung in Standardform nur für `N=2` integrabel nichtautonom fortgesetzt werden kann. Unsere Rekursion gehört zu `N=3`. Abrundung und Wachstum kommen dort nicht vor. Die Arbeit ist als Einordnung zitierbar.

## 7. Grenzen dieser Prüfung

* Es ist eine Prüfung durch eine KI, kein menschliches Fachgutachten und kein formaler Beweis.
* Lean habe ich nicht selbst laufen lassen. Ich habe die Aussage `A372983.Order.arbitrary_starts` gelesen, sie passt genau. Das vorhandene Protokoll nennt nur `propext`, `Classical.choice` und `Quot.sound`.
* `huelle.c` rechnet mit Gleitkommazahlen und einem Sicherheitszuschlag von `10⁻¹²`. Es ist eine unabhängige Kontrolle, kein zweites strenges Zertifikat.
* Die vollständige Liste der 22.188.041 Endzustände habe ich nur mit dem Originalprogramm wiederholt. Seine Übergangsregel habe ich an 180.000 Fällen gegen die Originalrekursion geprüft.
* Die Literatursuche bestand aus wenigen Websuchen, ohne zbMATH und MathSciNet.

## 8. Wiederholen

Im Ordner dieses Berichts, jeder Teil braucht unter einer Minute:

~~~sh
sh run.sh uebergang
sh run.sh rotation
sh run.sh ende
sh run.sh start
sh run.sh tempo
python -B ohne_rundung.py
~~~

Die Ergebnisse stehen in [records](records). Die Originalprogramme liegen in [tests/convergence](../../tests/convergence), ihre Ausgaben heißen `records/original-*.txt`.
