#!/bin/sh
# Eigene Kontrollen zum Gutachten. Aufruf in diesem Ordner:  sh run.sh TEIL
# TEIL: uebergang | start | tempo | rotation | ende      (jeweils unter etwa einer Minute, hoechstens 12 Prozesse)
# Die Programme brauchen keine Kopfdateien. CC darf auf einen beliebigen C99-Compiler mit __builtin_sqrt zeigen.
CC="${CC:-cc}"
T="tmp/$1"; mkdir -p bau "$T" records; rm -f "$T"/*
bau(){ for p in "$@"; do "$CC" -std=c99 -O3 -fno-math-errno "$p.c" -o "bau/$p.exe" 2>/dev/null || { echo "Bau von $p fehlgeschlagen"; exit 1; }; done; }
case "$1" in
uebergang)
  bau huelle bogen abschnitt4; python -B enthalten_bauen.py; bau enthalten
  for i in $(seq 0 39); do echo $i; done | xargs -P 12 -I{} sh -c './bau/huelle.exe -4 1 40 {} $(( {} + 1 )) 0.0038910505836575876 1 16 8 32 > '"$T"'/h_{}.txt 2>&1'
  for i in $(seq 0 39); do cat $T/h_$i.txt; done > records/huelle.txt
  for i in 0 1 2 3 4 5 6 7 8 9 10 11; do ./bau/bogen.exe $((i*40)) $((i*40+40)) 4000 480 256 -4 1 0.00390625 2 > $T/r_$i.txt & done; wait
  { echo "alpha, rho des groessten Verhaeltnisses, F(Ende)/F(Anfang), c, d, log-Zeit dort, groesste log-Zeit"; for i in 0 1 2 3 4 5 6 7 8 9 10 11; do cat $T/r_$i.txt; done; } > records/raster.txt
  for i in 0 1 2 3 4 5 6 7; do ./bau/bogen.exe $((i*8)) $((i*8+8)) 200000 64 64 -0.1 0.2 0.40 0.56 > $T/f_$i.txt & done; wait
  { echo "wie raster.txt, Umgebung des Maximums mit Basis 200000"; for i in 0 1 2 3 4 5 6 7; do cat $T/f_$i.txt; done; } > records/raster-fein.txt
  for s in 21 22 23; do for b in 20000 100000 500000 2000000; do ./bau/enthalten.exe $s 100 $b > $T/e_${b}_$s.txt & done; done; wait
  for b in 20000 100000 500000 2000000; do cat $T/e_${b}_*.txt; done > records/enthalten.txt
  for i in 1 2 3 4 5 6; do ./bau/abschnitt4.exe $i 200 200000 0 > $T/a0_$i.txt & ./bau/abschnitt4.exe $i 200 200000 1 > $T/a1_$i.txt & done; wait; cat $T/a?_*.txt > records/abschnitt4.txt
  echo "Einschliessung: $(wc -l < records/huelle.txt) Streifen, offen: $(grep -vc 'offen 0 ' records/huelle.txt)"
  echo "Raster: groesstes Verhaeltnis $(tail -n +2 records/raster.txt | sort -k3,3 -g -r | head -1), fein $(tail -n +2 records/raster-fein.txt | sort -k3,3 -g -r | head -1)"
  cat records/enthalten.txt records/abschnitt4.txt ;;
start)
  bau starts fenster
  for i in 0 1 2 3 4 5 6 7 8 9; do b=$((i*30+30)); [ $i = 9 ] && b=301; ./bau/starts.exe 0 $((i*30)) $b 300 1000000000000 > $T/a_$i.txt & done; wait
  for i in 1 2 3 4 5 6 7 8 9 10 11 12; do ./bau/starts.exe 1 $i 100000 $((8+3*i)) 1000000000000000 > $T/z_$i.txt & done; wait
  cat $T/a_*.txt $T/z_*.txt > records/startwerte.txt
  ./bau/fenster.exe 11 20000 600 0.5 0 > $T/f01.txt & ./bau/fenster.exe 12 20000 600 3 0 > $T/f02.txt & ./bau/fenster.exe 13 6000 600 20 0 > $T/f03.txt &
  ./bau/fenster.exe 14 20000 600 3 1 > $T/f04.txt & ./bau/fenster.exe 15 3000 5000 1 0 > $T/f05.txt & ./bau/fenster.exe 16 3000 5000 4 0 > $T/f06.txt &
  ./bau/fenster.exe 17 3000 5000 3 1 > $T/f07.txt & ./bau/fenster.exe 18 300 50000 3 0 > $T/f08.txt & ./bau/fenster.exe 19 300 50000 1 1 > $T/f09.txt &
  ./bau/fenster.exe 20 300 50000 0.4 0 > $T/f10.txt & wait
  cat $T/f*.txt > records/fenster.txt; cat records/startwerte.txt records/fenster.txt ;;
tempo)
  bau tempo resonanz
  for i in 1 2 3 4 5 6 7 8 9 10; do ./bau/tempo.exe $i 20000 1000000000 > $T/t_$i.txt & done; ./bau/resonanz.exe > records/resonanz.txt & wait
  cat $T/t_*.txt > records/tempo.txt; cat records/tempo.txt records/resonanz.txt ;;
rotation)
  bau zert umgebung
  for k in 0 1 2 3 4 5 6 7 8 9 10 11; do ./bau/zert.exe 1 $((1000+k)) 1900 12 > $T/z1_$k.txt & done; wait
  for k in 0 1 2 3 4 5; do ./bau/zert.exe 1 $((100000+k)) $((100000+k)) 1 > $T/z1g_$k.txt & done
  ( for D in 100000 1000000 10000000 100000000; do ./bau/zert.exe 2 $D $((D+11)) 1 200; done > $T/z2_a.txt ) &
  ( for z in 1000 -1000 20000 -20000 300000 -300000; do ./bau/zert.exe 2 100000000 100000011 1 40 2 $z; done > $T/z2_b.txt ) &
  ./bau/zert.exe 2 5000000 5000059 1 60 > $T/z2_c.txt & wait
  cat $T/z1_*.txt $T/z1g_*.txt | sort -k2,2n > records/zert-offen.txt; cat $T/z2_*.txt > records/zert-grenzfall.txt
  i=10; for W in 3 40 1000; do for l in 22 28; do i=$((i+1)); ./bau/umgebung.exe $i 1500 1 $l $W 6000 > $T/u_$i.txt & i=$((i+1)); ./bau/umgebung.exe $i 1500 2 $l $W 6000 > $T/u_$i.txt & done; done; wait
  for W in 3 40 1000; do for l in 22 26; do i=$((i+1)); ./bau/umgebung.exe $i 1500 3 $l $W 6000 > $T/u_$i.txt & done; done
  for eta in 0.02 0.01 0.003 0.001; do i=$((i+1)); ./bau/umgebung.exe $i 1500 4 26 3 6000 $eta > $T/u_$i.txt & done; wait
  cat $T/u_*.txt | sort > records/umgebung.txt; python -B zusammenfassung.py zert-offen zert-grenzfall; cat records/umgebung.txt ;;
ende)
  bau zert endlauf
  ./bau/zert.exe 3 10000000 10000011 1 1000 12 > $T/q1.txt & ./bau/zert.exe 3 100000000 100000011 1 30000 12 > $T/q2.txt & ./bau/zert.exe 3 100000006 100000017 1 5003 12 > $T/q3.txt &
  for i in 1 2 3; do ./bau/endlauf.exe 1 $i 60000 > $T/e1_$i.txt & ./bau/endlauf.exe 2 $i 20000 > $T/e2_$i.txt & ./bau/endlauf.exe 3 $i 60000 > $T/e3_$i.txt & done; wait
  cat $T/q?.txt > records/quarter.txt; cat $T/e?_*.txt > records/endlauf.txt; python -B eintritt.py > records/eintritt.txt; python -B kleinkontrollen.py > records/kleinkontrollen.txt
  python -B zusammenfassung.py quarter; cat records/endlauf.txt records/eintritt.txt; tail -n 1 records/kleinkontrollen.txt ;;
*) echo "Teil angeben: uebergang start tempo rotation ende"; exit 2 ;;
esac
