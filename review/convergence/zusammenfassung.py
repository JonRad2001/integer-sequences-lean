"""Fasst die Zeilen von zert.c zusammen."""
import re,sys
for name in sys.argv[1:]:
    rows=[[int(x) for x in re.findall(r'-?\d+',l.replace('2D',''))] for l in open(f'records/{name}.txt') if l.startswith('D ')]
    k={'zert-offen':(1,2,4,5,7,8),'zert-grenzfall':(1,2,3,4,5,None),'quarter':(2,3,4,5,6,None)}[name]
    s=f"{name}: {len(rows)} Laeufe, {sum(r[k[0]] for r in rows)} Zustaende, laengste Gruppe {max(r[k[1]] for r in rows)}, hoechster Zwischenwert {max(r[k[2]] for r in rows)}, Ausnahmen {sum(r[k[3]] for r in rows)}, Regelbrueche {sum(r[k[4]] for r in rows)}"
    if k[5] is not None: s+=f", alle hoechstens {max(r[k[5]] for r in rows)} von H=D oder H=2D entfernt"
    print(s)
