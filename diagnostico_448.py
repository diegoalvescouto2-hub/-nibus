"""Mostra os trajetos da linha 448 e qual deles o app usa.
Rodar na mesma pasta do onibus_rio.py:  python diagnostico_448.py
"""
import csv, io, zipfile
from collections import Counter
import requests
from onibus_rio import ESTATICO

LINHA = "448"

r = requests.get(ESTATICO, timeout=90)
r.raise_for_status()
z = zipfile.ZipFile(io.BytesIO(r.content))


def ler(nome):
    return csv.DictReader(io.TextIOWrapper(z.open(nome), "utf-8-sig"))


nomes = {x["route_id"]: x["route_short_name"].upper() for x in ler("routes.txt")}
ids = {i for i, n in nomes.items() if n == LINHA}
if not ids:
    print("Não há linha", LINHA, "nos dados. Parecidas:",
          sorted({n for n in nomes.values() if LINHA in n}))
    raise SystemExit

viagens = [x for x in ler("trips.txt") if x["route_id"] in ids]
formas = Counter((x.get("direction_id") or "0", x.get("shape_id")) for x in viagens)
usados = set()
for (sentido, forma), n in formas.most_common():
    exemplo = next(x for x in viagens if x.get("shape_id") == forma
                   and (x.get("direction_id") or "0") == sentido)
    marca = "IGNORADO" if sentido in usados else "USADO"
    usados.add(sentido)
    print(f"{marca:8} sentido {sentido} | trajeto {forma} | {n} viagens | "
          f"{exemplo.get('trip_headsign')}")
if not viagens:
    print("A linha existe, mas não tem nenhuma viagem cadastrada.")
