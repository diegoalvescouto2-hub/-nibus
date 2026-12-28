"""Onde está meu ônibus: linhas municipais e BRT do Rio.
Instalar:  pip install requests gtfs-realtime-bindings
Rodar:     python onibus_rio.py   e abrir http://localhost:8000
Dados: SMTR / Prefeitura do Rio (data.rio), CC BY 4.0
"""
import csv, io, json, math, os, struct, threading, time, unicodedata, zipfile, zlib
from collections import Counter, deque
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlparse, parse_qs, quote
import re
from datetime import datetime, timezone
import requests
from google.transit import gtfs_realtime_pb2

BASE = "https://dados.mobilidade.rio/gtfs"
FEEDS = [BASE + f"/realtime/{tipo}/vehicle-positions" for tipo in ("onibus", "brt")]
ESTATICO = BASE + "/schedule"

rotas, viagens = {}, {}  # route_id -> linha; trip_id -> (route_id, sentido)
caras = set()            # linhas com tarifa mais alta (frescões)
linhas = {}              # linha -> {sentido: {nome, trajeto, acum, paradas}}
historico, sentidos = {}, {}
pontos_idx = {}          # stop_id -> {nome, lat, lon, linhas: [(linha, sentido, metros)]}
locais, trava_local, ultima_local = {}, threading.Lock(), [0]
cache = {"t": 0, "onibus": []}
ultimo_feed = {}  # url -> (hora, entidades) da última resposta com dados
# chave gratuita opcional do mapa: carto.com/basemaps/apikey
CHAVE = "".join(c for c in os.environ.get("CARTO_KEY", "") if c.isalnum() or c in "-_.")
trava = threading.Lock()
trava_transito = threading.Lock()  # separada: o mapa não espera a consulta à Prefeitura
ARQUIVO_TRANSITO = "transito.json"  # medições recentes, para sobreviver a um reinício
# trânsito medido pelos próprios ônibus
JANELA = 600             # segundos: só vale o que foi medido nos últimos 10 min
transito = {}            # (quadrado, direção) -> deque de (hora, carro, km/h, de, para)
andando = {}             # carro -> (hora, linha, direção, de, para) do último movimento
ruas, finais = {}, {}    # linha -> quadradinhos do trajeto / pontas do trajeto
linhas_brt = set()
# último sinal de cada linha e rastro recente dos carros (para medir o intervalo)
visto, rastro, INICIO = {}, {}, time.time()
JANELA_INTERVALO = 5400  # segundos: passagens dos últimos 90 min
# estimativa de tempo (m/s): ônibus sem medição, BRT e caminhada
V_ONIBUS, V_BRT, V_PE = 4.7, 7.0, 1.2
ESPERA_SEM_GPS = 15      # minutos, quando não há previsão do 1º ônibus
ESPERA_TROCA = 10        # minutos na baldeação, sem previsão nem intervalo medido
FOLGA_TROCA = 2          # minutos de margem para não contar com um ônibus em cima da hora


def metros(a, b):
    x = (b[1] - a[1]) * 111320 * math.cos(math.radians(a[0]))
    return math.hypot(x, (b[0] - a[0]) * 110540)


def projetar(s, p, inicio=0, janela=1e9):
    """(metros percorridos no trajeto, distância até ele, índice do trecho)."""
    t, ac = s["trajeto"], s["acum"]
    k = math.cos(math.radians(p[0])) * 111320
    melhor = (0, 1e9, inicio)
    for i in range(inicio, len(t) - 1):
        if ac[i] > ac[inicio] + janela:
            break
        ax, ay = (t[i][1] - p[1]) * k, (t[i][0] - p[0]) * 110540
        dx, dy = (t[i+1][1] - t[i][1]) * k, (t[i+1][0] - t[i][0]) * 110540
        u = max(0, min(1, -(ax*dx + ay*dy) / (dx*dx + dy*dy or 1)))
        d = math.hypot(ax + u*dx, ay + u*dy)
        if d < melhor[1]:
            melhor = (ac[i] + u * (ac[i+1] - ac[i]), d, i)
    return melhor


def quadrado(lat, lon, lado=.0045):  # ~500 m
    return int(lat // lado), int(lon // lado)


def preparar_transito():
    """Guarda por onde cada linha passa e onde ficam os finais (para ignorar ônibus parado lá)."""
    for linha, formas in linhas.items():
        for s in formas.values():
            t = s["trajeto"]
            finais.setdefault(linha, []).extend((t[0], t[-1]))
            celulas = ruas.setdefault(linha, set())
            for a, b in zip(t, t[1:]):
                n = int(metros(a, b) // 80) + 1
                for i in range(n + 1):
                    celulas.add(quadrado(a[0] + (b[0]-a[0])*i/n, a[1] + (b[1]-a[1])*i/n, .0015))


def medir(linha, carro, antes, depois):
    """Registra a velocidade entre duas posições (hora, lat, lon) do mesmo ônibus."""
    dt = depois[0] - antes[0]
    if not 15 <= dt <= 180:
        return
    a, b = antes[1:3], depois[1:3]
    perto_de = ruas.get(linha, ())
    if any(quadrado(*p, .0015) not in perto_de for p in (a, b)):
        return  # fora do trajeto: garagem, desvio ou GPS ruim
    if any(metros(p, f) < 300 for p in (a, b) for f in finais.get(linha, ())):
        return  # no ponto final, parado não quer dizer trânsito
    d = metros(a, b)
    kmh = d / dt * 3.6
    if kmh > 90:  # salto do GPS
        return
    if d < 25:
        # parado não tem direção: usa a do último movimento, senão o engarrafamento some
        ultimo = andando.get(carro)
        if not ultimo or ultimo[1] != linha or depois[0] - ultimo[0] > JANELA:
            return
        _, _, direcao, de, para = ultimo
        onde = b
    else:
        rumo = math.degrees(math.atan2((b[1]-a[1]) * math.cos(math.radians(a[0])), b[0]-a[0])) % 360
        direcao, de, para = int((rumo + 45) // 90) % 4, a, b
        andando[carro] = (depois[0], linha, direcao, a, b)
        onde = (a[0]+b[0]) / 2, (a[1]+b[1]) / 2
    chave = quadrado(*onde), direcao
    with trava_transito:
        transito.setdefault(chave, deque(maxlen=40)).append((depois[0], carro, kmh, de, para))


def ver_transito():
    agora, saida = time.time(), []
    with trava_transito:
        for chave, fila in list(transito.items()):
            v = [x for x in fila if agora - x[0] <= JANELA]
            if not v:
                del transito[chave]
                continue
            if len({x[1] for x in v}) < 2 or len(v) < 3:
                continue  # um ônibus só não representa a rua
            kmh = sorted(x[2] for x in v)[len(v) // 2]  # mediana
            media = lambda i: [round(sum(x[i][k] for x in v) / len(v), 5) for k in (0, 1)]
            saida.append({"de": media(3), "para": media(4), "kmh": round(kmh),
                          "nivel": "lento" if kmh < 10 else "moderado" if kmh < 18 else "livre"})
    return saida


def velocidades():
    """(quadrado, direção) -> m/s medidos agora."""
    agora, saida = time.time(), {}
    with trava_transito:
        for chave, fila in transito.items():
            v = [x for x in fila if agora - x[0] <= JANELA]
            if len(v) >= 3 and len({x[1] for x in v}) >= 2:
                saida[chave] = max(1.5, sorted(x[2] for x in v)[len(v) // 2] / 3.6)
    return saida


def tempo_onibus(linha, pontos, vel, padrao=V_ONIBUS):
    """(segundos no ônibus, metros com trânsito medido, metros totais)."""
    seg = medido = total = 0
    for a, b in zip(pontos, pontos[1:]):
        d = metros(a, b)
        total += d
        if linha in linhas_brt:
            seg += d / V_BRT
            continue
        rumo = math.degrees(math.atan2((b[1]-a[1]) * math.cos(math.radians(a[0])), b[0]-a[0])) % 360
        quadrante, n = int((rumo + 45) // 90) % 4, int(d // 200) + 1
        for i in range(n):  # trechos longos cruzam mais de um quadrado
            f = (i + .5) / n
            v = vel.get((quadrado(a[0] + (b[0]-a[0])*f, a[1] + (b[1]-a[1])*f), quadrante))
            seg += d / n / (v or padrao)
            medido += d / n if v else 0
    return seg, medido, total


def ordenar_por_tempo(opcoes):
    """Estima a duração de porta a porta e põe primeiro a que chega mais cedo ao destino."""
    vel = velocidades()
    for o in opcoes:
        a_pe = o["ate"] / V_PE / 60
        # só serve o ônibus que passa depois de você chegar ao ponto
        o["min"] = [m for m in o["min"] if m >= math.ceil(a_pe)][:3]
        embarque = max(a_pe, o["min"][0]) if o["min"] else a_pe + ESPERA_SEM_GPS
        seg, medido, total = tempo_onibus(o["linha"], o["trecho"], vel)
        duracao = embarque + seg / 60 + o["depois"] / V_PE / 60
        b = o.get("troca")
        if b:
            # quando você chega ao 2º ponto, qual ônibus da 2ª linha ainda dá para pegar?
            chego = embarque + seg / 60 + b["ape"] / V_PE / 60
            previstos = b.pop("_min")
            servem = [m for m in previstos if m >= chego + FOLGA_TROCA]
            perdidos = [m for m in previstos if m < chego + FOLGA_TROCA]
            meio_intervalo = b.pop("_intervalo")
            if servem:
                espera, b["fonte"] = servem[0] - chego, "gps"
            elif meio_intervalo:
                espera, b["fonte"] = meio_intervalo / 2, "intervalo"
            else:
                espera, b["fonte"] = ESPERA_TROCA, "presumida"
            b["chego"], b["espera"] = round(chego), round(espera)
            b["passa"] = servem[0] if servem else None
            b["perde"] = perdidos[-1] if perdidos else None
            s2, m2, t2 = tempo_onibus(b["linha"], b["trecho"], vel)
            medido, total = medido + m2, total + t2
            duracao += b["ape"] / V_PE / 60 + espera + s2 / 60
        o["total"] = round(duracao)
        o["medido"] = round(100 * medido / total) if total else 0
        o["sem_previsao"] = not o["min"]
    return sorted(opcoes, key=chegada)


def chegada(o):
    """Ordem das opções: chega antes; no empate, a que não depende de troca."""
    return o["total"], "troca" in o, o["sem_previsao"]


def salvar_transito():
    with trava_transito:
        dados = [(c, d, list(f)) for (c, d), f in transito.items()]
    try:
        with open(ARQUIVO_TRANSITO + ".tmp", "w") as arq:
            json.dump(dados, arq)
        os.replace(ARQUIVO_TRANSITO + ".tmp", ARQUIVO_TRANSITO)
    except OSError as e:
        print("Aviso: não salvei o trânsito:", e)


def carregar_transito():
    try:
        with open(ARQUIVO_TRANSITO) as arq:
            for c, d, f in json.load(arq):
                transito[tuple(c), d] = deque(map(tuple, f), maxlen=40)
    except (OSError, ValueError):
        pass  # primeira vez, ou arquivo estragado: começa vazio


def coletar():
    """Consulta o GPS mesmo sem ninguém com o app aberto, para ter o que medir."""
    while True:
        try:
            posicoes()
            salvar_transito()
        except Exception as e:
            print("Erro na coleta:", e)
        time.sleep(30)


def carregar_linhas():
    try:
        r = requests.get(ESTATICO, timeout=90)
        r.raise_for_status()
        z = zipfile.ZipFile(io.BytesIO(r.content))
        def ler(nome):
            return csv.DictReader(io.TextIOWrapper(z.open(nome), "utf-8-sig"))
        for x in ler("routes.txt"):
            rotas[x["route_id"]] = x["route_short_name"].upper()
            if x.get("route_type") == "200":  # 200 = frescão nos dados da SMTR
                caras.add(rotas[x["route_id"]])
        try:  # pega também outras linhas com preço acima da tarifa mais comum
            precos = {x["fare_id"]: float(x["price"]) for x in ler("fare_attributes.txt")}
            tarifas = {x["route_id"]: precos[x["fare_id"]] for x in ler("fare_rules.txt")
                       if x.get("route_id") in rotas and x["fare_id"] in precos}
            comum = Counter(tarifas.values()).most_common(1)[0][0]
            caras.update(rotas[r] for r, v in tarifas.items() if v > comum)
        except Exception as e:
            print("Aviso: sem dados de tarifa:", e)
        modelos = {}  # (linha, sentido) -> viagens
        for x in ler("trips.txt"):
            sentido = x.get("direction_id") or "0"
            viagens[x["trip_id"]] = (x["route_id"], sentido)
            modelos.setdefault((rotas.get(x["route_id"], ""), sentido), []).append(x)
        print(f"{len(rotas)} linhas carregadas ({len(caras)} com tarifa mais alta).")
    except Exception as e:
        print("Aviso: não consegui carregar a lista de linhas:", e)
        return
    try:  # trajetos e pontos; sem eles o mapa continua funcionando
        escolhidas = {}
        for chave, lista in modelos.items():  # usa o trajeto mais frequente
            forma = Counter(x.get("shape_id") for x in lista).most_common(1)[0][0]
            escolhidas[chave] = next(x for x in lista if x.get("shape_id") == forma)
        formas = {x.get("shape_id"): [] for x in escolhidas.values()}
        for x in ler("shapes.txt"):
            if x["shape_id"] in formas:
                formas[x["shape_id"]].append((int(x["shape_pt_sequence"]),
                    float(x["shape_pt_lat"]), float(x["shape_pt_lon"])))
        pontos = {x["stop_id"]: (x["stop_name"], float(x["stop_lat"]), float(x["stop_lon"]))
                  for x in ler("stops.txt") if x["stop_lat"]}
        horarios = {x["trip_id"]: [] for x in escolhidas.values()}
        for x in ler("stop_times.txt"):
            if x["trip_id"] in horarios:
                horarios[x["trip_id"]].append((int(x["stop_sequence"]), x["stop_id"]))
        for (linha, sentido), v in escolhidas.items():
            t = [p[1:] for p in sorted(formas.get(v.get("shape_id"), []))]
            if len(t) < 2:
                continue
            acum = [0]
            for a, b in zip(t, t[1:]):
                acum.append(acum[-1] + metros(a, b))
            s = {"trajeto": t, "acum": acum, "paradas": []}
            i = 0
            for _, pid in sorted(horarios[v["trip_id"]]):
                if pid not in pontos:
                    continue
                nome, lat, lon = pontos[pid]
                m, d, j = projetar(s, (lat, lon), i, 3000)
                if d > 100:
                    m, d, j = projetar(s, (lat, lon), i)
                i = j
                s["paradas"].append({"id": pid, "nome": nome, "lat": lat, "lon": lon, "m": round(m)})
            fim = s["paradas"][-1]["nome"] if s["paradas"] else ""
            s["nome"] = v.get("trip_headsign") or fim or ("Ida" if sentido == "0" else "Volta")
            linhas.setdefault(linha, {})[sentido] = s
        indexar()
        preparar_transito()
        print(f"Trajetos de {len(linhas)} linhas prontos.")
    except Exception as e:
        print("Aviso: não consegui montar os trajetos:", e)


# fontes extras de GPS, para pegar ônibus que faltam no feed principal
EXTRAS = (  # nome, endereço, parâmetros de início e fim
    ("gps2", "https://its.mobilidade.rio/v1/geolocalizacao/veiculos", "datetime_inicio", "datetime_fim"),
    ("conecta", "https://dados.mobilidade.rio/sppo/conecta/gps", "dataInicial", "dataFinal"),
)
situacao_extras = {}  # nome -> texto para o diagnóstico


def converter(x, fonte, agora):
    """Registro JSON -> ônibus no formato do app, ou None se não servir."""
    try:
        t = datetime.fromisoformat(str(x["datetime"]).replace("Z", "+00:00"))
        hora = (t if t.tzinfo else t.replace(tzinfo=timezone.utc)).timestamp()
        # a Conecta manda horário de Brasília marcado como se fosse UTC
        if fonte == "conecta" and hora + 10800 <= agora + 120:
            hora += 10800
        lat = float(str(x["latitude"]).replace(",", "."))
        lon = float(str(x["longitude"]).replace(",", "."))
        linha, carro = str(x.get("servico") or "").strip().upper(), str(x.get("id_veiculo") or "").strip()
        if not linha or not carro or not -300 < agora - hora < 300:
            return None
        def numero(k):
            try:
                return float(str(x.get(k)).replace(",", "."))
            except ValueError:
                return None
        sentido = str(x.get("sentido"))
        return {"linha": linha, "carro": carro, "lat": lat, "lon": lon, "hora": int(hora),
                "vel": round(numero("velocidade") or 0), "rumo": numero("direcao"),
                "sentido": {"0": "0", "1": "1", "I": "0", "V": "1"}.get(sentido.upper())}
    except (KeyError, TypeError, ValueError, AttributeError):
        return None


def ler_paginas(url, params):
    """Segue o cursor até a última página."""
    registros, cursor = [], None
    for _ in range(20):
        r = requests.get(url, params=dict(params, cursor=cursor) if cursor else params, timeout=10)
        r.raise_for_status()
        dados = r.json()
        if not isinstance(dados, dict):
            return registros + dados
        registros += dados.get("data") or dados.get("veiculos") or dados.get("registros") or []
        cursor = dados.get("next_cursor")
        if not cursor:
            break
    return registros


def buscar_extras():
    agora, saida = time.time(), []
    iso = lambda t: datetime.fromtimestamp(t, timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    for fonte, url, ini, fim in EXTRAS:
        try:
            if fonte == "gps2":  # entrega um minuto por consulta: pede o atual e os 2 anteriores
                dados = []
                for n in range(3):
                    dados += ler_paginas(url, {"limit": 5000, "minuto_utc": iso((agora // 60 - n) * 60)})
            else:
                dados = ler_paginas(url, {ini: iso(agora - 180), fim: iso(agora)})
            bons = [o for o in (converter(x, fonte, agora) for x in dados) if o]
            situacao_extras[fonte] = f"{len(dados)} registros, {len(bons)} aproveitados"
            saida.extend(bons)
        except Exception as e:
            situacao_extras[fonte] = f"erro: {e}"
            print("Erro na fonte extra", fonte, e)
    return saida


def posicoes():
    with trava:  # no máximo uma consulta à Prefeitura a cada 10 s
        if time.time() - cache["t"] < 10:
            return cache["onibus"]
        entidades, erros = [], []
        for url in FEEDS:  # se um dos feeds falhar, mostra o outro
            try:
                r = requests.get(url, timeout=20)
                r.raise_for_status()
                feed = gtfs_realtime_pb2.FeedMessage()
                feed.ParseFromString(r.content)
                if feed.entity:
                    ultimo_feed[url] = (time.time(), list(feed.entity))
            except Exception as e:
                print("Erro no feed", url, e)
                erros.append(e)
            hora, itens = ultimo_feed.get(url, (0, []))
            if time.time() - hora < 180:
                entidades.extend((e, "/brt/" in url) for e in itens)
        if len(erros) == len(FEEDS) and not entidades:
            raise erros[0]
        lista, brutos = [], []
        for e, brt in entidades:
            if not e.HasField("vehicle"):
                continue
            v = e.vehicle
            rid_viagem, sentido = viagens.get(v.trip.trip_id, ("", None))
            if v.trip.HasField("direction_id"):
                sentido = str(v.trip.direction_id)
            rid = v.trip.route_id
            if rid not in rotas:  # id ausente ou desconhecido: usa o da viagem
                rid = rid_viagem or rid
            nome = rotas.get(rid)
            if not nome:  # código fora da lista, ex.: O0874AAA0A -> 874
                achou = re.fullmatch(r"O0(\d{3}|LECD\d+)AAA0A", rid)
                nome = achou.group(1) if achou else rid
            o = {"linha": nome.upper(), "carro": v.vehicle.label or v.vehicle.id,
                 "lat": v.position.latitude, "lon": v.position.longitude,
                 "vel": round(v.position.speed), "hora": v.timestamp, "sentido": sentido,
                 "rumo": v.position.bearing if v.position.HasField("bearing") else None}
            brutos.append((o, brt))
        # junta as fontes: para cada carro, vale a posição mais recente
        por_carro = {o["carro"]: (o, brt) for o, brt in brutos}
        for o in buscar_extras():
            atual = por_carro.get(o["carro"])
            if not atual or o["hora"] > atual[0]["hora"]:
                if atual and atual[0]["linha"] == o["linha"] and o["sentido"] is None:
                    o["sentido"] = atual[0]["sentido"]
                por_carro[o["carro"]] = (o, atual[1] if atual else False)
        for o, brt in por_carro.values():
            if brt:
                linhas_brt.add(o["linha"])
            h = historico.setdefault(o["carro"], deque(maxlen=16))
            if h and (h[-1][3] != o["linha"] or o["hora"] - h[-1][0] > 600):
                h.clear()
                sentidos.pop(o["carro"], None)
            if not h or o["hora"] >= h[-1][0] + 15:  # histórico espaçado para medir o trânsito
                if h and not brt:
                    medir(o["linha"], o["carro"], h[-1][:3], (o["hora"], o["lat"], o["lon"]))
                h.append((o["hora"], o["lat"], o["lon"], o["linha"]))
            anotar(o)
            lista.append(o)
        cache.update(t=time.time(), onibus=lista)
        return lista


def anotar(o):
    """Guarda o último sinal da linha e o rastro do carro (chamar com a trava)."""
    hora = min(o["hora"], time.time())
    if not hora:
        return
    visto[o["linha"]] = max(hora, visto.get(o["linha"], 0))
    r = rastro.setdefault(o["linha"], {}).setdefault(o["carro"], deque(maxlen=120))
    if not r or hora - r[-1][0] >= 45:
        r.append((hora, o["lat"], o["lon"], o["sentido"]))


def intervalo(linha, sentido, m=None):
    """(mediana em minutos entre passagens num ponto do trajeto, nº de passagens)."""
    s = linhas.get(linha, {}).get(sentido)
    if not s:
        return None, 0
    if m is None:  # sem ponto escolhido: mede no meio do trajeto
        m = s["acum"][-1] / 2
    ref = trecho(s, m, m)[0]
    with trava:
        carros = [list(r) for r in rastro.get(linha, {}).values()]
    limite, passagens = time.time() - JANELA_INTERVALO, []
    for r in carros:
        ultima = 0
        for a, b in zip(r, r[1:]):
            if a[0] < limite or b[0] - a[0] > 300 or b[3] not in (sentido, None):
                continue
            if min(metros(ref, a[1:3]), metros(ref, b[1:3])) > 3000:
                continue
            m0, d0, _ = projetar(s, a[1:3])
            m1, d1, _ = projetar(s, b[1:3])
            if d0 < 150 and d1 < 150 and m0 < m <= m1 and m1 - m0 < 4000:
                hora = a[0] + (b[0] - a[0]) * (m - m0) / (m1 - m0)
                if hora - ultima > 600:
                    passagens.append(hora)
                    ultima = hora
    passagens.sort()
    difs = sorted(b - a for a, b in zip(passagens, passagens[1:]))
    if len(difs) < 2:
        return None, len(passagens)
    meio = (difs[(len(difs) - 1) // 2] + difs[len(difs) // 2]) / 2
    return round(meio / 60), len(passagens)


def ao_redor(lat, lon, raio=1000):
    """Ônibus de todas as linhas a até `raio` metros, do mais perto ao mais longe."""
    achados = []
    for o in posicoes():
        if time.time() - o["hora"] < 180:
            d = metros((lat, lon), (o["lat"], o["lon"]))
            if d <= raio:
                achados.append(dict(o, dist=round(d)))
    return sorted(achados, key=lambda o: o["dist"])[:150]


def detalhar(o):
    """Completa sentido, rumo, posição no trajeto e velocidade média."""
    o = dict(o, m=None, media=None)
    with trava:
        h = list(historico.get(o["carro"], []))
    formas = linhas.get(o["linha"], {})
    atual = (o["lat"], o["lon"])
    antes = next((p for p in reversed(h) if metros(p[1:3], atual) > 30), None)
    if antes and o["rumo"] is None:
        dx = (o["lon"] - antes[2]) * math.cos(math.radians(o["lat"]))
        o["rumo"] = math.degrees(math.atan2(dx, o["lat"] - antes[1])) % 360
    if o["sentido"] is None and h:  # deduz pelo sentido em que ele avançou
        avancos = []
        for k, s in formas.items():
            m0, d0, _ = projetar(s, h[0][1:3])
            m1, d1, _ = projetar(s, atual)
            if d0 < 150 and d1 < 150 and m1 - m0 > 150:
                avancos.append((m1 - m0, k))
        if avancos:
            sentidos[o["carro"]] = max(avancos)[1]
        o["sentido"] = sentidos.get(o["carro"])
    s = formas.get(o["sentido"])
    if s:
        m, d, _ = projetar(s, atual)
        if d < 150:
            o["m"] = round(m)
            if len(h) > 1 and o["hora"] - h[0][0] >= 90:
                andou = m - projetar(s, h[0][1:3])[0]
                if andou > 0:
                    o["media"] = andou / (o["hora"] - h[0][0])  # m/s
    return o


def indexar():
    pontos_idx.clear()
    for linha, formas in linhas.items():
        for sentido, s in formas.items():
            for p in s["paradas"]:
                x = pontos_idx.setdefault(p["id"], {"id": p["id"], "nome": p["nome"],
                    "lat": p["lat"], "lon": p["lon"], "linhas": []})
                x["linhas"].append((linha, sentido, p["m"]))


def proximos(raio, lugar):
    achados = [(metros(lugar, (p["lat"], p["lon"])), p) for p in pontos_idx.values()]
    return sorted((a for a in achados if a[0] <= raio), key=lambda a: a[0])


def chegadas(pedidos, quantos=3):
    """{(linha, sentido, metros do ponto): minutos dos próximos ônibus}; None se o GPS falhar."""
    try:
        todos = posicoes()
    except Exception as e:
        print("Erro:", e)
        return None
    querem = {p[0] for p in pedidos}
    onibus = [detalhar(o) for o in todos if o["linha"] in querem and time.time() - o["hora"] < 300]
    vel, saida = velocidades(), {}
    for linha, sentido, m in pedidos:
        t = []
        for o in onibus:
            if o["linha"] == linha and o["sentido"] == sentido and o["m"] is not None and o["m"] < m:
                v = min(10, max(2.2, o["media"] or 4.7))
                seg = (m - o["m"]) / v
                if linha not in linhas_brt:  # usa o trânsito medido no caminho até o ponto
                    caminho = trecho(linhas[linha][sentido], o["m"], m)
                    seg = tempo_onibus(linha, caminho, vel, v)[0]
                t.append(max(0, round((seg - (time.time() - o["hora"])) / 60)))
        saida[linha, sentido, m] = sorted(t)[:quantos]
    return saida


def perto(lugar, fora=()):
    lista = [{"id": p["id"], "nome": p["nome"], "dist": round(d),
              "linhas": sorted({l[0] for l in p["linhas"]} - set(fora))} for d, p in proximos(800, lugar)]
    return [x for x in lista if x["linhas"]][:10]


def no_ponto(pid, fora=()):
    p = pontos_idx.get(pid)
    if not p:
        return None
    pedidos = list({(l, s): (l, s, m) for l, s, m in p["linhas"] if l not in fora}.values())
    t = chegadas(pedidos)
    lista = [{"linha": l, "sentido": s, "destino": linhas[l][s]["nome"],
              "min": t[l, s, m] if t else []} for l, s, m in pedidos]
    lista.sort(key=lambda x: (x["min"][0] if x["min"] else 999, x["linha"]))
    return {"id": pid, "nome": p["nome"], "lat": p["lat"], "lon": p["lon"],
            "gps": t is not None, "linhas": lista}


def trecho(s, m1, m2):
    """Pedaço do trajeto entre duas distâncias percorridas."""
    t, ac = s["trajeto"], s["acum"]
    def em(m):
        for i in range(len(t) - 1):
            if ac[i+1] >= m:
                u = max(0, min(1, (m - ac[i]) / (ac[i+1] - ac[i] or 1)))
                return (t[i][0] + u * (t[i+1][0] - t[i][0]), t[i][1] + u * (t[i+1][1] - t[i][1]))
        return t[-1]
    return [em(m1)] + [p for p, m in zip(t, ac) if m1 < m < m2] + [em(m2)]


def montar(origem, destino, escolhidas, perto=1000, baldeio=400):
    """Trajeto com as linhas que a pessoa escolheu, na ordem; calcula onde trocar."""
    for n in escolhidas:
        if n not in linhas:
            return {"erro": f"Não tenho o trajeto da linha {n}."}
    PESO = 5  # 1 m a pé pesa como 5 m de ônibus

    def pos(p):
        return (p["lat"], p["lon"])

    def celula(p):
        return int(p["lat"] // .004), int(p["lon"] // .0044)

    # quem pode embarcar em cada parada da 1ª linha: (custo, anterior)
    entradas = {}
    for sen, forma in linhas[escolhidas[0]].items():
        for j, p in enumerate(forma["paradas"]):
            d = metros(origem, pos(p))
            if d <= perto:
                entradas[sen, j] = (PESO * d, None)
    etapas = []
    for i, n in enumerate(escolhidas):
        saidas = {}  # (sentido, parada de descida) -> (custo, parada de subida)
        fator = .9 + .02 * i  # no empate, segue mais tempo na linha anterior
        for sen, forma in linhas[n].items():
            melhor = None
            for j, p in sorted(enumerate(forma["paradas"]), key=lambda x: x[1]["m"]):
                if melhor:
                    saidas[sen, j] = (melhor[0] + fator * p["m"], melhor[1])
                e = entradas.get((sen, j))
                if e and (not melhor or e[0] - fator * p["m"] < melhor[0]):
                    melhor = (e[0] - fator * p["m"], j)
        etapas.append((entradas, saidas))
        if not saidas:
            return {"erro": f"Não consegui embarcar na linha {n} a partir do trecho anterior."}
        if i + 1 == len(escolhidas):
            break
        grade = {}
        for (sen, j), (c, _) in saidas.items():
            p = linhas[n][sen]["paradas"][j]
            grade.setdefault(celula(p), []).append((c, sen, j, p))
        entradas = {}
        for sen, forma in linhas[escolhidas[i + 1]].items():
            for j, p in enumerate(forma["paradas"]):
                a, b = celula(p)
                opcoes = []
                for da in (-1, 0, 1):
                    for db in (-1, 0, 1):
                        for c, s0, j0, x in grade.get((a + da, b + db), []):
                            d = metros(pos(x), pos(p))
                            if d <= baldeio:
                                opcoes.append((c + PESO * d, (s0, j0)))
                if opcoes:
                    entradas[sen, j] = min(opcoes)
        if not entradas:
            return {"erro": f"As linhas {n} e {escolhidas[i + 1]} não se encontram (até {baldeio} m)."}
    fins = []
    for (sen, j), (c, _) in etapas[-1][1].items():
        d = metros(destino, pos(linhas[escolhidas[-1]][sen]["paradas"][j]))
        if d <= perto:
            fins.append((c + PESO * d, sen, j))
    if not fins:
        return {"erro": f"A linha {escolhidas[-1]} não chega a até {perto} m do destino."}
    _, sen, j = min(fins)
    pernas, atual = [], (sen, j)
    for i in range(len(escolhidas) - 1, -1, -1):
        entradas, saidas = etapas[i]
        sen, fim = atual
        ini = saidas[atual][1]
        forma = linhas[escolhidas[i]][sen]
        a, b = forma["paradas"][ini], forma["paradas"][fim]
        pernas.append({"linha": escolhidas[i], "sentido": sen, "destino": forma["nome"],
                       "sobe": {k: a[k] for k in ("nome", "lat", "lon")},
                       "desce": {k: b[k] for k in ("nome", "lat", "lon")},
                       "trecho": trecho(forma, a["m"], b["m"]), "viagem": round(b["m"] - a["m"])})
        atual = entradas[sen, ini][1]
    pernas.reverse()
    antes = origem
    for x in pernas:
        x["ape"] = round(metros(antes, pos(x["sobe"])))
        antes = pos(x["desce"])
    return {"pernas": pernas, "depois": round(metros(antes, destino))}


def como_chegar(origem, destino, raio=700, fora=()):
    """Linhas diretas: embarca perto da origem e desce, mais adiante, perto do destino."""
    def por_linha(lugar):
        r = {}
        for d, p in proximos(raio, lugar):
            for linha, sentido, m in p["linhas"]:
                if linha in fora:
                    continue
                r.setdefault((linha, sentido), []).append((d, m, p))
        return r
    ida, volta = por_linha(origem), por_linha(destino)
    opcoes = []
    for chave in ida.keys() & volta.keys():
        pares = [(a, b) for a in ida[chave] for b in volta[chave] if b[1] > a[1]]
        if not pares:
            continue
        # pesa a caminhada e, um pouco, o trecho dentro do ônibus
        a, b = min(pares, key=lambda x: x[0][0] + x[1][0] + .1 * (x[1][1] - x[0][1]))
        linha, sentido = chave
        opcoes.append({"linha": linha, "sentido": sentido, "destino": linhas[linha][sentido]["nome"],
            "sobe": {k: a[2][k] for k in ("nome", "lat", "lon")}, "desce": b[2]["nome"],
            "desce_em": [b[2]["lat"], b[2]["lon"]], "trecho": trecho(linhas[linha][sentido], a[1], b[1]),
            "ate": round(a[0]), "depois": round(b[0]), "viagem": round(b[1] - a[1]), "_m": a[1]})
    opcoes.sort(key=lambda o: o["ate"] + o["depois"] + .1 * o["viagem"])
    opcoes = opcoes[:20]
    t = chegadas([(o["linha"], o["sentido"], o["_m"]) for o in opcoes], 30) if opcoes else {}
    for o in opcoes:
        m = o.pop("_m")
        o["min"] = t[o["linha"], o["sentido"], m] if t else []
    return ordenar_por_tempo(opcoes)[:8]


FOLGA_A_PE, FOLGA_ONIBUS = 200, 1500  # metros a mais aceitos para trocar mais tarde


def com_baldeacao(origem, destino, raio=700, troca=300, fora=()):
    """Uma troca: desce da 1ª linha e anda até `troca` metros para pegar a 2ª."""
    def por_linha(lugar):
        r = {}
        for d, p in proximos(raio, lugar):
            for linha, sentido, m in p["linhas"]:
                if linha in fora:
                    continue
                r.setdefault((linha, sentido), []).append((d, m, p))
        return r
    ida, volta = por_linha(origem), por_linha(destino)
    # linhas que já vão direto não entram na baldeação
    diretas = {k[0] for k in ida.keys() & volta.keys()
               if any(b[1] > a[1] for a in ida[k] for b in volta[k])}
    def celula(p):
        return int(p["lat"] // .003), int(p["lon"] // .0033)
    grade = {}  # pontos onde dá para embarcar na 2ª linha
    for (linha, sentido), fins in volta.items():
        if linha in diretas:
            continue
        for p in linhas[linha][sentido]["paradas"]:
            depois = [f for f in fins if f[1] > p["m"]]
            if depois:
                f = min(depois, key=lambda f: f[0] + .1 * (f[1] - p["m"]))
                grade.setdefault(celula(p), []).append((linha, sentido, p, f))
    trocas = {}  # (linha1, linha2) -> todos os lugares possíveis para trocar
    for (l1, s1), inicios in ida.items():
        if l1 in diretas:
            continue
        for x in linhas[l1][s1]["paradas"]:
            antes = [a for a in inicios if a[1] < x["m"]]
            if not antes:
                continue
            a = min(antes, key=lambda a: a[0] + .1 * (x["m"] - a[1]))
            i, j = celula(x)
            for di in (-1, 0, 1):
                for dj in (-1, 0, 1):
                    for l2, s2, y, f in grade.get((i + di, j + dj), []):
                        if l2 == l1:
                            continue
                        pe = metros((x["lat"], x["lon"]), (y["lat"], y["lon"]))
                        if pe > troca:
                            continue
                        custo = a[0] + pe + f[0] + .1 * (x["m"] - a[1] + f[1] - y["m"])
                        andando = a[0] + pe + f[0]
                        rodando = x["m"] - a[1] + f[1] - y["m"]
                        trocas.setdefault((l1, l2), []).append(
                            ((custo, s1, s2, a, x, y, f, pe), andando, rodando))
    # fica no 1º ônibus o máximo possível, sem andar nem rodar muito a mais por isso
    melhores = {}
    for par, lista in trocas.items():
        custo, andando, rodando = min((c[0][0], c[1], c[2]) for c in lista)
        boas = [c for c in lista if c[1] <= andando + FOLGA_A_PE and c[2] <= rodando + FOLGA_ONIBUS]
        escolha = max(boas, key=lambda c: (c[0][4]["m"] - c[0][3][1], -c[0][0]))[0]
        melhores[par] = (custo,) + escolha[1:]  # a ordem das opções segue o menor custo
    def ponto(p):
        return {k: p[k] for k in ("nome", "lat", "lon")}
    opcoes = []
    for (l1, l2), (_, s1, s2, a, x, y, f, pe) in sorted(melhores.items(), key=lambda i: i[1][0])[:12]:
        opcoes.append({"linha": l1, "sentido": s1, "destino": linhas[l1][s1]["nome"],
            "sobe": ponto(a[2]), "desce": x["nome"], "desce_em": [x["lat"], x["lon"]],
            "trecho": trecho(linhas[l1][s1], a[1], x["m"]), "ate": round(a[0]),
            "viagem": round(x["m"] - a[1]), "_m": a[1], "depois": round(f[0]),
            "troca": {"linha": l2, "destino": linhas[l2][s2]["nome"], "sobe": ponto(y),
                "desce": f[2]["nome"], "desce_em": [f[2]["lat"], f[2]["lon"]],
                "trecho": trecho(linhas[l2][s2], y["m"], f[1]), "ape": round(pe),
                "viagem": round(f[1] - y["m"]), "_s": s2, "_m": y["m"]}})
    pedidos = [(o["linha"], o["sentido"], o["_m"]) for o in opcoes]
    pedidos += [(o["troca"]["linha"], o["troca"]["_s"], o["troca"]["_m"]) for o in opcoes]
    t = chegadas(pedidos, 30) if opcoes else {}
    for o in opcoes:
        m, b = o.pop("_m"), o["troca"]
        o["min"] = t[o["linha"], o["sentido"], m] if t else []
        s2, m2 = b.pop("_s"), b.pop("_m")
        b["_min"] = t[b["linha"], s2, m2] if t else []
        b["_intervalo"] = intervalo(b["linha"], s2, m2)[0]
    return ordenar_por_tempo(opcoes)[:5]


def nominatim(q):
    time.sleep(max(0, 1 - (time.time() - ultima_local[0])))  # no máximo 1 pedido por segundo
    ultima_local[0] = time.time()
    r = requests.get("https://nominatim.openstreetmap.org/search", timeout=8,
        headers={"User-Agent": "onibus-rio/1.0 (app pessoal)", "Accept-Language": "pt-BR"},
        params={"q": q, "format": "jsonv2", "limit": 10, "bounded": 1,
                "viewbox": "-43.80,-22.74,-43.09,-23.09"})
    r.raise_for_status()
    return [{"nome": x["display_name"], "lat": float(x["lat"]), "lon": float(x["lon"])} for x in r.json()]


def photon(q, perto_de=None):
    """Outro buscador do OpenStreetMap, que tolera nomes incompletos."""
    r = requests.get("https://photon.komoot.io/api/", timeout=8,
        headers={"User-Agent": "onibus-rio/1.0 (app pessoal)"},
        params=dict({"q": q, "limit": 15, "bbox": "-43.80,-23.09,-43.09,-22.74"},
                    **({"lat": perto_de[0], "lon": perto_de[1]} if perto_de else {})))
    r.raise_for_status()
    achados = []
    for f in r.json()["features"]:
        x, (lon, lat) = f["properties"], f["geometry"]["coordinates"]
        partes = [x.get(k) for k in ("name", "street", "housenumber", "district", "city")]
        achados.append({"nome": ", ".join(dict.fromkeys(v for v in partes if v)), "lat": lat, "lon": lon})
    return achados


def pontos_com_nome(q):
    """Último recurso, sem internet: pontos cujo nome tem todas as palavras buscadas."""
    def simples(t):
        return "".join(c for c in unicodedata.normalize("NFD", t.lower()) if not unicodedata.combining(c))
    palavras = simples(q).replace(",", " ").split()
    achados = {}
    for p in list(pontos_idx.values()):
        if palavras and all(w in simples(p["nome"]) for w in palavras):
            achados.setdefault(p["nome"], {"nome": "Ponto: " + p["nome"], "lat": p["lat"], "lon": p["lon"]})
    return list(achados.values())[:5]


def simplificar(t):
    """Minúsculas, sem acento e sem pontuação."""
    t = "".join(c for c in unicodedata.normalize("NFD", t.lower()) if not unicodedata.combining(c))
    return " ".join(re.findall(r"[a-z0-9]+", t))


GENERICAS = {"restaurante", "bar", "lanchonete", "loja", "padaria", "pizzaria",
             "o", "a", "do", "da", "de", "no", "na", "em"}


def procurar_local(q, perto_de=None):
    """Lugar, comércio ou endereço -> coordenadas. Junta os buscadores e ordena."""
    q = q.strip()[:120]
    chave = (q.lower(), perto_de and (round(perto_de[0], 2), round(perto_de[1], 2)))
    with trava_local:
        if chave in locais:
            return locais[chave]
        achados, erro = [], None

        def tentar(nome, busca):
            nonlocal erro
            try:
                achados.extend(busca())
            except Exception as e:
                print(f"Busca de endereço ({nome}) falhou:", e)
                erro = e

        tentar("photon", lambda: photon(q, perto_de))
        tentar("nominatim", lambda: nominatim(q))
        palavras = simplificar(q).split()
        curtas = [w for w in palavras if w not in GENERICAS]
        if not achados and curtas and curtas != palavras:  # "restaurante Fulano" -> "Fulano"
            tentar("photon", lambda: photon(" ".join(curtas), perto_de))

        def nota(x):  # primeiro quantas palavras batem, depois a distância
            nome = simplificar(x["nome"])
            bate = sum(w in nome for w in curtas or palavras)
            return (-bate, metros(perto_de, (x["lat"], x["lon"])) if perto_de else 0)

        unicos = []
        for x in sorted(achados, key=nota):
            if all(metros((x["lat"], x["lon"]), (u["lat"], u["lon"])) > 80 for u in unicos):
                if perto_de:
                    x = dict(x, dist=round(metros(perto_de, (x["lat"], x["lon"]))))
                unicos.append(x)
        unicos = unicos[:10] or pontos_com_nome(q)
        if not unicos and erro:
            raise RuntimeError(erro)
        if unicos and not erro:
            locais[chave] = unicos
        return unicos


def cep_do_local(lat, lon):
    """Coordenadas -> endereço e CEP(s). OpenStreetMap; se faltar o CEP, consulta o ViaCEP pela rua."""
    chave = ("cep", round(lat, 5), round(lon, 5))
    with trava_local:
        if chave in locais:
            return locais[chave]
        time.sleep(max(0, 1 - (time.time() - ultima_local[0])))
        ultima_local[0] = time.time()
        r = requests.get("https://nominatim.openstreetmap.org/reverse", timeout=8,
            headers={"User-Agent": "onibus-rio/1.0 (app pessoal)", "Accept-Language": "pt-BR"},
            params={"lat": lat, "lon": lon, "format": "jsonv2", "zoom": 18, "addressdetails": 1})
        r.raise_for_status()
        a = r.json().get("address", {})
    rua = a.get("road") or a.get("pedestrian") or ""
    bairro = a.get("suburb") or a.get("neighbourhood") or ""
    cidade = a.get("city") or a.get("town") or a.get("municipality") or ""
    d = "".join(c for c in a.get("postcode", "") if c.isdigit())
    ceps = [{"cep": d[:5] + "-" + d[5:], "detalhe": ""}] if len(d) == 8 else []
    falhou = False
    if not ceps and len(rua) >= 3 and cidade:
        try:
            v = requests.get(f"https://viacep.com.br/ws/RJ/{quote(cidade)}/{quote(rua.replace('/', ' '))}/json/", timeout=8)
            v.raise_for_status()
            lista = v.json()
            no_bairro = [x for x in lista if x.get("bairro", "").lower() == bairro.lower()]
            ceps = [{"cep": x["cep"], "detalhe": ", ".join(filter(None, (x.get("complemento"), x.get("bairro"))))}
                    for x in (no_bairro or lista)[:5]]
        except Exception as e:
            print("ViaCEP falhou:", e)
            falhou = True
    saida = {"rua": rua, "bairro": bairro, "ceps": ceps}
    if not falhou:
        locais[chave] = saida
    return saida


def icone(n):
    """Desenha o ícone do app (ônibus) em PNG."""
    def cor(x, y):
        def em(a, b, c, d): return a <= x < c and b <= y < d
        if em(.25, .27, .75, .45): return (255, 255, 255)
        if em(.29, .58, .37, .66) or em(.63, .58, .71, .66): return (255, 196, 0)
        if em(.2, .18, .8, .72) or em(.26, .72, .36, .82) or em(.64, .72, .74, .82): return (20, 33, 61)
        return (255, 196, 0)
    cru = b"".join(b"\0" + bytes(c for x in range(n) for c in cor(x/n, y/n)) for y in range(n))
    def bloco(t, d): return struct.pack(">I", len(d)) + t + d + struct.pack(">I", zlib.crc32(t + d))
    return (b"\x89PNG\r\n\x1a\n" + bloco(b"IHDR", struct.pack(">IIBBBBB", n, n, 8, 2, 0, 0, 0))
            + bloco(b"IDAT", zlib.compress(cru)) + bloco(b"IEND", b""))


MANIFESTO = {"name": "Onde está meu ônibus", "short_name": "Meu ônibus", "start_url": "/",
             "display": "standalone", "background_color": "#14213d", "theme_color": "#ffc400",
             "icons": [{"src": f"/icone-{n}.png", "sizes": f"{n}x{n}", "type": "image/png"} for n in (192, 512)]}

PAGINA = """<!doctype html><html lang="pt-BR"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover">
<title>Onde está meu ônibus</title>
<link rel="manifest" href="/manifest.json"><link rel="apple-touch-icon" href="/icone-192.png">
<meta name="theme-color" content="#ffc400">
<link rel="stylesheet" href="https://cdnjs.cloudflare.com/ajax/libs/leaflet/1.9.4/leaflet.min.css">
<script src="https://cdnjs.cloudflare.com/ajax/libs/leaflet/1.9.4/leaflet.min.js"></script>
<link rel="stylesheet" href="https://cdn.jsdelivr.net/npm/maplibre-gl@4.7.1/dist/maplibre-gl.css">
<script src="https://cdn.jsdelivr.net/npm/maplibre-gl@4.7.1/dist/maplibre-gl.js"></script>
<script src="https://cdn.jsdelivr.net/npm/@maplibre/maplibre-gl-leaflet@0.0.22/leaflet-maplibre-gl.js"></script>
<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=Barlow:wght@500;600;700;800&display=swap">
<style>
:root{--cartao:#fff;--suave:#eef0f4;--texto:#14213d;--fraco:#687089;--barra:68px;--folha:120px;--filtro:saturate(.45) brightness(1.06) contrast(.92);color-scheme:light dark}
@media(prefers-color-scheme:dark){:root{--cartao:#171d2b;--suave:#252d40;--texto:#f2f4f8;--fraco:#9aa3b8;--filtro:invert(1) hue-rotate(180deg) saturate(.35) brightness(.9)}}
*{-webkit-tap-highlight-color:transparent}
html,body{height:100%;margin:0;overflow:hidden;font:15px system-ui,sans-serif;color:var(--texto);background:var(--cartao)}
[hidden]{display:none!important}
#mapa{position:fixed;inset:0 0 calc(var(--barra) + env(safe-area-inset-bottom,0px))}
.suave .leaflet-tile{filter:var(--filtro)}
.leaflet-bottom{bottom:var(--folha)}
button{font:600 14px system-ui;border:0;background:transparent;color:var(--texto);cursor:pointer;touch-action:manipulation}
button:active{transform:scale(.96)}
button svg{width:22px;height:22px;fill:none;stroke:currentColor;stroke-width:2;stroke-linecap:round;stroke-linejoin:round;vertical-align:middle}
#topo,#folha,#fabs{position:fixed;z-index:1000}
#topo{top:calc(10px + env(safe-area-inset-top,0px));left:12px;right:12px;max-width:480px;margin:auto}
form{display:flex;align-items:center;gap:6px;padding:6px 6px 6px 14px;background:var(--cartao);border-radius:99px;box-shadow:0 6px 24px #0003}
input{flex:1;min-width:0;border:0;outline:0;background:transparent;color:var(--texto);font:600 17px system-ui}
#fav{font-size:24px;color:#e8a800;width:40px;height:40px}
form [type=submit]{background:#ffc400;color:#14213d;border-radius:99px;width:40px;height:40px}
nav{display:flex;gap:4px;overflow-x:auto;scrollbar-width:none;margin-top:8px}
nav:empty{display:none}
#dirs,#estilos{background:var(--cartao);border-radius:99px;padding:4px;box-shadow:0 4px 16px #0002}
nav button{flex:1 0 auto;white-space:nowrap;border-radius:99px;padding:9px 14px}
nav button.on{background:#14213d;color:#fff;box-shadow:inset 0 -3px #ffc400}
#fabs{right:12px;bottom:calc(var(--barra) + var(--folha) + 30px + env(safe-area-inset-bottom,0px));display:grid;gap:10px}
#fabs button{width:48px;height:48px;border-radius:16px;background:var(--cartao);box-shadow:0 4px 16px #0003}
#folha{left:0;right:0;bottom:calc(var(--barra) + env(safe-area-inset-bottom,0px));max-width:500px;margin:auto;box-sizing:border-box;max-height:42vh;overflow:auto;padding:8px 18px 14px;background:var(--cartao);border-radius:24px 24px 0 0;box-shadow:0 -6px 24px #0002}
#folha::before{content:"";display:block;width:36px;height:4px;border-radius:4px;background:var(--suave);margin:0 auto 10px}
p{margin:0}#s{color:var(--fraco);font-size:13px}
#prev{margin-top:8px;font-weight:700;font-size:16px}
.chegadas{display:flex;gap:8px;margin-top:8px}
.chegadas div{flex:1;background:var(--suave);border-radius:16px;padding:10px;text-align:center}
.chegadas div:first-child{background:#ffc400;color:#14213d}
.chegadas b{display:block;font-size:24px}.chegadas small{font-weight:500}
#acoes{display:flex;gap:8px;margin-top:10px}
#acoes button{flex:1;padding:11px;border-radius:14px;background:var(--suave)}
#tela-fav,#tela{position:fixed;inset:0 0 calc(var(--barra) + env(safe-area-inset-bottom,0px));z-index:1100;overflow:auto;background:var(--cartao);padding:calc(20px + env(safe-area-inset-top,0px)) 18px 20px}
h1{font-size:28px;margin:0 0 16px}h2{font-size:13px;text-transform:uppercase;color:var(--fraco);margin:20px 0 0}
#lista{display:grid;gap:8px;margin-top:12px}
#tela button{text-align:left;padding:14px 16px;background:var(--suave);border-radius:16px;font-size:16px}
#tela button small{display:block;font-weight:500;color:var(--fraco);margin-top:4px}
.onde{display:flex;border-radius:16px;box-shadow:none;background:var(--suave);margin-bottom:8px}
#tela .onde button{width:auto;padding:8px 14px;background:#ffc400;color:#14213d}
#x{width:32px;height:40px}
#tela-fav nav{display:grid;gap:8px;overflow:visible}
#tela-fav nav:empty{display:block;color:var(--fraco)}
#dfav:empty::after{content:"Escolha um destino em Ir e toque em salvar."}
.destinos{display:grid;gap:8px;margin:8px 0}
.cep b{display:block;font-size:20px}.cep button{margin:4px 0 8px;padding:6px 12px;border-radius:10px;background:var(--suave)}
#favs:empty::after{content:"Busque uma linha e toque na ☆."}
#pts:empty::after{content:"Toque em um ponto da rota e salve."}
#tela-fav nav button{text-align:left;padding:16px;background:var(--suave);border-radius:16px;font-size:16px;white-space:normal}
#abas{position:fixed;left:0;right:0;bottom:0;z-index:1200;display:flex;height:var(--barra);padding-bottom:env(safe-area-inset-bottom,0px);background:var(--cartao);border-top:1px solid var(--suave)}
#abas button{flex:1;display:flex;flex-direction:column;align-items:center;justify-content:center;gap:3px;color:var(--fraco);font-size:12px}
#abas button.on{color:var(--texto)}#abas button.on svg{background:#ffc400;color:#14213d;border-radius:99px;padding:3px 14px}
#abas svg{box-sizing:content-box}
.voce{width:18px;height:18px;border-radius:50%;background:#2a7fff;border:3px solid #fff;box-shadow:0 0 0 0 #2a7fff99;animation:pulso 2s infinite}
.voce b{position:absolute;left:50%;top:22px;transform:translateX(-50%);white-space:nowrap;background:#14213d;color:#fff;border-radius:99px;padding:2px 8px;font:700 11px system-ui}
@keyframes pulso{70%{box-shadow:0 0 0 16px #2a7fff00}100%{box-shadow:0 0 0 0 #2a7fff00}}
.bus{position:relative;box-sizing:border-box;width:44px;height:26px;border-radius:9px;background:#ffc400;color:#14213d;border:2px solid #fff;box-shadow:0 2px 8px #0006;text-align:center;font:800 12px/22px system-ui}
.bus i{position:absolute;left:14px;top:-13px;width:12px;height:48px;font:11px/11px system-ui;color:#14213d;text-shadow:0 0 3px #fff;font-style:normal}
.perto{background:#2a7fff;color:#fff}
#lenda{margin-top:8px;width:fit-content;background:var(--cartao);border-radius:14px;padding:6px 12px;font-size:12px;box-shadow:0 4px 16px #0002}
#fabs #tr{font-size:22px}#fabs #tr.on{background:#14213d;box-shadow:inset 0 -3px #ffc400}
.leaflet-popup-content-wrapper,.leaflet-popup-tip{background:var(--cartao);color:var(--texto)}
/* visual novo: sinalização de ponto de ônibus + calçadão */
:root{--barra:72px;--borda:#e1e5ee;--suave:#f0f2f7;--sombra:0 8px 28px #14213d29}
@media(prefers-color-scheme:dark){:root{--suave:#252d40;--borda:#313a52;--sombra:0 8px 28px #0008}}
html,body,button,input{font-family:Barlow,system-ui,sans-serif}
body{font-size:16px}
button{font-size:15px;transition:background .15s,transform .1s}
button:focus-visible{outline:3px solid #2a7fff;outline-offset:2px}
#f,.onde{border:2px solid transparent}
#f:focus-within,.onde:focus-within{border-color:#ffc400}
#f{box-shadow:var(--sombra)}
#dirs{flex-wrap:wrap;overflow:visible;gap:6px;padding:6px;border-radius:20px;box-shadow:var(--sombra)}
#dirs button{flex:1 1 40%;white-space:normal;line-height:1.2;min-height:42px;border-radius:14px;background:var(--suave)}
#dirs button:first-child{flex:0 0 auto}
#estilos{display:grid;grid-template-columns:repeat(3,1fr);gap:6px;padding:8px;border-radius:20px;box-shadow:var(--sombra)}
#estilos button{display:grid;gap:6px;justify-items:center;padding:8px 4px;border-radius:14px;white-space:normal}
#estilos button::before{content:"";width:100%;height:30px;border-radius:9px;background:linear-gradient(115deg,#f3efe6 45%,#fff 45% 55%,#a9d3f5 55%)}
#estilos button:nth-child(2)::before{background:linear-gradient(115deg,#fbe9b0 45%,#fff 45% 55%,#7cc4f0 55%)}
#estilos button:nth-child(3)::before{background:linear-gradient(115deg,#eee 45%,#fff 45% 55%,#cfd6da 55%)}
#estilos button:nth-child(4)::before{background:linear-gradient(115deg,#20242c 45%,#4a5160 45% 55%,#10151f 55%)}
#estilos button:nth-child(5)::before{background:linear-gradient(115deg,#f7f3ea 45%,#ffd98a 45% 55%,#c5e3c0 55%)}
nav button.on,#fabs #tr.on{background:#ffc400!important;color:#14213d;box-shadow:inset 0 0 0 2px #14213d}
#fabs button{border:1px solid var(--borda);box-shadow:var(--sombra)}
#folha{box-shadow:var(--sombra);border-top:4px solid #ffc400}
#acoes{flex-wrap:wrap}
#acoes button{flex:1 1 30%;min-height:44px;border:1px solid var(--borda)}
#acoes #salvar{background:#ffc400;color:#14213d}
#abas{border-top-color:var(--borda);box-shadow:0 -4px 16px #0001}
#abas button{font-size:13px}
#abas button svg{padding:4px 16px;border-radius:99px;transition:background .2s}
#abas button.on svg{background:#ffc400;color:#14213d;padding:4px 16px}
#tela,#tela-fav{padding-left:max(16px,calc(50% - 260px));padding-right:max(16px,calc(50% - 260px))}
h1{font-size:30px;line-height:1.1;font-weight:800;padding-bottom:22px;background:url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' width='40' height='12'%3E%3Cpath d='M0 6Q10 0 20 6T40 6' fill='none' stroke='%23ffc400' stroke-width='4'/%3E%3C/svg%3E") repeat-x bottom}
h2{display:flex;align-items:center;gap:10px;text-transform:none;font-size:18px;color:var(--texto);margin:24px 0 8px}
h2::after{content:"";flex:1;height:1px;background:var(--borda)}
#lista{gap:10px}
#tela button{border:1px solid var(--borda);border-radius:16px}
#tela #lista button{position:relative;padding:14px 36px 14px 16px;background:var(--cartao);box-shadow:0 3px 10px #14213d12;line-height:1.3;font-weight:700}
#lista button::after,#tela-fav nav button::after{content:"›";position:absolute;right:15px;top:50%;transform:translateY(-50%);font-size:24px;color:#d99b00}
#lista button small{font-size:14px;line-height:1.45}
#tela #lista button.acao{background:var(--suave);box-shadow:none}
.selos{display:flex;flex-wrap:wrap;gap:6px;margin-bottom:8px}
.selos span{background:#ffc400;color:#14213d;border:2px solid #14213d;border-radius:8px;padding:1px 9px;font-weight:800;font-size:14px}
#sem,#no-mapa,#partida-mapa,#partida-eu{width:100%;margin-top:4px}
#tela .onde{border:2px solid var(--borda)}
#tela .onde button{border:0}
#tela-fav nav button{position:relative;padding:16px 36px 16px 16px;border:1px solid var(--borda);border-left:6px solid #ffc400;background:var(--cartao)}
#dsalvos button{width:100%}
#tela-fav nav:empty{padding:14px;border:2px dashed var(--borda);border-radius:16px}
@media(prefers-reduced-motion:reduce){*{transition:none!important;animation:none!important}}
#tour{position:fixed;inset:0;z-index:2000}
#foco{position:fixed;border:3px solid #ffc400;border-radius:16px;box-shadow:0 0 0 100vmax #000a;box-sizing:border-box}
#balao{position:fixed;box-sizing:border-box;width:min(320px,calc(100% - 24px));background:var(--cartao);color:var(--texto);border-radius:18px;padding:14px 16px;box-shadow:var(--sombra)}
#balao b{display:block;font-size:19px;margin-bottom:4px}
#seta{position:fixed;width:0;height:0;border:11px solid transparent}
#tour nav{display:flex;align-items:center;justify-content:space-between;margin-top:10px}
#tour nav button{flex:0 0 auto;padding:8px 12px;background:var(--suave)}
#tour #t-prox{background:#ffc400;color:#14213d}
#bordo{margin-top:8px}#bordo b{display:block;font-size:17px}
#bordo ul{margin:6px 0;padding-left:18px}#bordo select,#bordo button,#embarcar{width:100%;min-height:44px;margin-top:6px;border-radius:14px;border:1px solid var(--borda);background:var(--suave);color:var(--texto);font:600 15px Barlow,system-ui,sans-serif}
#embarcar,.leaflet-popup-content button.embarca{background:#ffc400;color:#14213d}
.leaflet-popup-content button.embarca{display:block;width:100%;margin-top:6px;padding:9px;border-radius:10px}
#bordo.alerta{background:#ffc400;color:#14213d;border-radius:16px;padding:10px}#bordo.alerta select,#bordo.alerta button{background:#fff;color:#14213d}
.bus.meu{background:#14213d;color:#ffc400;transform:scale(1.25)}
#letreiro{background:#0b1630;color:#ffc400;border:2px solid #ffc400;border-radius:14px;padding:8px 14px;margin-bottom:8px;overflow:hidden;text-align:center;box-shadow:var(--sombra)}
#letreiro b{display:block;font:800 22px/1.2 'Barlow Condensed',Barlow,system-ui;text-transform:uppercase;letter-spacing:.06em;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;text-shadow:0 0 8px #ffc40080}
#f{gap:2px}#menu{width:36px;height:40px}#topo:has(#tr.on) #menu{background:#ffc400;color:#14213d;border-radius:99px}
#menubox{margin:8px 0 0 auto;width:210px;background:var(--cartao);border-radius:18px;padding:6px;box-shadow:var(--sombra)}
#menubox button{display:flex;align-items:center;gap:10px;width:100%;min-height:46px;padding:0 12px;border-radius:12px}#menubox .on{background:#ffc400;color:#14213d}
#folha{padding-top:0;overflow-anchor:none}#folha::before{display:none}
#puxa{position:sticky;top:0;z-index:2;display:block;width:100%;height:26px;background:var(--cartao);touch-action:none;cursor:grab}
#puxa::after{content:"";display:block;width:44px;height:5px;border-radius:5px;background:#9aa3b8;margin:auto}
#s{display:flex;flex-wrap:wrap;gap:6px}#s span{background:var(--suave);color:var(--texto);border-radius:10px;padding:5px 9px}
#atalhos{display:flex;gap:8px;overflow-x:auto;margin-top:8px}#atalhos:empty{display:none}
#atalhos button{flex:none;min-height:44px;padding:0 14px;border-radius:12px;background:var(--suave);border-left:5px solid #ffc400}
.chegadas{flex-wrap:wrap}.chegadas div:first-child{flex-basis:100%}.chegadas div:first-child b{font:800 52px/1 'Barlow Condensed',Barlow,system-ui}
dialog{border:0;border-top:5px solid #ffc400;border-radius:20px;padding:18px;width:min(320px,85vw);background:var(--cartao);color:var(--texto);box-shadow:var(--sombra)}dialog::backdrop{background:#000a}
dialog form{display:block;padding:0;background:none;border-radius:0}dialog input{box-sizing:border-box;width:100%;margin:12px 0;padding:12px;border-radius:12px;background:var(--suave)}
dialog nav{justify-content:flex-end;margin-top:12px}dialog nav button{flex:none;background:var(--suave)}dialog form nav button[value=ok]{width:auto;background:#ffc400;color:#14213d}
.bus i{transition:transform .8s}.bus.meu,.bus.sel{animation:escolhido 1.4s infinite}
@keyframes escolhido{0%{box-shadow:0 0 0 0 #ffc400}100%{box-shadow:0 0 0 14px #ffc40000}}
#embarcar::before,#renomear::before,#todas::before,#no-mapa::before{content:"";display:inline-block;width:18px;height:18px;margin-right:6px;vertical-align:-3px;background:currentColor}
#embarcar::before{-webkit-mask:url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 24 24' fill='none' stroke='black' stroke-width='2'%3E%3Cpath d='M5 17V6q0-3 7-3t7 3v11zM5 11h14M8 17v3M16 17v3M8 14h1M15 14h1'/%3E%3C/svg%3E") center/contain no-repeat;mask:url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 24 24' fill='none' stroke='black' stroke-width='2'%3E%3Cpath d='M5 17V6q0-3 7-3t7 3v11zM5 11h14M8 17v3M16 17v3M8 14h1M15 14h1'/%3E%3C/svg%3E") center/contain no-repeat}
#renomear::before{-webkit-mask:url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 24 24' fill='none' stroke='black' stroke-width='2'%3E%3Cpath d='M4 20l4-1L20 7l-3-3L5 16z'/%3E%3C/svg%3E") center/contain no-repeat;mask:url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 24 24' fill='none' stroke='black' stroke-width='2'%3E%3Cpath d='M4 20l4-1L20 7l-3-3L5 16z'/%3E%3C/svg%3E") center/contain no-repeat}
#todas::before{-webkit-mask:url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 24 24' fill='none' stroke='black' stroke-width='2'%3E%3Cpath d='M6 22V3h12v8H6'/%3E%3C/svg%3E") center/contain no-repeat;mask:url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 24 24' fill='none' stroke='black' stroke-width='2'%3E%3Cpath d='M6 22V3h12v8H6'/%3E%3C/svg%3E") center/contain no-repeat}
#no-mapa::before{-webkit-mask:url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 24 24' fill='none' stroke='black' stroke-width='2'%3E%3Cpath d='M12 22s7-7 7-13a7 7 0 0 0-14 0c0 6 7 13 7 13z'/%3E%3C/svg%3E") center/contain no-repeat;mask:url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 24 24' fill='none' stroke='black' stroke-width='2'%3E%3Cpath d='M12 22s7-7 7-13a7 7 0 0 0-14 0c0 6 7 13 7 13z'/%3E%3C/svg%3E") center/contain no-repeat}
#topo.escolhido:not(.abrir) #dirs{display:none}#letreiro{cursor:pointer}
#folha:not(.tudo) #s span:nth-child(n+2),#folha:not(.tudo):has(#prev:not([hidden]) .chegadas) #s,#folha:not(.tudo) #acoes{display:none}
#mais{display:none;width:100%;min-height:36px;margin-top:4px;color:var(--fraco)}#folha:has(#prev:not([hidden])) #mais{display:block}
.chegadas{margin-top:6px}.chegadas div{padding:6px}.chegadas div:first-child{display:flex;align-items:baseline;justify-content:center;gap:10px}.chegadas div:first-child b{font-size:38px}
#embarcar{margin-top:6px}.leaflet-control-attribution{font-size:9px}
#folha:not(.tudo) #acoes.novo:not([hidden]){display:flex}#folha:not(.tudo) #acoes.novo #renomear,#folha:not(.tudo) #acoes.novo #todas{display:none}
#favs button{flex:none;min-height:36px;padding:4px 16px;background:var(--cartao);border-radius:99px;box-shadow:var(--sombra)}#favs::after{content:none!important}
#topo:has(#l:not(:placeholder-shown)) #favs{display:none}
#tela-fav nav .fav-item{display:grid;grid-template-columns:1fr 1fr;gap:6px}
#tela-fav nav .fav-item button:first-child{grid-column:1/-1}
#tela-fav nav .fav-item button:not(:first-child){padding:8px;border:1px solid var(--borda);font-size:14px;text-align:center;min-height:40px}
#tela-fav nav .fav-item button:not(:first-child)::after{content:none}
#tela-fav nav small{display:block;font-weight:500;color:var(--fraco);margin-top:4px}
#pts:empty::after{content:"Toque em um ponto da rota e salve."!important}
#guardar{width:100%;margin-bottom:8px}.cep button{display:block;width:100%;min-height:40px}
#folha:has(#painel:not([hidden])){max-height:56vh}#folha:has(#painel:not([hidden])) #s{display:none}
#inicio .onde{margin:0}#inicio input{flex:1;min-width:0;border:0;background:none;color:inherit;font:inherit;padding:10px 14px}
#inicio .onde button{padding:8px 14px;border-radius:14px;background:#ffc400;color:#14213d}
#ini-res{display:grid;gap:6px;margin-top:6px}#ini-res:empty{display:none}#ini-res button{text-align:left;padding:10px 12px;border-radius:12px;background:var(--suave)}
.ini-acoes{display:flex;gap:8px;margin:8px 0}.ini-acoes button{flex:1;min-height:40px;border-radius:12px;background:var(--suave)}
#previa{height:220px;border-radius:16px;overflow:hidden;isolation:isolate;margin:0 0 8px}#previa .leaflet-bottom{bottom:0}
#painel .nome{display:block;font-size:22px;font-weight:800;padding:4px 0}
#painel .partida{display:flex;align-items:center;gap:12px;width:100%;min-height:52px;text-align:left;border-bottom:1px solid var(--borda)}
#painel .partida b{background:#ffc400;color:#14213d;border-radius:8px;padding:3px 9px}#painel .partida span{flex:1}
#painel .quando{flex:none!important;text-align:right}#painel .quando strong{display:block;font-size:24px}#painel .quando small{color:var(--fraco)}#painel>small{display:block}#painel .ativar{margin-top:8px;padding:11px 14px;border-radius:12px;background:#ffc400;color:#14213d}
</style></head><body>
<div id="mapa"></div>
<div id="topo"><div id="letreiro" role="button" tabindex="0" title="Trocar sentido" hidden><b></b></div><form id="f"><input id="l" placeholder="Qual linha?" aria-label="Número da linha" enterkeyhint="search">
<button type="button" id="x" aria-label="Limpar busca" hidden>✕</button><button type="button" id="fav" aria-label="Favoritar linha">☆</button><button type="submit" aria-label="Buscar"><svg viewBox="0 0 24 24"><circle cx="11" cy="11" r="7"/><path d="m21 21-5-5"/></svg></button><button type="button" id="menu" aria-label="Menu" aria-expanded="false"><svg viewBox="0 0 24 24"><path d="M4 7h16M4 12h16M4 17h16"/></svg></button></form>
<div id="menubox" hidden><button type="button" id="tr" aria-pressed="false"><svg viewBox="0 0 24 24"><path d="M8 3h8v18H8zM12 7h.01M12 12h.01M12 17h.01"/></svg>Trânsito</button><button type="button" id="mp"><svg viewBox="0 0 24 24"><path d="m12 3 9 5-9 5-9-5zM3 13l9 5 9-5"/></svg>Estilo do mapa</button><button type="button" id="ajuda"><svg viewBox="0 0 24 24"><path d="M9 9a3 3 0 1 1 4 3q-1 .5-1 2M12 18h.01"/></svg>Ajuda</button></div><nav id="favs" aria-label="Linhas favoritas"></nav><nav id="dirs"></nav><nav id="estilos" hidden></nav><p id="lenda" role="status" hidden></p></div>
<div id="fabs"><button type="button" id="redor" aria-label="Ônibus ao meu redor" aria-pressed="false"><svg viewBox="0 0 24 24"><path d="M5 17V6q0-3 7-3t7 3v11zM5 11h14M8 17v3M16 17v3M8 14h1M15 14h1"/></svg></button><button type="button" id="eu" aria-label="Onde estou"><svg viewBox="0 0 24 24"><circle cx="12" cy="12" r="6"/><circle cx="12" cy="12" r="1"/><path d="M12 2v4M12 18v4M2 12h4M18 12h4"/></svg></button></div>
<div id="folha"><button type="button" id="puxa" aria-label="Mudar a altura do painel"></button><div id="atalhos"></div><div id="inicio" hidden><form id="ini" class="onde"><input id="qi" placeholder="Partida: minha localização" aria-label="Local de partida" enterkeyhint="search"><button type="submit">Buscar</button></form>
<div id="ini-res" role="status"></div><div class="ini-acoes"><button type="button" id="ini-mapa">Marcar no mapa</button><button type="button" id="ini-eu" hidden>Usar minha localização</button></div></div><div id="painel" hidden></div><p id="s" role="status">Digite o número da linha para começar.</p><div id="prev" role="status" hidden></div><button type="button" id="embarcar" hidden>Estou nesse ônibus</button><div id="bordo" aria-live="polite" hidden></div><button type="button" id="mais">Mais detalhes</button><div id="acoes" hidden><button type="button" id="salvar"></button><button type="button" id="renomear">Renomear</button><button type="button" id="todas">Todas as linhas</button></div></div>
<section id="tela" hidden><h1 id="titulo"></h1>
<div id="ir" hidden><form id="de" class="onde"><input id="qp" placeholder="Partida: minha localização" aria-label="Local de partida" enterkeyhint="search"><button type="submit">Buscar</button></form>
<form id="onde" class="onde"><input id="q" placeholder="Chegada: lugar ou endereço" aria-label="Local de chegada" enterkeyhint="search"><button type="submit">Buscar</button></form>
<div id="previa" role="img" aria-label="Prévia da partida e da chegada no mapa" hidden></div>
<button type="button" id="partida-mapa">Marcar partida no mapa</button><button type="button" id="partida-eu" hidden>Sair da minha localização</button>
<button type="button" id="no-mapa">Marcar chegada no mapa</button><div id="dsalvos" class="destinos"></div><button type="button" id="favd" hidden></button></div>
<button type="button" id="sem"></button>
<button type="button" id="guardar" hidden></button><p id="aviso" role="status"></p><div id="lista"></div></section>
<section id="tela-fav" hidden><h1>Favoritos</h1><h2>Meus pontos</h2><nav id="pts"></nav><h2>Meus destinos</h2><nav id="dfav"></nav></section>
<div id="tour" role="dialog" aria-modal="true" aria-labelledby="t-tit" hidden><div id="foco"></div><div id="seta"></div>
<div id="balao"><b id="t-tit"></b><p id="t-txt" aria-live="polite"></p><nav><button type="button" id="t-sair">Pular</button><small id="t-num"></small><button type="button" id="t-ant">Voltar</button><button type="button" id="t-prox"></button></nav></div></div>
<div id="abas"><button type="button" id="a-mapa" class="on"><svg viewBox="0 0 24 24"><path d="M9 4 3 6v14l6-2 6 2 6-2V4l-6 2zM9 4v14M15 6v14"/></svg>Mapa</button>
<button type="button" id="a-perto"><svg viewBox="0 0 24 24"><path d="M12 21s7-6 7-12a7 7 0 0 0-14 0c0 6 7 12 7 12z"/><circle cx="12" cy="9" r="2"/></svg>Perto</button>
<button type="button" id="a-ir"><svg viewBox="0 0 24 24"><path d="m3 11 18-8-8 18-2-8z"/></svg>Ir</button>
<button type="button" id="a-fav"><svg viewBox="0 0 24 24"><path d="m12 3 2.8 5.700 6.200.9-4.500 4.400 1.100 6.200-5.600-3-5.600 3 1.100-6.200L3 9.600l6.200-.9z"/></svg>Favoritos</button></div>
<script>
const $=id=>document.getElementById(id);
const mapa=L.map('mapa',{zoomControl:false}).setView([-22.91,-43.3],11);
const chave='__CHAVE__';
const estilos={liberty:'Liberty',bright:'Bright',positron:'Positron',dark:'Escuro'};
if(chave)estilos.voyager='Voyager';
let estilo='liberty',fundo=null,credito='';
try{estilo=localStorage.getItem('estilo')||estilo}catch(e){}
function usar(k){
  estilo=estilos[k]?k:'liberty';
  if(fundo)mapa.removeLayer(fundo);
  if(credito)mapa.attributionControl.removeAttribution(credito);
  mapa.getContainer().classList.remove('suave');
  try{
    if(estilo==='voyager'){
      credito='© OpenStreetMap © CARTO | SMTR/data.rio';
      fundo=L.tileLayer(`https://basemaps.cartocdn.com/rastertiles/voyager/{z}/{x}/{y}{r}.png?key=${encodeURIComponent(chave)}`,{maxZoom:20}).addTo(mapa);
    }else{
      fundo=L.maplibreGL({style:'https://tiles.openfreemap.org/styles/'+estilo,attributionControl:false}).addTo(mapa);
      credito='OpenFreeMap © OpenMapTiles © OpenStreetMap | SMTR/data.rio';
    }
  }catch(e){  // sem WebGL ou sem a biblioteca: volta ao mapa simples
    mapa.getContainer().classList.add('suave');
    credito='© OpenStreetMap | SMTR/data.rio';
    fundo=L.tileLayer('https://tile.openstreetmap.org/{z}/{x}/{y}.png',{maxZoom:19}).addTo(mapa);
  }
  mapa.attributionControl.addAttribution(credito);
  try{localStorage.setItem('estilo',estilo)}catch(e){}
  $('estilos').replaceChildren();
  for(const [id,nome] of Object.entries(estilos))botao($('estilos'),nome,id===estilo,()=>usar(id));
}
mapa.setMaxZoom(19);
const rota=L.layerGroup().addTo(mapa),grupo=L.layerGroup().addTo(mapa);
let linha='',sentido='',formas={},onibus=[],eu=null,ponto=null,marcaEu=null,seguir=false,enquadrar=false,plano=null,centrar=false;
let favs=[];try{favs=JSON.parse(localStorage.getItem('favs'))||[]}catch(e){}
function botao(pai,texto,ativo,acao){const b=document.createElement('button');b.textContent=texto;b.className=ativo?'on':'';b.onclick=acao;pai.append(b)}
let pts=[];try{pts=JSON.parse(localStorage.getItem('pontos'))||[]}catch(e){}
if(pts.some(x=>x.linha)){
  try{localStorage.setItem('pontos_antigos',JSON.stringify(pts))}catch(e){}
  const unicos=[];
  for(const x of pts)if(!unicos.some(y=>y.apelido===x.apelido&&Math.hypot(y.lat-x.lat,y.lon-x.lon)<.00055))unicos.push({apelido:x.apelido,lat:x.lat,lon:x.lon});
  pts=unicos;try{localStorage.setItem('pontos',JSON.stringify(pts))}catch(e){}
}
const salvo=()=>ponto&&pts.find(x=>x.id&&x.id===ponto.id||x.lat===ponto.lat&&x.lon===ponto.lon);
function gravar(){try{localStorage.setItem('pontos',JSON.stringify(pts))}catch(e){}menus();previsao()}
let dests=[],nomeDestino='';try{dests=JSON.parse(localStorage.getItem('destinos'))||[]}catch(e){}
const destSalvo=()=>destino&&dests.find(x=>x.lat===destino[0]&&x.lon===destino[1]);
function irPara(x){definirChegada([x.lat,x.lon],x.apelido);calcular()}
const camadaPts=L.layerGroup().addTo(mapa);
// marca no mapa os pontos salvos; o mesmo lugar salvo para várias linhas vira um só alfinete
function marcarFavoritos(){
  camadaPts.clearLayers();
  for(const lista of lugares()){
    const caixa=document.createElement('div');caixa.className='cep';
    for(const x of lista)botao(caixa,x.apelido,false,()=>{mapa.closePopup();verFavorito([x])});
    const nome=document.createElement('span');nome.textContent=lista.map(x=>x.apelido).join(' / ');
    L.marker([lista[0].lat,lista[0].lon],{zIndexOffset:500,
      icon:L.divIcon({className:'',iconSize:[28,28],iconAnchor:[6,26],html:'<svg width="28" height="28" viewBox="0 0 24 24" fill="#ffc400" stroke="#14213d" stroke-width="1.8"><path d="M12 22s7-7 7-13a7 7 0 0 0-14 0c0 6 7 13 7 13z"/></svg>'})})
      .bindTooltip(nome).bindPopup(caixa).addTo(camadaPts);
  }
  for(const x of dests){
    const caixa=document.createElement('div');caixa.className='cep';
    botao(caixa,`Ir para ${x.apelido}`,false,()=>{mapa.closePopup();irPara(x)});
    const nome=document.createElement('span');nome.textContent=x.apelido;
    L.marker([x.lat,x.lon],{zIndexOffset:600,
      icon:L.divIcon({className:'',iconSize:[28,28],iconAnchor:[14,14],html:'<svg width="28" height="28" viewBox="0 0 24 24" fill="#ffc400" stroke="#14213d" stroke-width="1.8"><path d="m12 3 2.8 5.7 6.2.9-4.5 4.4 1.1 6.2-5.6-3-5.6 3 1.1-6.2L3 9.6l6.2-.9z"/></svg>'})})
      .bindTooltip(nome).bindPopup(caixa).addTo(camadaPts);
  }
}
function menus(){
  letreiro();atalhos();
  marcarFavoritos();
  for(const id of ['dsalvos']){$(id).replaceChildren();dests.forEach(x=>botao($(id),x.apelido,x===destSalvo(),()=>irPara(x)))}
  $('favd').hidden=!destino;$('favd').textContent=destSalvo()?'★ Remover destino dos favoritos':'☆ Salvar destino nos favoritos';
  $('pts').replaceChildren();
  listarFavoritos();
  $('favs').replaceChildren();favs.forEach(n=>botao($('favs'),'★ '+n,n===linha,()=>buscar(n)));
  $('fav').textContent=favs.includes(linha)?'★':'☆';
  $('dirs').replaceChildren();
  const ids=Object.keys(formas);
  if(ids.length){botao($('dirs'),'Todos',!sentido,()=>escolher(''));
    ids.forEach(k=>botao($('dirs'),'→ '+formas[k].nome,k===sentido,()=>escolher(k)))}
}
function escolher(k){sentido=k;ponto=null;enquadrar=true;desenharRota();if(eu)pontoPerto();menus();desenhar()}
function desenharRota(){
  rota.clearLayers();
  for(const [k,f] of Object.entries(formas)){
    if(sentido&&k!==sentido)continue;
    L.polyline(f.trajeto,{color:'#fff',weight:9,opacity:.9}).addTo(rota);
    const viagem=plano&&k===sentido&&k===plano.sentido&&linha===plano.linha;
    L.polyline(f.trajeto,{color:k==='1'?'#e4572e':'#2a7fff',weight:5,opacity:viagem?.35:1}).addTo(rota);
    if(viagem)desenharViagem();
    if(sentido)f.paradas.forEach(p=>L.circleMarker([p.lat,p.lon],{radius:5,weight:2,color:'#14213d',fillColor:'#fff',fillOpacity:1})
      .on('click',()=>{ponto=p;menus();desenhar()}).addTo(rota));
  }
}
function desenharViagem(){
  const sobe=[plano.sobe.lat,plano.sobe.lon],ape={color:'#687089',weight:4,dashArray:'2 8'};
  L.polyline([plano.de,sobe],ape).addTo(rota);
  const b=plano.troca;
  L.polyline([plano.desce_em,b?[b.sobe.lat,b.sobe.lon]:plano.para],ape).addTo(rota);
  if(b){
    L.polyline([b.desce_em,plano.para],ape).addTo(rota);
    L.polyline(b.trecho,{color:'#14213d',weight:8}).addTo(rota);
    L.polyline(b.trecho,{color:'#7ad151',weight:4}).addTo(rota);
    for(const [pos,texto] of [[[b.sobe.lat,b.sobe.lon],'Pegue a '+b.linha],[b.desce_em,'Destino: desça aqui']])
      L.circleMarker(pos,{radius:9,color:'#14213d',weight:3,fillColor:'#7ad151',fillOpacity:1})
        .bindTooltip(texto,{permanent:true,direction:'bottom'}).addTo(rota);
  }
  L.polyline(plano.trecho,{color:'#14213d',weight:8}).addTo(rota);
  L.polyline(plano.trecho,{color:'#ffc400',weight:4}).addTo(rota);
  for(const [pos,texto] of [[sobe,'Suba aqui'],[plano.desce_em,plano.troca?'Troque aqui':'Desça aqui']])
    L.circleMarker(pos,{radius:9,color:'#14213d',weight:3,fillColor:'#ffc400',fillOpacity:1})
      .bindTooltip(texto,{permanent:true,direction:'top'}).addTo(rota);
  L.marker(plano.para).addTo(rota);
}
function pontoPerto(){
  const f=formas[sentido];if(!f||!f.paradas.length)return;
  ponto=f.paradas.reduce((a,b)=>mapa.distance(eu,[b.lat,b.lon])<mapa.distance(eu,[a.lat,a.lon])?b:a);
}
// ---- "estou nesse ônibus" ----
let noBus=null,telaAcesa=null;
// mesma conta do servidor: metros percorridos no trajeto e distância até ele
function noTrajeto(t,p,de=0,ate=1e9){
  const k=Math.cos(p[0]*Math.PI/180)*111320;let ac=0,m=0,d=1e9;
  for(let i=0;i<t.length-1;i++){
    const ax=(t[i][1]-p[1])*k,ay=(t[i][0]-p[0])*110540,dx=(t[i+1][1]-t[i][1])*k,dy=(t[i+1][0]-t[i][0])*110540;
    const c=Math.hypot((t[i+1][1]-t[i][1])*111320*Math.cos(t[i][0]*Math.PI/180),dy);
    if(ac+c>=de&&ac<=ate){
      const u=Math.max(0,Math.min(1,-(ax*dx+ay*dy)/(dx*dx+dy*dy||1))),dist=Math.hypot(ax+u*dx,ay+u*dy);
      if(dist<d){d=dist;m=ac+u*c}
    }
    ac+=c;
  }
  return {m,d};
}
function el(tag,texto){const e=document.createElement(tag);e.textContent=texto||'';return e}
async function manterTela(){try{if(noBus&&navigator.wakeLock)telaAcesa=await navigator.wakeLock.request('screen')}catch(e){}}
document.addEventListener('visibilitychange',()=>{if(!document.hidden)manterTela()});
function embarcar(o,k){
  k=k||o.sentido;mapa.closePopup();
  const f=formas[k];if(!f){$('s').textContent='Não tenho o trajeto desse ônibus.';return}
  sentido=k;ponto=null;plano=null;enquadrar=false;desenharRota();menus();
  const ini=noTrajeto(f.trajeto,[o.lat,o.lon]);
  noBus={carro:o.carro,linha,sentido:k,m:o.m??ini.m,seguir:true,avisado:false,destino:null};
  const c=$('bordo');c.replaceChildren(el('b'),el('small'),el('ul'));
  const sel=el('select');sel.setAttribute('aria-label','Onde você vai descer');
  sel.add(new Option('Avisar quando eu for descer em…',''));
  f.paradas.forEach((p,i)=>{if(p.m>noBus.m)sel.add(new Option(p.nome,i))});
  sel.onchange=()=>{noBus.destino=sel.value===''?null:f.paradas[+sel.value];noBus.avisado=false;bordo()};
  c.append(sel);
  botao(c,'Centralizar no ônibus',false,()=>{noBus.seguir=true;bordo()});
  botao(c,'Saí do ônibus',false,()=>{sair();desenhar()});
  manterTela();aba('mapa');desenhar();
}
function sair(){
  noBus=null;$('bordo').hidden=true;$('bordo').className='';
  if(telaAcesa){telaAcesa.release().catch(()=>{});telaAcesa=null}
}
function bordo(){
  const f=formas[noBus.sentido];if(!f)return;
  const o=onibus.find(x=>x.carro===noBus.carro);
  const perto=p=>noTrajeto(f.trajeto,p,noBus.m-300,noBus.m+2500);
  const doBus=o?perto([o.lat,o.lon]):null,meu=eu?perto(eu):null;
  // o GPS do celular é mais atual; só vale se estiver no trajeto e coerente com o ônibus
  const usaMeu=meu&&meu.d<100&&(!doBus||doBus.d>150||Math.abs(meu.m-doBus.m)<1500);
  let pos=null;
  if(usaMeu){noBus.m=meu.m;pos=eu}else if(doBus&&doBus.d<150){noBus.m=doBus.m;pos=[o.lat,o.lon]}
  if(pos&&noBus.seguir)mapa.setView(pos,Math.max(mapa.getZoom(),16));
  const c=$('bordo'),[titulo,info,ul]=c.children;c.hidden=false;
  titulo.textContent=`Você está no ${noBus.linha} · carro ${noBus.carro}`;
  const idade=o?Math.round((Date.now()/1000-o.hora)/60):null;
  info.textContent=usaMeu?'Acompanhando pelo GPS do seu celular.':!pos?'Sem posição confiável agora. Mostrando a última.':`Pelo GPS do ônibus, há ${idade} min.`;
  const faltam=f.paradas.filter(p=>p.m>noBus.m+30);
  const proximas=faltam.length?faltam.slice(0,3).map((p,i)=>(i?'':'Próximo: ')+p.nome):['Fim da linha.'];
  if([...ul.children].map(x=>x.textContent).join('|')!==proximas.join('|'))ul.replaceChildren(...proximas.map(x=>el('li',x)));
  const d=noBus.destino;if(!d){c.className='';return}
  const resta=d.m-noBus.m,n=faltam.filter(p=>p.m<=d.m).length;
  const chegando=n<=2||resta<400;
  info.textContent+=resta<-50?' Você passou do seu ponto.':` Faltam ${n} ponto(s) até ${d.nome}.`;
  c.className=chegando?'alerta':'';
  if(chegando&&!noBus.avisado&&pos){
    noBus.avisado=true;titulo.textContent='🔔 Prepare-se para descer!';
    if(navigator.vibrate)navigator.vibrate([500,200,500,200,500]);
  }else if(chegando)titulo.textContent='🔔 Prepare-se para descer!';
}
mapa.on('dragstart',()=>{if(noBus)noBus.seguir=false});
// botão do rodapé: escolhe o ônibus da linha mais perto de você
$('embarcar').onclick=async()=>{
  let p;try{p=await localizar()}catch(e){$('s').textContent='Sem sua localização: toque no seu ônibus no mapa.';return}
  const lista=onibus.filter(o=>(!sentido||o.sentido===sentido)&&Date.now()/1000-o.hora<300)
    .map(o=>[mapa.distance(p,[o.lat,o.lon]),o]).sort((a,b)=>a[0]-b[0]);
  if(!lista.length||lista[0][0]>600){$('s').textContent='Nenhum ônibus desta linha perto de você. Se estiver nele, toque nele no mapa.';return}
  const [d,o]=lista[0];
  if(!o.sentido){$('s').textContent='Toque no seu ônibus no mapa e escolha o destino dele.';return}
  if(await pergunta(`Você está no carro ${o.carro} (a ${Math.round(d)} m)?`))embarcar(o);
};
function caixaBus(carro,texto){
  const caixa=el('div');caixa.append(el('div',texto));
  const o=onibus.find(x=>x.carro===carro),ids=o&&o.sentido?[o.sentido]:Object.keys(formas);
  for(const k of ids){
    if(!formas[k])continue;
    botao(caixa,ids.length>1?`Estou nele, indo para ${formas[k].nome}`:'Estou nesse ônibus',false,()=>embarcar(onibus.find(x=>x.carro===carro)||o,k));
    caixa.lastChild.className='embarca';
  }
  return caixa;
}
function previsao(){
  letreiro();atalhos();
  if(noBus&&(noBus.linha!==linha||noBus.sentido!==sentido))sair();
  $('embarcar').hidden=!!noBus||!linha||!onibus.length;
  if(noBus){$('prev').hidden=true;$('acoes').hidden=true;bordo();return}
  const marcado=salvo();
  $('acoes').hidden=!ponto;$('acoes').classList.toggle('novo',!marcado);$('todas').hidden=!ponto||!ponto.id;$('renomear').hidden=!marcado;
  $('salvar').textContent=marcado?'★ Remover ponto':'☆ Salvar ponto';
  $('prev').hidden=!linha||!formas||!Object.keys(formas).length;
  if(!sentido){$('prev').textContent='Escolha o sentido para ver pontos e previsão.';return}
  if(!ponto){$('prev').textContent='Toque em um ponto (ou no botão Onde estou) para ver a previsão.';return}
  const t=onibus.filter(o=>o.sentido===sentido&&o.m!==null&&o.m<ponto.m&&Date.now()/1000-o.hora<300).map(o=>{
    const v=Math.min(10,Math.max(2.2,o.media||4.7));
    return {carro:o.carro,min:Math.max(0,Math.round(((ponto.m-o.m)/v-(Date.now()/1000-o.hora))/60))}}).sort((a,b)=>a.min-b.min).slice(0,3);
  const caixa=document.createElement('div'),cria=(tag,texto)=>{const e=document.createElement(tag);e.textContent=texto;return e};
  caixa.replaceChildren(cria('div',marcado?marcado.apelido:ponto.nome));
  const mostrar=()=>{if($('prev').innerHTML!==caixa.innerHTML){trocar($('prev'),[...caixa.childNodes]);virar()}};
  if(!t.length){caixa.append(cria('small','Sem previsão agora.'));mostrar();return}
  const cartoes=cria('div','');cartoes.className='chegadas';
  for(const x of t){const c=cria('div','');c.append(cria('b',x.min<1?'Já':'~'+x.min),cria('small',(x.min<1?'chegando':'min')+' · '+x.carro));cartoes.append(c)}
  caixa.append(cartoes);
  mostrar();
}
let situ={chave:''};
const chaveSitu=()=>`linha=${encodeURIComponent(linha)}&sentido=${sentido||''}&m=${ponto?ponto.m:''}`;
async function situacao(){
  const chave=chaveSitu();
  if(situ.chave!==chave)situ={chave};
  try{const d=await pedir('/situacao?'+chave);if(chave!==chaveSitu())return;situ={chave,d};desenhar()}catch(e){}
}
function textoSitu(){
  if(situ.chave!==chaveSitu()){situacao();return ''}
  const d=situ.d;if(!d)return '';
  const hm=t=>new Date(t*1000).toLocaleTimeString('pt-BR',{hour:'2-digit',minute:'2-digit'});
  let t='';
  const ha=d.visto?Math.round((Date.now()/1000-d.visto)/60):null;
  if(ha===null)t+=`. Sem sinal desta linha desde que o app foi ligado (${hm(d.desde)})`;
  else if(ha>=5)t+=`. Último sinal da linha às ${hm(d.visto)}, há ${ha<60?ha+' min':Math.floor(ha/60)+' h '+ha%60+' min'}`;
  if(sentido){
    const onde=ponto?'neste ponto':'no meio do trajeto';
    t+=d.intervalo!==null?`. Passando a cada ~${d.intervalo} min ${onde} (últimos 90 min)`:`. Intervalo ${onde}: ainda sem passagens suficientes`;
  }
  return t;
}
let recebido=false;  // já chegou resposta para a linha pesquisada?
const marcas=new Map();  // carro -> marcador, reaproveitado para não piscar
// desliza o marcador até a nova posição do GPS, em vez de pular
function deslizar(x,para){
  if(x.alvo&&x.alvo[0]===para[0]&&x.alvo[1]===para[1])return;
  x.alvo=para;cancelAnimationFrame(x.anim);
  const de=x.m.getLatLng();
  // salto grande, aba escondida ou pouco movimento pedido no aparelho: vai direto
  if(document.hidden||mapa.distance(de,para)>800||matchMedia('(prefers-reduced-motion:reduce)').matches){x.m.setLatLng(para);return}
  const inicio=performance.now();
  const passo=agora=>{
    if(!grupo.hasLayer(x.m))return;
    const f=Math.max(0,Math.min(1,(agora-inicio)/DESLIZE));
    x.m.setLatLng([de.lat+(para[0]-de.lat)*f,de.lng+(para[1]-de.lng)*f]);
    if(f<1)x.anim=requestAnimationFrame(passo);
  };
  x.anim=requestAnimationFrame(passo);
}
const DESLIZE=10000;  // duração em milissegundos
function desenhar(){
  const d=onibus.filter(o=>!sentido||o.sentido===sentido);
  const perto=eu&&d.length?d.reduce((a,b)=>mapa.distance(eu,[b.lat,b.lon])<mapa.distance(eu,[a.lat,a.lon])?b:a):null;
  const carros=new Set(d.map(o=>o.carro));
  for(const [carro,x] of marcas)if(!carros.has(carro)){grupo.removeLayer(x.m);marcas.delete(carro)}
  for(const o of d){
    const min=Math.max(0,Math.round((Date.now()/1000-o.hora)/60));
    const seta=o.rumo===null?'':`<i>▲</i>`;
    const num=linha.replace(/[^A-Z0-9]/g,'').slice(0,5);
    const html=`<div class="bus ${noBus&&o.carro===noBus.carro?'meu':o===perto?'perto':''}">${num}${seta}</div>`;
    const icone=()=>L.divIcon({className:'',iconSize:[44,26],html});
    const texto=`Carro ${o.carro}, ${o.vel} km/h, há ${min} min`,opacity=min>5?.4:1;
    let x=marcas.get(o.carro);
    if(!x||!grupo.hasLayer(x.m)){
      x={m:L.marker([o.lat,o.lon],{icon:icone(),opacity}),html,texto};
      x.m.bindPopup(caixaBus(o.carro,texto),{autoPan:false}).addTo(grupo);marcas.set(o.carro,x);girar(x,o.rumo);
      continue;
    }
    deslizar(x,[o.lat,o.lon]);x.m.setOpacity(opacity);
    if(x.html!==html){x.m.setIcon(icone());x.html=html;x.ang=null}
    girar(x,o.rumo);
    if(x.texto!==texto){x.m.setPopupContent(caixaBus(o.carro,texto));x.texto=texto}
  }
  if(linha){
    let t=d.length?`${d.length} ônibus da linha ${linha}`:`Nenhum ônibus da linha ${linha} nesta seleção agora.`;
    if(perto){const m=mapa.distance(eu,[perto.lat,perto.lon]);t+=`. Mais perto (em linha reta): ${m<1000?Math.round(m)+' m':(m/1000).toFixed(1)+' km'}`}
    const sem=onibus.filter(o=>o.sentido===null).length;
    if(sentido&&sem)t+=`. ${sem} ainda sem sentido identificado (veja em Todos)`;
    if(!recebido)t=`Buscando ônibus da linha ${linha}…`;
    t+=textoSitu();
    blocos(t);
  }
  previsao();
  if(enquadrar&&d.length){mapa.fitBounds(d.map(o=>[o.lat,o.lon]).concat(eu?[eu]:[]),{paddingTopLeft:[30,140],paddingBottomRight:[70,220],maxZoom:15});enquadrar=false}
}
async function pedir(u){const r=await fetch(u);if(!r.ok)throw 0;return r.json()}
async function atualizar(){
  if(!linha)return;const pedida=linha;
  try{const d=await pedir('/api?linha='+encodeURIComponent(pedida));if(pedida!==linha)return;onibus=d;recebido=true;desenhar();situacao()}
  catch(e){$('s').textContent='Não consegui buscar os dados. Tento de novo em 10 s.'}
}
function aba(n){
  $('guardar').hidden=true;
  vez++;vendo='';marcando='';
  $('tela-fav').hidden=n!=='fav';$('tela').hidden=n!=='perto'&&n!=='ir'&&n!=='ponto';$('ir').hidden=n!=='ir';
  for(const k of ['mapa','perto','ir','fav'])$('a-'+k).className=n===k?'on':'';
  if(n==='ir')previa();
}
// vez: descarta respostas que chegam depois que a pessoa já mudou de tela
let vez=0,vendo='',marcando='',origem=null,destino=null,marcaO=null,marcaD=null;
function tela(n,titulo,aviso){aba(n);$('titulo').textContent=titulo;$('aviso').textContent=aviso;$('lista').replaceChildren();return vez}
function item(texto,detalhe,acao,selos=[]){const b=document.createElement('button'),p=document.createElement('small');b.type='button';b.textContent=texto;p.textContent=detalhe;b.append(p);b.onclick=acao;
  if(selos.length){const c=document.createElement('span');c.className='selos';for(const n of selos){const e=document.createElement('span');e.textContent=n;c.append(e,' ')}b.prepend(c)}
  else if(!detalhe)b.className='acao';
  $('lista').append(b)}
const dist=m=>m<1000?m+' m':(m/1000).toFixed(1)+' km';
const tempo=t=>t.length?t.map(m=>m<1?'chegando':'~'+m+' min').join(', '):'sem previsão agora';
function localizar(){return new Promise((ok,erro)=>{
  if(eu)return ok(eu);
  if(!navigator.geolocation||!isSecureContext)return erro();
  navigator.geolocation.getCurrentPosition(p=>{acompanhar();ok([p.coords.latitude,p.coords.longitude])},erro,{enableHighAccuracy:true,timeout:10000});
})}
function marcar(qual,titulo){aba('mapa');marcando=qual;$('s').textContent=titulo;painel()}
function definirChegada(p,nome){
  destino=p;nomeDestino=nome;$('q').value=nome||'Ponto marcado no mapa';
  marcaD=marcaD||L.marker(p).addTo(mapa);marcaD.setLatLng(p);previa();
}
// p=null volta a sair da localização do aparelho
function definirPartida(p,nome){
  origem=p;$('qp').value=$('qi').value=p?nome||'Ponto marcado no mapa':'';$('partida-eu').hidden=$('ini-eu').hidden=!p;painelN=null;
  if(!p){if(marcaO){marcaO.remove();marcaO=null}previa();return}
  marcaO=marcaO||L.marker(p,{interactive:false}).addTo(mapa);marcaO.setIcon(simbolo('Saída'));marcaO.setLatLng(p);previa();
}
mapa.on('click',e=>{
  if(!marcando)return;const p=[e.latlng.lat,e.latlng.lng],qual=marcando;
  if(qual==='destino'){definirChegada(p,'');calcular()}
  else{definirPartida(p,'');if(qual==='inicio'){aba('mapa');mostrarPartida()}else qual==='perto'?pontosPerto():calcular()}
});
let sem=false;try{sem=localStorage.getItem('sem')==='1'}catch(e){}
const filtro=()=>sem?'&sem=1':'';
function rotular(){$('sem').textContent=(sem?'☑':'☐')+' Esconder frescões (tarifa mais alta)'}
rotular();
$('sem').onclick=()=>{
  sem=!sem;try{localStorage.setItem('sem',sem?'1':'0')}catch(e){}rotular();
  if(vendo)verPonto(vendo);else if($('a-perto').className==='on')pontosPerto();else calcular();
};
async function pontosPerto(){
  const v=tela('perto','Perto de mim','Procurando você…');let p;
  try{p=await localizar()}catch(e){
    if(v!==vez)return;
    if(!origem){$('aviso').textContent='Sem acesso à sua localização.';item('Marcar onde estou no mapa','',()=>marcar('perto','Toque no mapa onde você está.'));return}
    p=origem}
  try{const d=await pedir(`/perto?lat=${p[0]}&lon=${p[1]}`+filtro());if(v!==vez)return;
    $('aviso').textContent=d.length?'Distâncias em linha reta.':'Nenhum ponto a menos de 800 m.';
    d.forEach(x=>item(`${x.nome} · ${dist(x.dist)}`,'',()=>verPonto(x.id),x.linhas));
    if(!eu)item('Mudar onde estou','',()=>marcar('perto','Toque no mapa onde você está.'));
  }catch(e){if(v===vez)$('aviso').textContent='Não consegui buscar os pontos. Tente de novo.'}
}
async function verPonto(id,atualizando){
  if(!atualizando){tela('ponto','Ponto','Buscando…');vendo=id}
  const v=vez;
  try{const d=await pedir('/ponto?id='+encodeURIComponent(id)+filtro());if(v!==vez)return;
    if(!d)throw 0;
    const fav=pts.find(x=>x.id===id);$('titulo').textContent=fav?fav.apelido:d.nome;
    const g=$('guardar');g.hidden=false;g.textContent=fav?'★ Remover ponto':'☆ Salvar ponto';
    g.onclick=async()=>{if(fav){pts=pts.filter(x=>x!==fav);gravar()}else await salvarPonto({id,nome:d.nome,lat:d.lat,lon:d.lon});if(v===vez)verPonto(id,true)};
    $('aviso').textContent=d.gps?'Previsões estimadas pelo GPS.':'GPS indisponível agora. Linhas deste ponto:';
    // se as linhas são as mesmas, troca só os minutos, sem recriar os cards
    d.linhas.sort((a,b)=>a.linha.localeCompare(b.linha,'pt-BR',{numeric:true})||a.destino.localeCompare(b.destino));
    const chave=JSON.stringify(d.linhas.map(x=>[x.linha,x.destino,x.sentido])),cards=$('lista').children;
    if(atualizando&&$('lista').dataset.chave===chave&&cards.length===d.linhas.length){
      d.linhas.forEach((x,i)=>{const s=cards[i].querySelector('small'),t=tempo(x.min);if(s.textContent!==t)s.textContent=t});return}
    $('lista').replaceChildren();$('lista').dataset.chave=chave;
    d.linhas.forEach(x=>item(`→ ${x.destino}`,tempo(x.min),()=>buscar(x.linha,{sentido:x.sentido,lat:d.lat,lon:d.lon}),[x.linha]));
  }catch(e){if(v===vez)$('aviso').textContent='Não consegui atualizar este ponto.'}
}
const camadaMeu=L.layerGroup().addTo(mapa);
async function meuCaminho(p){
  let antes='';try{antes=localStorage.getItem('meuCaminho')||''}catch(e){}
  const t=await pergunta('Quais linhas, na ordem? Separe por vírgula.',antes);
  if(!t||!t.trim())return;
  try{localStorage.setItem('meuCaminho',t)}catch(e){}
  const v=tela('ir','Meu caminho','Montando…');
  try{const d=await pedir(`/montar?lat=${p[0]}&lon=${p[1]}&dlat=${destino[0]}&dlon=${destino[1]}&linhas=`+encodeURIComponent(t));if(v!==vez)return;
    $('aviso').textContent=d.erro||'Toque em uma etapa para ver os ônibus da linha. Caminhadas em linha reta.';
    if(!d.erro){
      camadaMeu.clearLayers();
      d.pernas.forEach((x,i)=>{
        L.polyline(x.trecho,{color:['#1565c0','#e65100','#2e7d32','#6a1b9a','#c62828'][i],weight:6}).addTo(camadaMeu);
        item(`${i+1}º: linha ${x.linha} → ${x.destino}`,`Ande ${dist(x.ape)} até ${x.sobe.nome}. Desça em ${x.desce.nome} (${dist(x.viagem)} de ônibus).`,
          ()=>{camadaMeu.clearLayers();buscar(x.linha,{sentido:x.sentido,lat:x.sobe.lat,lon:x.sobe.lon})});
      });
      item(`Depois, ande ${dist(d.depois)} até o destino`,'Toque para ver o caminho no mapa',()=>{aba('mapa');mapa.fitBounds(d.pernas.flatMap(x=>x.trecho),{padding:[40,40]})});
    }
    item('Trocar as linhas','',()=>meuCaminho(p));item('Voltar às sugestões','',()=>calcular());
  }catch(e){if(v===vez)$('aviso').textContent='Não consegui montar. Tente de novo.'}
}
async function calcular(){
  camadaMeu.clearLayers();
  const v=tela('ir','Como chegar','Comparando linhas diretas e com baldeação…');
  menus();
  if(!destino){$('aviso').textContent='Digite o local de chegada ou marque no mapa.';return}
  let p=origem;
  if(!p)try{p=await localizar()}catch(e){
    if(v!==vez)return;
    $('aviso').textContent='Sem acesso à sua localização. Digite o local de partida ou marque no mapa.';item('Marcar de onde saio no mapa','',()=>marcar('origem','Toque no mapa de onde você vai sair.'));return}
  if(v!==vez)return;previa();
  try{const d=await pedir(`/ir?lat=${p[0]}&lon=${p[1]}&dlat=${destino[0]}&dlon=${destino[1]}`+filtro());if(v!==vez)return;
    $('aviso').textContent=!d.length?'Nenhuma opção, nem com uma baldeação, com pontos a até 700 m da saída e do destino.':'Quem chega antes ao destino vem primeiro (estimativa). Caminhadas em linha reta.';
    d.forEach((o,i)=>{const b=o.troca;
      const passa=o.sem_previsao?'sem previsão':o.min[0]<1?'chegando agora':`passa em ${o.min[0]} min (${relogio(o.min[0])})`;
      let troca='';
      if(b){
        troca=` Desça em ${o.desce} e ande ${dist(b.ape)} até ${b.sobe.nome}, onde você deve chegar às ${relogio(b.chego)}. `+
          (b.fonte==='gps'?`A ${b.linha} passa às ${relogio(b.passa)} (espera de ${b.espera} min).${b.passa-b.chego<4?' Baldeação apertada.':''}`
           :`A ${b.linha} ainda não tem previsão para esse horário: espera estimada em ${b.espera} min.`)+
          (b.perde!==null?` A das ${relogio(b.perde)} não dá para pegar.`:'')+` Desça em ${b.desce}`;
      }else troca=` Desça em ${o.desce}`;
      item((i?'':'✅ Melhor: ')+`${b?o.linha+' + '+b.linha:o.linha} · chegada ~${relogio(o.total)} (${o.total} min)`,
        `${o.linha} ${passa}. Suba em ${o.sobe.nome} (${dist(o.ate)} a pé).${troca} (${dist(o.depois)} até o destino). Trânsito medido em ${o.medido}% do trajeto.`+
        (o.sem_previsao?' Espera do 1º ônibus presumida em 15 min.':''),
        ()=>{
          if(marcaD){marcaD.remove();marcaD=null}
          buscar(o.linha,{sentido:o.sentido,lat:o.sobe.lat,lon:o.sobe.lon,plano:{...o,de:p,para:destino}})},b?[o.linha,b.linha]:[o.linha])});
    if(d.length)item('🔄 Atualizar chegadas','',()=>calcular());
    item('Escolher minhas linhas','Ex.: 10, 319, 448',()=>meuCaminho(p));
    item('Mudar de onde saio','',()=>marcar('origem','Toque no mapa de onde você vai sair.'));
  }catch(e){if(v===vez)$('aviso').textContent='Não consegui calcular. Tente de novo.'}
}
// mapinha do "Como chegar": mostra o que já foi escolhido
var miniMapa=null,miniPontos=null;
function previa(){
  const caixa=$('previa'),de=origem||eu;
  if($('ir').hidden||$('tela').hidden)return;
  caixa.hidden=!de&&!destino;if(caixa.hidden)return;
  if(!miniMapa){
    miniMapa=L.map(caixa,{dragging:false,scrollWheelZoom:false,touchZoom:false,doubleClickZoom:false});
    L.tileLayer('https://tile.openstreetmap.org/{z}/{x}/{y}.png',{maxZoom:19,attribution:'© OpenStreetMap'}).addTo(miniMapa);
    miniPontos=L.layerGroup().addTo(miniMapa);
  }
  miniMapa.invalidateSize();miniPontos.clearLayers();
  const marcas=[];
  if(de)marcas.push([de,origem?'Saída':'Você','#2e9e5b']);
  if(destino)marcas.push([destino,'Chegada','#d7263d']);
  for(const [pos,nome,cor] of marcas)L.circleMarker(pos,{radius:8,color:'#fff',weight:3,fillColor:cor,fillOpacity:1}).bindTooltip(nome,{permanent:true,direction:'top'}).addTo(miniPontos);
  // tracejado: liga os dois pontos, não é o caminho do ônibus
  if(marcas.length>1){L.polyline([de,destino],{color:'#14213d',weight:3,dashArray:'6 8'}).addTo(miniPontos);miniMapa.fitBounds([de,destino],{padding:[40,40],maxZoom:16,animate:false})}
  else miniMapa.setView(marcas[0][0],15,{animate:false});
}
async function procurarEndereco(campo,escolher){
  const q=$(campo).value.trim();if(!q)return;$(campo).blur();
  const v=tela('ir','Como chegar',campo==='qp'?'Procurando o local de partida…':'Procurando o local de chegada…');
  try{const c=eu?L.latLng(eu):mapa.getCenter(),d=await pedir('/local?q='+encodeURIComponent(q)+'&lat='+c.lat+'&lon='+c.lng);if(v!==vez)return;
    $('aviso').textContent=d.length?(campo==='qp'?'De onde você sai?':'Para onde você vai?')+' (endereços © OpenStreetMap)':'Endereço não encontrado. Tente outro nome ou marque no mapa.';
    d.forEach(x=>item(x.nome,x.dist===undefined?'':(x.dist<1000?x.dist+' m':(x.dist/1000).toFixed(1).replace('.',',')+' km')+(eu?' de você':' do centro do mapa'),()=>{escolher([x.lat,x.lon],x.nome.split(',').slice(0,2).join(','));calcular()}));
  }catch(e){if(v===vez)$('aviso').textContent='A busca de endereço falhou. Marque o local no mapa.'}
}
$('de').onsubmit=e=>{e.preventDefault();if($('qp').value.trim())procurarEndereco('qp',definirPartida);else{definirPartida(null);calcular()}};
$('onde').onsubmit=e=>{e.preventDefault();procurarEndereco('q',definirChegada)};
$('partida-mapa').onclick=()=>marcar('origem','Toque no mapa de onde você vai sair.');
$('partida-eu').onclick=()=>{definirPartida(null);calcular()};
$('no-mapa').onclick=()=>marcar('destino','Toque no mapa onde você quer chegar.');
$('a-perto').onclick=pontosPerto;$('a-ir').onclick=()=>calcular();
$('todas').onclick=()=>verPonto(ponto.id);
$('l').oninput=()=>{$('x').hidden=!$('l').value};
$('x').onclick=()=>{
  sair();$('embarcar').hidden=true;
  linha='';plano=null;sentido='';formas={};onibus=[];ponto=null;enquadrar=false;$('l').value='';$('x').hidden=true;
  rota.clearLayers();grupo.clearLayers();menus();$('acoes').hidden=true;$('prev').hidden=true;
  $('s').textContent='Digite o número da linha para começar.';$('l').focus();
};
setInterval(()=>{if(vendo)verPonto(vendo,true)},20000);
$('a-mapa').onclick=()=>{aba('mapa');painel()};$('a-fav').onclick=()=>aba('fav');
new ResizeObserver(()=>document.documentElement.style.setProperty('--folha',$('folha').offsetHeight+'px')).observe($('folha'));
async function buscar(n,alvo){
  aba('mapa');$('l').blur();
  linha=n;plano=alvo&&alvo.plano||null;$('l').value=n;$('x').hidden=false;sentido='';ponto=null;formas={};onibus=[];recebido=false;enquadrar=!alvo;
  rota.clearLayers();grupo.clearLayers();menus();$('prev').hidden=true;$('s').textContent='Buscando…';
  atualizar();
  try{const d=await pedir('/trajeto?linha='+encodeURIComponent(n));if(n!==linha)return;formas=d;
    if(alvo&&d[alvo.sentido]){
      sentido=alvo.sentido;
      ponto=d[sentido].paradas.find(p=>p.lat===alvo.lat&&p.lon===alvo.lon)||null;
      mapa.setView([alvo.lat,alvo.lon],15);
      if(!ponto)$('s').textContent='Esse ponto não está mais no trajeto da linha.';
    }
    desenharRota();menus();
    if(plano)mapa.fitBounds(plano.trecho.concat(plano.troca?plano.troca.trecho:[],[plano.de,plano.para]),{paddingTopLeft:[30,140],paddingBottomRight:[70,220]});
    if(alvo&&ponto)desenhar();else previsao()}catch(e){console.error(e);$('s').textContent='Erro ao desenhar o trajeto: '+(e&&e.message||e)}
}
$('f').onsubmit=e=>{e.preventDefault();const n=$('l').value.trim().toUpperCase();if(n)buscar(n)};
$('fav').onclick=()=>{if(!linha)return;favs=favs.includes(linha)?favs.filter(n=>n!==linha):[...favs,linha];
  try{localStorage.setItem('favs',JSON.stringify(favs))}catch(e){}menus()};
$('favd').onclick=async()=>{
  const x=destSalvo();
  if(x)dests=dests.filter(y=>y!==x);
  else{
    const nome=await pergunta('Nome do destino:',nomeDestino||'Destino');
    if(nome===null)return;
    dests.push({apelido:nome.trim()||nomeDestino||'Destino',lat:destino[0],lon:destino[1]});
  }
  try{localStorage.setItem('destinos',JSON.stringify(dests))}catch(e){}menus();
};
// segurar o dedo no mapa (ou botão direito) mostra o CEP
mapa.on('contextmenu',async e=>{
  const caixa=document.createElement('div');caixa.className='cep';caixa.textContent='Buscando o CEP…';
  const balao=L.popup().setLatLng(e.latlng).setContent(caixa).openOn(mapa);
  const linhaDe=(tag,texto)=>{const x=document.createElement(tag);x.textContent=texto;caixa.append(x);return x};
  try{const d=await pedir(`/cep?lat=${e.latlng.lat}&lon=${e.latlng.lng}`);
    caixa.replaceChildren();
    linhaDe('div',[d.rua,d.bairro].filter(Boolean).join(', ')||'Endereço sem nome');
    if(!d.ceps.length)linhaDe('div','Não achei o CEP deste lugar.');
    if(d.ceps.length>1)linhaDe('small','Essa rua tem mais de um CEP:');
    for(const c of d.ceps){
      linhaDe('b',c.cep);if(c.detalhe)linhaDe('small',c.detalhe);
      if(navigator.clipboard){const b=linhaDe('button','Copiar');b.type='button';
        b.onclick=()=>navigator.clipboard.writeText(c.cep).then(()=>b.textContent='Copiado',()=>b.textContent='Não deu para copiar')}
    }
    if(d.ceps.length)linhaDe('div','CEP aproximado: confira o número.');
  }catch(x){caixa.textContent='Não consegui buscar o CEP. Tente de novo.'}
  const rua=caixa.children.length?caixa.firstChild.textContent:'';
  botao(caixa,'Salvar ponto de ônibus',false,async()=>{mapa.closePopup();
    try{const p=await paradaEm(e.latlng.lat,e.latlng.lng);
      if(!p){$('s').textContent='Não há ponto de ônibus a menos de 150 m daqui.';return}
      const d=await pedir('/ponto?id='+encodeURIComponent(p.id));salvarPonto({id:p.id,nome:d.nome,lat:d.lat,lon:d.lon});
    }catch(x){$('s').textContent='Não consegui buscar o ponto. Tente de novo.'}});
  botao(caixa,'Salvar como destino',false,async()=>{mapa.closePopup();
    const nome=await pergunta('Nome do destino:',rua||'Destino');if(nome===null)return;
    dests.push({apelido:nome.trim()||'Destino',lat:e.latlng.lat,lon:e.latlng.lng});gravarDestinos()});
  balao.update();
});
$('salvar').onclick=()=>{
  const x=salvo();
  if(x){pts=pts.filter(y=>y!==x);gravar()}else salvarPonto(ponto);
};
$('renomear').onclick=async()=>{
  const x=salvo(),g=lugares().find(l=>l.includes(x));await renomearLugar(g);
};
const simbolo=texto=>L.divIcon({className:'',iconSize:[24,24],html:`<div class="voce"><b>${texto}</b></div>`});
function acompanhar(){
  if(seguir!==false||!navigator.geolocation||!isSecureContext)return;
  seguir=navigator.geolocation.watchPosition(p=>{
    eu=[p.coords.latitude,p.coords.longitude];
    if(!marcaEu)marcaEu=L.marker(eu,{icon:simbolo('Você'),zIndexOffset:1000,interactive:false}).addTo(mapa);
    marcaEu.setLatLng(eu);
    if(marcaO&&!origem){marcaO.remove();marcaO=null}
    if(centrar){centrar=false;mapa.setView(eu,15);if(!ponto)pontoPerto()}
    desenhar();
  },()=>{if(centrar)$('s').textContent='Não consegui obter sua localização.';centrar=false;navigator.geolocation.clearWatch(seguir);seguir=false},{enableHighAccuracy:true});
}
$('eu').onclick=()=>{
  if(eu){mapa.setView(eu,15);return}
  if(!navigator.geolocation||!isSecureContext){$('s').textContent='A localização só funciona em localhost ou HTTPS.';return}
  centrar=true;acompanhar();
};
if(navigator.permissions)navigator.permissions.query({name:'geolocation'}).then(r=>{if(r.state==='granted')acompanhar()}).catch(()=>{});
$('mp').onclick=()=>{$('estilos').hidden=!$('estilos').hidden};
const camadaTr=L.layerGroup();
const cores={lento:'#d7263d',moderado:'#f29e1f',livre:'#2e9e5b'};
let ultimoTr=[];
// afasta cada sentido 4 pixels para a sua direita, em qualquer zoom
function desenharTr(){
  camadaTr.clearLayers();
  for(const t of ultimoTr){
    const a=mapa.project(t.de),b=mapa.project(t.para),dx=b.x-a.x,dy=b.y-a.y,n=Math.hypot(dx,dy)||1;
    const desvio=p=>mapa.unproject([p.x-dy/n*4,p.y+dx/n*4]);
    L.polyline([desvio(a),desvio(b)],{color:cores[t.nivel],weight:5,opacity:.85})
      .bindTooltip(`Ônibus a ~${t.kmh} km/h`).addTo(camadaTr);
  }
}
mapa.on('zoomend',()=>{if(mapa.hasLayer(camadaTr))desenharTr()});
async function verTransito(){
  if(!mapa.hasLayer(camadaTr))return;
  try{const d=await pedir('/transito');if(!mapa.hasLayer(camadaTr))return;
    ultimoTr=d;desenharTr();
    $('lenda').textContent=d.length?'Ritmo dos ônibus: vermelho lento, laranja moderado, verde livre':'Juntando dados do trânsito. Aguarde alguns minutos.';
  }catch(e){$('lenda').textContent='Não consegui buscar o trânsito.'}
}
$('tr').onclick=()=>{
  const ligar=!mapa.hasLayer(camadaTr);
  if(ligar)camadaTr.addTo(mapa);else camadaTr.remove();
  $('tr').className=ligar?'on':'';$('tr').setAttribute('aria-pressed',ligar);$('lenda').hidden=!ligar;
  if(ligar){$('lenda').textContent='Carregando trânsito…';verTransito()}
};
setInterval(verTransito,30000);
// ---- letreiro, atalhos, painel e animações ----
const parado=()=>matchMedia('(prefers-reduced-motion:reduce)').matches;
function letreiro(){
  const e=$('letreiro'),f=formas&&formas[sentido],t=linha?linha+' → '+(f?f.nome+' ▾':'Todos'):'';
  $('topo').classList.toggle('escolhido',!!f);
  e.hidden=!t;const b=e.firstChild;if(b.textContent===t)return;b.textContent=t;$('topo').classList.remove('abrir');
  if(t&&!parado())b.animate([{transform:'translateY(110%)'},{transform:'none'}],{duration:450,easing:'steps(9)'});
}
function atalhos(){
  const c=$('atalhos'),chave=linha?'':JSON.stringify([pts,dests]);
  if(c.dataset.k===chave)return;c.dataset.k=chave;c.replaceChildren();painel();if(linha)return;
  lugares().forEach(g=>botao(c,g[0].apelido,false,()=>verFavorito(g)));
  dests.forEach(x=>botao(c,'Ir: '+x.apelido,false,()=>irPara(x)));
}
function blocos(t){
  const s=$('s');if(s.dataset.t===t&&s.children.length)return;s.dataset.t=t;
  s.replaceChildren(...t.split('. ').map(x=>el('span',x.replace(' (em linha reta)','').replace('Passando a cada','A cada'))));
}
function girar(x,rumo){
  const i=x.m.getElement()&&x.m.getElement().querySelector('i');if(!i||rumo===null)return;
  x.ang=x.ang==null?rumo:x.ang+((rumo-x.ang)%360+540)%360-180;i.style.transform=`rotate(${Math.round(x.ang)}deg)`;
}
let antigos=[];
function virar(){
  const n=[...document.querySelectorAll('.chegadas b')];
  n.forEach((b,i)=>{if(antigos[i]!==b.textContent&&!parado())b.animate([{transform:'rotateX(90deg)'},{transform:'none'}],350)});
  antigos=n.map(b=>b.textContent);
}
function pergunta(titulo,valor){return new Promise(ok=>{
  const d=el('dialog'),f=el('form'),n=el('nav'),i=el('input');f.method='dialog';f.append(el('b',titulo));
  if(valor!==undefined){i.value=valor;i.setAttribute('aria-label',titulo);f.append(i)}
  for(const [v,t] of [['nao','Cancelar'],['ok','Confirmar']]){const b=el('button',t);b.value=v;n.append(b)}
  i.onkeydown=e=>{if(e.key==='Enter'){e.preventDefault();d.close('ok')}};
  f.append(n);d.append(f);document.body.append(d);
  d.onclose=()=>{d.remove();ok(d.returnValue!=='ok'?null:valor===undefined?true:i.value)};d.showModal();
})}
const fecharMenu=()=>{$('menubox').hidden=true;$('menu').setAttribute('aria-expanded',false)};
$('menu').onclick=()=>{const abrir=$('menubox').hidden;$('menubox').hidden=!abrir;$('menu').setAttribute('aria-expanded',abrir);$('estilos').hidden=true};
$('menubox').addEventListener('click',fecharMenu);mapa.on('click',fecharMenu);
$('x').addEventListener('click',()=>setTimeout(()=>{letreiro();atalhos()}));
// painel com três alturas: recolhido, normal e alto
let nivel=1,y0=null,h0=0,arrastou=false;
function altura(n){nivel=n;$('folha').classList.toggle('tudo',n===2);$('mais').textContent=n===2?'Menos detalhes':'Mais detalhes';const f=$('folha').style;f.height=n===0?'64px':n===2?'70vh':'';f.maxHeight=n===2?'70vh':''}
const puxa=$('puxa');
puxa.onpointerdown=e=>{y0=e.clientY;h0=$('folha').offsetHeight;arrastou=false;puxa.setPointerCapture(e.pointerId)};
puxa.onpointermove=e=>{if(y0===null)return;if(Math.abs(e.clientY-y0)>8)arrastou=true;
  if(arrastou){const f=$('folha').style;f.transition='none';f.maxHeight='70vh';f.height=Math.max(64,Math.min(innerHeight*.7,h0+y0-e.clientY))+'px'}};
puxa.onpointerup=puxa.onpointercancel=()=>{if(y0===null)return;y0=null;if(!arrastou)return;$('folha').style.transition='';
  const h=$('folha').offsetHeight;altura(h<innerHeight*.22?0:h>innerHeight*.55?2:1)};
puxa.onclick=()=>{if(!arrastou)altura((nivel+1)%3);arrastou=false};
$('mais').onclick=()=>altura(nivel===2?1:2);
$('letreiro').onclick=()=>$('topo').classList.toggle('abrir');
$('letreiro').onkeydown=e=>{if(e.key==='Enter')$('letreiro').click()};
// ---- favoritos: pontos (lugar com várias linhas) e destinos ----
function lugares(){return pts.map(x=>[x])}
async function salvarPonto(p){
  const nome=await pergunta('Nome do ponto:',p.nome);if(nome===null)return;
  pts.push({apelido:nome.trim()||p.nome,id:p.id,lat:p.lat,lon:p.lon});gravar();
}
// ponto de ônibus mais próximo de um lugar do mapa
async function paradaEm(lat,lon){
  const d=await pedir(`/perto?lat=${lat}&lon=${lon}`);
  return d.length&&d[0].dist<=150?d[0]:null;
}
function gravarDestinos(){try{localStorage.setItem('destinos',JSON.stringify(dests))}catch(e){}menus()}
async function renomearLugar(g){
  const nome=await pergunta('Novo nome:',g[0].apelido);
  if(nome&&nome.trim()){g.forEach(x=>x.apelido=nome.trim());gravar()}
}
function cartao(pai,titulo,detalhe,abrir,renomear,excluir){
  const c=el('div'),b=el('button',titulo);c.className='fav-item';b.append(el('small',detalhe));b.onclick=abrir;c.append(b);
  botao(c,'Renomear',false,renomear);botao(c,'Excluir',false,async()=>{if(await pergunta(`Excluir ${titulo}?`))excluir()});
  pai.append(c);
}
function listarFavoritos(){
  $('pts').replaceChildren();$('dfav').replaceChildren();
  for(const g of lugares())cartao($('pts'),g[0].apelido,'Ver todas as linhas e chegadas',
    ()=>verFavorito(g),()=>renomearLugar(g),()=>{pts=pts.filter(x=>!g.includes(x));gravar()});
  for(const d of dests)cartao($('dfav'),d.apelido,'Ver como chegar',()=>irPara(d),
    async()=>{const nome=await pergunta('Novo nome:',d.apelido);if(nome&&nome.trim()){d.apelido=nome.trim();gravarDestinos()}},
    ()=>{dests=dests.filter(x=>x!==d);gravarDestinos()});
}
// abre o ponto com todas as linhas que passam nele
async function verFavorito(g){
  const x=g[0];
  try{
    if(!x.id){const p=await paradaEm(x.lat,x.lon);if(!p)throw 0;x.id=p.id;gravar()}
    verPonto(x.id);
  }catch(e){tela('ponto',x.apelido,'Não achei este ponto agora. Tente de novo.')}
}
// painel de partidas na tela inicial: o ponto mais perto de você (ou um favorito, se escolhido)
let painelN=null,painelVez=0,semLocal=false;
const relogio=m=>new Date(Date.now()+m*60000).toLocaleTimeString('pt-BR',{hour:'2-digit',minute:'2-digit'});
async function painel(){
  const e=$('painel'),v=++painelVez;
  // some quando o rodapé precisa mostrar outra mensagem
  if(linha||marcando||$('redor').getAttribute('aria-pressed')==='true'){e.hidden=$('inicio').hidden=true;return}
  const fav=painelN===null?null:pts[painelN];
  const titulo=el('button');titulo.className='nome';
  // tocar no nome alterna: mais perto -> favoritos -> mais perto
  titulo.onclick=()=>{const n=painelN===null?0:painelN+1;painelN=n<pts.length?n:null;painel()};
  const avisar=(nome,texto,...extra)=>{titulo.textContent=nome+(pts.length?' ▾':'');e.dataset.p='';e.replaceChildren(titulo,el('small',texto),...extra)};
  e.hidden=$('inicio').hidden=false;
  const de=origem||eu;
  if(!fav&&!de){
    const b=el('button','Ativar minha localização');b.className='ativar';
    b.onclick=()=>{semLocal=false;painel();ativarLocal()};
    avisar('Ponto mais perto',semLocal?'Sem acesso à sua localização. Digite um local de partida acima.':'Procurando você…',...(semLocal?[b]:[]));return;
  }
  try{
    let id,dist;
    if(fav){
      if(!fav.id){const p=await paradaEm(fav.lat,fav.lon);if(!p)throw 0;fav.id=p.id;gravar()}
      id=fav.id;
    }else{
      const perto=await pedir(`/perto?lat=${de[0]}&lon=${de[1]}`+filtro());if(v!==painelVez)return;
      if(!perto.length){avisar('Ponto mais perto',origem?'Nenhum ponto a até 800 m do local de partida.':'Nenhum ponto a até 800 m de você.');return}
      ({id,dist}=perto[0]);
    }
    if(e.dataset.p!==id)avisar(fav?fav.apelido:'Ponto mais perto','Buscando chegadas…');
    const d=await pedir('/ponto?id='+encodeURIComponent(id)+filtro());if(v!==painelVez)return;
    e.dataset.p=id;
    titulo.textContent=(fav?fav.apelido:d.nome)+(pts.length?' ▾':'');
    const nos=[titulo,el('small',fav?'Ponto favorito':`Mais perto ${origem?'da partida':'de você'} · ${dist} m em linha reta`)];
    if(!d.gps)nos.push(el('small','GPS dos ônibus indisponível agora.'));
    // quem tem previsão vem primeiro; o servidor já ordena pela chegada
    for(const l of d.linhas){
      const b=el('button');b.className='partida';
      const quando=el('span');quando.className='quando';
      quando.append(el('strong',l.min.length?(l.min[0]<1?'Já':l.min[0]+' min'):'–'),
        el('small',l.min.length?l.min.map(relogio).join(' · '):'sem previsão'));
      b.append(el('b',l.linha),el('span',l.destino),quando);
      b.onclick=()=>buscar(l.linha,{sentido:l.sentido,lat:d.lat,lon:d.lon});nos.push(b);
    }
    trocar(e,nos);
  }catch(err){if(v===painelVez&&!e.querySelector('.partida'))avisar(fav?fav.apelido:'Ponto mais perto','Não consegui buscar as chegadas.')}
}
function ativarLocal(){
  localizar().then(p=>{eu=eu||p;semLocal=false;painel()}).catch(()=>{semLocal=true;painel()});
}
setInterval(()=>{if(!document.hidden&&!linha)painel()},20000);
painel();ativarLocal();
let vezIni=0;
function mostrarPartida(){
  vezIni++;$('ini-res').replaceChildren();$('s').textContent='';
  if(origem)mapa.setView(origem,16);
  painel();
}
$('ini').onsubmit=async ev=>{
  ev.preventDefault();const q=$('qi').value.trim(),v=++vezIni,res=$('ini-res');$('qi').blur();
  if(!q){definirPartida(null);mostrarPartida();return}
  res.textContent='Procurando o endereço…';
  try{
    const c=eu?L.latLng(eu):mapa.getCenter(),d=await pedir('/local?q='+encodeURIComponent(q)+'&lat='+c.lat+'&lon='+c.lng);if(v!==vezIni)return;
    res.textContent='';
    if(!d.length){res.textContent='Endereço não encontrado. Tente outro nome ou marque no mapa.';return}
    res.append(el('small','De onde você sai? (endereços © OpenStreetMap)'));
    d.slice(0,5).forEach(x=>botao(res,x.nome,false,()=>{definirPartida([x.lat,x.lon],x.nome.split(',').slice(0,2).join(','));mostrarPartida()}));
    altura(2);
  }catch(err){if(v===vezIni)res.textContent='A busca de endereço falhou. Marque a partida no mapa.'}
};
$('qi').onfocus=()=>altura(2);
$('ini-mapa').onclick=()=>marcar('inicio','Toque no mapa de onde você vai sair.');
$('ini-eu').onclick=()=>{definirPartida(null);mostrarPartida();ativarLocal()};
// atualiza o que já está na tela, sem apagar e recriar (evita piscar)
function trocar(pai,novos){
  novos.forEach((n,i)=>{
    const a=pai.childNodes[i];
    if(!a)pai.append(n);
    else if(a.nodeName!==n.nodeName||a.className!==n.className)a.replaceWith(n);
    else if(a.nodeType===3){if(a.data!==n.data)a.data=n.data}
    else{a.onclick=n.onclick;trocar(a,[...n.childNodes])}
  });
  while(pai.childNodes.length>novos.length)pai.lastChild.remove();
}
// a rota se desenha depois da busca ou da troca de sentido
let rotaVista='';const rotaBase=desenharRota;
desenharRota=()=>{rotaBase();const k=linha+sentido+Object.keys(formas);if(k===rotaVista||parado())return;rotaVista=k;
  setTimeout(()=>rota.eachLayer(c=>{const p=c._path;if(!p||!(c instanceof L.Polyline)||c.options.dashArray)return;
    p.setAttribute('pathLength',1);
    p.animate([{strokeDasharray:'1 1',strokeDashoffset:1},{strokeDasharray:'1 1',strokeDashoffset:0}],900).onfinish=()=>p.removeAttribute('pathLength')}),350)};
mapa.on('popupopen popupclose',e=>{const m=e.popup._source,b=m&&m.getElement&&m.getElement()&&m.getElement().querySelector('.bus');if(b)b.classList.toggle('sel',e.type==='popupopen')});
usar(estilo);menus();setInterval(atualizar,10000);
const camadaRedor=L.layerGroup().addTo(mapa);let redor=false,vezRedor=0;
async function verRedor(){
  if(!redor||document.hidden)return;
  const v=++vezRedor,c=eu?L.latLng(eu):mapa.getCenter();
  try{const d=await pedir('/redor?lat='+c.lat+'&lon='+c.lng);if(!redor||v!==vezRedor)return;
    camadaRedor.clearLayers();
    L.circle(c,{radius:1000,weight:1,fillOpacity:.04,interactive:false}).addTo(camadaRedor);
    for(const o of d){const t=el('b',o.linha);t.style.cssText='display:inline-block;transform:translate(-50%,-50%);background:#14213d;color:#ffc400;border:2px solid #ffc400;border-radius:8px;padding:2px 6px;white-space:nowrap';
      L.marker([o.lat,o.lon],{icon:L.divIcon({className:'',html:t,iconSize:[0,0]}),title:'Linha '+o.linha+', a '+o.dist+' m'}).addTo(camadaRedor)
       .on('click',()=>{alternarRedor(false);$('l').value=o.linha;$('f').requestSubmit()});}
    $('s').textContent=d.length?d.length+' ônibus a até 1 km. Toque em um para ver a linha.':'Nenhum ônibus com GPS a até 1 km.';
  }catch(e){if(redor&&v===vezRedor)$('s').textContent='Não consegui buscar os ônibus ao redor.'}
}
function alternarRedor(liga){
  redor=liga;$('redor').setAttribute('aria-pressed',liga);$('redor').style.background=liga?'#ffc400':'';
  camadaRedor.clearLayers();
  if(!liga){$('s').textContent='';return}
  aba('mapa');$('s').textContent='Procurando ônibus perto…';
  if(eu){mapa.setView(eu,15);verRedor()}
  else localizar().then(p=>{if(!redor)return;mapa.setView(p,15);verRedor()}).catch(()=>{$('s').textContent='Sem sua localização: mostrando em volta do centro do mapa.';verRedor()});
}
$('redor').onclick=()=>{alternarRedor(!redor);painel()};
setInterval(verRedor,20000);
// tutorial: [elemento apontado, título, texto]
const passos=[
  ['f','Busque sua linha','Digite o número (ex.: 474). Toque na estrela para favoritar. No menu ao lado ficam trânsito, estilo do mapa e ajuda.'],
  ['folha','Acompanhe a chegada','Escolha o sentido e um ponto para ver a previsão. Arraste o painel para aumentar ou recolher.'],
  ['abas','Vá além','Veja pontos perto, planeje um caminho e abra seus favoritos. Segure o dedo no mapa para ver o CEP.']];
let passo=0;
function posicionar(){
  if($('tour').hidden)return;
  const r=$(passos[passo][0]).getBoundingClientRect(),b=$('balao'),a=$('seta');
  const limite=(v,max)=>Math.max(12,Math.min(v,max));
  Object.assign($('foco').style,{left:r.left-4+'px',top:r.top-4+'px',width:r.width+8+'px',height:r.height+8+'px'});
  const acima=r.top+r.height/2>innerHeight/2,x=r.left+r.width/2;
  const esq=limite(x-b.offsetWidth/2,innerWidth-b.offsetWidth-12);
  const topo=limite(acima?r.top-b.offsetHeight-24:r.bottom+24,innerHeight-b.offsetHeight-12);
  b.style.left=esq+'px';b.style.top=topo+'px';
  a.style.left=limite(x-11,innerWidth-34)+'px';
  a.style.top=(acima?topo+b.offsetHeight:topo-22)+'px';
  a.style.borderColor=acima?'var(--cartao) transparent transparent':'transparent transparent var(--cartao)';
}
function mostrarPasso(n){
  passo=n;const [,titulo,texto]=passos[n];
  $('t-tit').textContent=titulo;$('t-txt').textContent=texto;$('t-num').textContent=(n+1)+' de '+passos.length;
  $('t-ant').style.visibility=n?'visible':'hidden';
  $('t-prox').textContent=n===passos.length-1?'Concluir':'Próximo';
  posicionar();
}
function abrirTour(){aba('mapa');fecharMenu();altura(1);$('estilos').hidden=true;$('l').blur();$('tour').hidden=false;mostrarPasso(0);$('t-prox').focus()}
function fecharTour(){$('tour').hidden=true;try{localStorage.setItem('tour','1')}catch(e){}}
$('ajuda').onclick=abrirTour;$('t-sair').onclick=fecharTour;
$('t-ant').onclick=()=>mostrarPasso(passo-1);
$('t-prox').onclick=()=>passo===passos.length-1?fecharTour():mostrarPasso(passo+1);
addEventListener('keydown',e=>{if(e.key==='Escape'&&!$('tour').hidden)fecharTour()});
addEventListener('resize',posicionar);
new ResizeObserver(posicionar).observe($('folha'));
let visto=null;try{visto=localStorage.getItem('tour')}catch(e){}
if(!visto)abrirTour();
</script></body></html>"""


def diagnostico(linha, carro=""):
    """Texto para descobrir por que um ônibus não aparece."""
    todos = posicoes()
    achados = [detalhar(o) for o in todos if o["linha"] == linha]
    saida = [f"{len(achados)} ônibus da linha {linha} no feed:"]
    saida += [f"  carro {o['carro']}  sentido={o['sentido']}  GPS há {(time.time()-o['hora'])/60:.1f} min"
              for o in achados]
    conhecidas = set(rotas.values())
    soltos = [o for o in todos if o["linha"] not in conhecidas]
    saida.append(f"\n{len(soltos)} ônibus sem linha reconhecida:")
    saida += [f"  carro {o['carro']}  id={o['linha']!r}  posição {o['lat']:.5f},{o['lon']:.5f}" for o in soltos]
    if carro:
        iguais = [o for o in todos if carro.upper() in o["carro"].upper()]
        saida.append(f"\nBusca pelo carro {carro}: {len(iguais)} resultado(s)")
        saida += [f"  carro {o['carro']}  linha={o['linha']}  GPS há {(time.time()-o['hora'])/60:.1f} min" for o in iguais]
    saida.append("\nFontes extras:")
    saida += [f"  {n}: {t}" for n, t in situacao_extras.items()]
    return "\n".join(saida)


class App(BaseHTTPRequestHandler):
    def responder(self, status, tipo, corpo):
        if isinstance(corpo, str):
            corpo, tipo = corpo.encode(), tipo + "; charset=utf-8"
        self.send_response(status)
        self.send_header("Content-Type", tipo)
        self.end_headers()
        self.wfile.write(corpo)

    def do_GET(self):
        url = urlparse(self.path)
        linha = parse_qs(url.query).get("linha", [""])[0].strip().upper()
        if url.path == "/":
            return self.responder(200, "text/html", PAGINA.replace("__CHAVE__", CHAVE))
        if url.path == "/manifest.json":
            return self.responder(200, "application/manifest+json", json.dumps(MANIFESTO))
        if url.path in ("/icone-192.png", "/icone-512.png"):
            return self.responder(200, "image/png", icone(int(url.path[7:10])))
        if url.path == "/diagnostico":
            try:
                return self.responder(200, "text/plain", diagnostico(linha or "448", parse_qs(url.query).get("carro", [""])[0].strip()))
            except Exception as e:
                return self.responder(502, "text/plain", f"Erro ao consultar o GPS: {e}")
        if url.path == "/transito":
            return self.responder(200, "application/json", json.dumps(ver_transito()))
        if url.path == "/trajeto":
            dados = {k: {c: s[c] for c in ("nome", "trajeto", "paradas")}
                     for k, s in sorted(linhas.get(linha, {}).items())}
            return self.responder(200, "application/json", json.dumps(dados))
        q = {k: v[0] for k, v in parse_qs(url.query).items()}
        if url.path == "/situacao":
            try:
                m = float(q["m"]) if q.get("m") else None
            except ValueError:
                return self.responder(400, "application/json", "null")
            minutos, n = intervalo(linha, q.get("sentido"), m)
            return self.responder(200, "application/json", json.dumps(
                {"visto": visto.get(linha), "desde": INICIO, "intervalo": minutos, "passagens": n}))
        fora = caras if q.get("sem") == "1" else ()
        if url.path in ("/perto", "/ponto", "/ir", "/local", "/cep", "/montar"):
            try:
                if url.path == "/local":
                    dados = procurar_local(q["q"], (float(q["lat"]), float(q["lon"])) if "lat" in q and "lon" in q else None)
                elif url.path == "/cep":
                    dados = cep_do_local(float(q["lat"]), float(q["lon"]))
                elif not pontos_idx:
                    return self.responder(503, "application/json", "null")
                elif url.path == "/montar":
                    nomes = re.findall(r"[A-Z0-9]+", q["linhas"].upper())[:5]
                    if not nomes:
                        raise ValueError("sem linhas")
                    dados = montar((float(q["lat"]), float(q["lon"])), (float(q["dlat"]), float(q["dlon"])), nomes)
                elif url.path == "/perto":
                    dados = perto((float(q["lat"]), float(q["lon"])), fora)
                elif url.path == "/ponto":
                    dados = no_ponto(q.get("id"), fora)
                else:
                    de = float(q["lat"]), float(q["lon"])
                    para = float(q["dlat"]), float(q["dlon"])
                    # diretas e com baldeação disputam juntas
                    dados = sorted(como_chegar(de, para, fora=fora) + com_baldeacao(de, para, fora=fora),
                                   key=chegada)[:8]
                return self.responder(200, "application/json", json.dumps(dados))
            except (KeyError, ValueError):
                return self.responder(400, "application/json", "null")
            except Exception as e:
                print("Erro:", e)
                return self.responder(502, "application/json", "null")
        if url.path == "/redor":
            q = parse_qs(url.query)
            try:
                lat, lon = float(q["lat"][0]), float(q["lon"][0])
            except (KeyError, ValueError):
                return self.responder(400, "application/json", "[]")
            try:
                return self.responder(200, "application/json", json.dumps(ao_redor(lat, lon)))
            except Exception as e:
                print("Erro em /redor", e)
                return self.responder(502, "application/json", "[]")
        if url.path != "/api":
            return self.responder(404, "text/plain", "Não encontrado")
        try:
            dados = [detalhar(o) for o in posicoes() if o["linha"] == linha]
            self.responder(200, "application/json", json.dumps(dados))
        except Exception as e:
            print("Erro:", e)
            self.responder(502, "application/json", "[]")


if __name__ == "__main__":
    carregar_linhas()
    carregar_transito()
    threading.Thread(target=coletar, daemon=True).start()
    print("Abra http://localhost:8000")
    ThreadingHTTPServer(("0.0.0.0", int(os.environ.get("PORT", 8000))), App).serve_forever()
