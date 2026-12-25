"""Onde está meu ônibus: linhas municipais do Rio.
Instalar:  pip install requests gtfs-realtime-bindings
Rodar:     python onibus_rio.py   e abrir http://localhost:8000
Dados: SMTR / Prefeitura do Rio (data.rio), CC BY 4.0
"""
import csv, io, json, os, threading, time, zipfile
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlparse, parse_qs
import requests
from google.transit import gtfs_realtime_pb2

BASE = "https://dados.mobilidade.rio/gtfs"
FEED = BASE + "/realtime/onibus/vehicle-positions"
ESTATICO = BASE + "/schedule"

rotas, viagens = {}, {}
cache = {"t": 0, "onibus": []}
trava = threading.Lock()


def carregar_linhas():
    """Traduz os códigos internos do GTFS para o número da linha."""
    try:
        r = requests.get(ESTATICO, timeout=90)
        r.raise_for_status()
        with zipfile.ZipFile(io.BytesIO(r.content)) as z:
            def ler(nome):
                return csv.DictReader(io.TextIOWrapper(z.open(nome), "utf-8-sig"))
            for x in ler("routes.txt"):
                rotas[x["route_id"]] = x["route_short_name"]
            for x in ler("trips.txt"):
                viagens[x["trip_id"]] = x["route_id"]
        print(f"{len(rotas)} linhas carregadas.")
    except Exception as e:
        print("Aviso: não consegui carregar a lista de linhas:", e)


def posicoes():
    with trava:  # no máximo uma consulta à Prefeitura a cada 20 s
        if time.time() - cache["t"] < 20:
            return cache["onibus"]
        r = requests.get(FEED, timeout=20)
        r.raise_for_status()
        feed = gtfs_realtime_pb2.FeedMessage()
        feed.ParseFromString(r.content)
        lista = []
        for e in feed.entity:
            if not e.HasField("vehicle"):
                continue
            v = e.vehicle
            rid = v.trip.route_id or viagens.get(v.trip.trip_id, "")
            lista.append({
                "linha": rotas.get(rid, rid).upper(),
                "carro": v.vehicle.label or v.vehicle.id,
                "lat": v.position.latitude,
                "lon": v.position.longitude,
                "vel": round(v.position.speed),  # o feed parece vir em km/h
                "hora": v.timestamp,
            })
        cache.update(t=time.time(), onibus=lista)
        return lista


PAGINA = """<!doctype html><html lang="pt-BR"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Onde está meu ônibus</title>
<link rel="stylesheet" href="https://cdnjs.cloudflare.com/ajax/libs/leaflet/1.9.4/leaflet.min.css">
<script src="https://cdnjs.cloudflare.com/ajax/libs/leaflet/1.9.4/leaflet.min.js"></script>
<style>
html,body{height:100%;margin:0;font:16px system-ui,sans-serif}
body{display:flex;flex-direction:column}
form{display:flex;gap:8px;padding:10px;background:#ffc400}
input,button{font:700 18px system-ui;padding:10px;border:2px solid #14213d;border-radius:6px}
input{flex:1;min-width:0}button{background:#14213d;color:#fff}
p{margin:0;padding:6px 10px;background:#14213d;color:#fff}
#mapa{flex:1}
</style></head><body>
<form id="f"><input id="l" placeholder="Linha (ex.: 474)" aria-label="Número da linha">
<button>Buscar</button></form>
<p id="s">Digite o número da linha.</p><div id="mapa"></div>
<script>
const mapa=L.map('mapa').setView([-22.91,-43.3],11);
L.tileLayer('https://tile.openstreetmap.org/{z}/{x}/{y}.png',{attribution:'© OpenStreetMap | SMTR/data.rio'}).addTo(mapa);
const grupo=L.layerGroup().addTo(mapa);
const s=document.getElementById('s');
let linha='',enquadrar=false;
async function atualizar(){
  if(!linha)return;
  const pedida=linha;
  try{
    const r=await fetch('/api?linha='+encodeURIComponent(pedida));
    if(!r.ok)throw 0;
    const d=await r.json();
    if(pedida!==linha)return;
    grupo.clearLayers();
    for(const o of d){
      const min=Math.max(0,Math.round((Date.now()/1000-o.hora)/60));
      const texto=document.createElement('div');
      texto.textContent=`Carro ${o.carro}, ${o.vel} km/h, há ${min} min`;
      L.circleMarker([o.lat,o.lon],{radius:9,color:'#14213d',weight:3,fillColor:'#ffc400',fillOpacity:min>5?.3:1}).bindPopup(texto).addTo(grupo);
    }
    s.textContent=d.length?`${d.length} ônibus da linha ${pedida}`:`Nenhum ônibus da linha ${pedida} transmitindo agora.`;
    if(enquadrar&&d.length){mapa.fitBounds(d.map(o=>[o.lat,o.lon]),{padding:[30,30],maxZoom:15});enquadrar=false;}
  }catch(e){s.textContent='Não consegui buscar os dados. Tento de novo em 20 s.';}
}
document.getElementById('f').onsubmit=e=>{
  e.preventDefault();
  linha=document.getElementById('l').value.trim().toUpperCase();
  enquadrar=true;grupo.clearLayers();s.textContent='Buscando…';atualizar();
};
setInterval(atualizar,20000);
</script></body></html>"""


class App(BaseHTTPRequestHandler):
    def responder(self, status, tipo, corpo):
        self.send_response(status)
        self.send_header("Content-Type", tipo + "; charset=utf-8")
        self.end_headers()
        self.wfile.write(corpo.encode())

    def do_GET(self):
        url = urlparse(self.path)
        if url.path == "/":
            return self.responder(200, "text/html", PAGINA)
        if url.path != "/api":
            return self.responder(404, "text/plain", "Não encontrado")
        linha = parse_qs(url.query).get("linha", [""])[0].strip().upper()
        try:
            dados = [o for o in posicoes() if o["linha"] == linha]
            self.responder(200, "application/json", json.dumps(dados))
        except Exception as e:
            print("Erro:", e)
            self.responder(502, "application/json", "[]")


if __name__ == "__main__":
    carregar_linhas()
    print("Abra http://localhost:8000")
    ThreadingHTTPServer(("0.0.0.0", int(os.environ.get("PORT", 8000))), App).serve_forever()
