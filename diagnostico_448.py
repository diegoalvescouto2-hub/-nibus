"""Rodar na mesma pasta do onibus_rio.py:  python diagnostico_448.py [linha]"""
import sys, time
import onibus_rio as app

LINHA = (sys.argv[1] if len(sys.argv) > 1 else "448").upper()
app.carregar_linhas()
todos = app.posicoes()

achados = [app.detalhar(o) for o in todos if o["linha"] == LINHA]
print(f"\n{len(achados)} ônibus da linha {LINHA} no feed:")
for o in achados:
    print(f"  carro {o['carro']}  sentido={o['sentido']}  GPS há {(time.time()-o['hora'])/60:.1f} min")

conhecidas = set(app.rotas.values())
soltos = [o for o in todos if o["linha"] not in conhecidas]
print(f"\n{len(soltos)} ônibus sem linha reconhecida:")
for o in soltos:
    print(f"  carro {o['carro']}  id={o['linha']!r}  posição {o['lat']:.5f},{o['lon']:.5f}")
