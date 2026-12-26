"""Balance obligatorio de todo programa que transforme datos: cuántos entran, cuántos salen y por qué se descartó cada grupo. Si no cuadra, es un error."""
def balance(nombre,entran,salen,descartes):
    d={k:v for k,v in descartes.items() if v}
    print(f"BALANCE {nombre} | entran: {entran} | salen: {salen} | descartados: {sum(d.values())}"+"".join(f"\n    - {k}: {v}" for k,v in d.items()),flush=True)
    assert entran==salen+sum(d.values()),f"BALANCE {nombre}: no cuadra ({entran} != {salen} + {sum(d.values())})"
