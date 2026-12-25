# Pasos para publicar

Nada de esto está hecho todavía. Los pasos 1, 3 y 5 son de Luis.

1. **Luis:** abrir https://zenodo.org/uploads/new, pulsar **Get a DOI now!**, guardar el borrador (**Save draft**, no **Publish**) y copiar el número.
2. **Claude:** `python3 publicacion/poner_doi.py 10.5281/zenodo.NÚMERO`. Pone el DOI en los dos papers, rehace los PDF, agrega la fila 18 al catálogo general y la de `papers/`, y actualiza el estado. Después, commit y push en la rama.
3. **Luis:** dar permiso para pasar la rama a `main`. El paper enlaza a `main`: sin este paso, el enlace no muestra el trabajo.
4. **Claude:** pasar a `main` y comprobar los enlaces.
5. **Luis:** subir los dos PDF a Zenodo, copiar los campos de `ZENODO.md` y pulsar **Publish**. Una vez publicado, los archivos solo se cambian con una versión nueva.
