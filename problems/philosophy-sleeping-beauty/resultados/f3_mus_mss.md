# F3: mapa de consistencia (generado por z3/mapa_principios.py)

Subconjuntos revisados: 4096 · consistentes: 3187 · inconsistentes: 909

## Choques mínimos (MUS): 25

1. {MITAD, IND, COND-L, E1}
2. {MITAD, T2>0, COND-L, E1}
3. {AZAR, NADA-NUEVO, IND, COND-L, E1}
4. {AZAR, NADA-NUEVO, NADA-SUEÑO, SUEÑO-H2>0, COND-D}
5. {AZAR, NADA-NUEVO, NADA-SUEÑO, SUEÑO-IND, COND-D}
6. {AZAR, NADA-NUEVO, T2>0, COND-L, E1}
7. {AZAR, NADA-SUEÑO, MITAD, SUEÑO-H2>0, COND-D}
8. {AZAR, NADA-SUEÑO, MITAD, SUEÑO-IND, COND-D}
9. {MITAD, SUEÑO-IND, COND-L, E1, COND-D}
10. {NADA-NUEVO, NADA-SUEÑO, MITAD, SUEÑO-H2>0, COND-D}
11. {NADA-NUEVO, NADA-SUEÑO, MITAD, SUEÑO-IND, COND-D}
12. {NADA-NUEVO, NADA-SUEÑO, SUEÑO-H2>0, T2>0, COND-D}
13. {AZAR, NADA-NUEVO, NADA-SUEÑO, IND, SUEÑO-INDEP, COND-D}
14. {AZAR, NADA-NUEVO, NADA-SUEÑO, SUEÑO-INDEP, T2>0, COND-D}
15. {AZAR, NADA-NUEVO, SUEÑO-IND, COND-L, E1, COND-D}
16. {AZAR, NADA-SUEÑO, MITAD, IND, SUEÑO-INDEP, COND-D}
17. {AZAR, NADA-SUEÑO, MITAD, SUEÑO-INDEP, T2>0, COND-D}
18. {MITAD, SUEÑO-INDEP, SUEÑO-H2>0, COND-L, E1, COND-D}
19. {NADA-NUEVO, NADA-SUEÑO, MITAD, IND, SUEÑO-INDEP, COND-D}
20. {NADA-NUEVO, NADA-SUEÑO, MITAD, SUEÑO-INDEP, T2>0, COND-D}
21. {NADA-NUEVO, NADA-SUEÑO, SUEÑO-H2>0, COND-L, E1, COND-D}
22. {NADA-NUEVO, NADA-SUEÑO, SUEÑO-IND, COND-L, E1, COND-D}
23. {AZAR, NADA-NUEVO, SUEÑO-INDEP, SUEÑO-H2>0, COND-L, E1, COND-D}
24. {NADA-NUEVO, NADA-SUEÑO, IND, SUEÑO-INDEP, COND-L, E1, COND-D}
25. {NADA-NUEVO, NADA-SUEÑO, SUEÑO-INDEP, T2>0, COND-L, E1, COND-D}

## Posiciones coherentes máximas (MSS): 20

1. rechaza {AZAR, NADA-NUEVO, IND, SUEÑO-IND, SUEÑO-INDEP, T2>0}
2. rechaza {NADA-SUEÑO, IND, SUEÑO-IND, SUEÑO-INDEP, T2>0}
3. rechaza {AZAR, MITAD, SUEÑO-IND, SUEÑO-INDEP, SUEÑO-H2>0}
4. rechaza {SUEÑO-IND, SUEÑO-INDEP, SUEÑO-H2>0, E1}
5. rechaza {SUEÑO-IND, SUEÑO-INDEP, SUEÑO-H2>0, COND-L}
6. rechaza {IND, SUEÑO-IND, SUEÑO-H2>0, T2>0}
7. rechaza {AZAR, MITAD, T2>0, E1}
8. rechaza {AZAR, MITAD, T2>0, COND-L}
9. rechaza {AZAR, MITAD, SUEÑO-H2>0, E1}
10. rechaza {AZAR, MITAD, SUEÑO-H2>0, COND-L}
11. rechaza {IND, T2>0, COND-D}
12. rechaza {AZAR, NADA-SUEÑO, MITAD}
13. rechaza {AZAR, MITAD, COND-D}
14. rechaza {AZAR, NADA-NUEVO, E1}
15. rechaza {AZAR, NADA-NUEVO, COND-L}
16. rechaza {NADA-SUEÑO, E1}
17. rechaza {NADA-SUEÑO, COND-L}
18. rechaza {E1, COND-D}
19. rechaza {COND-L, COND-D}
20. rechaza {NADA-NUEVO, MITAD}

## Chequeos del pre-registro

- SÍ: H-A  {IND,COND-L,E1} ⊢ P(H)=1/3
- SÍ: H-A  {IND,COND-L,E1,MITAD} inconsistente
- SÍ: H-A' {COND-L,E1,MITAD,T2>0} inconsistente
- SÍ: H-A' {COND-L,E1} ⊢ P(H1)=P(T1)
- SÍ: H-B  tercerista {AZAR,IND,COND-L,E1,T2>0} consistente
- SÍ: H-B  lewisiano {AZAR,NADA-NUEVO,MITAD,IND,COND-L,T2>0} consistente
- SÍ: H-B  lewisiano ⊢ P+(H)=2/3
- SÍ: H-B  doble mitadista {AZAR,NADA-NUEVO,MITAD,IND,E1,T2>0} consistente
- SÍ: H-C  {AZAR,NADA-SUEÑO,SUEÑO-H2>0,COND-D} ⊢ P(H)<1/2
- SÍ: H-C  {AZAR,NADA-SUEÑO,SUEÑO-H2>0,COND-D,MITAD} inconsistente
- SÍ: H-C  §3 completo ⊢ P(H)=1/3

## Chequeos exploratorios (agregados después de ver F3; no pre-registrados)

- SÍ: Ruta simetría simple: {AZAR,NADA-SUEÑO,COND-D} + P*(M)=1/2 NO basta para P(H)=1/3
- SÍ: Ruta simetría simple + SUEÑO-INDEP ⊢ P(H)=1/3 (ahí §3.2 sí hace falta)
- SÍ: H-C  SIN SUEÑO-INDEP: {AZAR,NADA-SUEÑO,SUEÑO-IND,COND-D} ⊢ P(H)=1/3
- NO: H-C  SIN NADA-SUEÑO: {SUEÑO-IND,SUEÑO-INDEP,COND-D} ⊢ P(H)=1/3
- SÍ: Escape lewisiano: {AZAR,NADA-SUEÑO,COND-D,MITAD,IND,COND-L,T2>0} (sin SUEÑO-H2>0 ni SUEÑO-IND) consistente
- SÍ: Escape lewisiano ⊢ P*(H2)=0
- SÍ: {SUEÑO-IND,NADA-SUEÑO,AZAR} ⊢ P*(H2)=1/4 (>0)
- SÍ: P5  salidas del lewisiano: exactamente 3, todas rechazan E1
- SÍ: P5  tercerista completo (rechaza solo NADA-NUEVO y MITAD) es una MSS
