"""Une los pesos exactos de varias semillas: pool.json (sin repetidos) y pool.txt para src/cubre.cpp."""
import sys,json
out=[];seen=set();lines=[]
for f in sys.argv[2:]:
    for k,R in enumerate(json.load(open(f))):
        for p in R["pesos"]:
            if not p["okw"]: continue
            key=(k,tuple(p["w"]))
            if key in seen: continue
            seen.add(key); c=sum(w.count("*")+w.count("p")+w.count("q")+w.count("r")+1 for w in p["w"] if w!="0")
            out.append({"region":k,"w":p["w"],"S":p["S"]}); lines.append(f"{k} {c} "+" ".join(map(str,p["S"])))
json.dump(out,open(sys.argv[1]+".json","w")); open(sys.argv[1]+".txt","w").write("\n".join(lines)+"\n"); print("pool",len(out))
