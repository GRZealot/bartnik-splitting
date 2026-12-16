from pathlib import Path
import hashlib, json, subprocess, re, os
os.chdir(Path(__file__).resolve().parent)
def sha(f):
    return hashlib.sha256(Path(f).read_bytes()).hexdigest()
src=["Ray","Mean","Energy"]
files=[n+".lean" for n in src+["Key"]]+["lake-manifest.json","lakefile.toml","lean-toolchain","verify.py"]
hashes={p:sha(p) for p in files}
v=Path("verification.json")
v.write_text('{"status":"incomplete"}\n')
logs={}
def run(name,cmd):
    p=subprocess.run(cmd.split(),stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    f=Path(name+".log")
    f.write_text(p.stdout)
    logs[name]=dict(command=cmd,sha256=sha(f),exit=p.returncode)
    if p.returncode: raise RuntimeError(p.stdout[-1800:])
    return p.stdout
rev=subprocess.check_output(["git","-C",".lake/packages/mathlib","rev-parse","HEAD"],text=True).strip()
assert rev==next(p["rev"] for p in json.loads(Path("lake-manifest.json").read_text())["packages"] if p["name"]=="mathlib")
lean=run("version","lake env lean --version").strip()
assert 'version 4.30.0,' in lean
run("build","lake --no-cache build Key")
decls=[]
for n in src+["Key"]:
    s=Path(n+".lean").read_text()
    assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b",s)
    decls.extend(re.findall(r"^theorem (\w+)",s,re.M))
    ax=run(n,"lake env lean -DwarningAsError=true "+n+".lean")
pairs=re.findall(r"'Key\.(\w+)' depends on axioms:\s*\[([^\]]*)\]",ax)
assert len(set(decls))==len(decls)==8 and sorted(decls)==sorted(n for n,_ in pairs)
for n,ls in pairs: assert set(ls.split(", "))<={"propext","Classical.choice","Quot.sound"}
replay=run("replay","lake env leanchecker --verbose Ray Mean Energy Key")
assert set(src+["Key"])<=set(re.findall(r"replaying (\w+)",replay))
assert all(sha(p)==h for p,h in hashes.items())
v.write_text(json.dumps(dict(status="passed",lean=lean,mathlib=rev,inputs=hashes,logs=logs,axioms=dict(pairs)),indent=2)+"\n")
print("Passed",len(decls),"theorems, 4 modules")
