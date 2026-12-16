"""Run with Python 3.9+ from any directory. No external packages required."""
import hashlib
import json
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
def check(ok, msg):
    if not ok:
        raise SystemExit(msg)

def read(name):
    return (root / name).read_text(encoding='utf-8')

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def links():
    for md in [root/'README.md', *sorted((root/'verification').glob('*.md'))]:
        for url in re.findall(r'\]\(([^)]+)\)',md.read_text()):
            if url.startswith('https://'):
                continue
            dst, _, loc = url.partition('#')
            p = (md.parent / dst).resolve()
            check(root in p.parents and p.is_file(), 'Broken link '+url)
            if loc.startswith('L'):
                check(1 <= int(loc[1:]) <= len(p.read_text().splitlines()),url)
            elif loc:
                anchors={re.sub('[^a-z0-9 -]', '', h.lower()).replace(' ','-')
                         for h in re.findall(r'^#+ (.*)$', p.read_text(),re.M)}
                check(loc in anchors, 'Broken heading '+url)

def inventory():
    entries={}
    for folder in ['main/BartnikCheck','supplement']:
        for f in sorted((root/'lean'/folder).glob('*.lean')):
            ns=[]
            for i,line in enumerate(f.read_text().splitlines(),1):
                if line.startswith('namespace '):
                    ns.append(line.split()[1])
                elif line.startswith('end ') and ns:
                    check(ns.pop()==line.split()[1],str(f))
                elif line.startswith('theorem '):
                    name='.'.join(ns[int(ns[0]=='BartnikCheck'):] + [line.split()[1]])
                    check(name not in entries,name)
                    entries[name]='../'+f.relative_to(root).as_posix()+'#L'+str(i)
    return entries

def run():
    for line in read('SHA256SUMS').splitlines():
        h,f=line.split('  ',1)
        p=(root/f).resolve()
        check(root in p.parents and p.is_file() and digest(p)==h, 'Changed or missing file '+f)
    links()
    tex=read('paper/Bartnik_proof_note.tex').splitlines()
    proof=read('verification/proof-map.md')
    lines=[i for i,line in enumerate(tex,1) if re.match(r'\\begin\{(?:theorem|prop|lemma)\}',line)]
    check(len(lines)==20 and lines==[int(k) for k in re.findall(r'^### \[.*?\]\(.*?#L(\d+)\)',proof,re.M)],'Statement anchors')
    idx=read('verification/declarations.md')
    decl=inventory()
    groups=json.loads(read('verification/groups.json'))
    check(len(groups)==72 and sum(bool(g['main']) for g in groups)==44,'Audit counts')
    check(len(decl)==292 and sum(n.startswith('Key.') for n in decl)==8,'Theorem inventory')
    for name,dst in decl.items():
        check(idx.count('['+name+']('+dst+')')==1,'Missing declaration '+name)
    for f in ['proof-map.md','groups.md','declarations.md']:
        for name,dst in re.findall(r'\[([\w.]+)\]\((\.\./lean/[^)]+)\)',read('verification/'+f)):
            check(decl.get(name)==dst,'Wrong Lean link '+name)
    check(set(re.findall(r'groups\.md#(g\d+)',proof))=={g['id'].lower() for g in groups},'Crosswalk coverage')
    detail=read('verification/groups.md')
    for j,g in enumerate(groups,1):
        check(g['id']==f'G{j:02d}',g['id'])
        part=detail.split('## '+g['id']+'\n')[1].split('\n## ')[0]
        check(g['outside'] in part and '#L'+str(g['line'])+')' in part,g['id'])
        for name in g['main']+g['supplement']:
            check('['+name+']('+decl[name]+')' in part,g['id']+' '+name)
    print('Snapshot, internal links, 20 statement anchors, 72 groups and 292 declaration locations checked.')
    if '--replay' not in sys.argv:
        print('Static check only. Run bash scripts/verify.sh to rebuild Lean.')
        return
    for name in ['main','supplement']:
        folder=root/'lean'/name
        v=json.loads((folder/'verification.json').read_text())
        ref=json.loads(read('verification/'+name+'.json'))
        keys=['mathlib','axioms']+(['modules','sha256','maximizing_dependencies_including_root'] if name=='main' else ['inputs'])
        check(v['status']=='passed' and 'version 4.30.0,' in v['lean'],name+' status')
        for k in keys:
            check(v[k]==ref[k],name+' mismatch '+k)
        for f,h in v.get('sha256',v.get('inputs')).items():
            check(digest(folder/f)==h,name+' '+f)
        tasks=v.get('runs',v.get('logs'))
        check(set(tasks)==set(ref.get('runs',ref.get('logs'))),name+' missing checks')
        for t,record in tasks.items():
            h=v['log_sha256'][t] if name=='main' else record['sha256']
            check(record['exit']==0 and digest(folder/(t+'.log'))==h,t)
        if name=='main':
            used=set(v['maximizing_dependencies_including_root'])
            check(len(used)==241 and len(v['modules'])==78,'Dependency count')
            for key in used:
                check('['+key+']('+decl[key]+') | in closure' in idx,key)
        print(name,'matches snapshot inputs and proof inventory.')
if __name__=='__main__':
    run()
