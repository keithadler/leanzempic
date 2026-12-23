from run import d, archive, prepare
import lzma,zipfile,csv,hashlib
with zipfile.ZipFile(archive) as z, open(d/'manifest.csv','w') as out:
    w=csv.writer(out,lineterminator='\n')
    names=sorted(n for n in z.namelist() if n.endswith('.xz'))
    assert len(names)==len(set(names))==183
    for name in names:
        assert '/' not in name
        path=d/name[:-3]
        n,m=prepare(lzma.decompress(z.read(name)),path)
        w.writerow([path.name,n,m,hashlib.sha256(path.read_bytes()).hexdigest()])
        out.flush()
