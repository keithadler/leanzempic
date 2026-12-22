"""Build an offline HTML view of the validated benchmark summaries."""
import csv
import html
from pathlib import Path
from urllib.parse import quote
from trace_view import viewer
from full import OUT, REV, METHODS

NAMES = dict(zip(METHODS, ["Additive", "Polynomial", "2D triangular", "Dependency pairs",
                           "2D plans", "Extended plans", "New termination checks", "Loop checks"]))
NAMES["total"] = "Combined"
LABELS = {"dual":"Two-direction score", "cascade":"Composed parser", "context":"Context-dependent substitution", "transfer":"Automaton substitution", "block":"Affine automaton", "arctic":"Max-plus marker", "prior":"Earlier plan", "cube":"3D stages", "tune3":"3D tuning",
          "deep":"3D refinement", "graph":"Dependency graph", "linear":"Linear constraints",
          "tune":"2D tuning", "automaton":"Finite-state score", "matrix":"New 3D search", "loop":"Loop trace", "unknown":"Undecided"}


def read(name):
    with (OUT / (name + ".csv")).open() as f:
        return list(csv.DictReader(f))


def main():
    cov, families, times = map(read, ("coverage","families","timings"))
    before = sum(int(r["baseline"]) for r in cov)
    after = sum(int(r["certified"]) for r in cov)
    loops = sum(r["verdict"]=="nonterminating" for r in cov)
    out = ["""<!doctype html><html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Leanzempic · TermCOMP benchmark</title>
<style>
body{margin:0 auto;max-width:1000px;padding:5vw;color:#142c36;background:#f8faf8;font:16px/1.55 system-ui}
h1,h2{line-height:1.2;letter-spacing:-.03em}h1{font-size:clamp(32px,5vw,58px);margin:16px 0}
h2{margin:42px 0 10px}small,p{color:#415961}b,a{color:#006851}
table{width:100%;border-collapse:collapse;font-variant-numeric:tabular-nums}
td,th{padding:8px;text-align:right;border-bottom:1px solid #d6e0e0;white-space:nowrap}
td:first-child,th:first-child{text-align:left}th{background:#e5eeeb}
.win{background:#cff3dc;color:#04533c;font-weight:700}
section{overflow:auto;max-height:520px}thead{position:sticky;top:0}
meter{width:100%;min-width:90px;accent-color:#017e63}
input,select{font:inherit;border:1px solid #a1b6b3;border-radius:7px;padding:7px;margin:4px 0;background:white}
</style><body><b>LEANZEMPIC &nbsp; / &nbsp; TERMCOMP &nbsp; / &nbsp; SRS STANDARD</b>""",
           f"<h1>{after:,} of {len(cov):,} systems certified</h1>",
           f"<p>Coverage went from {before/len(cov):.2%} to {after/len(cov):.2%}. "
           f"Of {after} certificates, {after-loops} prove termination and {loops} prove nontermination. The remaining {len(cov)-after:,} systems are undecided.</p>",
           """<h2>Median checking time</h2><p>Milliseconds, lower is better. Seven measured rounds after one warmup.
Totals are medians of round sums. Loop checks include empty entries for systems without a proposed loop. Highlighted cells mark the lowest median.
Shared candidate discovery, parsing, process startup and the Python reference are excluded.</p>
<section><table><thead><tr><th>Workload</th><th>Native Lean</th><th>Leanzempic</th>
<th>Handwritten Haskell</th></tr></thead><tbody>"""]
    for m,name in NAMES.items():
        vals = [float(r["median_ms"]) for r in times if r["method"]==m]
        out.append(f"<tr><td>{name}</td>"+''.join(
            f'<td class="{"win" if v==min(vals) else ""}">{v:,.2f}</td>' for v in vals)+"</tr>")
    out.append("""</tbody></table></section><small>macOS arm64 · Lean 4.36.0 · GHC 9.14.1 · exact natural numbers</small>
<h2>Coverage by family</h2><section><table><thead><tr><th>Family</th><th>Systems</th>
<th>Prior</th><th>Terminate</th><th>Loop</th><th>Now</th><th>Added</th><th>Share certified</th></tr></thead><tbody>""")
    for fam in sorted(families,key=lambda r:-int(r["gain"])):
        out.append("<tr>"+''.join("<td>"+html.escape(fam[k])+"</td>" for k in
                    ("family","total","before","terminating","nonterminating","after","gain"))+
                   f'<td><meter max="{fam["total"]}" value="{fam["after"]}"></meter></td></tr>')
    out.append("</tbody></table></section>")
    out.append(viewer(OUT,cov))
    out.append("""<h2>Problem explorer</h2>
<p>Filter the full corpus. Problem links open the pinned TPDB XML on GitHub.
The source column identifies the selected proposal. Other approaches may also succeed.</p>
<input type="search" id="query" placeholder="Family or problem" aria-label="Problem">
<select id="kind" aria-label="Status"><option value="">All systems</option>
<option>New termination</option><option>Loop</option><option>Prior</option><option>Undecided</option></select>
<select id="source" aria-label="Source"><option value="">All sources</option>""")
    out.extend(f"<option>{v}</option>" for v in LABELS.values())
    out.append("""</select><p id="count" aria-live="polite"></p>
<section><table><thead><tr><th>Problem</th><th>Status</th><th>Source</th></tr></thead><tbody id="list">""")
    for row in cov:
        status = "Prior" if int(row["baseline"]) else "Loop" if row["verdict"]=="nonterminating" else "New termination" if int(row["certified"]) else "Undecided"
        path = row["problem"]
        url = f"https://github.com/TermCOMP/TPDB/blob/{REV}/{quote(path)}"
        out.append(f'<tr><td><a href="{url}">{html.escape(path.split("/",1)[1])}</a></td>'
                   f'<td>{status}</td><td>{LABELS[row["source"]]}</td></tr>')
    out.append("""</tbody></table></section>
<script>
const byId = id => document.getElementById(id);
const rows = Array.from(byId('list').rows);
function filterRows(){
 const term=byId('query').value.toLowerCase(), kind=byId('kind').value, source=byId('source').value;
 let n=0;
 for(const row of rows){
  const [name,state,method]=row.cells;
  row.hidden= !name.textContent.toLowerCase().includes(term) ||
    (kind!=='' && state.textContent!==kind) || (source!=='' && method.textContent!==source);
  if(!row.hidden) n++;
 }
 byId('count').textContent=n.toLocaleString()+' systems shown';
}
document.addEventListener('input',filterRows);filterRows();
</script></body></html>""")
    (OUT/"report.html").write_text("\n".join(out))


if __name__ == "__main__":
    main()
