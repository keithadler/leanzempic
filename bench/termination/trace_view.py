"""Produce a self-contained, step-through view of independently checked traces."""
import json
from targeted import parse, loop_ok


def viewer(out, cov):
    traces=[]
    cases=(out/"systems.txt").read_text().splitlines()
    for j,line in enumerate((out/"loop.txt").read_text().splitlines()):
        if line=="-":
            continue
        rs=[tuple(map(parse,t.split(">"))) for t in cases[j].split()]
        if not loop_ok(rs,line) or cov[j]["verdict"]!="nonterminating":
            raise ValueError("Inconsistent loop")
        start,left,right,*steps=line.split(";")
        traces.append(dict(name=cov[j]["problem"].split("/",1)[1],start=start,left=left,
                           right=right,steps=[x.split("/") for x in steps]))
    if not traces:
        return ""
    traces.sort(key=lambda t:-len(t["steps"]))
    data=json.dumps(traces,separators=(',',':')).replace('<','\\u003c')
    return """<style>
    .trace{background:#fff;border:1px solid #c9d9d6;border-radius:12px;padding:20px;}
    .trace select{max-width:100%}.trace input{width:100%;padding:0;accent-color:#006851}
    .trace button{background:#006851;border-radius:6px;color:white;border:0;font:inherit;padding:6px 14px;cursor:pointer}
    .trace button:disabled{background:#97afa8;cursor:default}
    .trace code{font-size:17px;line-height:1.8;white-space:pre-wrap;overflow-wrap:anywhere}
    .trace mark{background:#ffdfa5;color:#331c00;font-weight:bold;border-radius:4px;padding:2px}
    .trace .label{color:#415961;font-size:13px;font-weight:bold;display:block;margin-top:13px}
    </style><h2>Replay a nontermination proof</h2>
    <p>Each step applies a rule to the highlighted symbols. Numbers are the symbol IDs in this system.
    An empty word appears as ε. The final word contains the original word, so the same rewrites can run again.</p>
    <div class="trace">
    <select aria-label="Loop certificate" id="pick"></select>
    <div><button id="back">Previous</button> <button id="forward">Next</button>
    <span id="current" aria-live="polite"></span></div>
    <input type="range" id="step" min="1" value="1" aria-label="Trace step">
    <span class="label">Before</span><code id="pre"></code>
    <span class="label">After</span><code id="post"></code>
    <span class="label" id="why"></span><code id="finish"></code>
    </div><script>
    (function(){
      const all="""+data+""";
      const id = x => document.getElementById(x), slider=id('step'), pick=id('pick');
      all.forEach((t,i)=>pick.add(new Option(t.name+' · '+t.steps.length+' steps',i)));
      const display = s=>s.split(',').join(' ');
      function word(box,front,mid,tail){
        const focus=document.createElement('mark');
        focus.textContent=display(mid)||'ε';
        box.replaceChildren(display(front)+(front?' ':''),focus,(tail?' ':'')+display(tail));
      }
      function update(){
        const t=all[Number(pick.value)], n=Number(slider.value);
        const [front,l,r,tail]=t.steps[n-1];
        id('current').textContent='Step '+n+' of '+t.steps.length;
        id('back').disabled=n===1;
        id('forward').disabled=n===t.steps.length;
        word(id('pre'),front,l,tail);
        word(id('post'),front,r,tail);
        id('why').textContent=t.left||t.right ? 'Final word with the starting word highlighted' :
          'Final word equals the starting word';
        word(id('finish'),t.left,t.start,t.right);
      }
      function choose(){slider.max=all[Number(pick.value)].steps.length;slider.value=1;update();}
      id('back').onclick=()=>{slider.stepDown();update();};
      id('forward').onclick=()=>{slider.stepUp();update();};
      slider.oninput=update;pick.onchange=choose;choose();
    })();
    </script>"""
