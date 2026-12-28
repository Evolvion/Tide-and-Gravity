/* This is a source browser. Lean, the kernel replay and numerical checks run separately. */
(function(host){
  "use strict";
  const files=host.LeanSources;
  // id, module, declaration exactly as written, label, reading note, Letter, supplement, interactive step
  const topics=[
    ["mainBound","TidalGravity","mainBound","The sharp bound",
     "Read n as ℓ − 2. The five conclusions are positivity, strict decrease of the curve, a strict inequality for every response, the greatest lower bound (IsGLB), and exclusion of equality. The last two together say exactly how sharp the limit is.",2,1,"bound"],
    ["responses","TidalGravity","responses","Which stars count?",
     "A response y must arise from one stellar input with the specified peak cap. Matches requires the observed exterior amplitudes to reproduce both traces of the metric perturbation. No table of candidate stars enters this set.",2,1,"bound"],
    ["Input","MetricTide","Input","Stellar hypotheses",
     "The surface is at t = 0 and the center is the limit t → −∞. Local absolute continuity of A enforces transmission across density steps. The equations hold almost everywhere. Only the central normalization assumes a positive H near the center.",2,1,"bound"],
    ["Rates","MetricTide","Rates","Fluid and tidal equations",
     "Here k is dε/dp on a phase and J = dH/d ln r. Each rate contains 1/(1+g) because the independent variable is ln(rζ) up to an additive constant. These field equations are physical inputs.",1,1,"clock"],
    ["clock_cap_iff","Field","clock_cap_iff","All pairs of clocks",
     "The derivative inequality holds almost everywhere in the logarithmic radius. Under local absolute continuity it is equivalent to an envelope for every pair of positive radii. Fixing one radius to the surface loses the converse.",4,7,"clock"],
    ["step","MetricTide","step","The interface rule",
     "A jump in J is exactly the jump of the density offset times H. Subtraction makes the transmitted amplitude continuous before any division by H.",5,1,"jump"],
    ["no_node","MetricTide","Input.no_node","No hidden division by zero",
     "The proof establishes positivity of H and the transmitted amplitude A all the way to the surface. This licenses the logarithmic derivative Y = A/H used in the shorter derivation.",5,1,"jump"],
    ["project","MetricTide","Input.project","The projected equations",
     "This is the passage from the original metric perturbation to a regular profile. Check the division by H, the continuity needed across phases and the central limits before using the comparison.",7,2,"control"],
    ["change_of_variables","Comparison","change_of_variables","Two cancellations",
     "The mass, pressure and tidal rates reduce to a pair of equations for geometry and flux. Density no longer appears as an independent driving term. In this calculation t stands for the square root of f.",7,2,"control"],
    ["range","Star","Regular.range","Admissible region",
     "Nonnegative pressure restricts x in addition to the cap on g. The proof also keeps h strictly above the singular left endpoint. It never uses h as a globally monotone coordinate in a real star.",8,2,"control"],
    ["reference_exists","Existence","reference_exists","The limiting solution",
     "The reference equation is singular at h₀ = 1 − 2a. This existence argument fixes its continuous trace there. For 0 < G ≤ 2, the choice a = (G/(1+G))² satisfies 2a < 1.",9,2,"control"],
    ["unique","Reference","Solution.unique","Uniqueness of the reference",
     "Two admissible solutions with the same trace have no freedom to separate from the singular endpoint. The comparison uses their common domain and controls the difference toward its left edge.",10,2,"control"],
    ["gap_law","Star","Regular.gap_law","The gap equation",
     "Follow Δ = B(h) − U along the real star. The integrating factor acts on this difference even if h turns around. The drift is proportional to Δ and the remaining term has the factor z − x.",11,3,"shell"],
    ["source_test","Star","Regular.source_test","Which layers contribute?",
     "The source has a fixed sign. It contributes strictly where pressure is positive and the cap has slack. A vacuum region or a layer at the cap creates no gap.",15,3,"shell"],
    ["damping_lower","Shell","Regular.damping_lower","Damping",
     "The lower estimate for γ is strictly positive. A contribution from deeper in the star can decay as it propagates outward, without changing its sign.",13,3,"shell"],
    ["shell_identity","Shell","shell_identity","Sum over shells",
     "The positive secant converts the surface gap to an excess in deformability. The improper integral is expressed as a limit of finite integrals. There is no leftover term at the center.",14,3,"shell"],
    ["Matches","Matching","Matches","Boundary conditions",
     "The physical surface conditions match the growing and decaying modes in a common normalization. The exterior derivative includes the finite-density correction. See transmittedJ immediately above this definition.",12,4,"match"],
    ["matches_iff","Matching","Input.matches_iff","Reading the exterior tide",
     "Both directions matter. The matched metric field gives the algebraic response, and the formula gives exterior coefficients satisfying both boundary conditions. This connects the flux calculation to an observable.",12,4,"match"],
    ["hinderer","Hinderer","hinderer","Quadrupole normalization",
     "At ℓ = 2, compare the response against the usual expression for k₂ with the exterior slope. This conversion also checks the sign of its denominator.",12,4,"match"],
    ["sharp","Reconstruction","sharp","An unattained infimum",
     "The approximating stars solve the original fluid and tidal equations, with peak strictly below the cap. The extra sound-speed condition is imposed for G ≤ 1. This result leaves the infimum under a radial stability restriction open.",16,6,"sharp"],
    ["surface_limit","Limit","surface_limit","The shrinking core",
     "The flux comparison on an annulus suppresses the effect of the shrinking core. This controls the surface response without assuming convergence of the central tidal slopes.",16,6,"sharp"],
    ["optical_value","Normalization","optical_value","The exact optical value",
     "This identifies the quadrupole threshold with the exact expression in Eq. (17). Its two decimal endpoints are rational bounds. The abstract uses a slightly smaller decimal so that rounding cannot strengthen the claim.",17,7,"light"],
    ["optical_test","Consequences","optical_test","Interior light orbits",
     "The optical condition is evaluated at the exact threshold. The first orbit is interior. A second distinct one follows when surface compactness is strictly below one third. This conclusion gives existence, without fixing their positions.",3,7,"light"],
    ["opticalCorollary","TidalGravity","opticalCorollary","The abstract’s decimal",
     "This is the claim as printed in the abstract. It takes the observable y through the original surface matching and applies the proven decimal enclosure of the exact threshold.",3,7,"light"],
    ["positive_frequency","Radial","positive_frequency","Radial modes",
     "Given a positive regular zero-frequency solution and positive surface flux, every regular free-surface eigenmode has μ = ω² > 0. The sign enclosures for the specific model are separate calculations in S10. This test concerns radial modes only.",19,9,"light"],
    ["weight_sum","Binary","weight_sum","Binary weights",
     "The weight sum is one for equal masses. For positive unequal masses the correction is positive. This makes the test without a mass ratio conservative.",20,11,"binary"],
    ["binaryCorollary","TidalGravity","binaryCorollary","Binary inference",
     "If both stars obeyed the cap, their positive weighted sum would exceed the stated threshold. Either test therefore excludes that joint cap. The conclusion says one of the two peaks is larger, without specifying which star.",21,11,"binary"],
    ["inside","Consequences","inside","Beyond the surface field",
     "For a known compactness C, use C/(1−2C) as the proposed ceiling, provided it is at most two. If the measured tide rules this out, the stronger field must be attained strictly inside the surface.",2,7,"clock"],
    ["audit","Audit","","Axiom audit",
     "Audit checks the module inventory and inspects dependencies, including private declarations. The permitted axioms are propext, Classical.choice and Quot.sound. Run make formal in the lean directory to perform this check.",0,13,"bound"]
  ].map(([id,file,symbol,name,detail,eq,appendix,step])=>({id,file,symbol,name,detail,eq,appendix,step}));
  const groups=[[0,"The claim"],[4,"From clocks to flux"],[10,"The comparison"],[16,"Observable response"],[19,"Sharpness"],[21,"Consequences"],[28,"Verification"]];
  const esc=s=>String(s).replaceAll("&","&amp;").replaceAll("<","&lt;").replaceAll(">","&gt;").replaceAll('"',"&quot;");
  const firstLine=/^(?:(?:noncomputable|private|protected|partial|unsafe)\s+)*(?:theorem|lemma|def|structure|abbrev|instance|inductive)\s+([^\s(:{]+)/;
  const modules=Object.keys(files);
  function contents(file) {
    const lines=files[file].text.trimEnd().split("\n");
    const declarations=[];
    lines.forEach((s,i)=>{
      const match=s.match(firstLine);
      if(!match)return;
      let end=i;
      while(end+1<lines.length && (/^\s/.test(lines[end+1])||!lines[end+1]||/^(\||where\b)/.test(lines[end+1])))end++;
      while(end>i && !lines[end].trim())end--;
      declarations.push({symbol:match[1],start:i,end});
    });
    return {lines,declarations};
  }
  function locate(part){
    const indexed=topics.find(t=>t.id===part);
    const [file,num]=part.split(".L");
    if(!indexed&&modules.includes(file)){
      const {declarations,lines}=contents(file);
      const at=Number(num)-1;
      const item=declarations.find(d=>d.start===at);
      if(item){
        const known=topics.find(t=>t.file===file&&t.symbol===item.symbol);
        if(known)return known;
      }
      return {id:part,file,at:Number.isInteger(at)&&at>=0&&at<lines.length?at:0,
        symbol:item?.symbol||"",name:item?.symbol||file,detail:"Source from the first paper’s Lean project. Choose a declaration or use the line numbers to link to a specific passage.",eq:0,appendix:0};
    }
    return indexed||topics[0];
  }
  function snippet(topic){
    const {lines,declarations}=contents(topic.file);
    const def=declarations.find(d=>d.symbol===topic.symbol);
    if(topic.symbol&&!def)throw Error("Missing declaration "+topic.symbol);
    return {lines,declarations,start:def?.start??topic.at??0,end:def?.end??(topic.at??lines.length-1)};
  }
  function paint(line){
    if(/^\s*(?:--|\/-|\* |# )/.test(line))return '<span class="comment">'+esc(line)+'</span>';
    return esc(line).replace(/\b(theorem|noncomputable|structure|by|have|let|obtain|exact|apply|refine|intro|def|where|fun|rw|on_goal|calc|show|from|namespace|open|end|import|do|private|variable|constructor|simp|use|linarith|rintro|suffices|run_cmd)\b/g,'<b>$1</b>');
  }
  function reproduce(el,ctx) {
    const {icon,paper,copy}=ctx;
    const runs=[
      ["The mathematical proof","From the project root, enter the pinned Lean project. With Elan installed, the first run needs access to its dependencies. The build treats warnings as errors and runs the axiom audit.",
        "cd lean\nlake exe cache get\nmake formal"],
      ["Independent replay","In the lean directory, the first command replays all project modules using the Lean kernel. The second runs Lean4Lean and Nanoda on the selected proof exports and their dependencies. It requires the checker binaries listed in lean/README.md.",
        "LEAN_NUM_THREADS=2 lake env leanchecker --verbose TidalGravity\npython3 -B replay.py"],
      ["The numerical evidence","From the project root, check file hashes, the threshold table and the archived summaries. The second command also checks the algebra and example star, including the two radial signs. See the project README for FLINT, Python dependencies and the separate data replays.",
        "python3 -B checks/verify.py\npython3 -B checks/verify.py --theory"],
      ["The browser edition","From the project root, compare the source browser with the original Lean files, then check the simulator across the pressure slider and test the proof links. The Letter generator also checks the typeset equations, references and two figures.",
        "python3 -B guide/sources.py --check\nnode guide/test.js\npython3 -B guide/letter.py --check"]
    ];
    el.innerHTML=`<article class="reproduce"><a class="link back" href="#review/mainBound">${icon("forward")} Lean review</a>
      <h1>Reproduce the results</h1><p class="lead">Start with the complete first-paper project. Copy a command block to run it in your own terminal. This page displays the sources and runs the illustrations locally. The formal proof runs separately in Lean.</p>
      <div class="anchors"><a class="link" href="README.md">Project instructions ${icon("out")}</a><a class="link" href="lean/README.md">Lean setup ${icon("out")}</a>${paper(13,"Verification · S13",true)}</div>
      ${runs.map(([name,detail,code],i)=>`<section><div class="row"><h2>${name}</h2><button class="outline" data-copy="${i}">${icon("copy")} Copy</button></div><p>${detail}</p><pre><code>${esc(code)}</code></pre></section>`).join("")}</article>`;
    el.querySelectorAll("[data-copy]").forEach(b=>b.onclick=()=>copy(b,runs[+b.dataset.copy][2]));
  }
  function mount(el,part,ctx) {
    const {copy,icon,paper,save}=ctx;
    if(part==="reproduce")return reproduce(el,ctx);
    const t=locate(part),f=files[t.file],{lines,declarations,start,end}=snippet(t);
    const opts=topics.map((q,j)=>`<option value="${q.id}" ${q===t?"selected":""}>${q.name}</option>`).join("");
    const list=topics.map((q,j)=>{
      const group=groups.find(g=>g[0]===j);
      return (group?`<h3>${group[1]}</h3>`:"")+`<a href="#review/${q.id}" ${q===t?'aria-current="step"':''}>${q.name}</a>`;
    }).join("");
    const proof=!!t.symbol && (lines[start].includes("theorem")||lines[start].includes("lemma"));
    const jump=n=>"#review/"+t.file+".L"+(n+1);
    el.innerHTML=`<div class="reader review-grid"><aside class="contents"><div class="eyebrow"><span class="rule"></span>Proof index</div>
      <div class="chapters topic-list">${list}</div>
      <label class="picker">Review a result<select id="review-topic">${topics.includes(t)?"":'<option value="">All results</option>'}${opts}</select></label>
      <a class="link how" href="#review/reproduce">Run the checks ${icon("forward")}</a></aside>
      <article class="studio"><div class="row lesson-head"><span class="eyebrow">Lean 4 · source</span><a class="link" href="#review/reproduce">Reproduce ${icon("forward")}</a></div>
        <h1>${esc(t.name)}</h1><p class="lead">${t.detail}</p>
        <div class="anchors">
          ${t.eq?`<a class="link" href="letter.html#eq-${t.eq}">${icon("paper")} Letter · Eq. ${t.eq}</a>`:""}
          ${t.appendix?paper(t.appendix,"Appendix · S"+t.appendix,true):""}
          ${t.step?`<a class="link" href="#proof/${t.step}">Interactive proof ${icon("forward")}</a>`:""}
        </div>
        <div class="file-locators">
          <label>File<select id="file-choice">${modules.map(k=>`<option ${k===t.file?"selected":""} value="${k}">${k}.lean</option>`).join("")}</select></label>
          <label>Declaration<select id="decl-choice" ${declarations.length?"":"disabled"}><option value="-1">Full file</option>${declarations.map(d=>`<option value="${d.start}" ${d.start===start&&t.symbol?"selected":""}>${esc(d.symbol)}</option>`).join("")}</select></label>
        </div>
        <div class="source-panel">
          <div class="source-head"><span class="file-path">${f.path}</span><span id="line-label"></span></div>
          <div class="code-view" id="code-view" role="region" aria-label="Lean source" tabindex="0"></div>
          <div class="source-tools">
            <div class="source-switch" role="group" aria-label="Source range">
              ${proof?'<button data-region="statement">Statement</button>':""}
              ${t.symbol?`<button data-region="proof">${proof?"Proof":"Definition"}</button>`:""}
              <button data-region="file">Full file</button>
            </div>
            <button type="button" class="link" id="copy-code">${icon("copy")} Copy code</button>
          </div>
        </div>
        <div class="source-links"><button class="link" id="save-file">${icon("download")} Save ${t.file}.lean</button>
        <button class="link" id="copy-link">${icon("copy")} Copy link</button></div>
        <details class="derivation"><summary>Scope and source integrity</summary>
          <p>These are the Lean declarations from the accompanying project. The statements assume the stellar equations and equilibrium interface conditions. The data analysis, numerical enclosures and the plots are separate from the Lean proof. This page does not run Lean.</p>
          <p>There are ${modules.length-1} project modules plus the <a class="inline" href="#review/audit">audit</a>. A single file needs its imports to build. The SHA-256 digest below refers to the entire unmodified file.</p>
          <code>${f.sha256}</code>
        </details>
      </article></div>`;
    const find=s=>el.querySelector(s),code=find("#code-view");
    find("#review-topic").onchange=e=>{if(e.target.value)location.hash="#review/"+e.target.value;};
    find("#file-choice").onchange=e=>{location.hash="#review/"+e.target.value;};
    find("#decl-choice").onchange=e=>{location.hash=+e.target.value<0?"#review/"+t.file:jump(+e.target.value);};
    let text="";
    function render(mode) {
      const file=mode==="file";
      const from=file?0:start,to=file?lines.length-1:end;
      let selected=lines.slice(from,to+1);
      if(mode==="statement"){
        const s=selected.join("\n").split(/:=\s*by\b|:=\s*\n/)[0].trimEnd();
        selected=s.split("\n");
      }
      text=file?f.text:selected.join("\n");
      find("#line-label").textContent=`Lines ${from+1}–${from+selected.length}`;
      code.innerHTML=`<pre><code>${selected.map((line,i)=>{
        const at=from+i,marked=file&&(t.symbol||t.at>0)&&at>=start&&at<=end;
        return `<span class="cline${marked?" marked":""}"><a href="${jump(at)}" aria-label="Line ${at+1}">${at+1}</a><span>${paint(line)}</span></span>`;
      }).join("")}</code></pre>`;
      code.scrollLeft=0;
      const mark=code.querySelector(".marked");
      code.scrollTop=mark?Math.max(0,mark.offsetTop-45):0;
      el.querySelectorAll("[data-region]").forEach(b=>b.setAttribute("aria-pressed",b.dataset.region===mode));
    }
    el.querySelectorAll("[data-region]").forEach(b=>b.onclick=()=>render(b.dataset.region));
    find("#copy-code").onclick=e=>copy(e.currentTarget,text);
    find("#save-file").onclick=()=>save(t.file+".lean",f.text,"text/plain;charset=utf-8");
    find("#copy-link").onclick=e=>copy(e.currentTarget,location.href);
    const current=find(".topic-list [aria-current]");
    if(current)find(".contents").scrollTop=Math.max(0,current.offsetTop-135);
    render(t.symbol?"proof":"file");
  }
  host.Review=Object.freeze({mount,topics,contents,locate,snippet});
})(globalThis);
