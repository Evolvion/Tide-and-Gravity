/* Hash-based links work when opened from disk and below a hosted subdirectory. */
(function() {
  "use strict";
  const $=s=>document.querySelector(s), all=s=>[...document.querySelectorAll(s)];
  const {icon,copy,save}=Actions;
  const {drawStar,plot,clamp}=Diagrams;
  const paper=(p,label,app=false)=>`<a class="link" href="${app?"Verification":"Tide-and-Gravity"}.pdf#page=${p}" rel="noopener" target="_blank">${label} ${icon("out")}</a>`;
  const range=input=>input.style.setProperty("--pct",100*(input.value-input.min)/(input.max-input.min)+"%");
  const format=(x,n=4)=>Number(x).toLocaleString("en-US",{minimumFractionDigits:n,maximumFractionDigits:n});
  let model,route,view,graph,slice,layer="lapse",mouse=null,theta=-.23,frame=0;
  let isStill=matchMedia("(prefers-reduced-motion: reduce)").matches;
  const slider=$("#pressure");
  const ac=()=>{let x=location.hash.slice(1).split("/");return ["proof","review"].includes(x[0])?x[0]:"star";};
  function address() {
    const hash=location.hash;
    if(hash==="#main"){$("#main").focus();return;}
    const name=ac(), bits=hash.slice(1).split("/");
    const part=/^[A-Za-z0-9._-]+$/.test(bits[1]||"")?bits[1]:"";
    const fresh=route!==undefined;
    route=name;
    for(const node of all("main > section"))node.hidden=node.id!=="page-"+route;
    for(const a of all("nav a")){
      if(a.hash.split("/")[0]==="#"+route)a.setAttribute("aria-current","page");
      else a.removeAttribute("aria-current");
    }
    const p=name==="star" && /^\d{2,3}$/.test(part)?Number(part)/100:null;
    if(!model || (p && p>=.3&&p<=2.4))model=Tides.star(p && p>=.3&&p<=2.4?p:2);
    view=null;
    document.title=({star:"Star simulator",proof:"Proof guide",review:"Lean review"})[name]+" · Tide & Gravity";
    const context={$,all,icon,range,format,copy,save,paper,plot,model};
    if(route==="star"){
      slider.value=model.pc;
      mouse=null;
      refresh();
    }
    if(route==="proof")view=Proof.mount($("#page-proof"),part,context);
    if(route==="review")view=Review.mount($("#page-review"),part,context);
    if(fresh){
      window.scrollTo({top:0,behavior:"instant"});
      $("#main").focus({preventScroll:true});
    }
  }

  function drawing(){
    if(route!=="star"){view?.redraw?.();return;}
    slice=drawStar(model,layer);
    const points=Array.from({length:451},(_,j)=>[j/450,Tides.at(model.rows,j/450).g]);
    points.push([model.peakAt,model.peak],...model.rings.map(r=>[r,1]));
    points.sort((a,b)=>a[0]-b[0]);
    const pc=model.peak;
    graph=plot($("#profile"),{xlim:[0,1],ylim:[0,1.3],xticks:[0,.2,.4,.6,.8,1],
      yticks:[0,.5,1,1.3],xlabel:"Radius   r / R",top:11,bottom:40,
      rules:[{value:1,color:"#b9572c"}],
      points:model.rings.map(r=>({x:r,y:1,size:4.15})),
      lines:[{data:points,fill:true}],labels:pc<.85?[{x:.05,y:1,dy:-7,anchor:"start",text:"g = 1",color:"#a84923"}]:[]});
    probe(mouse,theta);
  }
  function probe(value,angle=-.23) {
    mouse=value==null?null:clamp(value);theta=angle;
    if(!graph||!slice)return;
    const r=mouse??.5;
    const v=Tides.at(model.rows,r);
    graph.draw(mouse,v.g);
    slice.draw(mouse,theta);
    $("#profile").setAttribute("aria-valuenow",Math.round(r*1000)/10);
    $("#profile").setAttribute("aria-valuetext",`At ${(r*100).toFixed(1)} percent of the radius, slope ${v.g.toFixed(4)}, clock rate ${v.lapse.toFixed(4)} and relative pressure ${(v.p/model.pc).toFixed(4)}`);
  }
  function refresh(){
    const m=model;
    $("#pc").value=m.pc.toFixed(2);
    range(slider);
    $("#less").disabled=m.pc<=.3;$("#more").disabled=m.pc>=2.4;
    all("[data-pressure]").forEach(b=>b.setAttribute("aria-pressed",Number(b.dataset.pressure)===m.pc));
    $("#tide").textContent=m.tide.toFixed(5);
    $("#compact").textContent=m.C.toFixed(5);
    $("#peak").textContent=m.peak.toFixed(5);
    const forced=m.tide<=Tides.opticalLimit, found=m.rings.length===2;
    $("#motion").hidden=m.rings.length===0;
    const title=forced?"Two light orbits guaranteed":found?"Two orbits, but the test is inconclusive":"No light orbits in this model";
    const line=forced?"Λ₂ is below the light-orbit threshold and M/R is below ⅓.":found?"The computed slope crosses 1 twice, even though Λ₂ exceeds the threshold.":"The computed slope stays below 1. The tidal test alone cannot rule out an orbit.";
    $(".verdict").className="verdict "+(forced?"":found?"maybe":"none");
    $("#finding").innerHTML=`<h3>${title}</h3><p>${line}</p>`;
    const cert=m.pc===2?"This is the paper’s example. Separate interval calculations give 2.24041 < Λ₂ < 2.24042 and 0.32034 < M/R < 0.32035. They also establish the signs used in the radial stability proof. The orbit positions remain numerical.":
      "This pressure setting is a numerical experiment. The paper’s radial stability check applies to the model at central pressure 2.00 only.";
    $("#model-status").textContent=cert;
    const steps=[
      ["How much gravity is necessary?",`A small tidal response means the star is difficult to deform. For Λ₂ = ${m.tide.toFixed(5)}, inverting the bound puts the peak clock slope above ${(Math.floor(m.floor*10000)/10000).toFixed(4)}. Direct integration gives ${m.peak.toFixed(5)}. The surface value alone is ${m.surface.toFixed(5)}.`],
      [forced?"The tide forces the first crossing.":"A larger tide leaves the question open.",forced?
        "At a slope of one, the rate at which clocks speed up outward balances the increase in circumference. A circular null orbit is possible there. The slope starts at zero and the tide forces it above one, so it must cross one.":
        "A quadrupolar deformability at or below 2.4002094496 is sufficient to force a circular light orbit. A larger value tells us too little to decide. We can still count crossings by solving the interior equations."],
      [found?"Why is there a second crossing?":"Try a higher pressure.",found?
        `At the surface the slope is ${m.surface.toFixed(4)}, below one because the star extends beyond three gravitational radii. Once the slope rises above one, it must come back down. This model crosses at ${m.rings[0].toFixed(4)} R and ${m.rings[1].toFixed(4)} R.`:
        "Compare central pressures of 1.40 and 2.00. The same equation of state produces two light orbits in both stars. Only the smaller tidal response at 2.00 forces this conclusion from the bound and surface compactness."]
    ];
    $("#interpretation").innerHTML=steps.map(([h,p],i)=>`<article><span class="num">0${i+1}</span><div><h3>${h}</h3><p>${p}</p></div></article>`).join("");
    drawing();
  }
  function setPressure(value){
    const pc=Math.round(clamp(value,.3,2.4)*100)/100;
    slider.value=pc;
    if(model.pc===pc)return;
    model=Tides.star(pc);
    try {history.replaceState(null,"","#star/"+Math.round(pc*100));} catch {}
    refresh();
  }
  function animate() {
    $("#sky").classList.toggle("still",isStill);
    $("#motion").innerHTML=icon(isStill?"play":"pause");
    $("#motion").setAttribute("aria-label",isStill?"Play orbit markers":"Pause orbit markers");
  }
  function error(message){
    const el=$("#fault");
    el.textContent="The calculation could not be displayed. "+message;
    el.hidden=false;
  }
  function change(){try{address();}catch(e){error(e.message);console.error(e);}}
  addEventListener("hashchange",change);
  addEventListener("resize",()=>{cancelAnimationFrame(frame);frame=requestAnimationFrame(drawing);});
  slider.addEventListener("input",()=>setPressure(+slider.value));
  $("#less").onclick=()=>setPressure(+slider.value-.01);
  $("#more").onclick=()=>setPressure(+slider.value+.01);
  all("[data-pressure]").forEach(b=>b.onclick=()=>setPressure(+b.dataset.pressure));
  all("[data-layer]").forEach(b=>b.onclick=()=>{
    layer=b.dataset.layer;
    all("[data-layer]").forEach(el=>el.setAttribute("aria-pressed",el===b));
    drawing();
  });
  $("#motion").onclick=()=>{isStill=!isStill;animate();};
  for(const node of [$("#profile"),$("#slice")]){
    function onptr(e) {
      if(!slice||!graph)return;
      const rect=node.getBoundingClientRect();
      if(node.id==="profile")probe(graph.inverse(e.clientX-rect.left));
      else {
        const dx=e.clientX-rect.left-slice.cx,dy=e.clientY-rect.top-slice.cy;
        const r=Math.hypot(dx,dy)/slice.r;
        probe(r>1.06?null:r,Math.atan2(dy,dx));
      }
    }
    node.onpointermove=node.onpointerdown=onptr;
    node.onpointerleave=e=>{if(e.pointerType==="mouse")probe(null);};
  }
  $("#profile").addEventListener("keydown",e=>{
    const d=e.shiftKey?.1:.01, values={ArrowRight:d,ArrowLeft:-d,ArrowUp:d,ArrowDown:-d,PageUp:.1,PageDown:-.1};
    if(e.key in values)probe((mouse??.5)+values[e.key]);
    else if(e.key==="Home")probe(0);
    else if(e.key==="End")probe(1);
    else if(e.key==="Escape")probe(null);
    else return;
    e.preventDefault();
  });
  $("#profile").onfocus=()=>probe(mouse??.5);
  $("#profile").onblur=()=>probe(null);
  $("#profile-download").onclick=()=>{
    const rows=["pc,r_over_R,m_over_r,p_over_epsilon0,energy_density_over_epsilon0,g,lapse_over_surface_lapse,h,x,U,Y"];
    for(const v of model.rows)rows.push([model.pc,v.r,v.u,v.p,v.e,v.g,v.lapse,v.h,v.control,v.U,v.Y].join(","));
    save("profile-pc-"+model.pc.toFixed(2)+".csv",rows.join("\n")+"\n","text/csv");
  };
  $(".share").onclick=e=>copy(e.currentTarget,location.href.split("#")[0]+"#star/"+Math.round(model.pc*100));
  animate();change();
})();
