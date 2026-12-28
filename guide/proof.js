/* Guided reading. Every step has a calculation and a link into the same
 * release of the manuscript and Lean sources. */
(function(host) {
  "use strict";
  const {min,max,sqrt,log,log10,round,exp}=Math;
  const teal="#096b62", rust="#ae4921", slate="#61778b", navy="#113954";
  const fmt=(n,d=4)=>n.toLocaleString("en-US",{minimumFractionDigits:d,maximumFractionDigits:d});
  const pretty=x=>x>=10000?fmt(x,0):x<.01?fmt(x,6):fmt(x,4);
  const domain=Array.from({length:401},(_,j)=>j/400);
  const ticks=[0,.2,.4,.6,.8,1];
  const index=(l)=>["","","₂","₃","₄"][l];
  const link=(name,title)=>`<a href="#review/${name}" class="inline">${title}</a>`;
  const pages=[
    {
      id:"bound",name:"The bound",title:"A small tide requires strong gravity",
      intro:"Imagine trying to build a star that barely changes shape in a tidal field. How weak could gravity be everywhere inside it? Pick a ceiling <i>G</i> for the strongest local field. The curve gives the smallest possible response in the limit.",
      formula:"g<sub>max</sub> ≤ G &nbsp; ⇒ &nbsp; Λ<sub>ℓ</sub> &gt; L<sub>*,ℓ</sub>(G)",
      takeaway:"Read the graph from the tide back to the field. A response on or below the curve at your chosen ceiling rules that ceiling out. A larger response does not prove that the ceiling holds.",
      detail:"The result applies to regular, static, spherical, isotropic perfect fluids in four-dimensional general relativity. The center has finite positive density and pressure. Density is nonnegative, pressure is positive inside and zero at a free surface. The exterior is Schwarzschild. There are no horizons or material shells. Density steps obey the equilibrium rule. The perturbation is static and electric.<br><br>The theorem covers every integer ℓ ≥ 2 for 0 &lt; G ≤ 2. ℓ = 2 measures a quadrupolar distortion. Higher orders measure finer angular structure. No regular star attains the curve. Approaching it with a sequence of regular stars is part of the proof. The chart samples three orders with the series in S8.",
      lean:"mainBound",appendix:8,page:1,eq:"2",label:"Tidal response Λℓ",kind:"bound"
    },
    {
      id:"clock",name:"Clocks and gravity",title:"Compare two nearby clocks",
      intro:"Gravity changes the rate of a clock from one spherical layer to the next. If the radius increases by 1%, the clock rate increases by about <i>g</i>% to first order. Pressure contributes to this effect alongside the enclosed mass.",
      formula:"g = d ln ζ / d ln r = (m + 4πr³p) / (r − 2m)",
      takeaway:"A comparison with the surface averages over all the layers in between. It can miss a strong local field. To bound the peak using clocks, we must compare every pair of radii.",
      detail:"The lapse ζ is the rate of a static clock relative to infinity. For every 0 &lt; r₁ &lt; r₂ ≤ R, the local cap is equivalent to ζ(r₁) / ζ(r₂) ≥ (r₁ / r₂)ᴳ. The logarithm of the lapse must be locally absolutely continuous. The dashed curve shows ln[ζ(R) / ζ(r)] divided by ln(R / r). Its value at the surface is the limiting local slope. At any positive radius the orange point is the average, while the green point is the local slope.",
      lean:"clock_cap_iff",appendix:7,page:2,eq:"4",label:"Fractional clock slope",kind:"clock"
    },
    {
      id:"jump",name:"A density step",title:"What crosses a phase boundary?",
      intro:"A sudden density change makes the slope of the tidal perturbation jump. Subtract the density term and the jump disappears. Move the density outside this one boundary while keeping the enclosed mass, pressure and inner slope fixed.",
      formula:"Y = J/H − (E + 3P)/(u + P) + 2 + 2g",
      takeaway:"The combination Y crosses a density step unchanged. A finite density at the surface needs the same correction before matching to vacuum.",
      detail:"In this local illustration u = m/r = 0.12, P = 4πr²p = 0.03, E = 4πr²ε and J = dH/d ln r. Across a step, J changes by [E]H/(u + P). This toy interface tests the algebra only. The proof first works with H and the transmitted amplitude A = J − [(E + 3P)/(u + P) − 2 − 2g]H. Both stay positive. Only then is it safe to divide by H. The raw equations are in "+link("Input","the stellar hypotheses")+".",
      lean:"no_node",appendix:1,page:2,eq:"5",label:"Equilibrium interface",kind:"jump"
    },
    {
      id:"control",name:"Permitted fields",title:"Which layer can use the full field?",
      intro:"Measure radius with ρ = rζ. This radius increases outward even where light can orbit. In the new coordinate, the same squared clock gradient <i>x</i> drives both the geometry and the tidal response.",
      formula:"x = [g/(1+g)]² ≤ z(h) = min{a, 1 − h}",
      takeaway:"At a given geometry h the reference uses the largest permitted x. First it uses the full cap. Farther out, that would require negative pressure, so the reference continues in vacuum.",
      detail:"Write f = 1 − 2m/r, h = 1/[f(1+g)²], a = [G/(1+G)]² and P = 4πr²p. The identity 1 − h − x = 2Ph gives the sloping ceiling. The field cap gives the horizontal ceiling. The reference starts at h₀ = 1 − 2a and changes from fluid to vacuum at hₛ = 1 − a. Follow the actual star from its center at h = 1. Its h can reverse direction. This is why the next step compares both solutions along the star’s own radius.",
      lean:"range",appendix:2,page:2,eq:"6–10",label:"Allowed squared clock gradient x",kind:"control"
    },
    {
      id:"shell",name:"Each layer’s sign",title:"Can two layers cancel each other?",
      intro:"Compare the tidal flux U to the reference flux B at the same local geometry. Each layer can add to the difference. Material farther out can damp a contribution, but it cannot reverse its sign. Move the radius to see how much of the final excess has already accumulated.",
      formula:"dΔ/dτ = −γΔ + S, &nbsp; γ &gt; 0, &nbsp; S ≥ 0",
      takeaway:"Every part of the cumulative curve rises or stays flat. This is a decomposition of the response of one star. If you remove a shell, the rest of the star changes too.",
      detail:"Here τ = ln(ρ/ρᴿ), U = (u + P)²Y/√f and Δ = B(h) − U. The positive weight K(τ) = exp[−∫<sub>τ</sub><sup>0</sup> γ(v) dv] gives (KΔ)′ = KS. In the proof S is the product of z − x = min{a − x, 2Ph} and a positive factor. The fraction shown is K(τ)Δ(τ)/Δ(0). It is computed by backward quadrature on the stellar profile. The matching factor in Eq. (14) is common to the entire star. A different cap changes the reference and the weights.",
      lean:"shell_identity",appendix:3,page:3,eq:"11–15",label:"Cumulative share of the tidal excess",kind:"shell"
    },
    {
      id:"match",name:"Matching to vacuum",title:"How does the outside reveal the inside?",
      intro:"Outside the star, one part of the tidal field grows with distance and the other decays. Their relative strength determines the deformability. Matching the field and its derivative at the surface translates an inequality for the flux into an inequality for the tide.",
      formula:"Λ = A (T − U) / (U − D), &nbsp; T &gt; 0 &gt; D, &nbsp; A &gt; 0",
      takeaway:"Increasing the flux decreases the response. The reference has the larger flux and the smaller tide. Its amplitude ratio stays fixed through vacuum, so the reference and the real star may have different surface radii.",
      detail:"In the formula T and D are the fluxes of the growing and decaying vacuum modes. A is their normalized amplitude factor. The derivative is −A(T − D)/(U − D)². For the chart, compactness is fixed and flux runs from the star’s value to the reference value transported to this geometry. The cap is 1.25. Intermediate fluxes illustrate the matching map. They need not be realized by physical stars. The standard "+link("hinderer","quadrupole expression")+" agrees exactly with this construction.",
      lean:"matches_iff",appendix:4,page:2,eq:"12",label:"Exterior response Λ₂ at fixed geometry",kind:"match"
    },
    {
      id:"sharp",name:"Sharpness",title:"Shrink the regular core",
      intro:"A regular star has zero slope at its center. The ideal reference instead has a nonzero constant slope in its fluid. Give it a small regular core and let that core shrink. The response approaches the boundary from above.",
      formula:"g(r) = r² / (δ + r²), &nbsp; R = 1, &nbsp; G = 1",
      takeaway:"Any proposed increase in the bound fails for a sufficiently small core. This limiting argument proves sharpness even though every regular star stays strictly above the curve.",
      detail:"This is the G = 1 Tolman IV family, distinct from the example in the simulator. The slider changes δ in the lapse law ζ ∝ (δ + r²)¹ᐟ². The other curves have δ = 1/3, 1/30 and 1/300. The regular center has vanishing g for every positive δ. For each fixed r &gt; 0, g tends to 1. The proof controls the residual influence of the core with a damping estimate on an annulus. For G ≤ 1 one can require subluminal sound speed. Members of this particular family develop unstable radial modes near the limit. Sharpness with radial stability imposed is open.",
      lean:"sharp",appendix:6,page:3,eq:"16",label:"Clock slope g for regular cores",kind:"sharp"
    },
    {
      id:"light",name:"Light orbits",title:"Where can light go in a circle?",
      intro:"An orbit is possible where the optical circumference 2πr/ζ stops changing with radius. At that point the fractional increase in clock rate matches the fractional increase in radius. The local slope is exactly one.",
      formula:"d ln(r/ζ) / d ln r = 1 − g",
      takeaway:"The tidal test is sufficient. There are models with two orbits for which the test says nothing. The two crossings in the simulation have calculated positions. The theorem alone does not give their radii or orbital stability.",
      detail:"At the exact threshold L<sub>*,2</sub>(1) = 2.40020944961962586… the strict bound forces g above 1 somewhere. The regular center has g = 0. Continuity gives a first crossing inside. If R &gt; 3M, then g at the surface is C/(1 − 2C) &lt; 1, forcing a second distinct interior crossing. At R = 3M the second crossing could coincide with the surface. The graph shows the derivative of the logarithm of optical circumference. A zero is a stationary point. The proof of the exact threshold is "+link("optical_value","checked separately")+".",
      lean:"optical_test",appendix:7,page:1,eq:"3",label:"Optical slope 1 − g",kind:"light"
    },
    {
      id:"binary",name:"A binary system",title:"One measurement, two stars",
      intro:"A gravitational wave constrains a weighted sum of the two tidal responses. Divide by the sum of the weights. At least one star responds no more than this average. That gives a lower limit on the stronger interior field.",
      formula:"Z = Λ̃ / (w₁ + w₂), &nbsp; Z ≤ L<sub>*,2</sub>(G) ⇒ max(g₁, g₂) &gt; G",
      takeaway:"The two stars can have different equations of state. This inference cannot identify which one has the stronger field. The controls illustrate possible inputs and do not estimate the probability of either star’s properties.",
      detail:"At a fixed measured tidal parameter Λ̃ the green line uses the mass ratio. The gray line discards it. Here q = M₂/M₁ ≤ 1 and w₁ + w₂ = 1 + (1 − q)²(3 + 130q + 3q²)/[13(1 + q)⁴]. The result assumes the fitted component tides represent the static responses of stars in the theorem’s class.<br><br>At G = 0.21, the test passes for 3,715 of 3,952 and 7,392 of 8,078 low-spin posterior samples in two analyses of GW170817. Those are fractions of draws under specified priors and waveform models. They are not independent events. Neither sample contains a draw passing the light-orbit test. See S11 for the prior comparison.",
      lean:"binaryCorollary",appendix:11,page:4,eq:"21",label:"Inferred lower limit on the larger peak",kind:"binary"
    }
  ];
  const numbers=(a,b,n,fn=x=>x)=>Array.from({length:n+1},(_,i)=>fn(a+(b-a)*i/n));
  const buttons=(id,options,value)=>`<div class="presets" role="group" aria-label="${id}">${options.map(([k,label])=>`<button data-mode="${k}" aria-pressed="${Number(k)===value}">${label}</button>`).join("")}</div>`;
  const control=(name,label,lo,hi,step,value)=>`<div class="scale"><div class="row"><label for="${name}">${label}</label><output id="${name}-value" for="${name}"></output></div><input id="${name}" type="range" min="${lo}" max="${hi}" step="${step}" value="${value}"><div class="scalelabel"><span>${lo}</span><span>${hi}</span></div></div>`;
  const legends=items=>items.map(([t,c,d])=>`<span><i style="border-color:${c};border-top-style:${d?"dashed":"solid"}"></i>${t}</span>`).join("");
  const tag=(label,value)=>`<div><dt>${label}</dt><dd>${value}</dd></div>`;
  const sample=(m,key)=>domain.map(r=>[r,Tides.at(m.rows,r)[key]]);
  function mount(el,part,ctx) {
    const {icon,range,model:m,paper,plot}=ctx;
    const i=max(0,pages.findIndex(p=>p.id===part)),p=pages[i],prev=pages[i-1],next=pages[i+1];
    const pad=i=>String(i+1).padStart(2,"0");
    const nav=pages.map((q,j)=>`<a href="#proof/${q.id}" ${q===p?'aria-current="step"':''}><span>${pad(j)}</span>${q.name}</a>`).join("");
    const more=next?`<a class="link" href="#proof/${next.id}">${next.name} ${icon("forward")}</a>`:`<a class="link" href="#review">Review the proof ${icon("forward")}</a>`;
    const back=prev?`<a class="link back" href="#proof/${prev.id}">${icon("forward")} ${prev.name}</a>`:`<a class="link back" href="#star">${icon("forward")} Star simulator</a>`;
    el.innerHTML=`<div class="reader"><aside class="contents"><div class="eyebrow"><span class="rule"></span>Proof guide</div><div class="chapters">${nav}</div>
      <label class="picker">Choose a step<select id="chapter">${pages.map((q,j)=>`<option value="${q.id}" ${j===i?"selected":""}>${pad(j)} · ${q.name}</option>`).join("")}</select></label>
      <a class="back-model" href="#star">${icon("orbit")} Model &nbsp; p<sub>c</sub> = ${fmt(m.pc,2)}</a></aside>
      <article class="lesson">
        <div class="row lesson-head"><span class="eyebrow">Step ${pad(i)} / ${pad(pages.length-1)}</span>${more}</div>
        <h1>${p.title}</h1>
        <p class="lead">${p.intro}</p>
        <div class="demo">
          <div class="row demo-title"><h3>${p.label}</h3><span class="plot-meta" id="demo-info"></span></div>
          <div class="demo-controls" id="demo-controls"></div>
          <div class="chart demo-plot" id="demo-plot" role="img"></div>
          <div class="demo-legend" id="demo-legend"></div>
          <dl class="demo-facts" id="demo-facts"></dl>
          <p class="take" id="demo-result" aria-live="polite"></p>
        </div>
        <div class="prose"><p>${p.takeaway}</p><div class="formula">${p.formula}</div>
        <details class="derivation"><summary>Inside the calculation</summary><p>${p.detail}</p></details></div>
        <div class="anchors"><a class="link" href="letter.html#eq-${p.eq.split("–")[0]}">${icon("paper")} Letter · Eq. ${p.eq}</a>${paper(p.appendix,"Appendix · S"+p.appendix,true)}<a class="link" href="#review/${p.lean}">${icon("code")} Inspect Lean proof</a></div>
        <div class="row lesson-pages">${back}${more}</div>
      </article></div>`;
    const find=s=>el.querySelector(s),zone=find("#demo-controls"),canvas=find("#demo-plot");
    find("#chapter").onchange=e=>{location.hash="#proof/"+e.target.value;};
    const pc=`p<sub>c</sub> = ${fmt(m.pc,2)}`;
    const base={xlim:[0,1],xticks:ticks,xlabel:"Radius   r / R",left:41,bottom:45};
    const read=id=>Number(find("#"+id).value);
    const value=(id,str)=>{find("#"+id+"-value").textContent=str;};
    let draw,mode=2;
    const show=(chart,legend,facts,take,info=pc)=>{
      if(chart)plot(canvas,{...base,...chart,alt:p.label+". "+take});
      find("#demo-legend").innerHTML=legends(legend);
      find("#demo-facts").innerHTML=facts.map(([l,v])=>tag(l,v)).join("");
      find("#demo-result").textContent=take;
      find("#demo-info").innerHTML=info;
    };
    const capControls=()=>buttons("Reference cap",[[1.25,"G = 1.25"],[1.5,"G = 1.50"],[2,"G = 2"]],mode);
    const radius=()=>control("inspect","Radius r / R",.01,1,.005,.75);
    if(p.id==="bound") {
      zone.innerHTML=control("cap","Gravity ceiling G",.125,2,.005,1)+buttons("Electric order",[[2,"ℓ = 2"],[3,"ℓ = 3"],[4,"ℓ = 4"]],mode);
      draw=()=>{
        const G=read("cap"),l=mode,lim=Tides.limit(l,G),tide=m.tides[l-2];
        value("cap",fmt(G,3));
        const values=numbers(-3,1,160,t=>[2**t,Tides.limit(l,2**t)]);
        const lo=Math.floor(log10(values.at(-1)[1])),hi=Math.ceil(log10(values[0][1]));
        const yts=[];for(let j=lo;j<=hi;j+=hi-lo>=6?2:1)yts.push(10**j);
        const rules=[{value:G,axis:"x",end:lim},{value:lim,end:G}];
        show({xlim:[.125,2],ylim:[10**lo,10**hi],logX:true,logY:true,left:58,right:18,
          xticks:[.125,.25,.5,1,2],yticks:yts,fmtY:x=>x>=1e6?x/1e6+"M":x>=1e3?x/1e3+"k":x,
          xlabel:"Ceiling on the peak slope G · log scale",vertical:true,
          lines:[{data:values,fill:true}],rules,points:[{x:G,y:lim},{x:m.peak,y:tide,color:navy,fill:navy}]},
          [["Sharp boundary",teal],["Chosen cap",rust,true],["Star at its actual peak",navy]],
          [["Order","ℓ = "+l],["Boundary L*",""+pretty(lim)],["Star’s Λ"+index(l),pretty(tide)]],
          (tide<=lim?"This tide rules out a peak at or below "+fmt(G,3)+".":"This tide alone does not rule out the chosen ceiling.")+" The shaded region and the boundary are excluded for regular stars.",pc+" · log axes");
      };
    } else if(p.id==="clock") {
      zone.innerHTML=radius();
      const loc=sample(m,"g");
      const avg=domain.map(r=>[r,r===0?0:r===1?m.surface:log(Tides.at(m.rows,r).lapse)/log(r)]);
      draw=()=>{
        const r=read("inspect"),v=Tides.at(m.rows,r),g=r===1?m.surface:log(v.lapse)/log(r);
        value("inspect",fmt(r,3));
        show({ylim:[0,1.3],yticks:[0,.25,.5,.75,1,1.25],
          lines:[{data:loc},{data:avg,color:rust,dash:"6 4"}],rules:[{axis:"x",value:r,color:slate}],
          points:[{x:r,y:g},{x:r,y:v.g,color:teal}]},
          [["Local slope g",teal],["Average to the surface",rust,true]],
          [["Clock rate ζ / ζᴿ",fmt(v.lapse)],["Local slope",fmt(v.g)],["Average slope",fmt(g)]],
          "At this layer a clock advances "+fmt(100*v.lapse,1)+"% as fast as a surface clock. The largest local slope anywhere is "+fmt(m.peak)+".");
      };
    } else if(p.id==="jump") {
      zone.innerHTML=control("drop","Density drop as a fraction of inner density",0,.95,.01,.75);
      draw=()=>{
        const d=read("drop"),e=.36*(1-d),g=.15/.76,Q=(e+.09)/.15,y=2-.36*d/.15;
        const Y=2-3+2+2*g;
        value("drop",fmt(d*100,0)+"%");
        show({xlim:[0,1],ylim:[-.5,2.25],xticks:[.16,.5,.84],fmtX:x=>x===.5?"Step":x<.5?"Inside":"Outside",
          yticks:[-.5,0,.5,1,1.5,2],xlabel:"Local illustration across one interface",
          lines:[{data:[[0,2],[.5,2],[.5,y],[1,y]],color:rust},{data:[[0,Y],[1,Y]],color:teal,dash:"6 3"}],
          points:[{x:.5,y:2},{x:.5,y},{x:.5,y:Y,color:teal}]},
          [["Raw slope J/H",rust],["Transmitted slope Y",teal,true]],
          [["Outer J/H",fmt(y)],["Outer density term",fmt(Q)],["Both sides · Y",fmt(y-Q+2+2*g)]],
          "Both the raw slope and the subtracted term fall by "+fmt(.36*d/.15)+". Their difference stays fixed.","Illustrative interface");
      };
    } else if(p.id==="control") {
      mode=1.25;zone.innerHTML=radius()+capControls();
      const rows=domain.map(r=>Tides.at(m.rows,r)),data=rows.map(v=>[v.h,v.control]);
      draw=()=>{
        const r=read("inspect"),v=Tides.at(m.rows,r),a=(mode/(1+mode))**2,z=min(a,1-v.h);
        value("inspect",fmt(r,3));
        show({xlim:[0,1],xlabel:"Radial metric coefficient h",ylim:[0,.5],yticks:[0,.1,.2,.3,.4,.5],
          lines:[{data:[[1-2*a,a],[1-a,a],[1,0]],color:rust,fill:true,dash:"5 3"},{data}],
          points:[{x:v.h,y:v.control,color:teal},{x:v.h,y:z}],
          rules:[{value:v.h,axis:"x",start:v.control,end:z,color:slate}]},
          [["Actual profile",teal],["Ceiling z(h)",rust,true]],
          [["Metric h",fmt(v.h)],["Gradient x",fmt(v.control)],["Allowed z",fmt(z)]],
          "At this layer, "+(a<1-v.h?"the gravity cap":"nonnegative pressure")+" sets the tighter limit. The unused allowance is "+fmt(max(0,z-v.control),5)+".");
      };
    } else if(p.id==="shell") {
      mode=1.25;zone.innerHTML=radius()+capControls();
      let last,result;
      draw=()=>{
        if(last!==mode){last=mode;result=Tides.shells(m,mode);}
        const r=read("inspect"),share=Tides.at(result.data,r).share;
        value("inspect",fmt(r,3));
        show({ylim:[0,100],yticks:[0,25,50,75,100],fmtY:v=>v+"%",left:48,
          lines:[{data:domain.map(t=>[t,100*Tides.at(result.data,t).share]),fill:true}],
          points:[{x:r,y:share*100}],rules:[{axis:"x",value:r,end:share*100}]},
          [["Share accumulated inside the selected radius",teal]],
          [["Interior share",fmt(100*share,1)+"%"],["Exterior share",fmt(100*(1-share),1)+"%"],["Total Λ₂ − L*",fmt(m.tide-result.bound)]],
          "The layers inside "+fmt(r,3)+" R account for "+fmt(100*share,1)+"% of the excess above this particular reference.");
      };
    } else if(p.id==="match") {
      zone.innerHTML=control("mix","Move from the star to the reference",0,1,.01,.5);
      const h=m.rows.at(-1),U=h.U,B=Tides.shells(m,1.25).data.at(-1).B;
      const toTide=u=>Tides.match(2,m.C,h.Y*u/U-2-2*m.surface);
      const values=numbers(U,B,130,u=>[u,toTide(u)]);
      draw=()=>{
        const t=read("mix"),u=U+(B-U)*t,tide=toTide(u);
        value("mix",fmt(100*t,0)+"%");
        show({xlim:[U,B],ylim:[0,1.1*m.tide],left:42,right:28,
          xticks:numbers(U,B,canvas.clientWidth<440?2:4),fmtX:x=>fmt(x,3),
          yticks:numbers(0,m.tide,4),fmtY:x=>fmt(x,2),xlabel:"Surface flux U",lines:[{data:values}],
          points:[{x:u,y:tide}],rules:[{value:u,axis:"x",end:tide}]},
          [["Matching function",teal],["Selected flux",rust,true]],
          [["Star’s Λ₂",fmt(m.tide)],["At this flux",fmt(tide)],["Reference L*",fmt(toTide(B))]],
          "Moving right raises the flux while the surface compactness stays at "+fmt(m.C)+". The smaller tide belongs to the reference.");
      };
    } else if(p.id==="sharp") {
      zone.innerHTML=control("depth","Shrink the core · powers of ten",0,5,.05,1);
      const curve=d=>domain.map(r=>[r,r*r/(d+r*r)]);
      draw=()=>{
        const depth=read("depth"),delta=(10**(-depth))/3,v=Tides.tolman(delta);
        value("depth","δ = "+delta.toPrecision(3));
        show({ylim:[0,1.08],yticks:[0,.25,.5,.75,1],lines:[...[1/3,1/30,1/300].map(d=>({data:curve(d),color:"#91a6b0",width:1.55})),{data:curve(delta)}],
          rules:[{value:1}],points:[{x:1,y:v.g,color:teal}]},
          [["Chosen regular core",teal],["Other cores",slate],["Limiting slope",rust,true]],
          [["Peak slope",fmt(v.g,6)],["Model Λ₂",fmt(v.tide,6)],["Limit",fmt(Tides.opticalLimit,6)]],
          "The response is "+fmt(v.tide-Tides.opticalLimit,6)+" above the limiting value. The field still vanishes at the exact center.","Tolman IV · G = 1");
      };
    } else if(p.id==="light") {
      zone.innerHTML=control("pressure2","Central pressure",.3,2.4,.01,m.pc);
      draw=()=>{
        const v=read("pressure2"),z=v===m.pc?m:Tides.star(v);
        value("pressure2",fmt(v,2));
        show({ylim:[-.30,1.04],yticks:[-.25,0,.25,.5,.75,1],
          lines:[{data:domain.map(r=>[r,1-Tides.at(z.rows,r).g])}],bands:[{lo:0,hi:1,top:0,fill:"#f1dfca88"}],
          rules:[{value:0}],points:z.rings.map(r=>({x:r,y:0}))},
          [["Optical slope",teal],["Circular orbit condition",rust,true]],
          [["Tidal response Λ₂",fmt(z.tide)],["Peak g",fmt(z.peak)],["Computed zeros",String(z.rings.length)]],
          z.tide<=Tides.opticalLimit?"The small tide and M/R < ⅓ guarantee at least two interior orbits.":z.rings.length?"The curve crosses zero twice. This time the tide is too large to force even one crossing.":"No crossing appears in this model. A large tide alone cannot exclude an orbit.",
          `<a class="link" href="#star/${round(100*v)}">Open this star ${icon("forward")}</a>`);
      };
    } else if(p.id==="binary") {
      zone.innerHTML=control("ratio","Mass ratio q",.3,1,.01,.8)+control("combined","Binary tide Λ̃",10,1500,5,300);
      draw=()=>{
        const q=read("ratio"),v=read("combined"),z=Tides.binary(q,v),floor=Tides.invert(2,v);
        value("ratio",fmt(q,2));value("combined",fmt(v,0));
        const top=Tides.binary(.3,v).bound,lo=floor-.12*(top-floor),hi=top+.09*(top-floor);
        show({xlim:[.3,1],ylim:[lo,hi],xticks:[.3,.4,.5,.6,.7,.8,.9,1],xlabel:"Mass ratio q",
          yticks:numbers(floor,top,4),fmtY:y=>fmt(y,3),left:48,lines:[{data:numbers(.3,1,96,k=>[k,Tides.binary(k,v).bound])}],
          rules:[{value:floor,color:slate},{value:q,axis:"x",start:lo,end:z.bound}],points:[{x:q,y:z.bound}]},
          [["Using the mass ratio",teal],["Using Λ̃ alone",slate,true]],
          [["Sum of weights",fmt(z.w1+z.w2)],["Average tide Z",fmt(z.average,2)],["Peak exceeds",fmt(Math.floor(z.bound*1e4)/1e4)]],
          "At least one star must have a peak above "+fmt(Math.floor(z.bound*1e4)/1e4)+". Without the mass ratio, the corresponding figure is "+fmt(Math.floor(floor*1e4)/1e4)+".","Illustrative binary");
      };
    }
    const refresh=()=>{
      zone.querySelectorAll("input").forEach(range);
      draw();
    };
    zone.oninput=refresh;
    zone.querySelectorAll("[data-mode]").forEach(b=>b.onclick=()=>{
      mode=+b.dataset.mode;
      zone.querySelectorAll("[data-mode]").forEach(d=>d.setAttribute("aria-pressed",b===d));
      refresh();
    });
    refresh();
    return {redraw:draw};
  }
  host.Proof=Object.freeze({mount,pages});
})(globalThis);
