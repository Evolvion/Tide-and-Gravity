/* Scientific diagrams with no external images or network dependencies.
 * The radial coordinate throughout is the areal radius divided by R. */
(function(host) {
  "use strict";
  const {sin,cos,PI,round,max,min,hypot}=Math;
  const clamp=(v,l=0,h=1)=>max(l,min(h,v));
  const two=x=>Number(x.toFixed(2));
  function line(x1,y1,x2,y2,stroke,attrs="") {
    return `<line x1="${two(x1)}" y1="${two(y1)}" x2="${two(x2)}" y2="${two(y2)}" stroke="${stroke}" ${attrs}/>`;
  }
  function text(x,y,value,anchor="middle",attrs="") {
    return `<text x="${two(x)}" y="${two(y)}" text-anchor="${anchor}" ${attrs}>${value}</text>`;
  }
  function circle(x,y,r,fill,attrs="") {
    return `<circle cx="${two(x)}" cy="${two(y)}" r="${r}" fill="${fill}" ${attrs}/>`;
  }
  function path(rows,x,y) {
    return rows.map(([u,v],i)=>(i?"L":"M")+two(x(u))+" "+two(y(v))).join("");
  }

  // Draw only from method-owned labels and numbers. User-entered strings
  // are excluded from SVG and the chart receives an accessible description.
  function plot(node,opt) {
    const w=node.clientWidth,h=node.clientHeight;
    if (w<10 || h<10) return null;
    const narrow=w<392, left=opt.left??(narrow?29:34), right=opt.right??12;
    const a=left, b=w-right, t=opt.top||14, d=h-(opt.bottom||41);
    const fx=opt.logX?Math.log:v=>v,fy=opt.logY?Math.log:v=>v;
    const [xa,xb]=opt.xlim.map(fx),[ya,yb]=opt.ylim.map(fy);
    const x=v=>a+(b-a)*(fx(v)-xa)/(xb-xa),y=v=>d-(d-t)*(fy(v)-ya)/(yb-ya);
    const inverse=px=>{
      const v=xa+clamp((px-a)/(b-a))*(xb-xa);
      return opt.logX?Math.exp(v):v;
    };
    const id="plot-"+node.id;
    let s=`<svg viewBox="0 0 ${w} ${h}" aria-hidden="true">
      <defs><clipPath id="${id}-clip"><rect x="${a}" y="${t-1}" width="${b-a}" height="${d-t+1}"/></clipPath>
        <linearGradient id="${id}-wash" x1="0" x2="0" y1="0" y2="1">
          <stop stop-color="#4faaa1" stop-opacity=".27"/><stop offset="1" stop-color="#4faaa1" stop-opacity=".035"/>
        </linearGradient></defs>`;
    for(const v of opt.yticks) {
      s+=line(a,y(v),b,y(v),v===opt.ylim[0]?"#acbbb4":"#d8dfd8");
      s+=text(a-9,y(v)+4,opt.fmtY?opt.fmtY(v):v,"end");
    }
    for(const v of opt.xticks) {
      if(opt.vertical) s+=line(x(v),t,x(v),d,"#e1e6e1");
      s+=line(x(v),d,x(v),d+4,"#9dacaa");
      s+=text(x(v),d+18,opt.fmtX?opt.fmtX(v):v);
    }
    if(opt.xlabel) s+=text((a+b)/2,h-2,opt.xlabel,"middle",'class="axis-name"');
    if(opt.ylabel) s+=text(a-4,t-8,opt.ylabel,"start",'class="axis-name"');
    s+=`<g clip-path="url(#${id}-clip)">`;
    if(opt.bands) for(const band of opt.bands) {
      const px=x(band.lo),py=y(band.top??opt.ylim[1]);
      s+=`<rect x="${px}" y="${py}" width="${x(band.hi)-px}" height="${y(band.bottom??opt.ylim[0])-py}" fill="${band.fill}"/>`;
    }
    for(const q of opt.lines) {
      if(!q.fill) continue;
      const base=y(q.base??opt.ylim[0]);
      s+=`<path d="${path(q.data,x,y)}L${x(q.data.at(-1)[0])} ${base}L${x(q.data[0][0])} ${base}Z" fill="${q.fill===true?'url(#'+id+'-wash)':q.fill}"/>`;
    }
    for(const mark of opt.rules||[]) {
      const v=mark.value,attrs=`stroke-width="${mark.width||1.35}" stroke-dasharray="${mark.dash||'5 4'}"`;
      s+=mark.axis==="x"?line(x(v),y(mark.start??opt.ylim[0]),x(v),y(mark.end??opt.ylim[1]),mark.color||'#ba542b',attrs):
        line(x(mark.start??opt.xlim[0]),y(v),x(mark.end??opt.xlim[1]),y(v),mark.color||'#ba542b',attrs);
    }
    for(const q of opt.lines) {
      s+=`<path d="${path(q.data,x,y)}" fill="none" stroke="${q.color||'#096b62'}" stroke-width="${q.width||2.45}" stroke-linejoin="round" stroke-linecap="round" stroke-dasharray="${q.dash||'none'}"/>`;
    }
    s+="</g>";
    for(const q of opt.points||[]) {
      s+=circle(x(q.x),y(q.y),q.size||4.15,q.fill||"#f9f8f4",`stroke="${q.color||'#ad4622'}" stroke-width="2"`);
    }
    for(const q of opt.labels||[]) {
      s+=text(x(q.x)+(q.dx||0),y(q.y)+(q.dy||0),q.text,q.anchor||"middle",`style="fill:${q.color||'#356057'};font-weight:550;font-size:${narrow?11:12}px"`);
    }
    s+=`<g class="cursor" visibility="hidden"></g></svg>`;
    node.innerHTML=s;
    if(opt.alt) node.setAttribute("aria-label",opt.alt);
    const cursor=node.querySelector(".cursor");
    return {x,y,inverse,draw(v,f) {
      if(v==null) {cursor.setAttribute("visibility","hidden");return;}
      const px=x(v),py=y(f);
      cursor.setAttribute("visibility","visible");
      cursor.innerHTML=line(px,t,px,d,"#2d4d50",'stroke-dasharray="3 3"')+
        circle(px,py,4.7,"#104943",'stroke="#fff" stroke-width="1.5"');
    }};
  }

  // Grain and the diffuse halo are decorative. Only the one-dimensional
  // color gradient, surface, orbit positions and ruler encode measurements.
  let grain,background;
  function seedRandom(seed) {
    return ()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296;};
  }
  function stellarTexture() {
    if(grain)return grain;
    const n=710,rand=seedRandom(51642),pixels=new Float32Array(n*n);
    for(const width of [5,11,21,49,86,163,336,582]) {
      const field=Float32Array.from({length:(width+1)**2},()=>rand()-.5);
      const mix=(l,r,t)=>l+(r-l)*t*t*(3-2*t);
      const weight=width<10?9:width<40?5:width<100?4:8;
      for(let j=0;j<n;j++){
        const py=j*width/n,y0=Math.floor(py),dy=py-y0;
        for(let i=0;i<n;i++){
          const px=i*width/n,x0=Math.floor(px),dx=px-x0;
          const a=y0*(width+1)+x0, b=a+width+1;
          pixels[j*n+i]+=weight*mix(mix(field[a],field[a+1],dx),mix(field[b],field[b+1],dx),dy);
        }
      }
    }
    const c=document.createElement("canvas");c.width=n;c.height=n;
    const ctx=c.getContext("2d"),im=ctx.createImageData(n,n);
    for(let i=0;i<n*n;i++){
      const v=128+pixels[i]+36*(rand()-.5);
      im.data.set([v,v,v,255],i*4);
    }
    ctx.putImageData(im,0,0);
    grain=c;
    return c;
  }
  function backgroundLayer(w,h,r,scale) {
    const key=[w,h,r,scale].join("-");
    if(background?.key===key)return background.canvas;
    const canvas=document.createElement("canvas");
    canvas.width=round(w*scale);canvas.height=round(h*scale);
    const c=canvas.getContext("2d"),rand=seedRandom(42);
    c.scale(scale,scale);c.translate(w/2,h/2);
    const glow=c.createRadialGradient(0,0,0,0,0,r*2.15);
    for(const [x,col] of [[0,"#65c5bc"],[.452,"#296375"],[.47,"#255361"],[.51,"#204855"],[.62,"#1b3d49"],[.89,"#112d38"],[1,"#112d38"]])glow.addColorStop(x,col);
    c.fillStyle=glow;c.fillRect(-w/2,-h/2,w,h);
    for(let i=0;i<w*h/460;i++) {
      const x=rand()*w-w/2,y=rand()*h-h/2,sz=.15+.82*(rand()**3),opacity=.1+.47*rand();
      c.fillStyle=`rgba(204,225,249,${opacity})`;
      c.beginPath();c.arc(x,y,sz,0,2*PI);c.fill();
    }
    for(let j=0;j<120;j++) {
      const a=j*PI/60,s=j%5===0?8:3;
      c.beginPath();c.moveTo((r+5)*cos(a),(r+5)*sin(a));
      c.lineTo((r+s+5)*cos(a),(r+s+5)*sin(a));
      c.strokeStyle=j%5===0?"#a8c9e377":"#a8c9e338";c.lineWidth=.85;c.stroke();
    }
    background={key,canvas};return canvas;
  }

  const colors=[[255,243,203],[251,177,106],[129,189,164],[57,143,153],[29,96,118]];
  function colorAt(t) {
    const i=min(3,Math.floor(t*4));
    return "rgb("+colors[i].map((v,j)=>round(v+(colors[i+1][j]-v)*(t*4-i))).join(",")+")";
  }

  function drawStar(m,layer) {
    const root=document.getElementById("slice");
    const w=root.clientWidth,h=root.clientHeight;
    if(w<1 || h<1)return null;
    const small=w<445,compact=w<550, s=min(2,max(1.3,devicePixelRatio||1));
    const r=round(min(w*(w<365?.31:small?.33:.338),h*(h<400?.335:.37)));
    const cv=document.getElementById("star-field"),c=cv.getContext("2d");
    cv.width=round(w*s);cv.height=round(h*s);
    c.drawImage(backgroundLayer(w,h,r,s),0,0);c.scale(s,s);c.translate(w/2,h/2);
    const grad=c.createRadialGradient(0,0,0,0,0,r);
    const l0=m.rows[0].lapse;
    for(let j=0;j<=180;j++){
      const u=j/180,v=Tides.at(m.rows,u);
      const t=layer==="lapse"?(v.lapse-l0)/(1-l0):1-v.p/m.pc;
      grad.addColorStop(u,colorAt(clamp(t)));
    }
    c.beginPath();c.arc(0,0,r,0,2*PI);c.fillStyle=grad;c.fill();
    c.save();c.clip();c.globalCompositeOperation="overlay";
    c.globalAlpha=.68;c.drawImage(stellarTexture(),-r,-r,r*2,r*2);c.restore();
    // Contours at equal increments of the normalized field.
    let prev=0;
    for(let j=1;j<=820;j++){
      const v=Tides.at(m.rows,j/820);
      const t=layer==="lapse"?(v.lapse-l0)/(1-l0):1-v.p/m.pc;
      if(Math.floor(t*16)>prev) {
        prev=Math.floor(t*16);
        c.beginPath();c.arc(0,0,r*j/820,0,2*PI);
        c.lineWidth=.62;c.strokeStyle=prev%4===0?"#e1faff4a":"#e1faff20";c.stroke();
      }
    }
    c.save();
    c.strokeStyle="#cce7e7";c.shadowBlur=6*s;c.shadowColor="#79b6bf";
    c.lineWidth=1.15;c.beginPath();c.arc(0,0,r,0,2*PI);c.stroke();c.restore();

    const cx=w/2,cy=h/2,txt=small?11:13,big=small?14:17;
    const svg=document.getElementById("orbits");
    svg.setAttribute("viewBox",`0 0 ${w} ${h}`);
    let output=`<defs><radialGradient id="glint"><stop stop-color="#fff" offset="0"/><stop stop-color="#ffe4a0" stop-opacity=".82" offset=".17"/><stop stop-color="#ffbb5b" stop-opacity="0" offset="1"/></radialGradient></defs>`;
    const n=m.rings.length;
    const label=(index,f,name,value)=>{
      const right=index===1;
      const sign=right?1:-1,ang=(small?.36:.29)*PI;
      const tx=cx+sign*cos(ang)*r*f,ty=cy+sign*sin(ang)*r*f;
      const start=right?w-(small?14:26):(small?14:26);
      const anchor=right?"end":"start";
      const yy=cy+sign*(small?.253:.247)*h;
      const labelW=small?66:88;
      const mid=start-sign*labelW;
      const color=n?"#ffdc90":"#cae8ff";
      const box=small?4:6;
      const ly=yy+(right?-21:24);
      output+=`<polyline points="${start},${ly} ${mid},${ly} ${tx},${ty}" fill="none" stroke="${color}" stroke-width="1" opacity=".8"/>`;
      output+=circle(tx,ty,2.4,color);
      output+=text(start,yy-box,name,anchor,`fill="#d8e6f4" font-size="${txt}"`);
      output+=text(start,yy+big-1,value,anchor,`fill="#ffffff" font-size="${big}" font-weight="550"`);
    };
    const maxOmega=n?Math.max(...m.rings.map(r=>Tides.at(m.rows,r).lapse/r)):1;
    m.rings.forEach((v,i)=>{
      const radius=r*v;
      const omega=Tides.at(m.rows,v).lapse/v;
      output+=circle(cx,cy,two(radius),"none",'stroke="#ffcd75" stroke-width="4" opacity=".11"');
      output+=circle(cx,cy,two(radius),"none",'stroke="#ffda88" stroke-width="1.3"');
      const period=(14*maxOmega/omega).toFixed(5);
      const phase=i?138:-35;
      output+=`<g class="moving" style="--period:${period}s"><g transform="rotate(${phase} ${cx} ${cy})">`;
      for(let j=1;j<=28;j++){
        const u=j/28,a=-u*.49,b=a+.019;
        output+=line(cx+radius*cos(a),cy+radius*sin(a),cx+radius*cos(b),cy+radius*sin(b),"#fff0bb",`stroke-width="${2.8-u*1.6}" opacity="${1-u}"`);
      }
      output+=circle(cx+radius,cy,small?8:12,"url(#glint)")+
        circle(cx+radius,cy,small?2.45:3.1,"#fffcdd")+"</g></g>";
    });
    if(n===2){
      label(0,m.rings[0],"Inner orbit",m.rings[0].toFixed(4)+" R");
      label(1,m.rings[1],"Outer orbit",m.rings[1].toFixed(4)+" R");
    } else {
      label(0,m.peakAt,"Peak slope",m.peakAt.toFixed(4)+" R");
      label(1,1,"Surface","1.0000 R");
    }
    svg.innerHTML=output+'<g id="shell-cursor"></g>';
    document.getElementById("color-label").textContent=layer==="lapse"?"Clock rate / surface rate":"Pressure / central pressure";
    document.getElementById("color-lo").textContent=layer==="lapse"?l0.toFixed(3):"1.0";
    document.getElementById("color-hi").textContent=layer==="lapse"?"1.0":"0.0";
    document.getElementById("star-alt").textContent=`Cross section colored by ${layer==="lapse"?"clock rate":"pressure"}. ${n? "Two light orbits at "+m.rings.map(v=>v.toFixed(4)).join(" and ")+" stellar radii.":"No circular light orbits in this solution."}`;
    const probe=svg.querySelector("#shell-cursor");
    return {cx,cy,r,draw(frac,theta=-.22){
      const read=document.getElementById("cross-read");
      if(frac==null) {
        probe.innerHTML="";
        read.innerHTML=n?'<span style="color:#ffda8a">○</span> Light orbits<br>'+ (compact?"":"Areal radius · ")+ "R = 1":"No light orbits<br>Peak g &lt; 1";
        return;
      }
      const xx=cx+frac*r*cos(theta),yy=cy+frac*r*sin(theta);
      probe.innerHTML=circle(cx,cy,frac*r,"none",'stroke="#fff" stroke-dasharray="3 4" opacity=".72"')+
        line(cx,cy,xx,yy,"#ffffffad")+circle(xx,yy,4,"#f8fffc",'stroke="#10415b" stroke-width="1.5"');
      const row=Tides.at(m.rows,frac),val=layer==="lapse"?row.lapse:row.p/m.pc;
      read.innerHTML=`r/R ${frac.toFixed(3)} · g ${row.g.toFixed(3)}<br>${layer==="lapse"?"Clock rate":"Pressure"} ${val.toFixed(3)}`;
    }};
  }
  host.Diagrams=Object.freeze({plot,drawStar,clamp});
})(globalThis);
