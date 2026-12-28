/* Floating-point illustration of S1, S4, S5, S7 and S8. No fitted stellar data.
 * The public functions also run under Node so the same solver can be checked
 * against the separate Python and interval results without a browser. */
(function (host) {
  "use strict";
  const {sqrt, log, exp, log1p, min, max, abs} = Math;
  const switchP = (1 - 1e-4) / (80 - 1.01);
  const orders = [2, 3, 4];
  const opticalLimit = (function () {
    const e = 6.5 - 3 * sqrt(1.5), d = (27 * log(3) - 28) / 16;
    return 3 * e / (5 * (1 - d * e));
  })();

  // F and z F' from the positive Gauss series in S8.
  function gauss(a, b, c, z) {
    let v = 1, f = 1, d = 0;
    for (let j = 0; j < 1400; j++) {
      v *= z * (a + j) * (b + j) / ((1 + j) * (c + j));
      f += v;
      d += (j + 1) * v;
      if ((j + 1) * v <= 5e-17 * f) return [f, d];
    }
    throw new Error("Gauss series did not converge");
  }

  // y denotes J_out / H. The two exterior powers have unit leading coefficient.
  function match(l, C, y) {
    const z = 2 * C, g = C / (1 - z);
    let term = 1, fg = 1, dg = 0, odd = 1;
    for (let j = 0; j < l-2; j++) {
      term *= z * (2-l+j) * (-l+j) / ((j+1) * (-2*l+j));
      fg += term;
      dg += (j+1) * term;
    }
    for (let i = 1; i < 2*l; i += 2) odd *= i;
    const [fd, dd] = gauss(l+3, l+1, 2*l+2, z);
    const denominator = (y + l + 1 - 2*g) * fd + dd;
    return (fg * (l + 2*g - y) - dg) / (odd * C ** (2*l+1) * denominator);
  }

  function innerSlope(l, G, w) {
    const A = 1 + 2*G - G*G, alpha = 2*A/(1+G), L = (l-1)*(l+2);
    const n = (1+G + sqrt((1+G)**2 + 4*L*A))/2, r = n/alpha, s = (1+G)/alpha;
    const [f, d] = gauss(r, r+1.5-s, 1+2*r-s, w);
    return n + alpha*d/f;
  }

  function limit(l, G) {
    if (!orders.includes(l) || !(G > 0 && G <= 2)) throw new RangeError("Choose 0 < G ≤ 2 and ℓ = 2, 3 or 4");
    const C = G/(1+2*G);
    return match(l, C, innerSlope(l, G, G*C)-2-2*G);
  }
  function invert(l, tide) {
    if (!(tide > 0 && Number.isFinite(tide))) throw new RangeError("The tide must be positive and finite");
    let a = 0, b = 2;
    if (tide <= limit(l, 2)) return 2;
    for (let j = 0; j < 54; j++) {
      const m = (a+b)/2;
      if (limit(l,m) > tide) a=m;
      else b=m;
    }
    return a;
  }

  // Integrated enthalpy makes ζ(r)/ζ(R) exact given p(r) for this barotrope.
  function lapse(p) {
    return exp(-log1p(81*min(p,switchP)/1e-4)/81 -
      log1p(2.01*max(0,p-switchP)/(1+2.01*switchP))/2.01);
  }

  function rates(x, s, core) {
    const u=s[0], p=s[1], k=core ? 1.01 : 80, e=(core?1:1e-4)+k*p;
    const r2=exp(2*x), E=e*r2, P=p*r2, f=1-2*u, g=(u+P)/f;
    const a=(1+P-E)/f, b=(5*E+9*P+k*(E+P))/f-4*g*g;
    const slope = l => -(s[l]**2) - a*s[l] - b + l*(l+1)/f;
    return [E-u, -(e+p)*g, slope(2), slope(3), slope(4)];
  }
  function rk4(x,s,d,core) {
    const move = (v,h) => s.map((t,i) => t+h*v[i]);
    const a=rates(x,s,core), b=rates(x+d/2,move(a,d/2),core);
    const c=rates(x+d/2,move(b,d/2),core), e=rates(x+d,move(c,d),core);
    return s.map((z,i) => z+(d/6)*(a[i]+2*b[i]+2*c[i]+e[i]));
  }
  function point(x,s,core) {
    const r=exp(x), u=s[0], p=s[1], f=1-2*u, P=p*r*r;
    const e=core ? 1+1.01*p : 1e-4+80*p, E=e*r*r;
    const g=(u+P)/f, h=1/(f*(1+g)**2), control=(g/(1+g))**2;
    const Y=s[2]+2+2*g-(E+3*P)/(u+P);
    return {r,u,p,e,g,h,control,Y,U:(u+P)**2*Y/sqrt(f),lapse:lapse(p),
      dg:((1+g)*E+(2-g)*P-(1+2*g)*u)/f};
  }

  function bisect(x,s,step,core,test) {
    let left=0, right=step;
    const sign=test(x,s) > 0;
    for (let j=0;j<46;j++) {
      const mid=(left+right)*0.5;
      if ((test(x+mid,rk4(x,s,mid,core)) > 0) === sign) left=mid;
      else right=mid;
    }
    const width=(left+right)*0.5;
    return [width,rk4(x,s,width,core)];
  }

  // Direct integration in log radius. Split exactly at the slope change and
  // surface. Solve the orbit and stationary-point equations on each step.
  function star(pc, refinement=1) {
    if (!(pc >= .3 && pc <= 2.4 && refinement >= 1)) throw new RangeError("Outside the illustrated pressure range");
    const ec=1+1.01*pc, r0=1e-6;
    let x=log(r0), s=[ec*r0**2/3,pc-(ec+pc)*(ec/3+pc)*r0**2/2,2,3,4];
    const rows=[{r:0,u:0,p:pc,e:ec,g:0,h:1,control:0,Y:1,U:0,lapse:lapse(pc),dg:0}];
    const rings=[];
    let peak=rows[0], junction=0;
    for (const core of [true,false]) {
      const boundary = core ? switchP : 0;
      let a=point(x,s,core);
      if (core) rows.push(a);
      while (s[1] > boundary) {
        if (x > 2 || !Number.isFinite(s[1])) throw new Error("No free surface");
        // Resolve arbitrary probe positions as well as mesh nodes near the interface.
        const step = (core && x < -1.6 ? .0025 : .00032)/refinement;
        let d=step, b=rk4(x,s,d,core);
        if (b[1] <= boundary) {
          [d,b]=bisect(x,s,d,core,(_,v) => v[1]-boundary);
          b[1]=boundary;
        }
        const t=point(x+d,b,core);
        if (a.dg>0 && t.dg<=0) {
          const [dx,w] = bisect(x,s,d,core,(u,v)=>point(u,v,core).dg);
          const z=point(x+dx,w,core);
          if (z.g>peak.g) peak=z;
          // Split around the maximum, so two very close roots are resolved.
          if (z.g>1 && a.g<1 && t.g<1) {
            for (const [xx,ss,dd] of [[x,s,dx],[x+dx,w,d-dx]]) {
              const [root]=bisect(xx,ss,dd,core,(u,v)=>3*v[0]+exp(2*u)*v[1]-1);
              rings.push(exp(xx+root));
            }
          }
        }
        if (t.g>peak.g) peak=t;
        if ((a.g-1)*(t.g-1)<0) {
          const [dr]=bisect(x,s,d,core,(u,v)=>3*v[0]+exp(2*u)*v[1]-1);
          rings.push(exp(x+dr));
        } else if (t.g===1) rings.push(t.r);
        x+=d; s=b; a=t;
        rows.push(t);
      }
      if (core) junction=exp(x);
    }
    const end=rows.at(-1), R=end.r, C=end.u, reset=R*R*1e-4/C;
    const tides=orders.map(l=>match(l,C,s[l]-reset));
    if (!(end.p===0 && C>0 && C<.5 && tides.every(v=>v>0 && Number.isFinite(v)))) {
      throw new Error("Invalid surface state");
    }
    const peakAt=peak.r/R;
    for (const a of rows) {
      a.r/=R;
      a.optical=a.r/a.lapse;
    }
    return {pc,C,R,M:C*R,rows,rings:rings.map(r=>r/R),join:junction/R,
      peak:peak.g,peakAt,
      surface:end.g,tides,tide:tides[0],floor:invert(2,tides[0]),jump:reset,y:s[2]-reset};
  }

  function at(rows,r) {
    if (r<=0) return rows[0];
    if (r>=1) return rows.at(-1);
    let a=0,b=rows.length-1;
    while(b-a>1) {
      const m=(a+b)>>1;
      if (rows[m].r <= r) a=m;
      else b=m;
    }
    const l=rows[a], h=rows[b], t=(r-l.r)/(h.r-l.r);
    const out={};
    for (const k in l) out[k]=l[k]+(h[k]-l[k])*t;
    return out;
  }

  function binary(q,tilde) {
    const w1=16*(1+12*q)/(13*(1+q)**5), w2=16*(12+q)*q**4/(13*(1+q)**5);
    const average=tilde/(w1+w2);
    return {w1,w2,average,bound:invert(2,average)};
  }

  // Unit-cap Tolman IV family in S5. V=U/x remains regular at the center.
  function tolman(delta) {
    if (!(delta>0)) throw new RangeError("A regular core requires δ > 0");
    const rate=(t,V)=>{
      const r2=exp(2*t), g=r2/(delta+r2);
      const f=(1-r2/(delta+3))*(delta+r2)/(delta+2*r2);
      const h=1/(f*(1+g)**2);
      return (1+g)*(4/sqrt(h)+V-h**1.5*V**2)-4*(1-g)*V/(1+g);
    };
    let V=1;
    const n=4500,d=18/n;
    for (let i=0;i<n;i++) {
      const t=(i-n)*d;
      const a=rate(t,V), b=rate(t+d/2,V+a*d/2);
      const c=rate(t+d/2,V+b*d/2), e=rate(t+d,V+c*d);
      V+=d*(a+2*b+2*c+e)/6;
    }
    const g=1/(1+delta), C=g/(1+2*g), h=1-(g/(1+g))**2, Y=(1+g)*h**1.5*V;
    return {delta,C,g,tide:match(2,C,Y-2-2*g)};
  }
  // Evaluate the quadrupole reference at the *star's* current h, using the
  // inner series or the same constant response transported through vacuum.
  function reference(h,G,bound) {
    const a=(G/(1+G))**2, h0=1-2*a;
    if (h < h0 || h > 1) throw new RangeError("Outside the reference branch");
    if (h<=1-a) return a*innerSlope(2,G,1-h0/h)/((1+G)*h**1.5);
    const v=sqrt(1-h), g=v/(1-v);
    let sum=0, power=1;
    for(let i=1;i<301;i+=2){
      const term=power/(i*(i+2)*(i+4));
      sum+=term;
      if(term<1e-18)break;
      power*=1-h;
    }
    const coeff=3*sum/(1+g), q=15*bound*g**5;
    const margin=q/((1+2*g)**2+coeff*q);
    return (1-h)*(4+4*g-margin)/((1+g)*h**1.5);
  }
  // S3 gives the cumulative source exactly as K(τ)Δ(τ). Evaluate this
  // identity with a backward quadrature for K on the original stellar mesh.
  function shells(model,G) {
    if(G < model.peak || G>2) throw new RangeError("The chosen cap must cover the whole star");
    const rows=model.rows, bound=limit(2,G), data=Array(rows.length);
    let logK=0,prev=0,den;
    for(let i=rows.length-1;i>0;i--) {
      const row=rows[i],B=reference(row.h,G,bound);
      const gap=B-row.U;
      const rate=(1+row.g)*(row.h**1.5*(B+row.U)/row.control-1);
      if (i===rows.length-1)den=gap;
      else logK-=.5*(prev+rate)*log(rows[i+1].r/row.r);
      if(!(rate>0 && gap>0))throw new Error("Nonpositive gap or damping in shell comparison");
      data[i]={r:row.r,share:exp(logK)*gap/den,B,U:row.U};
      prev=rate;
    }
    data[0]={r:0,share:0,B:0,U:0};
    return {data,bound};
  }
  const api=Object.freeze({star,at,limit,invert,match,binary,tolman,shells,opticalLimit,switchP});
  if (typeof module !== "undefined" && module.exports) module.exports=api;
  else host.Tides=api;
})(globalThis);
