/* Offline tests for the shipped article, browser calculations and review tools.
 * Run with node guide/test.js. No browser, clipboard or email client is opened. */
"use strict";
const assert = require("node:assert/strict");
const {readFileSync} = require("node:fs");
const {join} = require("node:path");
const {createHash} = require("node:crypto");
const T = require("./physics.js");
require("./sources.js");
require("./review.js");
require("./proof.js");
const {reviewMarkdown,localNotes,emailDraft} = require("./letter.js");
const read = path => readFileSync(join(__dirname,"..",path),"utf8");
const sha = data => createHash("sha256").update(data).digest("hex");
function near(a,b,tol) {
  assert(Math.abs(a-b) < tol, `${a} differs from ${b} by at least ${tol}`);
}

function checkLinks() {
  const sources = Object.values(LeanSources);
  assert.equal(sources.length,36);
  for (const {path,text,sha256} of sources) {
    assert.equal(text,read(path),path);
    assert.equal(sha(text),sha256,path);
  }
  const steps = new Set(Proof.pages.map(t=>t.id));
  const topics = new Set(Review.topics.map(t=>t.id));
  assert.equal(steps.size,9);
  assert.equal(topics.size,29);
  for (const topic of Review.topics) {
    const {lines,start,end} = Review.snippet(topic);
    assert.equal(Review.locate(topic.id),topic);
    assert(steps.has(topic.step));
    assert(start >= 0 && end >= start && end < lines.length);
    if (topic.symbol) assert(lines[start].includes(topic.symbol),topic.id);
  }
  for (const p of Proof.pages) assert(topics.has(p.lean),p.lean);
  const html = read("letter.html");
  const rows = JSON.parse(html.match(/<script id="commentary" type="application\/json">([\s\S]*?)<\/script>/)[1]);
  const tex = read("paper/gravity.tex"), lines = tex.split("\n");
  const ids = new Set(rows.map(t=>t.id));
  assert.equal(ids.size,69);
  assert.equal(rows.length,ids.size);
  assert.equal(html.match(/<math display="block"/g).length,21);
  assert.equal(html.match(/<li id="ref-/g).length,22);
  assert.equal(html.match(/<figure>/g).length,2);
  assert(html.includes('data-edition="'+sha(tex)+'"'));
  for (const item of rows) {
    assert(html.includes('id="'+item.id+'"'));
    assert.equal(item.src,lines.slice(item.lines[0]-1,item.lines[1]).join("\n"),item.id);
    assert(item.page >= 1 && item.page <= 4);
    assert(item.appendix >= 1 && item.appendix <= 13);
    assert(!item.lean || topics.has(item.lean),item.lean);
    assert(steps.has(item.view) || ["star/140","star/200","review/reproduce"].includes(item.view));
  }
  for (let i=1;i<=21;++i) {
    const t = rows.find(t=>t.id==="eq-"+i);
    assert.equal(t.page,i<=3?1:i<=12?2:i<=19?3:4);
  }
  for (const {eq} of Proof.pages) for (const n of eq.split("–")) assert(ids.has("eq-"+n));
  for (const {eq} of Review.topics) if(eq)assert(ids.has("eq-"+eq));
  for (const file of ["letter.html","index.html"]) {
    const page=read(file), domIds=new Set([...page.matchAll(/ id="([^"]+)"/g)].map(m=>m[1]));
    for (const [,url] of page.matchAll(/(?:href|src)="([^"]+)"/g)) {
      if (/^(https:|mailto:)/.test(url)) continue;
      const [path,id] = url.split("#");
      if(path) readFileSync(join(__dirname,"..",path));
      else if(file==="letter.html" || !/^(review|proof|star)\b/.test(id)) assert(domIds.has(id),url);
    }
    assert(!/<(?:script|img|link)\b[^>]*(?:src|href)="(?:https?:)?\/\//i.test(page));
  }
  console.log("Matched the 36 Lean files, 29 topics, nine proof steps, 69 passages and local links.");
  return {rows,edition:sha(tex),html};
}

function checkReview({rows,edition,html}) {
  const db = new Map(), storage = {
    getItem:key=>db.get(key)??null,
    setItem:(key,value)=>db.set(key,value),
    removeItem:key=>db.delete(key)
  };
  const notes = localNotes(storage,edition,rows);
  const eq = rows.find(t=>t.id==="eq-11");
  const title = html.match(/<h1 id="paper-title">([^<]+)<\/h1>/)[1];
  const recipient = html.match(/id="recipient">([^<]+)</)[1];
  assert.equal(recipient,"jan.vorel@evolvion.com");
  const privateText="Private\n~~~\n*note*";
  notes.put(eq.id,privateText);
  notes.put("p-2","Unrelated note");
  assert.equal(localNotes(storage,edition,rows).get(eq.id),privateText);
  assert.equal(localNotes(storage,"other",rows).get(eq.id),"");
  const md = reviewMarkdown(title,edition,rows,notes.get);
  assert(md.includes("~~~~\n"+privateText+"\n~~~~"));
  assert(md.includes("letter.html#eq-11") && md.includes(eq.src));
  assert.equal(md.match(/^## /gm).length,2);
  const comment="Δ > 0 & x < z?\n#shell + 3%? &bcc=nobody";
  for (const addr of ["file:///source/letter.html","http://127.0.0.1:8745/letter.html",
                       "https://localhost/letter.html","https://[::1]/letter.html",
                       "https://reader:password@example.org/sub/letter.html?secret=1#p-2"]) {
    const {url,plain} = emailDraft(recipient,title,eq,comment,addr);
    const parsed=new URL(url), body=parsed.searchParams.get("body");
    assert.equal(parsed.protocol,"mailto:");
    assert.equal(parsed.pathname,recipient);
    assert.deepEqual([...parsed.searchParams.keys()],["subject","body"]);
    assert(parsed.searchParams.get("subject").includes(eq.label));
    assert(body.startsWith(comment.replaceAll("\n","\r\n")));
    assert(plain.includes(comment) && plain.includes("paper/gravity.tex, lines "+eq.lines.join("–")));
    assert(body.includes(eq.label+" · page "+eq.page) && body.includes("#eq-11"));
    assert(!/Private|Unrelated|secret|password|localhost|127\.0|file:|#p-2|\[::1\]/.test(plain+body));
    assert.equal(body.includes("https://example.org/sub/letter.html#eq-11"),addr.includes("example.org"));
  }
  notes.put(eq.id,"");
  assert.equal(db.size,1);
  const ephemeral = localNotes(undefined,edition,rows);
  ephemeral.put(eq.id,"Only in memory");
  assert(!ephemeral.available(eq.id));
  assert.equal(ephemeral.get(eq.id),"Only in memory");
  console.log("Checked local storage, export, isolated email content, encoding and passage references.");
}

function checkPhysics() {
  near(T.opticalLimit,2.40020944961962586,1e-13);
  const table = [[.25,388.88010241,1080.30436090,2627.16915904],
                 [.5,25.97451521,25.36474643,21.46415608],
                 [1,2.40020944,1.00638767,.35373042],
                 [2,.28312976,.06661483,.01205360]];
  for(const [G,...row] of table) row.forEach((v,i)=>{
    const y=T.limit(i+2,G);
    assert(v<y && y<v+1.0001e-8);
    near(T.invert(i+2,y),G,1e-12);
  });
  const cN=(5*Math.sqrt(17)-19)/12;
  near(T.limit(2,1e-7)*1e-35,cN,1e-7);
  for(const q of [.3,.5,.75,.9,1]) {
    const {w1,w2,bound,average} = T.binary(q,300);
    near(w1+w2,1+(1-q)**2*(3+130*q+3*q*q)/(13*(1+q)**4),1e-14);
    near(T.limit(2,bound),average,2e-10);
  }
  let previous=Infinity;
  for(let i=0;i<=5;i++) {
    const v=T.tolman(10**(-i)/3);
    assert(v.g<1 && v.tide>T.opticalLimit && v.tide<previous);
    previous=v.tide;
  }
  let firstRing, firstForced;
  for(let j=30;j<=240;j++) {
    const m=T.star(j/100),fine=T.star(j/100,2);
    assert(m.C<1/3 && m.peak<1.25 && m.peak>m.floor);
    near(m.C,fine.C,1e-9);
    near(m.peak,fine.peak,1e-9);
    near(m.tide/fine.tide,1,1e-9);
    assert.equal(m.rings.length,fine.rings.length);
    assert.equal(m.rings.length,m.peak>1?2:0);
    m.rings.forEach((r,i)=>near(r,fine.rings[i],1e-8));
    if(m.rings.length) firstRing??=j;
    if(m.tide<=T.opticalLimit) {
      firstForced??=j;
      assert.equal(m.rings.length,2);
    }
    if([30,60,140,200,240].includes(j)) for(const G of [1.25,1.5,2]){
      const {data}=T.shells(m,G), ref=T.shells(fine,G).data;
      near(data[0].share,0,1e-12);
      near(data.at(-1).share,1,1e-12);
      for(let i=1;i<data.length;i++) assert(data[i].share>=data[i-1].share-1e-8);
      for(let i=0;i<=100;i++) near(T.at(data,i/100).share,T.at(ref,i/100).share,1e-5);
    }
  }
  assert.equal(firstRing,115);
  assert.equal(firstForced,188);
  const m=T.star(2);
  assert(m.C>.32034 && m.C<.32035 && m.tide>2.24041 && m.tide<2.24042);
  near(T.star(1.4).tide,3.40241237,1e-6);
  for(const line of read("validation/light_profile.csv").trim().split(/\r?\n/).slice(1)) {
    const [r,g]=line.split(",").map(Number);
    near(T.at(m.rows,r).g,g,6e-6);
  }
  console.log("Checked S8, the weak-field limit, binaries, regular cores, all 211 pressures at two resolutions, shell shares and the Figure 2 profile.");
}

checkReview(checkLinks());
checkPhysics();

function checkCitation() {
  const doi="10.5281/zenodo.25658866";
  const bib=read("README.md").split("```bibtex\n")[1].split("\n```")[0];
  assert(bib.includes("doi = {"+doi+"}"));
  assert(read("CITATION.cff").includes('doi: "'+doi+'"'));
  for(const path of ["index.html","letter.html"]) {
    const html=read(path);
    assert(html.includes('name="citation_doi" content="'+doi+'"'));
    assert.equal(html.split('<pre id="citation-bib">')[1].split("</pre>")[0],bib);
    assert(html.includes('href="https://doi.org/'+doi+'"'));
    assert(html.includes('data-copy="citation-text"') && html.includes('data-copy="citation-bib"'));
  }
  console.log("The website, annotated Letter, README and preferred GitHub citation use the archived Zenodo version.");
}
checkCitation();
