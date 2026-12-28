/* Annotation state is local to this edition and browser. No network calls.
 * The Markdown writer and storage adapter can also be exercised under Node. */
(function(host) {
  "use strict";
  function fenced(value,language=""){
    const fence="~".repeat(Math.max(3,1+Math.max(0,...(value.match(/~+/g)||[]).map(s=>s.length))));
    return [fence+language,value,fence].join("\n");
  }
  function reviewMarkdown(title,edition,passages,read) {
    const saved=passages.filter(item=>read(item.id).trim());
    const report=["# Review notes",title,"Manuscript SHA-256 `"+edition+"`",
      "Page numbers refer to the four-page Letter. The links use the article folder as their base."];
    for(const item of saved){
      const [a,b]=item.lines,place=a===b?"line "+a:"lines "+a+"–"+b;
      report.push(`## ${item.label} · ${item.title}`,
        `[Passage](letter.html#${item.id}) · [PDF p. ${item.page}](Tide-and-Gravity.pdf#page=${item.page}) · `+
          "`paper/gravity.tex` "+place+" · "+`[Appendix S${item.appendix}](Verification.pdf#page=${item.appendix})`+
          (item.lean?` · [Lean](index.html#review/${item.lean})`:""),
        "**Reviewer’s note**",fenced(read(item.id)),"**Original passage**",fenced(item.src,"tex"));
    }
    return report.join("\n\n")+"\n";
  }
  // This pure function has no access to the notebook. Only the current draft is included.
  function emailDraft(recipient,title,item,comment,publicAddress) {
    const subject="Comment on "+item.label+" · Tide and Gravity";
    const source=item.lines[0]===item.lines[1]?"line "+item.lines[0]:"lines "+item.lines.join("–");
    const reference=[title,item.label+" · page "+item.page+" · "+item.title,
      "paper/gravity.tex, "+source+" · #"+item.id];
    // Omit local paths, query strings, credentials and fragments supplied by the visitor.
    if(publicAddress){
      const url=new URL(publicAddress);
      if(url.protocol==="https:"&&url.hostname!=="localhost"&&!/^(127\.|\[::1\])/.test(url.hostname))
        reference.push(url.origin+url.pathname+"#"+item.id);
    }
    const body=[comment.trim(),"",...reference].join("\n");
    const plain="To: "+recipient+"\nSubject: "+subject+"\n\n"+body;
    const url="mailto:"+recipient+"?subject="+encodeURIComponent(subject)+"&body="+
      encodeURIComponent(body.replace(/\r?\n/g,"\r\n"));
    return {plain,url};
  }
  function localNotes(storage,edition,passages) {
    const prefix="tide-gravity.note.v1."+edition+".";
    const memory=new Map(),sessionOnly=new Set();
    function load(id) {
      if(sessionOnly.has(id))return;
      try{memory.set(id,storage.getItem(prefix+id)||"");}
      catch{sessionOnly.add(id);}
    }
    for(const {id} of passages)load(id);
    return {
      get:id=>memory.get(id)||"",
      available:id=>!sessionOnly.has(id),
      put(id,value){
        memory.set(id,value);
        try{
          if(value.trim())storage.setItem(prefix+id,value);
          else storage.removeItem(prefix+id);
          sessionOnly.delete(id);
        }catch{sessionOnly.add(id);}
      },
      observe(key){
        if(!key){for(const {id} of passages)load(id);return true;}
        if(!key.startsWith(prefix))return false;
        const id=key.slice(prefix.length);
        if(!passages.some(row=>row.id===id))return false;
        load(id);
        return true;
      }
    };
  }
  if(typeof module!=="undefined"&&module.exports)module.exports={reviewMarkdown,localNotes,emailDraft};
  if(typeof document==="undefined")return;
  const {icon,save,copy}=host.Actions;
  const $=s=>document.querySelector(s),all=s=>[...document.querySelectorAll(s)];
  const paper=$("#letter"),edition=paper.dataset.edition;
  const rows=JSON.parse($("#commentary").textContent);
  const items=new Map(rows.map((item,i)=>[item.id,{...item,i,node:document.getElementById(item.id)}]));
  const margin=$("#margin"),journal=$(".journal"),list=$("#note-list"),dialog=$("#notebook");
  const field=$("#note-text"),status=$("#save-state"),small=matchMedia("(max-width: 930px)");
  const locationField=$("#passage-location"),menu=$("#jump");
  let store;
  try{store=host.localStorage;}catch{}
  const notes=localNotes(store,edition,rows);
  const saved=()=>rows.filter(item=>notes.get(item.id).trim());
  let active=null;
  function badges(){
    const total=saved().length;
    $("#note-count").textContent=String(total);
    all("[data-export]").forEach(b=>b.disabled=!total);
    for(const [id,t] of items){
      const on=!!notes.get(id).trim();
      t.node.classList.toggle("annotated",on);
      const label=t.label+" · "+t.title+(on?" · has a private note":"");
      t.node.querySelector(".annotate").setAttribute("aria-label",label);
    }
  }
  function report(){
    const message=!notes.available(active.id)?"This tab only. Export before closing.":
      notes.get(active.id).trim()?"Saved in this browser only.":"Only in this browser. Export to keep a copy.";
    if(status.textContent!==message)status.textContent=message;
  }
  const composer=$("#composer"),message=$("#message"),mail=$("#open-email"),drafts=new Map();
  let selectedMail=null,prepared=null;
  function refreshMail(){
    const comment=message.value;
    if(comment)drafts.set(selectedMail.id,comment);
    else drafts.delete(selectedMail.id);
    $("#use-note").hidden=!!comment || !notes.get(selectedMail.id).trim();
    prepared=emailDraft($("#recipient").textContent,$("#paper-title").textContent,selectedMail,comment,location.href);
    const empty=!comment.trim(),long=prepared.url.length>1900;
    $("#copy-email").disabled=empty;
    mail.setAttribute("aria-disabled",String(empty||long));
    if(empty||long)mail.removeAttribute("href");
    else mail.setAttribute("href",prepared.url);
    $("#email-fallback").textContent=long?
      "This message is long. Use Copy email to keep the full text, then paste it into your email app.":
      "If you use webmail, copy the email and paste it into a new message.";
  }
  $("#compose").onclick=()=>{
    selectedMail=active;
    $("#email-place").textContent=active.label+" · page "+active.page;
    $("#email-about").textContent=active.title;
    message.value=drafts.get(active.id)||"";
    refreshMail();
    composer.showModal();
    message.focus();
  };
  $("#use-note").onclick=()=>{
    if(!message.value)message.value=notes.get(selectedMail.id);
    refreshMail();
    message.focus();
  };
  message.oninput=refreshMail;
  $("#copy-email").onclick=e=>copy(e.currentTarget,prepared.plain);
  composer.querySelector(".dialog-close").onclick=()=>composer.close();
  composer.onclose=()=>{
    mail.removeAttribute("href");message.value="";selectedMail=null;prepared=null;
  };
  locationField.onclick=()=>scrollToPassage(active,false);
  function showList(){
    list.replaceChildren();
    const entries=saved();
    const temporary=entries.some(t=>!notes.available(t.id));
    $("#storage-explain").textContent=(temporary?"At least one note is in memory only. Export before closing this tab.":
      "Notes stay in this browser for this edition. Anyone using the same browser profile can see them.")+
      " The Markdown export includes each note, its passage and proof links. Nothing is sent to the author.";
    if(!entries.length){
      const p=document.createElement("p");
      p.textContent="Select any passage and type in Private note. Your notes will appear here in reading order.";
      list.append(p);
    }
    entries.forEach(t=>{
      const b=document.createElement("button"),label=document.createElement("span"),text=document.createElement("span");
      label.textContent=t.label+" · "+t.title;
      text.textContent=notes.get(t.id);
      b.append(label,text);
      b.onclick=()=>{dialog.close();select(t.id,true,true);field.focus({preventScroll:true});};
      list.append(b);
    });
  }
  function saveFile(){
    const text=reviewMarkdown($("#paper-title").textContent,edition,rows,notes.get);
    save("Tide-and-Gravity-review-"+edition.slice(0,8)+".md",text,"text/markdown;charset=utf-8");
  }
  function updateAddress(id) {
    try{history.replaceState(null,"","#"+id);}catch{}
  }
  function place(){
    if(!active)return;
    if(small.matches)active.node.after(margin);
    else if(margin.parentElement!==journal)journal.append(margin);
  }
  function scrollToPassage(t,readingNote){
    const target=small.matches&&readingNote?margin:t.node;
    const dest=target.getBoundingClientRect().top+scrollY-$("#readbar").offsetHeight-(small.matches?17:28);
    // Keep an equation in sight above its explanation on a narrow screen.
    const extra=small.matches&&readingNote?Math.min(t.node.offsetHeight+20,innerHeight*.26):0;
    window.scrollTo({top:Math.max(0,dest-extra),behavior:"instant"});
  }
  function closePanel(){
    if(active){
      active.node.classList.remove("selected");
      const b=active.node.querySelector(".annotate");
      b.setAttribute("aria-expanded","false");
      b.focus({preventScroll:true});
    }
    margin.hidden=true;
    journal.append(margin);
    active=null;
  }
  function select(id,scroll=false,record=true,readingNote=true){
    const t=items.get(id);
    if(!t)return;
    if(active){
      active.node.classList.remove("selected");
      active.node.querySelector(".annotate").setAttribute("aria-expanded","false");
    }
    active=t;
    t.node.classList.add("selected");
    t.node.querySelector(".annotate").setAttribute("aria-expanded","true");
    locationField.textContent=t.label+" · p. "+t.page;
    $("#prev").disabled=t.i===0;
    $("#next").disabled=t.i===rows.length-1;
    $("#note-title").textContent=t.title;
    $("#explain").textContent=t.note;
    field.value=notes.get(id);
    report();
    $("#original").open=false;
    $("#original summary").textContent="Original TeX · L"+(t.lines[0]===t.lines[1]?t.lines[0]:t.lines.join("–"));
    $("#src-text").textContent=t.src;
    $("#pdf-place").href="Tide-and-Gravity.pdf#page="+t.page;
    const plot=t.view.includes("/")?t.view:"proof/"+t.view;
    const guide=t.view.startsWith("star/")?"Open this star":t.view.startsWith("review/")?"Reproduce the results":"Explore the proof";
    $("#connections").innerHTML=`<a class="link" href="index.html#${plot}">${icon("orbit")} ${guide}</a>
      ${t.lean?`<a class="link" href="index.html#review/${t.lean}">${icon("code")} ${t.lean==="audit"?"Lean audit":"Lean source"}</a>`:""}
      <a class="link" href="Verification.pdf#page=${t.appendix}" target="_blank" rel="noopener">Appendix S${t.appendix} ${icon("out")}</a>`;
    margin.hidden=false;
    place();
    margin.scrollTop=0;
    if(record)updateAddress(id);
    if(scroll)scrollToPassage(t,readingNote);
    updateProgress();
  }
  function followHash(){
    const key=location.hash.slice(1);
    if(items.has(key))select(key,true,false,false);
    else if(!small.matches&&!active)select("abstract",false,false);
  }
  function move(delta) {
    const t=rows[active.i+delta];
    if(t)select(t.id,true,true,false);
  }
  function updateProgress(){
    let key="abstract";
    for(const option of menu.options)
      if(document.getElementById(option.value).getBoundingClientRect().top<$("#readbar").offsetHeight+90)key=option.value;
    if(document.activeElement!==menu)menu.value=key;
    if(active && !small.matches){
      const box=active.node.getBoundingClientRect();
      const away=box.bottom<$("#readbar").offsetHeight || box.top>innerHeight;
      locationField.classList.toggle("offscreen",away);
      locationField.setAttribute("aria-label","Return to "+active.label+" on page "+active.page);
    }
    const progress=Math.max(0,Math.min(1,scrollY/Math.max(1,document.documentElement.scrollHeight-innerHeight)));
    $(".progress i").style.transform="scaleX("+progress+")";
  }
  document.documentElement.classList.add("enhanced");
  for(const [id,t] of items){
    t.node.addEventListener("click",event=>{
      if(event.target.closest("a"))return;
      if(!event.target.closest(".annotate") && host.getSelection()?.toString().trim())return;
      select(id,small.matches);
      if(event.detail===0)$("#prev").disabled?$("#next").focus():$("#prev").focus();
    });
  }
  field.addEventListener("input",()=>{
    notes.put(active.id,field.value);
    badges();
    report();
  });
  $("#prev").onclick=()=>move(-1);
  $("#next").onclick=()=>move(1);
  $("#dismiss").onclick=closePanel;
  menu.onchange=()=>{
    if(menu.value==="references"){
      if(small.matches)closePanel();
      $("#references").scrollIntoView();
      updateAddress("references");
    } else select(menu.value,true,true,false);
    menu.blur();
  };
  $("#review-notes").onclick=()=>{showList();dialog.showModal();};
  $("#notebook .dialog-close").onclick=()=>dialog.close();
  all("[data-export]").forEach(b=>b.onclick=saveFile);
  $("#copy-place").onclick=e=>copy(e.currentTarget,location.href.split("#")[0]+"#"+active.id);
  host.addEventListener("hashchange",followHash);
  host.addEventListener("storage",e=>{
    if(!notes.observe(e.key))return;
    if(active){
      if(document.activeElement!==field)field.value=notes.get(active.id);
      report();
    }
    badges();
    if(dialog.open)showList();
  });
  small.addEventListener("change",()=>{
    if(small.matches&&active)closePanel();
    else if(!small.matches&&!active)followHash();
    else place();
  });
  let frame=0;
  function updateSoon(){if(!frame)frame=requestAnimationFrame(()=>{frame=0;updateProgress();});}
  host.addEventListener("scroll",updateSoon,{passive:true});
  host.addEventListener("resize",updateSoon);
  badges();
  followHash();
  updateProgress();
})(globalThis);
