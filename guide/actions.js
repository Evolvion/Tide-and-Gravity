/* File and clipboard operations run only on a reader's direct request. */
(function(host){
  "use strict";
  const icon=id=>`<svg aria-hidden="true"><use href="#${id}"/></svg>`;
  function copy(button,value) {
    const old=button.innerHTML;
    const ok=()=>{
      button.innerHTML=icon("check")+" Copied";
      button.disabled=true;
      setTimeout(()=>{button.innerHTML=old;button.disabled=false;},1400);
    };
    const manual=()=>{
      const area=document.createElement("textarea");
      area.value=value;
      area.className="sr";
      document.body.append(area);
      area.select();
      let done=false;
      try {done=document.execCommand("copy");}catch {}
      area.remove();button.focus();
      if(done)ok();else window.prompt("Copy the selected text",value);
    };
    if(navigator.clipboard?.writeText)navigator.clipboard.writeText(value).then(ok,manual);
    else manual();
  }
  function save(name,text,type) {
    const a=document.createElement("a");
    const path=URL.createObjectURL(new Blob([text],{type}));
    a.href=path;a.download=name;
    document.body.append(a);a.click();a.remove();
    setTimeout(()=>URL.revokeObjectURL(path),1000);
  }

  host.Actions=Object.freeze({icon,copy,save});
})(globalThis);

/* The citation and DOI remain readable when scripting is disabled. */
if (typeof document !== "undefined") {
  const box=document.querySelector(".cite-paper");
  if (box) {
    const hide=()=>{box.open=false;box.querySelector("summary").focus();};
    box.querySelectorAll("button").forEach(button=>{button.hidden=false;});
    for (const button of box.querySelectorAll("[data-copy]")) {
      button.onclick=()=>Actions.copy(button,document.getElementById(button.dataset.copy).textContent);
    }
    box.querySelector("#save-bib").onclick=()=>Actions.save("vorel2026gravity.bib",
      document.getElementById("citation-bib").textContent+"\n","application/x-bibtex;charset=utf-8");
    box.querySelector(".citation-close").onclick=hide;
    document.addEventListener("keydown",event=>{
      if (event.key==="Escape" && box.open) {event.preventDefault();hide();}
    });
    document.addEventListener("click",event=>{if (!box.contains(event.target)) box.open=false;});
    box.addEventListener("focusout",event=>{
      if (event.relatedTarget && !box.contains(event.relatedTarget)) box.open=false;
    });
  }
}

/* Evolvion guide interface */
;(() => {
  if (typeof document === 'undefined' || !document.currentScript || document.getElementById('evg-assets')) return
  const css = document.createElement('link'), js = document.createElement('script')
  css.id = 'evg-assets'
  css.rel = 'stylesheet'
  css.href = 'guide/evolvion.css?v=f28704b6a221'
  js.src = 'guide/evolvion.js?v=f28704b6a221'
  document.head.append(css, js)
})()
/* End Evolvion guide interface */
