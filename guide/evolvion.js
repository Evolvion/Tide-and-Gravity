// Evolvion · interactive guide to Tide and Gravity
;(function mountGuide(edition, examples) {
  function run() {
    if (document.getElementById('eg-guide')) return
    const { id, papers, github } = edition
    const volumeSet = papers.length > 1
    const here = location.pathname.split('/').pop() || 'index.html'
    const home = here === 'index.html'
    const reader = /^paper-i{1,3}\.html$/.test(here)
    const lean = here === 'lean.html'
    const single = id === 'tidal-camouflage'
    const standalone = id === 'graviton-dynamics'
    const splitView = id === 'i-love-q' || id === 'tide-and-gravity'
    const pageFor = (p) => (github ? '' : '../') + p
    const $ = (selector, root = document) => root.querySelector(selector)
    const all = (selector, root = document) => [...root.querySelectorAll(selector)]
    const text = (sel) => $(sel)?.textContent.trim().replace(/\s+/g, ' ') || ''
    const make = (name, cls, label, attrs = {}) => {
      const node = document.createElement(name)
      if (cls) node.className = cls
      if (label != null) node.textContent = label
      for (const [k, v] of Object.entries(attrs)) node.setAttribute(k, v)
      return node
    }
    function link(label, href, cls = '') {
      const a = make('a', cls, label, { href })
      if (/\.pdf([#?]|$)/i.test(href) || /^https:/.test(href)) {
        a.target = '_blank'
        a.rel = 'noopener'
      }
      return a
    }
    function button(label, fn, cls = 'eg-text') {
      const b = make('button', cls, label, { type: 'button' })
      b.addEventListener('click', fn)
      return b
    }
    const old = $('.tg-mast') || $('body > header')
    const main = $('main')
    if (!old || !main) return
    const guide = make('div', 'eg-ui eg-band', null, { id: 'eg-guide' })
    const inner = make('div', 'eg-bar')
    const left = make('div', 'eg-left')
    const contents = make('details', 'eg-contents')
    const summary = make('summary', '', 'Sections')
    const sections = make('div', 'eg-menu')
    const more = make('div', 'eg-more')
    const pub = papers.find((p) => p.page === here)
    let paper = pub || papers[0]
    const homeLink = link(edition.title, 'index.html', 'eg-home')
    const pages = make('nav', 'eg-pages', null, { 'aria-label': 'Paper guide' })
    const explore = link('Explore', home ? '#eg-example' : 'index.html')
    const read = link('Read', 'letter.html')
    const proof = link('Proofs', 'lean.html')
    const pdf = link('PDF', pageFor(paper.url), 'eg-pdf')
    const cite = button('Cite', () => openCitation(paper))
    cite.setAttribute('aria-haspopup', 'dialog')
    pages.append(explore, read, proof, cite, pdf)
    const items = new Map()
    if (volumeSet) for (const p of papers) items.set(p.page, 'Paper ' + p.volume + ' · ' + p.title)
    else items.set('index.html', 'Explore the example')
    for (const a of all('a[href]', old)) {
      const href = a.getAttribute('href')
      const name = a.textContent.replace(/[↗→]/g, '').trim()
      if (
        !name ||
        !href ||
        a.closest('.cite-paper') ||
        /^(https?:|mailto:)/.test(href) ||
        href === pageFor(paper.url) ||
        items.has(href)
      )
        continue
      items.set(href, name)
    }
    if (single) items.set('index.html#proof', 'Main result')
    if (standalone)
      items.set(
        github
          ? 'https://evolvion.si/papers/graviton-reconstruction/'
          : '../graviton-reconstruction/index.html',
        'Paper II · Reconstruction',
      )
    for (const [href, name] of items) sections.append(link(name, href))
    more.append(
      link('All papers', github ? 'https://evolvion.si/papers/' : '../index.html'),
      link('Repository', paper.repository),
    )
    sections.append(more)
    contents.append(summary, sections)
    left.append(homeLink, contents)
    inner.append(left, pages)
    guide.append(inner)
    old.before(guide)
    old.hidden = true
    old.setAttribute('data-eg-previous', '')
    document.documentElement.classList.add('eg-active')
    document.body.dataset.egPaper = id
    document.addEventListener('click', (e) => {
      if (!contents.contains(e.target) || e.target.closest('a')) contents.open = false
    })
    document.addEventListener('keydown', (e) => {
      if (e.key === 'Escape' && contents.open) {
        contents.open = false
        summary.focus()
      }
    })
    contents.addEventListener('focusout', (e) => {
      if (e.relatedTarget && !contents.contains(e.relatedTarget)) contents.open = false
    })
    const hashPart = () => location.hash.slice(1).split('/')[0]
    const inProof = () => lean || (home && ['proof', 'lean', 'review', 'scope'].includes(hashPart()))
    function activeLinks() {
      if (volumeSet && !pub && lean && location.hash) {
        const dest = all('.nav-group a[data-full]').find((a) => a.hash === location.hash)
        const book = dest?.closest('[data-book]')?.dataset.book
        paper = papers.find((p) => p.volume === book) || paper
      }
      const root = home ? '' : 'index.html'
      const p = Number(/^#p(\d+)$/.exec(location.hash)?.[1]) || 1
      const isRead = volumeSet ? reader && /^#p\d+$/.test(location.hash) : !home && !lean
      const isSupplement = here === 'supplement.html' && paper.supplement
      pdf.href = pageFor(isSupplement ? paper.supplement : paper.url) + (reader && isRead ? '#page=' + p : '')
      pdf.setAttribute('aria-label', (isSupplement ? 'Supplement PDF' : 'PDF') + ' · ' + paper.title)
      if (volumeSet) {
        explore.href = reader ? '#eg-example' : home ? '#eg-example' : paper.page
        read.href = (reader ? '' : paper.page) + '#p' + (reader ? p : 1)
      } else {
        explore.href = home
          ? splitView
            ? id === 'i-love-q'
              ? '#top'
              : '#star'
            : '#eg-example'
          : 'index.html'
        read.href = single || standalone ? pageFor(paper.url) + '#page=1' : 'letter.html'
        if (single || standalone) {
          read.target = '_blank'
          read.rel = 'noopener'
        }
        if (splitView || single) proof.href = root + '#proof'
        if (standalone) proof.href = root + '#scope'
      }
      for (const a of [explore, read, proof]) a.removeAttribute('aria-current')
      const current = inProof() ? proof : isRead ? read : explore
      current.setAttribute('aria-current', 'page')
      if (home && splitView) document.body.classList.toggle('eg-argument', inProof())
    }
    activeLinks()
    addEventListener('hashchange', activeLinks)
    if (reader) {
      read.addEventListener('click', () =>
        requestAnimationFrame(() => {
          $('.viewer')?.scrollIntoView({ block: 'start' })
        }),
      )
      if (/^#p\d+$/.test(location.hash))
        requestAnimationFrame(() => $('.viewer')?.scrollIntoView({ block: 'start' }))
    }
    function showText(value, label) {
      const host = $('dialog[open]') || document.body
      const panel = make('dialog', 'eg-ui eg-dialog eg-manual', null, { 'aria-label': label })
      const box = make('textarea', '', value, { 'aria-label': label, readonly: '' })
      panel.append(
        make('p', '', label),
        box,
        button('Close', () => panel.close()),
      )
      host.append(panel)
      panel.addEventListener('close', () => panel.remove(), { once: true })
      panel.showModal()
      box.focus()
      box.select()
    }
    const feedback = new WeakMap()
    async function copy(trigger, data, label) {
      let ok = false
      try {
        await navigator.clipboard.writeText(data)
        ok = true
      } catch {}
      if (!ok) {
        const area = make('textarea', 'eg-copy-buffer', data, { readonly: '' })
        ;(trigger.closest('dialog') || document.body).append(area)
        area.select()
        try {
          ok = document.execCommand('copy')
        } catch {}
        area.remove()
        trigger.focus({ preventScroll: true })
      }
      if (!ok) return showText(data, label)
      const msg = feedback.get(trigger) || { name: trigger.textContent }
      trigger.textContent = 'Copied'
      clearTimeout(msg.timer)
      msg.timer = setTimeout(() => (trigger.textContent = msg.name), 1700)
      feedback.set(trigger, msg)
    }
    const dateFor = (p) =>
      new Date(p.date + 'T12:00:00Z').toLocaleDateString('en-GB', {
        day: 'numeric',
        month: 'long',
        year: 'numeric',
        timeZone: 'UTC',
      })
    function openCitation(original) {
      const dialog = make('dialog', 'eg-ui eg-dialog', null, { 'aria-labelledby': 'eg-cite-title' })
      const row = make('div', 'eg-row')
      const close = button('Close', () => dialog.close())
      row.append(make('h2', '', 'Cite this paper', { id: 'eg-cite-title' }), close)
      const content = make('div', 'eg-reference')
      dialog.append(row)
      const select = make('div', 'eg-choices', null, { role: 'group', 'aria-label': 'Volume' })
      function change(p) {
        const vol = p.volume ? 'Paper ' + p.volume + ' · ' : ''
        const title = p.title
        const url = 'https://doi.org/' + p.doi
        const issued = dateFor(p)
        const label = vol + (p.revised ? 'Revised preprint' : 'Preprint') + ' · ' + issued
        const citation =
          p.authors +
          '. ' +
          title +
          '. ' +
          (p.volume ? 'Gravitational Mediation, paper ' + p.volume + '. ' : '') +
          'Zenodo, ' +
          issued +
          '. ' +
          url
        const author = p.authors.replace(/^(.+) ([^ ]+)$/, '$2, $1')
        const bib =
          '@misc{Vorel' +
          p.date.slice(0, 4) +
          p.id
            .split('-')
            .map((t) => t.charAt(0).toUpperCase() + t.slice(1))
            .join('') +
          ',\n' +
          '  author = {' +
          author +
          '},\n  title = {{' +
          title.replace(/[&%_#$]/g, '\\$&') +
          '}},\n' +
          '  year = {' +
          p.date.slice(0, 4) +
          '},\n  publisher = {Zenodo},\n' +
          (p.volume ? '  note = {Gravitational Mediation, paper ' + p.volume + '},\n' : '') +
          '  doi = {' +
          p.doi +
          '},\n  url = {' +
          url +
          '}\n}\n'
        const actions = make('div', 'eg-tools')
        const download = link(
          'Download .bib',
          'data:application/x-bibtex;charset=utf-8,' + encodeURIComponent(bib),
        )
        download.download = p.id + '.bib'
        actions.append(
          button('Copy citation', (e) => copy(e.currentTarget, citation, 'Citation')),
          button('Copy BibTeX', (e) => copy(e.currentTarget, bib, 'BibTeX')),
          download,
        )
        const caption = make(
          'p',
          'eg-pub',
          p.authors + ' · ' + (p.volume ? 'Shared Zenodo DOI' : 'Zenodo') + ' ',
        )
        caption.append(link(p.doi, url))
        const detail = make('details', 'eg-bib')
        detail.append(make('summary', '', 'View BibTeX'), make('pre', '', bib))
        content.replaceChildren(
          make('p', 'eg-kicker', label),
          make('h3', '', title),
          caption,
          actions,
          detail,
        )
        const related = make('div', 'eg-tools')
        related.append(link(p.volume ? 'Paper ' + p.volume + ' PDF' : 'Paper PDF', pageFor(p.url)))
        if (p.supplement) related.append(link('Supplement PDF', pageFor(p.supplement)))
        if (p.id === 'tide-and-gravity') related.append(link('Verification PDF', 'Verification.pdf'))
        if (p.id === 'i-love-q')
          related.append(link('Previous edition', 'https://doi.org/10.5281/zenodo.25663214'))
        related.append(link('Source repository', p.repository))
        content.append(related)
        all('button', select).forEach((el, i) => el.setAttribute('aria-pressed', String(p === papers[i])))
      }
      if (volumeSet) {
        for (const p of papers) select.append(button('Paper ' + p.volume, () => change(p), 'eg-case'))
        dialog.append(select)
      }
      dialog.append(content)
      change(original)
      dialog.addEventListener(
        'close',
        () => {
          dialog.remove()
          cite.focus({ preventScroll: true })
        },
        { once: true },
      )
      dialog.addEventListener('click', (e) => {
        if (e.target !== dialog) return
        const rect = dialog.getBoundingClientRect()
        if (
          e.clientX < rect.left ||
          e.clientX > rect.right ||
          e.clientY < rect.top ||
          e.clientY > rect.bottom
        )
          dialog.close()
      })
      document.body.append(dialog)
      dialog.showModal()
    }

    // Values in shared URLs are limited to the public control's actual domain.
    // No selector, markup or action comes from a link.
    const fields = new Map()
    const inputs = new Set()
    const register = (key, readValue, apply, valid) => {
      const field = { read: () => String(readValue()), apply, valid }
      field.initial = field.read()
      fields.set(key, field)
    }
    function bind(key, selector) {
      const el = $(selector)
      if (!el) throw Error('Missing guide control ' + selector)
      inputs.add(el)
      function valid(value) {
        if (el.options) return [...el.options].some((o) => o.value === value && !o.disabled)
        if (!/^-?(?:\d+|\d*\.\d+)$/.test(value) || value.length > 24) return false
        const n = Number(value)
        if (
          !Number.isFinite(n) ||
          (el.min !== '' && n < Number(el.min)) ||
          (el.max !== '' && n > Number(el.max))
        )
          return false
        const steps = (n - Number(el.min || 0)) / Number(el.step || 1)
        return el.step === 'any' || Math.abs(steps - Math.round(steps)) < 1e-6
      }
      register(
        key,
        () => el.value,
        (v) => {
          el.value = v
          for (const type of ['input', 'change']) el.dispatchEvent(new Event(type, { bubbles: true }))
        },
        valid,
      )
      // The simulator may already have applied the pressure from a shared hash.
      if (id === 'tide-and-gravity' && key === 'pressure') fields.get(key).initial = el.defaultValue
    }
    function switches(key, selector, attr, active = 'aria-pressed') {
      const buttons = all(selector)
      const value = (b) => (attr ? b.getAttribute(attr) : b.value)
      const pick = () =>
        buttons.find((b) => (active === 'checked' ? b.checked : b.getAttribute(active) === 'true'))
      if (!buttons.length) throw Error('Missing guide choice ' + selector)
      buttons.forEach((b) => inputs.add(b))
      register(
        key,
        () => (pick() ? value(pick()) : ''),
        (v) => {
          const target = buttons.find((b) => value(b) === v)
          if (pick() !== target) target.click()
          else if (active === 'checked') target.dispatchEvent(new Event('change', { bubbles: true }))
        },
        (v) => buttons.some((b) => value(b) === v),
      )
    }
    function memory(key, values) {
      let v = values[0]
      register(
        key,
        () => v,
        (s) => (v = s),
        (s) => values.includes(s),
      )
    }
    const get = (key) => fields.get(key)?.read() || ''
    const number = (key) => Number(get(key))
    const fmt = (n, d = 2) =>
      Number(n).toLocaleString('en-GB', { minimumFractionDigits: d, maximumFractionDigits: d })
    const helpers = { $, all, text, bind, switches, memory, get, number, fmt, github, paper, pageFor }
    const exampleId = reader ? paper.id : id
    const demo = (home || reader) && examples[exampleId]
    const archive = () =>
      github
        ? 'https://evolvion.github.io/' + paper.repository.split('/').at(-1) + '/'
        : 'https://evolvion.si/papers/' + id + '/'
    const local = location.protocol === 'file:'
    if (demo) {
      const spec = demo(helpers)
      const initialURL = new URL(location.href)
      const at = (sel) => $(sel)
      let applying = false,
        frame = 0
      const state = () => Object.fromEntries([...fields].map(([key, f]) => [key, f.read()]))
      // Browsers restore form controls without dispatching input events. Re-run
      // the original model when returning from the reader, even if a restored
      // slider already has the requested value. Keep Reset at the original case.
      const defaults = Object.fromEntries(
        [...fields].map(([key, f]) => {
          const saved = history.state?.egDefaults?.[key]
          return [key, typeof saved === 'string' && f.valid(saved) ? saved : f.initial]
        }),
      )
      const pageState = () => ({ ...history.state, egExample: state(), egDefaults: defaults })
      function apply(values, refresh = false) {
        applying = true
        try {
          for (const [key, f] of fields) {
            if (!Object.hasOwn(values, key)) continue
            const v = String(values[key])
            if ((refresh || v !== f.read()) && f.valid(v)) f.apply(v)
          }
        } finally {
          applying = false
        }
      }
      function restore(url) {
        const values = {}
        for (const [key] of fields) {
          const value = url.searchParams.get('eg-' + key)
          if (value !== null) values[key] = value
        }
        apply(values, true)
      }
      function urlForExample(share = false, reset = false) {
        const url = new URL(share && local ? archive() + (home ? '' : here) : location.href)
        const values = state()
        for (const [k, f] of fields) {
          if (!reset && f.valid(values[k])) url.searchParams.set('eg-' + k, values[k])
          else url.searchParams.delete('eg-' + k)
        }
        if (share) {
          url.hash = id === 'tide-and-gravity' ? 'star/' + Math.round(number('pressure') * 100) : ''
          if (local) url.searchParams.delete('preview')
        }
        return url
      }
      function saveState(reset = false) {
        const url = urlForExample(false, reset)
        if (url.href === location.href) return
        try {
          history.replaceState(pageState(), '', url.href)
        } catch {
          // Local browsers can prohibit file-URL changes. Share uses the public URL.
        }
      }
      const example = make('div', 'eg-ui eg-example', null, { id: 'eg-example' })
      const story = make('div', 'eg-story')
      const lead = make(
        'p',
        'eg-kicker',
        spec.kicker ||
          (paper.volume
            ? 'Paper ' + paper.volume + ' · Worked example'
            : (paper.revised ? 'Revised preprint' : 'Preprint') + ' · ' + dateFor(paper)),
      )
      const question = make(reader ? 'h2' : 'h1', 'eg-question')
      const [plain, accent] = spec.question.split('|')
      question.append(plain)
      if (accent) question.append(make('em', '', accent))
      const context = make('p', 'eg-context', spec.answer)
      story.append(lead, question, context)
      const sources = make('div', 'eg-sources')
      function addSource(title, url) {
        if (!url) return
        const a = link(title, url)
        if (reader && /^#p\d+$/.test(url))
          a.addEventListener('click', () =>
            requestAnimationFrame(() => $('.viewer').scrollIntoView({ block: 'start' })),
          )
        sources.append(a)
      }
      for (const [label, dest] of spec.links || [])
        addSource(label, typeof dest === 'number' ? pageFor(paper.url) + '#page=' + dest : dest)
      const extra = make('details', 'eg-why')
      const why = make('summary', '', spec.scopeTitle || 'Assumptions and evidence')
      extra.append(why, make('p', '', spec.scope))
      if (spec.checks) {
        const checks = make('div', 'eg-sources')
        for (const [label, url] of spec.checks) checks.append(link(label, url))
        extra.append(checks)
      }
      const lab = make('div', 'eg-lab', null, { role: 'group', 'aria-label': spec.label || 'Worked example' })
      const actions = make('div', 'eg-tools')
      const share = button('Copy example link', (e) =>
        copy(e.currentTarget, urlForExample(true).href, 'Example link'),
      )
      share.setAttribute('aria-live', 'polite')
      const reset = button('Reset', () => {
        apply(defaults, true)
        schedule('reset')
      })
      const live = make('div', 'eg-result', null, { 'aria-live': 'polite', 'aria-atomic': 'true' })
      const value = make('strong', 'eg-value')
      const note = make('p', 'eg-note')
      live.append(value, note)
      const tests = []
      for (const [name, opts] of spec.controls || []) {
        const group = make('div', 'eg-group', null, { role: 'group', 'aria-label': name })
        group.append(make('div', 'eg-label', name))
        const choices = make('div', 'eg-choices')
        for (const [label, params] of opts) {
          const b = button(
            label,
            () => {
              apply(params)
              schedule('write')
            },
            'eg-case',
          )
          choices.append(b)
          tests.push([b, params])
        }
        group.append(choices)
        lab.append(group)
      }
      function render() {
        for (const [b, values] of tests) {
          const selected = Object.entries(values).every(([k, v]) => String(v) === get(k))
          b.setAttribute('aria-pressed', String(selected))
        }
        if (spec.result) {
          const [current, detail] = spec.result()
          if (value.textContent !== current) value.textContent = current
          if (note.textContent !== detail) note.textContent = detail
          note.hidden = !detail
        }
        if (spec.volume) {
          paper = papers[Number(get('volume')) - 1] || papers[0]
          activeLinks()
          const target = $('.eg-jump', actions)
          if (target) {
            target.href = paper.page
            target.textContent = 'Open paper ' + paper.volume + ' →'
          }
        }
      }
      const onExample = (el) =>
        inputs.has(el) || inputs.has(el.closest('button')) || (spec.listen && el.closest(spec.listen))
      let pending
      function schedule(mode) {
        if (applying) return
        if (mode) pending = mode
        cancelAnimationFrame(frame)
        frame = requestAnimationFrame(() => {
          render()
          if (pending) saveState(pending === 'reset')
          pending = undefined
        })
      }
      for (const type of ['input', 'change', 'click'])
        main.addEventListener(type, (e) => {
          if (e.target instanceof Element && onExample(e.target))
            schedule(e.target.id === 'reset' ? 'reset' : 'write')
        })
      if (spec.observe) {
        const observer = new MutationObserver(() => schedule())
        for (const target of all(spec.observe))
          observer.observe(target, { subtree: true, characterData: true, childList: true })
      }
      const original = spec.intro && at(spec.intro)
      const native = spec.native && at(spec.native)
      if (original) {
        if (original.id) {
          const marker = make('span', 'eg-marker', null, { id: original.id })
          original.removeAttribute('id')
          story.prepend(marker)
        }
        const headline = $('h1', original)
        if (headline?.id) {
          question.id = headline.id
          headline.removeAttribute('id')
        }
        original.before(example)
        original.hidden = true
        original.dataset.egPrevious = ''
        if (spec.backstory !== false) {
          const originalText = $(spec.text || '.lead', original)
          if (originalText) {
            const more = make('div', 'eg-original')
            more.append(...originalText.childNodes)
            extra.append(more)
          }
        }
        if (spec.compact) original.remove()
      } else main.prepend(example)
      example.append(story)
      if (native) {
        example.classList.add('eg-integrated')
        const before = $(spec.before, native)
        const group = make('div', 'eg-ui eg-native')
        if (spec.result) group.append(live)
        if (spec.reset) {
          const builtIn = at(spec.reset)
          builtIn.classList.add('eg-text')
          actions.append(builtIn, share)
        } else actions.append(reset, share)
        group.append(actions)
        before ? before.before(group) : native.append(group)
        story.append(sources, extra)
      } else {
        const jump = spec.jump ? link(spec.jump[0], spec.jump[1], 'eg-jump') : null
        if (jump) {
          if (reader)
            jump.addEventListener('click', () =>
              requestAnimationFrame(() => $('.viewer')?.scrollIntoView({ block: 'start' })),
            )
          actions.append(jump)
        }
        actions.append(reset, share)
        lab.append(live, actions)
        story.append(sources, extra)
        example.append(lab)
      }
      if (spec.compact) example.classList.add('eg-compact')
      if (spec.decorate) spec.decorate({ example, story, lab, live, extra, make, link, button, schedule })
      if (reader) example.classList.add('eg-volume')
      if (history.state?.egExample) apply(history.state.egExample, true)
      else restore(initialURL)
      render()
      schedule()
      addEventListener('pageshow', (event) => {
        if (event.persisted && history.state?.egExample) apply(history.state.egExample, true)
        schedule()
      })
      addEventListener('pagehide', () => {
        try {
          history.replaceState(pageState(), '')
        } catch {}
      })
    }

    // Preserve native MathML. A formula needs a keyboard stop only when the
    // local column is too narrow. The article itself must never scroll sideways.
    for (const node of all('.bound[aria-label],span.display[aria-label]')) {
      if (!node.hasAttribute('role')) node.setAttribute('role', 'group')
    }
    for (const b of all('button[data-model][aria-label]')) {
      const shown = b.textContent.trim()
      if (!b.getAttribute('aria-label').includes(shown))
        b.setAttribute('aria-label', shown + ' · ' + b.getAttribute('aria-label'))
    }
    const position = $('#passage-location')
    if (position) {
      function namePosition() {
        const label = 'Return to ' + position.textContent.trim()
        if (position.getAttribute('aria-label') !== label) position.setAttribute('aria-label', label)
      }
      new MutationObserver(namePosition).observe(position, {
        childList: true,
        subtree: true,
        characterData: true,
        attributes: true,
        attributeFilter: ['aria-label'],
      })
      namePosition()
    }
    // Safari can ignore max-width on inline MathML. Use a regular scrollable
    // span for long formulas while retaining the original math tree verbatim.
    // Let navigation to a deep anchor finish before measuring MathML. During
    // initial anchor placement Chromium can lay out an entire paper per read.
    function prepareEquations() {
      const formulas = all('main :is(p, li, dd) math[display="inline"]').filter(
        (eq) => !eq.closest('.display, .inline-math, .math-scroll, .equation-scroll, .table-scroll, .scroll'),
      )
      const wide = formulas.filter((eq) => eq.getBoundingClientRect().width > 224)
      for (const eq of wide) {
        const wrapper = make('span', 'eg-equation')
        eq.replaceWith(wrapper)
        wrapper.append(eq)
      }
      const scrollAreas = all(
        'main .scroll, main .table-scroll, main .math-scroll, main .equation-scroll, main .inline-math, main .display, main .table-wrap, main .eg-equation',
      )
      function measure() {
        const widths = scrollAreas.map((item) => [
          item,
          item.clientWidth,
          item.scrollWidth,
          getComputedStyle(item).overflowX,
        ])
        for (const [item, w, full, overflow] of widths) {
          if (!w) continue
          const scrolling = full > w + 1
          if (scrolling && !item.hasAttribute('data-eg-scroll') && item.getAttribute('tabindex') !== '0') {
            if (!['auto', 'scroll'].includes(overflow)) continue
            item.setAttribute('tabindex', '0')
            item.dataset.egScroll = ''
            if (
              (item.tagName === 'DIV' || item.classList.contains('eg-equation')) &&
              !item.hasAttribute('role')
            ) {
              item.setAttribute('role', 'group')
              if (!item.hasAttribute('aria-label'))
                item.setAttribute('aria-label', $('table', item) ? 'Scrollable table' : 'Scrollable equation')
            }
          } else if (!scrolling && item.hasAttribute('data-eg-scroll')) {
            item.removeAttribute('tabindex')
            delete item.dataset.egScroll
          }
        }
      }
      if (scrollAreas.length) {
        let resize = 0
        function requestMeasure() {
          cancelAnimationFrame(resize)
          resize = requestAnimationFrame(measure)
        }
        document.fonts.ready.then(requestMeasure)
        addEventListener('resize', requestMeasure, { passive: true })
        addEventListener('hashchange', requestMeasure)
        main.addEventListener('toggle', requestMeasure, true)
      }
    }
    if (location.hash && document.readyState !== 'complete') {
      window.addEventListener('load', () => requestAnimationFrame(prepareEquations), { once: true })
    } else prepareEquations()
  }
  if (
    document.readyState === 'loading' ||
    (document.readyState === 'interactive' &&
      !performance.getEntriesByType('navigation')[0]?.domContentLoadedEventStart)
  ) {
    document.addEventListener('DOMContentLoaded', run, { once: true })
    // A dynamically loaded Pages script can arrive after DOMContentLoaded in
    // browsers that don't expose navigation timing. run() is idempotent.
    window.addEventListener('load', run, { once: true })
  } else run()
})({
  "id": "tide-and-gravity",
  "title": "Tide and Gravity",
  "papers": [
    {
      "id": "tide-and-gravity",
      "title": "A Sharp Lower Bound on Interior Gravity from a Star’s Tidal Deformability",
      "authors": "Jan Vorel",
      "date": "2026-12-26",
      "doi": "10.5281/zenodo.25658866",
      "url": "Tide-and-Gravity.pdf",
      "repository": "https://github.com/Evolvion/Tide-and-Gravity",
      "page": "index.html"
    }
  ],
  "github": true
}, {
"tide-and-gravity": function ({ bind, switches, text }) {
    bind('pressure', '#pressure')
    switches('layer', 'button[data-layer]', 'data-layer')
    return {
      intro: '#page-star > .intro',
      native: '#page-star .instruments',
      before: '.profile',
      question: 'Can light orbit |inside a star?',
      answer:
        'A weak enough tidal response requires strong gravity inside a spherical fluid star. Change the central pressure to see when the bound guarantees light orbits.',
      links: [
        ['Figure 2', 'letter.html#fig-2'],
        ['PDF p. 3', 3],
        ['Proof steps', '#proof/light'],
      ],
      scope:
        'This example uses one equation of state. A numerical orbit can still exist when the analytic test is inconclusive. The separate radial stability check is for the paper star at central pressure 2.00 in units of ε₀.',
      checks: [
        ['Verification p. 10', 'Verification.pdf#page=10'],
        ['Lean review', '#review'],
      ],
      listen: '[data-pressure], #less, #more',
      observe: '#finding',
      result: () => [
        text('#finding h3'),
        'Tidal response Λ₂ = ' + text('#tide') + ' · Compactness M/R = ' + text('#compact'),
      ],
    }
  }
})
