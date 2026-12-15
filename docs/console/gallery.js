(() => {
  const container = document.querySelector(".gallery");
  const studies = [...document.querySelectorAll(".study")];
  const nav = document.querySelectorAll(".gallery-header nav a");
  function fit() {
    if (container.classList.contains("solo")) return;
    for (const study of studies) {
      const stage = study.querySelector(".stage");
      const view = study.querySelector(".mm-view");
      const scale = stage.clientWidth / view.offsetWidth;
      view.style.transform = `scale(${scale})`;
      stage.style.height = Math.ceil(view.offsetHeight * scale) + "px";
    }
  }
  function show() {
    const choice = location.hash.slice(1);
    const match = studies.find(s => s.querySelector(".mm-view").dataset.design === choice);
    container.classList.toggle("solo", !!match);
    for (const study of studies) {
      const stage = study.querySelector(".stage");
      stage.inert = !match;
      study.hidden = !!match && study !== match;
      stage.style.height = "";
      study.querySelector(".mm-view").style.transform = "";
    }
    for (const link of nav) {
      if (link.hash === (match ? location.hash : "#compare")) link.setAttribute("aria-current", "page");
      else link.removeAttribute("aria-current");
    }
    fit();
    window.scrollTo(0, 0);
  }
  const observer = new ResizeObserver(fit);
  for (const study of studies) observer.observe(study.querySelector(".mm-view"));
  observer.observe(container);
  window.addEventListener("hashchange", show);
  show();
})();
