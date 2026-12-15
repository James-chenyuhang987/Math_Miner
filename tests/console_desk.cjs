// Optional Playwright integration test. Use a separate browser profile and
// temporary directory, never an actual user's storage or proof queue.
"use strict";
const {chromium} = require("playwright");
const assert = require("node:assert/strict");
const {pathToFileURL} = require("node:url");
const path = require("node:path");
const {readFileSync} = require("node:fs");
const home = pathToFileURL(path.resolve(__dirname,"../docs/console/index.html")).href;
const failures = [];

async function audit(page, note) {
  const issues = await page.evaluate(() => {
    const issues = [];
    if (document.documentElement.scrollWidth > innerWidth) issues.push("page");
    for (const el of document.querySelectorAll("button:not(.star),select,.tile,dialog,.modal-head,.position-options,.overview,.nav-shell,.section-bar,.node-panel,.small-equation,.plan-info,.order")) {
      if (el.clientWidth && el.scrollWidth > el.clientWidth + 1) issues.push(el.className+" "+el.textContent.slice(0,30));
    }
    const nodes = [...document.querySelectorAll(".star i, .star span")].filter(n=>n.clientWidth);
    for (const el of nodes.filter(n=>n.matches("span"))) {
      const r=el.getBoundingClientRect();
      for (const other of nodes.filter(n=>n!==el)) {
        const s=other.getBoundingClientRect();
        if (s.right>r.left && s.left<r.right && s.top<r.bottom && s.bottom>r.top)
          issues.push(el.textContent+" overlaps "+other.parentNode.textContent);
      }
    }
    for (const b of document.querySelectorAll("button")) {
      if (!b.textContent.trim() && !b.getAttribute("aria-label")) issues.push("unlabelled action");
    }
    return issues;
  });
  assert.deepEqual(issues,[],note+": "+JSON.stringify(issues));
}

async function checkDesk(browser, mobile) {
  const page = await browser.newPage({hasTouch: mobile,viewport:{width:mobile?375:1280, height:890}});
  page.setDefaultTimeout(5000);
  page.on("pageerror",e=>failures.push(String(e)));
  page.on("request",req=>{if (!/^(file|blob):/.test(req.url())) failures.push(req.url());});
  const get = selector=>page.locator(selector);
  const act = (command,base="")=>get(base+' [data-do="'+command+'"]').first().click();
  const read = selector=>get(selector).innerText();
  const nav = async name=>{
    await get('[data-route="'+name+'"]').click();
    await get('[aria-current=page][data-route="'+name+'"]').waitFor();
  };
  await page.goto(home);
  assert.match(await read(".hero h1"),/#732/);
  assert.match(await read(".next h2"),/#607/);
  assert.match(await read(".next .goal-kind"),/本地待证/);
  assert.match(await read(".next .small-equation"),/G\(n\)/);
  assert.match(await read(".hero-meta"),/22 \/ 22/);
  assert.equal(await get(".star").count(),22);
  await act("detail:erdos-607");
  assert.match(await read("dialog"),/Miner733.erdos_733/);
  assert.match(await read("dialog .steps"),/依赖 01/);
  assert.match(await read("dialog .join-steps"),/02、03/);
  assert.equal(await get("dialog .sources a").first().getAttribute("href"),"https://www.erdosproblems.com/607");
  await act("ref:erdos-733-lower:Lower733.finite_both","dialog");
  assert.match(await read("dialog"),/Lower733\.finite_both/);
  assert.match(await read("dialog .theorem-context"),/d\(n\) 允许只选部分直线/);
  assert.match(await read("dialog"),/SHA-256/);
  await act("close");
  await nav("discover");
  assert.equal(await get(".pick").count(),4);
  await audit(page,"problem list");
  await get("#ep-query").fill("https://www.erdosproblems.com/716");
  assert.equal(await get(".pick").count(),1);
  await act("prioritize:erdos-716");
  await page.reload();
  await nav("desk");
  assert.match(await read(".next h2"),/#716/);
  await nav("plan");
  await act("defer:erdos-716");
  await nav("discover");
  await get("#ep-query").fill("#733");
  assert.match(await read(".unknown"),/相关归档/);
  await act("new-problem:733");
  assert.equal(await get("input[name=source]").inputValue(),"https://www.erdosproblems.com/733");
  await get("[name=statement]").fill("待核对新目标。");
  await get('input[value="current"]').check();
  await get("form [type=submit]").click();
  assert.equal(await read(".hero h1"),"Erdős #733");
  await nav("plan");
  await get('[data-do^="remove:"]').first().click();
  await get(".danger").click();
  await nav("results");
  await get("#query").fill("Sharp732.exact_constant");
  await get(".library-target").click();
  await get("dialog .primary").click();
  await nav("desk");
  if (!mobile) {
    await act("node:16",".sky");
    assert.match(await read(".node-panel"),/分拆编码/);
  } else {
    await get(".jump select").selectOption("16");
  }
  await act("node-info");
  assert.match(await read("dialog"),/Sharp732.encoded/);
  await act("target:Sharp732.encoded");
  assert.match(await read(".hero"),/余数向量/);
  await act("targets");
  assert.equal(await get(".target-list .library-target").count(),14);
  await act("target:Sharp732.exact_constant");
  await act("mode:bars");
  assert.equal(await get(".task").count(),22);
  await act("mode:graph");
  await act("add");
  const title = '角与三角形 <b>测试</b>';
  const statement = '任取 n > 1，若 x < n，则 x + 1 ≤ n。\n限定 x ∈ ℤ，n ∈ ℕ。';
  await get('[name=title]').fill("  ");
  await get('[name=statement]').fill(statement);
  await get("form [type=submit]").click();
  await get("#form-error").waitFor();
  await get('[name=title]').fill(title);
  await get('[name=source]').fill("引理 1 · 本地");
  await get('[name=steps]').fill("证明 x + 1 ≤ n。\n处理边界条件。");
  await get("#dependencies summary").click();
  await get('[data-step="1"][data-prior="1"]').click();
  assert.match(await read("#edge-count"),/1 条/);
  await audit(page,"form");
  await get("form [type=submit]").click();
  assert.match(await read(".next h2"),/角与三角形 <b>测试<\/b>/);
  assert.equal(await get(".next h2 b").count(),0);
  await page.reload();
  assert.equal(await read(".next h2"),title);
  await get(".next .accent").click();
  assert.equal(await read(".hero .statement"),statement);
  assert.equal(await get(".steps li").count(),2);
  assert.match(await read(".steps"),/依赖 01/);
  await page.reload();
  assert.equal(await read(".hero h1"),title);
  assert.match(await read(".hero"),/尚未运行 Lean/);
  await get('.hero [data-do^="edit:"]').click();
  assert.match(await read("#edge-count"),/1 条/);
  await get('[name=steps]').fill("固定 n。\n证明 x + 1 ≤ n。\n处理边界条件。");
  await get("#dependencies summary").click();
  assert.equal(await get('[data-step="2"][data-prior="2"]').getAttribute("aria-pressed"),"true");
  await get('[name=steps]').fill("证明 x + 1 ≤ n。\n处理边界条件。");
  assert.equal(await get('[data-step="1"][data-prior="1"]').getAttribute("aria-pressed"),"true");
  await get('[name=title]').fill("自建命题");
  await get("form [type=submit]").click();
  assert.equal(await read(".hero h1"),"自建命题");
  assert.match(await read(".join-steps"),/由 02 合成/);
  const z = page.waitForEvent("download");
  await get('.hero [data-do^="zip:"]').click();
  const zip=await z;
  assert.match(zip.suggestedFilename(),/\.zip$/);
  assert.ok(readFileSync(await zip.path()).includes(Buffer.from("case.json")));
  await act("add");
  await get('[name=title]').fill("证明计划第二项");
  await get('[name=statement]').fill("∀ n, n = n");
  await get('input[value="last"]').check();
  await get("form [type=submit]").click();
  await get(".plan-row").first().waitFor();
  await audit(page,"plan");
  assert.equal(await get(".plan-row").count(),5);
  // Removing the current custom entry promoted #607, so after browsing the
  // archive it sits at the end of the queue and #745 is now in second place.
  assert.match(await get(".plan-rows h3").first().innerText(),/#733/);
  await act("raise:suggested-745");
  assert.ok(await get('[data-do="raise:suggested-745"]').isDisabled());
  await act("lower:suggested-745");
  await act("raise:suggested-745");
  assert.match(await get(".plan-rows h3").first().innerText(),/#745/);
  const download = page.waitForEvent("download");
  await act("backup");
  const copy=await download;
  const data=readFileSync(await copy.path());
  assert.equal(JSON.parse(data).drafts.length,2);
  await get('[data-do^="remove:"]').first().click();
  await act("close");
  assert.equal(await get(".plan-row").count(),5);
  await get('[data-do^="remove:"]').first().click();
  await get(".danger").click();
  assert.equal(await get(".plan-row").count(),4);
  await get("#import").setInputFiles({name:"test.json",mimeType:"application/json",buffer:data});
  await act("confirm-import");
  assert.equal(await get(".plan-row").count(),5);
  await nav("desk");
  assert.equal(await read(".hero h1"),"自建命题");
  assert.match(await read(".next h2"),/#745/);
  await act("start:suggested-745");
  assert.match(await read(".hero"),/联合依分布收敛/);
  await nav("results");
  await get("#query").fill("");
  assert.equal(await read("main h1"),"成果");
  assert.match(await read("#result-count"),/28 个案例 · 323 项已验收定理/);
  assert.equal(await get("details").count(),28);
  assert.equal(await get("details[open]").count(),1);
  await get("#query").fill("#607");
  assert.match(await read("#result-count"),/0 项已验收定理/);
  assert.match(await read("#matches"),/没有匹配的定理/);
  await get("#query").fill("Dense733.same_rate");
  assert.match(await read("#result-count"),/1 个案例 · 1 项已验收定理/);
  const archivePath = "../../verified/erdos-733-dense/";
  assert.equal(await get("details[open] .archive-links a").first().getAttribute("href"),archivePath+"Solution.lean");
  assert.equal(await get("details[open] .archive-links a").last().getAttribute("href"),archivePath+"receipt.json");
  const receipt = JSON.parse(readFileSync(new URL(archivePath+"receipt.json",home),"utf8"));
  assert.equal(receipt.status,"verified");
  assert.ok(receipt.targets.includes("Dense733.same_rate"));
  await get(".library-target").click();
  assert.match(await read("dialog"),/Tendsto/);
  assert.equal(await get("dialog .archive-links a").count(),2);
  await get("dialog .primary").click();
  assert.match(await read(".hero"),/Dense733.same_rate/);
  assert.match(await read(".hero .theorem-context"),/例外点/);
  await audit(page, "archived detail");
  if (!mobile) {
    assert.equal(await get(".auto-scroll .star").count(),22);
    await act("node:1",".sky");
    assert.match(await read(".node-panel"),/证明块 01/);
  }
  await page.goto(home+"#library");
  await get('[aria-current=page][data-route="results"]').waitFor();
  await get("#query").fill("Sharp732.exact_constant");
  await get(".library-target").click();
  await get("dialog .primary").click();
  for (const w of [320,390,480,660,690,768,804,920,1024,1280,1536]) {
    await page.setViewportSize({width:w,height:880});
    await audit(page,"home "+w+" touch="+mobile);
    await act("add");
    await audit(page,"form "+w);
    await act("close");
  }
  await nav("results");
  await get("#query").fill("");
  for (const w of [320,768,1320]) {
    await page.setViewportSize({width:w,height:880});
    await audit(page,"results "+w+" touch="+mobile);
  }
  await page.close();
}
(async()=>{
  const browser=await chromium.launch({executablePath:process.env.PLAYWRIGHT_CHROMIUM_EXECUTABLE_PATH});
  try {
    await checkDesk(browser,false);
    await checkDesk(browser,true);
    assert.deepEqual(failures,[]);
    console.log("Theorem desk: local persistence, editing, ordering, drafts, receipts, import/export and responsive checks passed.");
  } finally { await browser.close(); }
})().catch(e=>{console.error(e);process.exitCode=1;});
