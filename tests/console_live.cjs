// Optional Playwright check. Only the CLI writes to the disposable odd-sum run.
"use strict";
const { chromium } = require("playwright");
const assert = require("node:assert/strict");
const { spawn, execFileSync } = require("node:child_process");
const fs = require("node:fs");
const os = require("node:os");
const path = require("node:path");
const { once } = require("node:events");
const { createInterface } = require("node:readline");

const cwd = path.resolve(__dirname, "..");
const command = (...args) => JSON.parse(execFileSync("python3", ["-m","math_miner", ...args],
  {cwd,encoding:"utf8",timeout:120000}));

async function exercise(page, local, run) {
  const errors = [];
  page.on("pageerror",e=>errors.push(e.message));
  page.setDefaultTimeout(15000);
  await page.goto(local);
  const status = text => page.locator("#run-notice").getByText(text).waitFor();
  await status(/下一块推荐/);
  assert.match(await page.locator(".hero").innerText(),/前 n 个正奇数的和/);
  assert.match(await page.locator(".hero-meta").innerText(),/0 \/ 3/);

  const job = command("claim",run,"desk-test");
  await page.locator(".node-panel").getByText(/desk-test/).waitFor();
  const response = await page.request.get(local+"run.json");
  assert.equal(response.status(),200);
  const body = await response.text();
  assert.ok(!body.includes(job.token) && !body.includes(run));
  assert.equal((await page.request.get(local+"run.json",{headers:{Origin:"https://example.org"}})).status(),403);
  assert.equal((await page.request.get(local+"case.json")).status(),404);
  assert.equal((await page.request.post(local+"run.json")).status(),501);

  await page.locator('[data-do="live"]').click();
  assert.match(await page.locator(".hero").innerText(),/#732/);
  await page.locator('[data-do="live"]').click();
  await status(/desk-test/);
  command("release",run,job.block,job.token);
  await status(/尚无已领取/);
  command("replay",run,"examples/odd-sum/proofs","--jobs","2");
  await status(/已全部通过/);
  assert.match(await page.locator(".hero-meta").innerText(),/3 \/ 3/);
  assert.doesNotMatch(await page.locator(".hero").innerText(),/已整案验收/);
  await page.getByRole("link",{name:"成果",exact:true}).click();
  await page.getByRole("heading",{name:"成果",exact:true}).waitFor();
  const links = page.locator("details[open] .archive-links");
  const solutionUrl = new URL(await links.getByRole("link",{name:"Lean 成品"}).getAttribute("href"),local);
  const solution = await page.request.get(solutionUrl.href);
  assert.equal(solution.status(),200);
  assert.match(await solution.text(),/theorem Sharp732\.exact_constant/);
  const receiptUrl = new URL(await links.getByRole("link",{name:"验收回执"}).getAttribute("href"),local);
  const receipt = await page.request.get(receiptUrl.href);
  assert.equal(receipt.status(),200);
  assert.ok((await receipt.json()).targets.includes("Sharp732.exact_constant"));
  assert.equal((await page.request.get(local+"verified/erdos-732-sharp/history.json")).status(),404);
  assert.equal((await page.request.get(local+"verified/local-run/input/receipt.json")).status(),404);
  await page.getByRole("link",{name:"证明工作台"}).click();

  // Tampering with the temporary snapshot must stop status refresh.
  fs.appendFileSync(path.join(run,"input","source.md"),"\n");
  await status(/读取运行失败.*上次读取结果/);
  assert.match(await page.locator(".hero-meta").innerText(),/3 \/ 3/);
  assert.deepEqual(errors,[]);
}

(async()=>{
  const temp = fs.mkdtempSync(path.join(os.tmpdir(),"math-miner-console-"));
  const run = path.join(temp,"run");
  let server, browser;
  try {
    command("prepare","examples/odd-sum",run);
    browser = await chromium.launch({executablePath:process.env.PLAYWRIGHT_CHROMIUM_EXECUTABLE_PATH});
    server = spawn("python3",["-m","scripts.console",run,"--port","0"],{cwd,stdio:["ignore","pipe","inherit"]});
    const lines=createInterface({input:server.stdout});
    const [local]=await Promise.race([
      once(lines,"line",{signal:AbortSignal.timeout(15000)}),
      once(server,"exit").then(([code])=>{throw new Error("Server exited with code "+code);})
    ]);
    assert.match(local,/^http:\/\/127\.0\.0\.1:\d+\/$/);
    await exercise(await browser.newPage(),local,run);
    console.log("Read-only run: claim, release, Lean replay, snapshot failure and access checks passed.");
  } finally {
    if (server && server.exitCode===null && server.pid) {
      const stopped=once(server,"exit");
      server.kill("SIGINT");
      await stopped;
    }
    if (browser) await browser.close();
    fs.rmSync(temp,{recursive:true,force:true});
  }
})().catch(e=>{console.error(e);process.exitCode=1;});
