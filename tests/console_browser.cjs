// Optional Playwright check. Serves no HTTP and only visits the local study.
"use strict";
const { chromium } = require("playwright");
const { pathToFileURL } = require("node:url");
const path = require("node:path");
const assert = require("node:assert/strict");
const pageUrl = pathToFileURL(path.resolve(__dirname, "../docs/console/designs.html")).href;
const designs = ["graph", "queue", "notes", "board"];

async function check(page) {
  const errors = [];
  page.on("pageerror", e => errors.push(e.message));
  page.on("request", req => {
    if (!req.url().startsWith("file:")) errors.push(req.url());
  });
  page.setDefaultTimeout(5000);
  await page.goto(pageUrl);
  assert.equal(await page.locator(".caption:visible").count(), 4);
  const current = page.locator(".study:visible .mm-view");
  const action = name => current.locator(`[data-act="${name}"]`);
  const open = async name => {
    await page.locator(`nav a[href="#${name}"]`).click();
    await page.locator(`[data-design="${name}"]`).waitFor({state: "visible"});
    assert.equal(await current.count(), 1);
  };
  await page.locator('.caption[href="#graph"]').click();
  await current.locator(".mm-graph").waitFor();
  assert.equal(await current.locator(".mm-dot").count(), 22);
  assert.equal(await current.locator(".mm-edges path").count(), 23);
  await current.locator('.mm-dot[data-act="pick:22"]').click();
  assert.equal(await current.locator(".mm-inspector h3").textContent(), "极限合成");
  assert.equal(await current.locator(".mm-assignment").count(), 0);
  await current.locator(".mm-next").click();
  assert.equal(await current.locator(".mm-inspector h3").textContent(), "分拆编码");
  await current.locator('[data-change="target"]').selectOption("3");
  await action("assign:16").click();
  assert.match(await current.locator(".mm-slot").last().textContent(), /分拆编码/);
  await open("queue");
  await action("filter:running").click();
  assert.equal(await current.locator(".mm-task-row").count(), 3);
  await action("release:16").click();
  assert.equal(await current.locator(".mm-task-row").count(), 2);
  await action("filter:pending").click();
  await current.locator('[data-change="order"]').selectOption("plan");
  assert.match(await current.locator(".mm-task-row").first().textContent(), /选取平面阶/);
  await action("page:1").click();
  assert.equal(await current.locator(".mm-task-row").count(), 3);
  await open("notes");
  await action("chapter:lower").click();
  assert.equal(await current.locator(".mm-reading h3").textContent(), "选取平面阶");
  await action("assign:15").click();
  await action("chapter:common").click();
  await action("pick:22").first().click();
  assert.match(await current.locator(".mm-proposition").textContent(), /1\/2/);
  await open("board");
  await action("reset").click();
  await current.locator('[data-drag="16"]').dragTo(current.locator('[data-drop="3"]'));
  assert.match(await current.locator(".mm-slot").last().textContent(), /分拆编码/);
  await current.locator('.mm-ticket[data-act="pick:16"]').click();
  assert.equal(await current.locator('[role="dialog"]').count(), 1);
  await page.keyboard.press("Escape");
  assert.equal(await current.locator('[role="dialog"]').count(), 0);
  await current.locator('.mm-ticket[data-act="pick:15"]').click();
  await action("assign:15").click();
  assert.equal(await action("fill").isDisabled(), true);
  await action("board:done:1").click();
  await open("graph");
  for (let i = 0; i < 10; i++) {
    if (await action("fill").isEnabled()) await action("fill").click();
    await action("step").click();
  }
  assert.equal(await current.locator('[role="progressbar"]').first().getAttribute("aria-valuenow"), "100");
  assert.equal(await action("step").isDisabled(), true);
  assert.equal(await current.locator(".mm-dot.mm-done").count(), 22);
  await action("reset").click();
  for (const width of [320, 390, 600, 736, 768, 900, 1024, 1440]) {
    await page.setViewportSize({ width, height: 880 });
    for (const name of designs) {
      await open(name);
      if (width === 736 && name === "graph") {
        await current.locator('.mm-dot[data-act="pick:10"]').click();
      }
      const audit = await current.evaluate(el => {
        const exceeds = elem => elem.scrollWidth > elem.clientWidth + 1;
        const outside = [...el.querySelectorAll("button:not(.mm-dot),select,.mm-slot-body,.mm-panel,.mm-tabs,.mm-assignment,.mm-refs")]
          .filter(node => node.clientWidth && exceeds(node))
          .map(node => node.className + " " + node.textContent.trim());
        // Labels intentionally extend past their circular buttons.
        const marks = [...el.querySelectorAll(".mm-dot span,.mm-dot i")].filter(n => n.clientWidth);
        for (const item of marks.filter(n => n.matches("span"))) {
          const a = item.getBoundingClientRect();
          for (const mark of marks.filter(n => n !== item)) {
            const b = mark.getBoundingClientRect();
            if (a.left < b.right && a.right > b.left && a.top < b.bottom && a.bottom > b.top)
              outside.push(item.textContent + " overlaps " + mark.parentNode.textContent);
          }
        }
        return {
          page: exceeds(document.documentElement), view: exceeds(el), outside,
          unnamed: [...el.querySelectorAll("button,select")].filter(b => !b.textContent.trim() && !b.getAttribute("aria-label")).length,
        };
      });
      assert.deepEqual(audit, {page:false,view:false,outside:[],unnamed:0}, `${name} at ${width}: ${JSON.stringify(audit)}`);
      if (width === 736 && name === "graph") await action("reset").click();
      if (width === 320 && name === "graph") {
        await current.locator('[data-change="jump"]').selectOption("22");
        assert.equal(await current.locator(".mm-inspector h3").textContent(), "极限合成");
        await action("reset").click();
      }
      if (width === 320 && name === "board") {
        await current.locator('[data-drag="15"]').click();
        await action("assign:15").click();
        await action("reset").click();
      }
    }
  }
  assert.deepEqual(errors, []);
}

(async () => {
  const browser = await chromium.launch({executablePath: process.env.PLAYWRIGHT_CHROMIUM_EXECUTABLE_PATH});
  try {
    for (const colorScheme of ["light", "dark"]) {
      const page = await browser.newPage({colorScheme, hasTouch: colorScheme === "dark"});
      await check(page);
      await page.close();
      console.log("Console interaction and responsive layout passed", colorScheme);
    }
  } finally {
    await browser.close();
  }
})().catch(e => { console.error(e); process.exitCode = 1; });
