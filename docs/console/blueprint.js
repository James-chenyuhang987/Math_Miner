// A two-file uncompressed ZIP, so a local file:// session can export a
// complete PaperPlan without a server, third-party libraries or file access.
function paperArchive(goal) {
  const files = MMRoadmap.blueprint(goal);
  const encoder = new TextEncoder();
  const records = [], directory = [];
  let offset = 0;
  const u16 = n => [n & 255, (n >>> 8) & 255];
  const u32 = n => [...u16(n), ...u16(n >>> 16)];
  function crc32(bytes) {
    let c = -1;
    for (const b of bytes) {
      c ^= b;
      for (let bit = 0; bit < 8; bit++) c = (c >>> 1) ^ (c & 1 ? 0xedb88320 : 0);
    }
    return (~c) >>> 0;
  }
  for (const [filename, text] of Object.entries(files)) {
    const name = encoder.encode(filename), bytes = encoder.encode(text);
    const data = [...u16(20), ...u16(0x800), ...u16(0), ...u16(0), ...u16(33),
      ...u32(crc32(bytes)), ...u32(bytes.length), ...u32(bytes.length), ...u16(name.length), ...u16(0)];
    const header = Uint8Array.from([...u32(0x04034b50), ...data, ...name]);
    records.push(header, bytes);
    directory.push(Uint8Array.from([...u32(0x02014b50), ...u16(20), ...data,
      ...u16(0), ...u16(0), ...u16(0), ...u32(0), ...u32(offset), ...name]));
    offset += header.length + bytes.length;
  }
  const size = directory.reduce((n, part) => n + part.length, 0);
  const end = Uint8Array.from([...u32(0x06054b50), ...u32(0), ...u16(directory.length),
    ...u16(directory.length), ...u32(size), ...u32(offset), ...u16(0)]);
  return new Blob([...records, ...directory, end], {type: "application/zip"});
}
if (typeof module !== "undefined") module.exports = paperArchive;
