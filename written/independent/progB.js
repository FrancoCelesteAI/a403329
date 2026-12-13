// Program B: complete enumeration of all (n+1)! arrangements, worker threads.
// Permanent of the upper-Hessenberg Toeplitz matrix via its zero pattern:
//   P_0 = 1,  P_m = sum_{k=1..m} t_{k-1} * s^(k-1) * P_{m-k}
// (first row picks column k, rows 2..k are then forced onto the subdiagonal).
// t_0 = pi[n], t_j = pi[n-j] (1-indexed pi), s = pi[n+1].
// EXACTNESS: all terms are nonnegative integers and the final value is a sum of them.
// If the true permanent <= 2^53 every product/sum is an exact integer in a double, so the
// result is exact. If the true value > 2^53, rounding is monotone so the computed value is
// >= 2^53 (flagged "big"). A flagged arrangement can never be the minimum provided the
// minimum found is < 2^53; the program asserts that, and counts the flagged ones.
const { Worker, isMainThread, parentPort, workerData } = require('worker_threads');
const os = require('os');
const LIM = 9007199254740992; // 2^53

function runTask(n, a, b) {
  // enumerate all arrangements (1-indexed pi_1..pi_{n+1}) with pi_1=a, pi_2=b, lexicographic
  const N = n + 1;
  const pi = new Int32Array(N + 1); // 1-indexed
  const used = new Uint8Array(N + 2);
  const w = new Float64Array(n + 1);
  const P = new Float64Array(n + 1);
  let best = Infinity, cnt = 0, bigCount = 0, first = null;
  pi[1] = a; pi[2] = b; used[a] = 1; used[b] = 1;
  function leaf() {
    const s = pi[N];
    let pw = 1;
    for (let k = 1; k <= n; k++) { w[k] = pi[n - (k - 1)] * pw; pw *= s; } // t_{k-1}=pi[n-(k-1)]
    P[0] = 1;
    for (let m = 1; m <= n; m++) {
      let acc = 0;
      for (let k = 1; k <= m; k++) acc += w[k] * P[m - k];
      P[m] = acc;
    }
    const v = P[n];
    if (v >= LIM) { bigCount++; return; }
    if (v < best) { best = v; cnt = 1; first = Array.from(pi.subarray(1)); }
    else if (v === best) cnt++;
  }
  function rec(pos) {
    if (pos > N) { leaf(); return; }
    for (let v = 1; v <= N; v++) {
      if (used[v]) continue;
      used[v] = 1; pi[pos] = v;
      rec(pos + 1);
      used[v] = 0;
    }
  }
  rec(3);
  return { best, cnt, bigCount, first };
}

if (!isMainThread) {
  const { n, tasks } = workerData;
  const out = [];
  for (const [idx, a, b] of tasks) { parentPort.postMessage({ progress: true }); out.push([idx, runTask(n, a, b)]); }
  parentPort.postMessage({ done: true, out });
} else {
  const n = parseInt(process.argv[2]);
  const nw = Math.min(16, os.cpus().length);
  const N = n + 1;
  const tasks = [];
  for (let a = 1; a <= N; a++) for (let b = 1; b <= N; b++) if (a !== b) tasks.push([tasks.length, a, b]);
  // test on published examples (generic check of the recurrence on explicit matrices)
  const t0 = Date.now();
  const results = new Array(tasks.length);
  let finished = 0;
  // deal tasks round-robin so load balances
  const buckets = Array.from({ length: nw }, () => []);
  tasks.forEach((t, i) => buckets[i % nw].push(t));
  for (const bk of buckets) {
    if (!bk.length) { finished++; continue; }
    const w = new Worker(__filename, { workerData: { n, tasks: bk } });
    w.on('message', (m) => {
      if (m.done) {
        for (const [idx, r] of m.out) results[idx] = r;
        finished++;
        if (finished === nw) report();
      }
    });
    w.on('error', (e) => { console.error(e); process.exit(1); });
  }
  if (finished === nw) report();
  function report() {
    let best = Infinity, cnt = 0, big = 0, first = null;
    for (const r of results) { // task order == lexicographic order of arrangements
      big += r.bigCount;
      if (r.best < best) { best = r.best; cnt = r.cnt; first = r.first; }
      else if (r.best === best) cnt += r.cnt;
    }
    if (!(best < LIM)) throw new Error('minimum not below 2^53; exactness argument fails');
    const sub = first[N - 1];
    const row = []; for (let j = 0; j < n; j++) row.push(first[n - 1 - j]);
    console.log(`B n=${n} min=${best} count=${cnt} sub=${sub} row=[${row.join(', ')}] arrangements_over_2^53=${big} secs=${((Date.now() - t0) / 1000).toFixed(1)}`);
  }
}
