import assert from "node:assert/strict";
const primes = [2, 3, 5, 7, 11];
let wheels = 0, signs = 0, offsets = 0;
for (let mask = 0; mask < 2 ** primes.length; mask++) {
  const ps = primes.filter((_, j) => (mask >> j) & 1);
  const P = ps.reduce((a, p) => a * p, 1);
  let sum = 0;
  for (let k = 0; k < P; k++)
    sum += ps.reduce((a, p) => a * (k % p === 0 ? p - 1 : 1), 1);
  assert.equal(sum, ps.reduce((a, p) => a * 2 * (p - 1), 1));
  wheels++;
}
for (let A = 1; A <= 10; A++) {
  let common = 1n;
  for (let a = A; a < 2 * A; a++) common *= BigInt(a);
  for (let mask = 0; mask < 2 ** A; mask++) {
    let mass = 0n, prefix = 0n, B = 0n;
    for (let j = 0; j < A; j++) {
      const s = ((mask >> j) & 1) ? 1n : -1n;
      prefix += s;
      if (prefix > B) B = prefix;
      if (-prefix > B) B = -prefix;
      mass += s * (common / BigInt(A + j));
    }
    assert((mass < 0n ? -mass : mass) <= B * (common / BigInt(A)));
    signs++;
  }
}
const prime = p => {
  for (let k = 2; k * k <= p; k++) if (p % k === 0) return false;
  return p >= 2;
};
const survives = (m, t) => {
  for (let p = 2; p <= t; p++) if (prime(p) && m % p === 0) return 0;
  return 1;
};
for (let A = 1; A <= 30; A++)
  for (let n = 2 * A; n <= 2 * A + 200; n++)
    for (let a = A; a < 2 * A; a++) {
      const m = n - a;
      const lo = survives(m, 2 * A - 1), actual = survives(m, a), hi = survives(m, A);
      assert(lo <= actual && actual <= hi);
      offsets++;
    }
assert.equal(3n - 2n, 1n); // (+1,-1) on [2,4): numerator at denominator 6
console.log(JSON.stringify({wheels, signs, offsets}));
