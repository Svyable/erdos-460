// Exact residue-wheel replay for rough-prefix leakage (offset 1 omitted).
// Every represented endpoint may be lifted to n > D without changing the result.
// Run: node research/rough-prefix-wheel.mjs
import assert from 'node:assert/strict';

const gcd = (a, b) => b ? gcd(b, a % b) : a;
function wheel(D) {
  const primes = [];
  for (let p = 2; p <= D; p++) if (primes.every(q => p % q)) primes.push(p);
  const modulus = primes.reduce((a, b) => a * b, 1);
  let lcm = 1;
  for (let d = 2; d <= D; d++) lcm = lcm * d / gcd(lcm, d);
  assert((D - 1) * lcm < 2 ** 32);
  const sums = new Uint32Array(modulus);
  const active = new Uint8Array(modulus);
  for (let d = 2; d <= D; d++) {
    active.fill(1);
    for (const p of primes) {
      if (p > d) break;
      for (let r = d % p; r < modulus; r += p) active[r] = 0;
    }
    for (let r = 0; r < modulus; r++) if (active[r]) sums[r] += lcm / d;
  }
  return { primes, modulus, lcm, sums };
}

// Independent direct trial-division oracle on all small wheels.
for (let D = 2; D <= 13; D++) {
  const { modulus, lcm, sums } = wheel(D);
  for (let r = 0; r < modulus; r++) {
    const n = modulus * (D + 1) + r;
    let sum = 0;
    for (let d = 2; d <= D; d++) {
      let rough = true;
      for (let t = 2; t <= d; t++) if ((n - d) % t === 0) { rough = false; break; }
      if (rough) sum += lcm / d;
    }
    assert.equal(sums[r], sum);
  }
}
const { primes, modulus, lcm, sums } = wheel(19);
const p = primes.at(-1), q = primes.at(-2);
let zero = 0, first = 0, second = 0;
for (let r = 0; r < modulus; r++) {
  const sum = sums[r];
  if (!sum) { assert.equal(r, 0); zero++; }
  else if (sum === lcm / p) {
    assert.equal(r % (modulus / p), 0);
    first++;
  } else if (sum === lcm / q) second++;
  else assert(sum > lcm / q);
}
assert.deepEqual({ modulus, zero, first, second }, { modulus: 9699690, zero: 1, first: 18, second: 34 });
console.log(JSON.stringify({ modulus, zero, first: [`1/${p}`, first], second: [`1/${q}`, second] }));

// Written general gap: let p>q be the largest two primes <=D, and suppose
// D<q^2. A nonzero residue pattern first leaks at its least missing prime r,
// and its positive mass is >=1/r. Omit p alone to attain 1/p, omit q alone
// to attain 1/q. There are no composite survivors in either construction
// because their least prime factor must be >= the omitted prime. If r=p,
// every smaller prime divides n and p is the only survivor; thus no weight
// lies between these first two levels. CRT determines the two lowest
// classes; this does not bound the full rough sum as n tends to infinity.
