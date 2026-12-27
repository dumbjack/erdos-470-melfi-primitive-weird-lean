# Erdős Problem 470 — Melfi's Conditional Infiniteness of Primitive Weird Numbers (Lean 4)

Self-contained Lean 4 formalization by **Gemini Neon** of `Erdos470.erdos_470.variants.prime_gap_imp_inf_prim_weird` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/cb7ce829bfba29dc3254fc8d616ea4e2d39a493a/FormalConjectures/ErdosProblems/470.lean) (reference commit `cb7ce829bfba29dc3254fc8d616ea4e2d39a493a`).

- **Author / Maintainer**: 洪浩淼 (Hong Haomiao, `@dumbjack`)
- **Formalized by**: Gemini Neon
- **Original paper**: Giuseppe Melfi, *On the conditional infiniteness of primitive weird numbers*, J. Number Theory **147** (2015), 508–514 ([Me15], Theorem 1).

## Target Theorem

```lean
theorem Erdos470.erdos_470.variants.prime_gap_imp_inf_prim_weird :
    (∀ᶠ n in Filter.atTop, primeGap n < √ (n.nth Nat.Prime) / 10) →
      Set.Infinite {n | PrimitiveWeird n}
```

## Proof Overview

1. **Melfi's Theorem 1**: For $k \ge 6$ and positive odd integers $a, b$ with $b + 3 < a$ and $a^2 < 2^{k-1}$, if $p = 2^{k+2} - a$ and $q = 2^{k+2} + b$ are primes, then $n = 2^k p q$ is a primitive weird number:
   - Its abundance is $\Delta(n) = \sigma(n) - 2n = 2^{k+1}(a - b - 3) + (a - 1)(b + 1) > 0$, so $n$ is abundant.
   - Its maximal proper divisors $2^k q$, $2^k p$, and $2^{k-1} p q$ are all strictly deficient, so no proper divisor of $n$ is abundant (hence none is weird).
   - Since $\Delta(n) < pq$, any subset of proper divisors summing to $\Delta(n)$ lies in $I_h = [hp, hq + 2^{k+1} - 1]$ for some $h \in \mathbb{N}$, whereas setting $h^* = \frac{a-b}{2} - 2$ gives $\max I_{h^*} < \Delta(n) < \min I_{h^* + 1}$, proving $n$ is not pseudoperfect.
2. **Infiniteness from the Prime Gap Hypothesis**: For arbitrarily large odd $k = 2t + 1$, the hypothesis $p_{n+1} - p_n < \frac{1}{10}\sqrt{p_n}$ guarantees a prime $q = 2^{k+2} + b$ with $10b < 3 \cdot 2^t$ and a prime $p = 2^{k+2} - a$ with $b + 3 < a < 2^t = 2^{(k-1)/2}$, producing infinitely many primitive weird numbers $2^k p q$.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution` (0 errors, 0 warnings, 0 `sorry` in `Solution.lean`)
- **Axioms**: `[propext, Classical.choice, Quot.sound]`
- **Parity**: `set_option pp.all true` 0-diff match between `Challenge` and `Solution` on `primeGap`, `Erdos470.PrimitiveWeird`, and `Erdos470.erdos_470.variants.prime_gap_imp_inf_prim_weird`.

## License

Apache-2.0 (see `LICENSE`).
