/-
Copyright 2026 The Formal Conjectures Authors / 洪浩淼 (Hong Haomiao).
Formalized by Gemini Neon.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

/--
The prime gap: the difference between the $n+1$-th and $n$-th prime.
-/
noncomputable def primeGap (n : ℕ) : ℕ := (n + 1).nth Nat.Prime - n.nth Nat.Prime

namespace Erdos470

/--
Primitive weird numbers are weird numbers such that no proper divisor of $n$ are weird.
-/
def PrimitiveWeird : Set ℕ := {n | n.Weird ∧ ∀ d ∈ n.properDivisors, ¬d.Weird}

/-! ### Part 1: Divisor Sum Identities and Abundance Monotonicity -/

private lemma sum_divisors_eq_sigma (n : ℕ) :
    ∑ d ∈ n.divisors, d = ArithmeticFunction.sigma 1 n := by
  simp [ArithmeticFunction.sigma_apply]

private lemma sum_divisors_mul_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  simp only [sum_divisors_eq_sigma]
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

private lemma sum_divisors_two_pow (k : ℕ) :
    ∑ d ∈ (2 ^ k).divisors, d = 2 ^ (k + 1) - 1 := by
  rw [Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
    omega

private lemma sum_divisors_prime {p : ℕ} (hp : Nat.Prime p) :
    ∑ d ∈ p.divisors, d = p + 1 := by
  rw [hp.divisors, Finset.sum_pair hp.ne_one.symm]
  ring

private lemma sum_properDivisors_add_self {n : ℕ} (_hn : n ≠ 0) :
    (∑ d ∈ n.properDivisors, d) + n = ∑ d ∈ n.divisors, d :=
  Nat.sum_divisors_eq_sum_properDivisors_add_self.symm

private lemma abundant_iff_two_mul_lt_sum_divisors {n : ℕ} (hn : n ≠ 0) :
    n.Abundant ↔ 2 * n < ∑ d ∈ n.divisors, d := by
  unfold Nat.Abundant
  have h := sum_properDivisors_add_self hn
  omega

private lemma abundant_of_dvd_abundant {d m : ℕ} (hdvd : d ∣ m) (hm : m ≠ 0)
    (hd : d.Abundant) : m.Abundant := by
  obtain ⟨q, rfl⟩ := hdvd
  have hq : 0 < q := Nat.pos_of_ne_zero (right_ne_zero_of_mul hm)
  unfold Nat.Abundant at hd ⊢
  have hsub : d.properDivisors.image (· * q) ⊆ (d * q).properDivisors := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [Nat.mem_properDivisors] at hx ⊢
    exact ⟨mul_dvd_mul_right hx.1 q, Nat.mul_lt_mul_of_pos_right hx.2 hq⟩
  have hsum : ∑ y ∈ d.properDivisors.image (· * q), y = (∑ x ∈ d.properDivisors, x) * q := by
    rw [Finset.sum_image (fun x _ y _ hxy => mul_right_cancel₀ hq.ne' hxy), Finset.sum_mul]
  have hle : ∑ y ∈ d.properDivisors.image (· * q), y ≤ ∑ y ∈ (d * q).properDivisors, y :=
    Finset.sum_le_sum_of_subset hsub
  have hlt : d * q < (∑ x ∈ d.properDivisors, x) * q := Nat.mul_lt_mul_of_pos_right hd hq
  omega

/-! ### Part 2: Melfi's Theorem 1 (2015) -/

private lemma melfi_theorem_1 {k a b p q : ℕ}
    (hk : 6 ≤ k) (ha_odd : Odd a) (hb_odd : Odd b)
    (hba : b + 3 < a) (ha_sq : a ^ 2 < 2 ^ (k - 1))
    (hp_eq : p = 2 ^ (k + 2) - a) (hq_eq : q = 2 ^ (k + 2) + b)
    (hp : Nat.Prime p) (hq : Nat.Prime q) :
    (2 ^ k * p * q) ∈ PrimitiveWeird := by
  have h2k_ge : 64 ≤ 2 ^ k := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have ha_ge5 : 5 ≤ a := by
    rcases hb_odd with ⟨u, hu⟩
    omega
  have hb_ge1 : 1 ≤ b := by
    rcases hb_odd with ⟨u, hu⟩
    omega
  have ha_lt_2k : a < 2 ^ (k - 1) := by
    nlinarith
  have h2k_split : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  have h2k1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have h2k2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_succ, pow_succ]; ring
  have hp_gt : 2 ^ (k + 1) < p := by omega
  have hq_gt : 2 ^ (k + 2) < q := by omega
  have hp_lt_q : p < q := by omega
  have hp_gt2 : 2 < p := by omega
  have hq_gt2 : 2 < q := by omega
  have hcop_2p : Nat.Coprime (2 ^ k) p :=
    ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).pow_left k
  have hcop_2q : Nat.Coprime (2 ^ k) q :=
    ((Nat.coprime_primes Nat.prime_two hq).mpr (by omega)).pow_left k
  have hcop_pq : Nat.Coprime p q :=
    (Nat.coprime_primes hp hq).mpr hp_lt_q.ne
  have hcop_2pq : Nat.Coprime (2 ^ k * p) q := hcop_2q.mul_left hcop_pq
  set n := 2 ^ k * p * q with hn_def
  have hn_pos : 0 < n := by positivity
  -- Compute σ(n)
  have hsigma_n : ∑ d ∈ n.divisors, d = (2 ^ (k + 1) - 1) * (p + 1) * (q + 1) := by
    rw [hn_def, sum_divisors_mul_of_coprime hcop_2pq, sum_divisors_mul_of_coprime hcop_2p,
      sum_divisors_two_pow, sum_divisors_prime hp, sum_divisors_prime hq]
  -- Exact formula for Δ(n) = σ(n) - 2n
  set Δ : ℕ := 2 ^ (k + 1) * (a - b - 3) + (a - 1) * (b + 1) with hΔ_def
  have hsigma_eq : ∑ d ∈ n.divisors, d = 2 * n + Δ := by
    rw [hsigma_n]
    have h1 : ((2 ^ (k + 1) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (k + 1) - 1 := by
      rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; rfl
    have h2 : (p : ℤ) = (2 : ℤ) ^ (k + 2) - (a : ℤ) := by
      rw [hp_eq, Nat.cast_sub (by omega)]; push_cast; rfl
    have h3 : (q : ℤ) = (2 : ℤ) ^ (k + 2) + (b : ℤ) := by
      rw [hq_eq]; push_cast; rfl
    have h4 : ((a - b - 3 : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) - 3 := by omega
    have h5 : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
    have hZ : (((2 ^ (k + 1) - 1) * (p + 1) * (q + 1) : ℕ) : ℤ) =
        ((2 * n + Δ : ℕ) : ℤ) := by
      push_cast [hn_def, hΔ_def]
      rw [h1, h2, h3, h4, h5]
      have hk1 : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by ring
      have hk2 : (2 : ℤ) ^ (k + 2) = 4 * (2 : ℤ) ^ k := by ring
      rw [hk1, hk2]
      ring
    exact Int.ofNat.inj hZ
  have hΔ_pos : 0 < Δ := by
    have : 1 ≤ a - b - 3 := by omega
    have : 2 ^ (k + 1) * 1 ≤ 2 ^ (k + 1) * (a - b - 3) := Nat.mul_le_mul_left _ this
    omega
  -- 1. n is abundant
  have hn_abundant : n.Abundant := by
    rw [abundant_iff_two_mul_lt_sum_divisors hn_pos.ne', hsigma_eq]
    omega
  -- 2. Every proper divisor of n is not abundant (hence not weird)
  have hnot_ab_2kq : ¬ (2 ^ k * q).Abundant := by
    rw [abundant_iff_two_mul_lt_sum_divisors (by positivity),
      sum_divisors_mul_of_coprime hcop_2q, sum_divisors_two_pow, sum_divisors_prime hq]
    have h1 : (2 ^ (k + 1) - 1) * (q + 1) + q + 1 = 2 ^ (k + 1) * (q + 1) := by
      have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      zify [this]; ring
    nlinarith
  have hnot_ab_2kp : ¬ (2 ^ k * p).Abundant := by
    rw [abundant_iff_two_mul_lt_sum_divisors (by positivity),
      sum_divisors_mul_of_coprime hcop_2p, sum_divisors_two_pow, sum_divisors_prime hp]
    have h1 : (2 ^ (k + 1) - 1) * (p + 1) + p + 1 = 2 ^ (k + 1) * (p + 1) := by
      have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      zify [this]; ring
    nlinarith
  have hnot_ab_half : ¬ (2 ^ (k - 1) * p * q).Abundant := by
    have hcop_2'p : Nat.Coprime (2 ^ (k - 1)) p :=
      ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).pow_left (k - 1)
    have hcop_2'q : Nat.Coprime (2 ^ (k - 1)) q :=
      ((Nat.coprime_primes Nat.prime_two hq).mpr (by omega)).pow_left (k - 1)
    rw [abundant_iff_two_mul_lt_sum_divisors (by positivity),
      sum_divisors_mul_of_coprime (hcop_2'q.mul_left hcop_pq),
      sum_divisors_mul_of_coprime hcop_2'p,
      sum_divisors_two_pow, sum_divisors_prime hp, sum_divisors_prime hq]
    have hsub : k - 1 + 1 = k := by omega
    rw [hsub]
    have hZ : (((2 ^ k - 1) * (p + 1) * (q + 1) : ℕ) : ℤ) ≤
        ((2 * (2 ^ (k - 1) * p * q) : ℕ) : ℤ) := by
      have h1 : ((2 ^ k - 1 : ℕ) : ℤ) = (2 : ℤ) ^ k - 1 := by
        rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; rfl
      have h2 : (p : ℤ) = (2 : ℤ) ^ (k + 2) - (a : ℤ) := by
        rw [hp_eq, Nat.cast_sub (by omega)]; push_cast; rfl
      have h3 : (q : ℤ) = (2 : ℤ) ^ (k + 2) + (b : ℤ) := by
        rw [hq_eq]; push_cast; rfl
      push_cast
      rw [h1, h2, h3]
      have hk1 : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by exact_mod_cast h2k_split
      have hk2 : (2 : ℤ) ^ (k + 2) = 8 * (2 : ℤ) ^ (k - 1) := by
        have : 2 ^ (k + 2) = 8 * 2 ^ (k - 1) := by omega
        exact_mod_cast this
      rw [hk1, hk2]
      set T : ℤ := (2 : ℤ) ^ (k - 1)
      have hT_eq : T = ((2 ^ (k - 1) : ℕ) : ℤ) := by simp [T]
      have hT : 32 ≤ T := by
        rw [hT_eq]; exact_mod_cast (by omega : 32 ≤ 2 ^ (k - 1))
      have haT : (a : ℤ) < T := by
        rw [hT_eq]; exact_mod_cast ha_lt_2k
      have habT : (a : ℤ) * (b : ℤ) < T := by
        rw [hT_eq]
        have hab_lt : a * b < 2 ^ (k - 1) := by
          calc a * b < a * a := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
            _ = a ^ 2 := (sq a).symm
            _ < 2 ^ (k - 1) := ha_sq
        exact_mod_cast hab_lt
      have hbaZ : (b : ℤ) + 3 < (a : ℤ) := by exact_mod_cast hba
      have hbZ : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb_ge1
      have hTa : T * (a : ℤ) < T ^ 2 := by
        calc T * (a : ℤ) < T * T := mul_lt_mul_of_pos_left haT (by omega)
          _ = T ^ 2 := (sq T).symm
      have hTb : 0 ≤ T * (b : ℤ) := by positivity
      have hTsq : 0 ≤ T ^ 2 := by positivity
      have hdiff : 2 * (T * (8 * T - ↑a) * (8 * T + ↑b)) -
          (2 * T - 1) * (8 * T - ↑a + 1) * (8 * T + ↑b + 1) =
          32 * T ^ 2 - 6 * T * ↑a + 6 * T * ↑b + 14 * T - ↑a * ↑b - ↑a + ↑b + 1 := by ring
      have hpos : 0 ≤ 32 * T ^ 2 - 6 * T * ↑a + 6 * T * ↑b + 14 * T - ↑a * ↑b - ↑a + ↑b + 1 := by
        linarith
      linarith
    exact_mod_cast not_lt.mpr hZ
  have hprop_not_weird : ∀ d ∈ n.properDivisors, ¬ d.Weird := by
    intro d hd hdw
    rw [Nat.mem_properDivisors] at hd
    have hda : d.Abundant := hdw.1
    by_cases hpd : p ∣ d
    · by_cases hqd : q ∣ d
      · have hpqd : p * q ∣ d := hcop_pq.mul_dvd_of_dvd_of_dvd hpd hqd
        obtain ⟨m, rfl⟩ := hpqd
        have hm_dvd : m ∣ 2 ^ k := by
          have : p * q * m ∣ p * q * 2 ^ k := by
            simpa [hn_def, mul_comm, mul_left_comm, mul_assoc] using hd.1
          exact (mul_dvd_mul_iff_left (by positivity)).mp this
        have hm_lt : m < 2 ^ k := by
          have : p * q * m < p * q * 2 ^ k := by
            simpa [hn_def, mul_comm, mul_left_comm, mul_assoc] using hd.2
          exact lt_of_mul_lt_mul_left this (by positivity)
        obtain ⟨j, hjle, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hm_dvd
        have hjlt : j < k := by
          by_contra hge
          push Not at hge
          have : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hge
          omega
        have hm_dvd' : 2 ^ j ∣ 2 ^ (k - 1) := Nat.pow_dvd_pow 2 (by omega)
        have hd_dvd : p * q * 2 ^ j ∣ 2 ^ (k - 1) * p * q := by
          have := mul_dvd_mul_left (p * q) hm_dvd'
          simpa [mul_comm, mul_left_comm, mul_assoc] using this
        exact hnot_ab_half (abundant_of_dvd_abundant hd_dvd (by positivity) hda)
      · have hcop_qd : Nat.Coprime d q := (hq.coprime_iff_not_dvd.mpr hqd).symm
        have hd_dvd : d ∣ 2 ^ k * p := hcop_qd.dvd_of_dvd_mul_right hd.1
        exact hnot_ab_2kp (abundant_of_dvd_abundant hd_dvd (by positivity) hda)
    · have hcop_pd : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hpd).symm
      have hd_dvd : d ∣ 2 ^ k * q := by
        have h1 : d ∣ 2 ^ k * q * p := by
          simpa [hn_def, mul_comm, mul_left_comm, mul_assoc] using hd.1
        exact hcop_pd.dvd_of_dvd_mul_right h1
      exact hnot_ab_2kq (abundant_of_dvd_abundant hd_dvd (by positivity) hda)
  -- 3. n is not pseudoperfect
  have hn_not_pseudo : ¬ n.Pseudoperfect := by
    rintro ⟨_, s, hs_sub, hs_sum⟩
    let t := n.properDivisors \ s
    have ht_sub : t ⊆ n.properDivisors := Finset.sdiff_subset
    have ht_sum : ∑ x ∈ t, x = Δ := by
      have hdisj : Disjoint s t := disjoint_sdiff_self_right
      have hunion : s ∪ t = n.properDivisors := Finset.union_sdiff_of_subset hs_sub
      have htot := Finset.sum_union hdisj (f := fun x => x)
      rw [hunion, hs_sum] at htot
      have hprop := sum_properDivisors_add_self hn_pos.ne'
      rw [hsigma_eq] at hprop
      omega
    -- Every element of t is ≤ Δ < p * q, so not divisible by p * q
    have hΔ_lt_pq : Δ < p * q := by
      have h1 : (a - 1) * (b + 1) ≤ a ^ 2 := by
        calc (a - 1) * (b + 1) ≤ a * a := Nat.mul_le_mul (by omega) (by omega)
          _ = a ^ 2 := (sq a).symm
      have h2 : 2 ^ (k + 1) * (a - b - 3) ≤ 2 ^ (k + 1) * a := Nat.mul_le_mul_left _ (by omega)
      have h3 : (a - 1) * (b + 1) < 2 ^ (k + 1) := by omega
      have h4 : Δ < 2 ^ (k + 1) * (a + 1) := by
        calc Δ = 2 ^ (k + 1) * (a - b - 3) + (a - 1) * (b + 1) := hΔ_def
          _ < 2 ^ (k + 1) * a + 2 ^ (k + 1) := Nat.add_lt_add_of_le_of_lt h2 h3
          _ = 2 ^ (k + 1) * (a + 1) := by ring
      have h5 : 2 ^ (k + 1) * (a + 1) ≤ 2 ^ (k + 1) * 2 ^ (k + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      have h6 : 2 ^ (k + 1) * 2 ^ (k + 2) < p * q :=
        Nat.mul_lt_mul'' hp_gt hq_gt
      omega
    have ht_not_pq : ∀ x ∈ t, ¬ (p * q ∣ x) := by
      intro x hx hpqx
      have hx_pos : 0 < x := Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp (ht_sub hx)).1 hn_pos
      have hx_le : x ≤ Δ := by
        rw [← ht_sum]
        exact Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx
      have hle : p * q ≤ x := Nat.le_of_dvd hx_pos hpqx
      omega
    -- Partition t into t0 (neither p nor q), t1 (divisible by p), t2 (divisible by q)
    let t0 := t.filter (fun x => ¬ p ∣ x ∧ ¬ q ∣ x)
    let t1 := t.filter (fun x => p ∣ x)
    let t2 := t.filter (fun x => q ∣ x)
    have hdisj01 : Disjoint t0 t1 := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      exact (Finset.mem_filter.mp hx0).2.1 (Finset.mem_filter.mp hx1).2
    have hdisj02 : Disjoint t0 t2 := by
      rw [Finset.disjoint_left]
      intro x hx0 hx2
      exact (Finset.mem_filter.mp hx0).2.2 (Finset.mem_filter.mp hx2).2
    have hdisj12 : Disjoint t1 t2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hxt : x ∈ t := (Finset.mem_filter.mp hx1).1
      exact ht_not_pq x hxt (hcop_pq.mul_dvd_of_dvd_of_dvd
        (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2)
    have ht_eq_union : t = t0 ∪ (t1 ∪ t2) := by
      ext x
      simp only [t0, t1, t2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hxt
        by_cases h1 : p ∣ x
        · exact Or.inr (Or.inl ⟨hxt, h1⟩)
        · by_cases h2 : q ∣ x
          · exact Or.inr (Or.inr ⟨hxt, h2⟩)
          · exact Or.inl ⟨hxt, h1, h2⟩
      · rintro (⟨hxt, _⟩ | ⟨hxt, _⟩ | ⟨hxt, _⟩) <;> exact hxt
    have hsum_split : Δ = (∑ x ∈ t0, x) + (∑ x ∈ t1, x) + (∑ x ∈ t2, x) := by
      rw [← ht_sum, ht_eq_union, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj01, hdisj02⟩),
        Finset.sum_union hdisj12]
      omega
    have ht0_le : ∑ x ∈ t0, x ≤ 2 ^ (k + 1) - 1 := by
      rw [← sum_divisors_two_pow k]
      refine Finset.sum_le_sum_of_subset fun x hx => ?_
      obtain ⟨hxt, hnp, hnq⟩ := Finset.mem_filter.mp hx
      have hxd : x ∣ 2 ^ k * p * q := (Nat.mem_properDivisors.mp (ht_sub hxt)).1
      have hcop_xq : Nat.Coprime x q := (hq.coprime_iff_not_dvd.mpr hnq).symm
      have hcop_xp : Nat.Coprime x p := (hp.coprime_iff_not_dvd.mpr hnp).symm
      have hx1 : x ∣ 2 ^ k * p := hcop_xq.dvd_of_dvd_mul_right hxd
      have hx2 : x ∣ 2 ^ k := hcop_xp.dvd_of_dvd_mul_right hx1
      exact Nat.mem_divisors.mpr ⟨hx2, by positivity⟩
    let c1 : ℕ := ∑ x ∈ t1, x / p
    let c2 : ℕ := ∑ x ∈ t2, x / q
    have ht1_eq : ∑ x ∈ t1, x = c1 * p := by
      dsimp [c1]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      exact (Nat.div_mul_cancel (Finset.mem_filter.mp hx).2).symm
    have ht2_eq : ∑ x ∈ t2, x = c2 * q := by
      dsimp [c2]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      exact (Nat.div_mul_cancel (Finset.mem_filter.mp hx).2).symm
    let h : ℕ := c1 + c2
    have hlb : h * p ≤ Δ := by
      have : c2 * p ≤ c2 * q := Nat.mul_le_mul_left c2 hp_lt_q.le
      have : h * p = c1 * p + c2 * p := by dsimp [h]; ring
      omega
    have hub : Δ ≤ h * q + (2 ^ (k + 1) - 1) := by
      have : c1 * p ≤ c1 * q := Nat.mul_le_mul_left c1 hp_lt_q.le
      have : h * q = c1 * q + c2 * q := by dsimp [h]; ring
      omega
    -- Compare Δ with I_{hstar} and I_{hstar + 1}
    let hstar : ℕ := (a - b) / 2 - 2
    have h2hstar : 2 * hstar + 4 = a - b := by
      rcases ha_odd with ⟨u, rfl⟩
      rcases hb_odd with ⟨v, rfl⟩
      dsimp [hstar]
      omega
    have hmax_lt_Δ : hstar * q + (2 ^ (k + 1) - 1) < Δ := by
      have h1 : a - b - 3 = 2 * hstar + 1 := by omega
      have h2 : hstar * q = 2 * hstar * 2 ^ (k + 1) + hstar * b := by
        rw [hq_eq, h2k2, h2k1]; ring
      have h3 : hstar * b < (a - 1) * (b + 1) := by
        calc hstar * b ≤ (a - 1) * b := Nat.mul_le_mul_right b (by omega)
          _ < (a - 1) * (b + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have h4 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      rw [hΔ_def, h1, h2]
      have : 2 ^ (k + 1) * (2 * hstar + 1) = 2 * hstar * 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
      omega
    have hΔ_lt_min : Δ < (hstar + 1) * p := by
      have h1 : a - b - 3 = 2 * hstar + 1 := by omega
      have h2 : (hstar + 1) * p + (hstar + 1) * a = (2 * hstar + 2) * 2 ^ (k + 1) := by
        have hpa : p + a = 2 * 2 ^ (k + 1) := by omega
        calc (hstar + 1) * p + (hstar + 1) * a = (hstar + 1) * (p + a) := by ring
          _ = (hstar + 1) * (2 * 2 ^ (k + 1)) := by rw [hpa]
          _ = (2 * hstar + 2) * 2 ^ (k + 1) := by ring
      have h3 : (a - 1) * (b + 1) + (hstar + 1) * a < 2 ^ (k + 1) := by
        have hhs : 2 * (hstar + 1) ≤ a := by omega
        have hprod1 : (a - 1) * (b + 1) ≤ a ^ 2 := by
          calc (a - 1) * (b + 1) ≤ a * a := Nat.mul_le_mul (by omega) (by omega)
            _ = a ^ 2 := (sq a).symm
        have hprod2 : 2 * ((hstar + 1) * a) ≤ a ^ 2 := by
          calc 2 * ((hstar + 1) * a) = (2 * (hstar + 1)) * a := by ring
            _ ≤ a * a := Nat.mul_le_mul_right a hhs
            _ = a ^ 2 := (sq a).symm
        have hpow : 2 ^ (k + 1) = 4 * 2 ^ (k - 1) := by omega
        omega
      rw [hΔ_def, h1]
      have : 2 ^ (k + 1) * (2 * hstar + 1) + 2 ^ (k + 1) = (2 * hstar + 2) * 2 ^ (k + 1) := by ring
      omega
    rcases le_or_gt h hstar with hle | hgt
    · have : h * q ≤ hstar * q := Nat.mul_le_mul_right q hle
      omega
    · have : (hstar + 1) * p ≤ h * p := Nat.mul_le_mul_right p hgt
      omega
  exact ⟨⟨hn_abundant, hn_not_pseudo⟩, hprop_not_weird⟩

/-! ### Part 3: Conditional Infiniteness from the Prime Gap Bound -/

/--
Melfi [Me15](https://mathscinet.ams.org/mathscinet/relay-station?mr=3276337) has proved that there
are infinitely many primitive weird numbers, conditional on the fact that
$p_{n+1} - p_n < \frac{1}{10} \sqrt{p_n}$ for all large $n$, which in turn would follow from
well-known conjectures concerning prime gaps.
-/
theorem erdos_470.variants.prime_gap_imp_inf_prim_weird :
    (∀ᶠ n in Filter.atTop, primeGap n < √ (n.nth Nat.Prime) / 10) →
      Set.Infinite PrimitiveWeird := by
  classical
  intro hgap
  rw [Filter.eventually_atTop] at hgap
  obtain ⟨N₀, hN₀⟩ := hgap
  refine Set.infinite_of_forall_exists_gt fun B => ?_
  -- Choose t large enough that k = 2*t + 1 satisfies 2^k > B, 2^(k+1) > N₀.nth Nat.Prime, t ≥ 6
  set P₀ := N₀.nth Nat.Prime
  let t : ℕ := max 6 (max B P₀)
  let k : ℕ := 2 * t + 1
  have ht6 : 6 ≤ t := le_max_left _ _
  have hk6 : 6 ≤ k := by dsimp [k]; omega
  have h2t_ge : 64 ≤ 2 ^ t := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht6
  have hB_lt : B < 2 ^ k := by
    have h1 : B ≤ t := (le_max_left B P₀).trans (le_max_right 6 _)
    have h2 : t < 2 ^ t := Nat.lt_two_pow_self
    have h3 : 2 ^ t ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by dsimp [k]; omega)
    omega
  have hP0_lt : P₀ < 2 ^ (k + 1) := by
    have h1 : P₀ ≤ t := (le_max_right B P₀).trans (le_max_right 6 _)
    have h2 : t < 2 ^ t := Nat.lt_two_pow_self
    have h3 : 2 ^ t ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by dsimp [k]; omega)
    omega
  -- Helper: any prime index m with m.nth Nat.Prime < 2^(k+2) and (m+1).nth Nat.Prime > 2^(k+1)
  -- satisfies m ≥ N₀ and 10 * primeGap m < 3 * 2^t
  have hgap_bound : ∀ m : ℕ, 2 ^ (k + 1) < (m + 1).nth Nat.Prime → m.nth Nat.Prime < 2 ^ (k + 2) →
      10 * primeGap m < 3 * 2 ^ t := by
    intro m hm_gt hm_lt
    have hm_ge_N0 : N₀ ≤ m := by
      by_contra hlt
      push Not at hlt
      have hle : m + 1 ≤ N₀ := by omega
      have hmono : (m + 1).nth Nat.Prime ≤ N₀.nth Nat.Prime :=
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hle
      omega
    have hg := hN₀ m hm_ge_N0
    have hsqrt_lt : Real.sqrt ((m.nth Nat.Prime : ℕ) : ℝ) < 3 * (2 ^ t : ℝ) := by
      rw [Real.sqrt_lt' (by positivity)]
      have hcast : ((m.nth Nat.Prime : ℕ) : ℝ) < (2 ^ (k + 2) : ℝ) := by exact_mod_cast hm_lt
      have hpow : (2 : ℝ) ^ (k + 2) = 8 * ((2 : ℝ) ^ t) ^ 2 := by
        dsimp [k]; ring
      have hpos : (0 : ℝ) < ((2 : ℝ) ^ t) ^ 2 := by positivity
      linarith
    have hg10 : (10 * (primeGap m : ℕ) : ℝ) < 3 * (2 ^ t : ℝ) := by
      linarith
    exact_mod_cast hg10
  -- Find the least prime index m₁ with 2^(k+2) < m₁.nth Nat.Prime
  set X : ℕ := 2 ^ (k + 2) with hX_def
  have hex_gt_X : ∃ m : ℕ, X < m.nth Nat.Prime := by
    obtain ⟨r, hr_gt, hr_p⟩ := Nat.exists_infinite_primes (X + 1)
    exact ⟨Nat.count Nat.Prime r, by rw [Nat.nth_count hr_p]; omega⟩
  let m₁ : ℕ := Nat.find hex_gt_X
  have hm₁_gt : X < m₁.nth Nat.Prime := Nat.find_spec hex_gt_X
  have hm₁_pos : 0 < m₁ := by
    by_contra h0
    have hm0 : m₁ = 0 := by omega
    rw [hm0, Nat.nth_prime_zero_eq_two] at hm₁_gt
    have : 2 < X := by
      have : 64 ≤ 2 ^ (k + 2) := (h2t_ge).trans (Nat.pow_le_pow_right (by omega) (by dsimp [k]; omega))
      omega
    omega
  let m₀ : ℕ := m₁ - 1
  have hm₀_succ : m₀ + 1 = m₁ := by omega
  have hm₀_le : m₀.nth Nat.Prime ≤ X := by
    have hnot : ¬ (X < m₀.nth Nat.Prime) := Nat.find_min hex_gt_X (by omega)
    omega
  have hX_not_prime : ¬ Nat.Prime X := by
    intro hXp
    have h2dvd : 2 ∣ X := dvd_pow_self 2 (by omega)
    have h2eq : 2 = X := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hXp).mp h2dvd
    have : 64 ≤ X := h2t_ge.trans (Nat.pow_le_pow_right (by omega) (by dsimp [k]; omega))
    omega
  have hm₀_lt : m₀.nth Nat.Prime < X :=
    lt_of_le_of_ne hm₀_le (fun h => hX_not_prime (h ▸ Nat.prime_nth_prime m₀))
  set q : ℕ := m₁.nth Nat.Prime with hq_def
  have hq_prime : Nat.Prime q := Nat.prime_nth_prime m₁
  set b : ℕ := q - X with hb_def
  have hq_eq : q = X + b := by omega
  have hb_gap : 10 * b < 3 * 2 ^ t := by
    have h1 := hgap_bound m₀ (by
      rw [hm₀_succ]
      have hX_gt : 2 ^ (k + 1) < X := by rw [hX_def]; exact Nat.pow_lt_pow_right (by omega) (by omega)
      exact lt_trans hX_gt hm₁_gt) hm₀_lt
    have h2 : b ≤ primeGap m₀ := by
      dsimp [primeGap]
      rw [hm₀_succ]
      omega
    omega
  have hb_odd : Odd b := by
    have hq_odd : Odd q := hq_prime.odd_of_ne_two (by
      have : 64 ≤ X := h2t_ge.trans (Nat.pow_le_pow_right (by omega) (by dsimp [k]; omega))
      omega)
    have hX_even : Even X := ⟨2 ^ (k + 1), by rw [hX_def, pow_succ]; ring⟩
    rcases hq_odd with ⟨u, hu⟩
    rcases hX_even with ⟨v, hv⟩
    exact ⟨u - v, by omega⟩
  -- Now find the largest prime p ≤ Y := X - (b + 4)
  set Y : ℕ := X - (b + 4) with hY_def
  have hY_gt_half : 2 ^ (k + 1) < Y := by
    have hX_eq : X = 2 * 2 ^ (k + 1) := by rw [hX_def, pow_succ]; ring
    have h2t_le : 2 ^ t ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by dsimp [k]; omega)
    omega
  have hex_gt_Y : ∃ m : ℕ, Y < m.nth Nat.Prime := ⟨m₁, by omega⟩
  let r₁ : ℕ := Nat.find hex_gt_Y
  have hr₁_gt : Y < r₁.nth Nat.Prime := Nat.find_spec hex_gt_Y
  have hr₁_pos : 0 < r₁ := by
    by_contra h0
    have hr0 : r₁ = 0 := by omega
    rw [hr0, Nat.nth_prime_zero_eq_two] at hr₁_gt
    have : 64 ≤ 2 ^ (k + 1) := h2t_ge.trans (Nat.pow_le_pow_right (by omega) (by dsimp [k]; omega))
    omega
  let r₀ : ℕ := r₁ - 1
  have hr₀_succ : r₀ + 1 = r₁ := by omega
  have hr₀_le : r₀.nth Nat.Prime ≤ Y := by
    have hnot : ¬ (Y < r₀.nth Nat.Prime) := Nat.find_min hex_gt_Y (by omega)
    omega
  set p : ℕ := r₀.nth Nat.Prime with hp_def
  have hp_prime : Nat.Prime p := Nat.prime_nth_prime r₀
  have hp_lt_X : p < X := by omega
  set a : ℕ := X - p with ha_def
  have hp_eq : p = X - a := by omega
  have hba : b + 3 < a := by omega
  have ha_lt_2t : a < 2 ^ t := by
    have h1 := hgap_bound r₀ (by rw [hr₀_succ]; omega) hp_lt_X
    have h2 : Y - p < primeGap r₀ := by
      dsimp [primeGap]
      rw [hr₀_succ]
      omega
    have h3 : a = b + 4 + (Y - p) := by omega
    omega
  have ha_sq : a ^ 2 < 2 ^ (k - 1) := by
    have hpow : 2 ^ (k - 1) = (2 ^ t) ^ 2 := by
      rw [show k - 1 = t * 2 by dsimp [k]; omega, pow_mul]
    rw [hpow]
    nlinarith
  have ha_odd : Odd a := by
    have hp_odd : Odd p := hp_prime.odd_of_ne_two (by
      have hX_eq : X = 2 * 2 ^ (k + 1) := by rw [hX_def, pow_succ]; ring
      have h2t_le : 2 ^ t ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by dsimp [k]; omega)
      omega)
    have hX_even : Even X := ⟨2 ^ (k + 1), by rw [hX_def, pow_succ]; ring⟩
    rcases hp_odd with ⟨u, hu⟩
    rcases hX_even with ⟨v, hv⟩
    exact ⟨v - u - 1, by omega⟩
  have hpw : (2 ^ k * p * q) ∈ PrimitiveWeird :=
    melfi_theorem_1 hk6 ha_odd hb_odd hba ha_sq hp_eq hq_eq hp_prime hq_prime
  refine ⟨2 ^ k * p * q, hpw, ?_⟩
  have h1 : 1 ≤ p * q := Nat.mul_pos hp_prime.pos hq_prime.pos
  have h2 : 2 ^ k ≤ 2 ^ k * (p * q) := Nat.le_mul_of_pos_right (2 ^ k) h1
  have h3 : 2 ^ k * p * q = 2 ^ k * (p * q) := by ring
  omega

end Erdos470
