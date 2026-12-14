/-
Adapted for Math Miner, Lean 4.30.0. Apache-2.0, see LICENSE.upstream.
Finite estimates from Ali Uyar / open-math-agents (29d2466aae6d).
Module boundaries and visibility changed. Factorization and split tactics ported.
-/
import Miner448.Basic

/-!
# The Hall–Tenenbaum upper bound for dyadic divisor occupancy

We bound the number of squarefree inputs with sparse divisor occupancy at every
finite cutoff. The energy of close divisor pairs is grouped by the largest
prime in their reduced support. Small supports use a fractional prime weight,
and large supports use a Rankin estimate. Summing over powerful factors
extends the finite bound to all inputs before taking the upper density.

The powerful decomposition is adapted from the Apache-2.0 open-math-agents proof
`Erdos448.erdos_448.variants.erdos_tenenbaum.R1.H2.R1.H3.lean`. The density
monotonicity and the coprime factor argument are adapted from its Apache-2.0
reduction `Erdos448.erdos_448.variants.erdos_tenenbaum.R1.H2.R1.lean`
(credited there to @marcusbuffett). The Mertens estimates in this file are from
the staged Apache-2.0 proof `Erdos448.erdos_448.variants.erdos_tenenbaum.R1.H1.lean`
(credit @deepqntm, with the estimates taken there from the Romanoff proof).
-/

namespace OMA.HT448

open Erdos448 Filter Set
open scoped Topology
/-- Prime harmonic mass in an interval whose upper endpoint is at most four
times its lower endpoint. The lower endpoint can be larger than the scale y. -/
theorem short_prime_mass (S : Finset ℕ) {y v : ℝ} (hy : 1 < y) (hyv : y ≤ v)
    (hS : ∀ p ∈ S, p.Prime ∧ v ≤ (p:ℝ) ∧ (p:ℝ) ≤ 4*v) :
    ∑ p ∈ S, (1:ℝ)/p ≤ 4 * Real.log 4 / Real.log y := by
  have hv : 0 < v := by linarith
  have hlog := Real.log_pos hy
  have hsum : (∑ p ∈ S, (1:ℝ)/p) * (v * Real.log y) ≤ Chebyshev.theta (4*v) := by
    rw [Finset.sum_mul, Chebyshev.theta_eq_sum_primesLE]
    apply le_trans (b := ∑ p ∈ S, Real.log p)
    · apply Finset.sum_le_sum
      intro p hp
      obtain ⟨_,hvp,_⟩ := hS p hp
      have hp0 : 0 < (p:ℝ) := hv.trans_le hvp
      calc
        _ = (v / p) * Real.log y := by ring
        _ ≤ 1 * Real.log y := mul_le_mul_of_nonneg_right ((div_le_one hp0).2 hvp) hlog.le
        _ ≤ _ := by simpa using Real.log_le_log (by linarith : 0 < y) (hyv.trans hvp)
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (hS p hp).2.2,(hS p hp).1⟩
      · intro p hp _
        exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)
  have h := hsum.trans (Chebyshev.theta_le_log4_mul_x (by positivity))
  apply (le_div_iff₀ hlog).2
  apply (mul_le_mul_iff_left₀ hv).mp
  nlinarith only [h]

/-- Squarefree logarithmic mean estimate obtained by deleting one prime at a time. -/
theorem log_mean_le (X : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hs : ∀ n, ¬Squarefree n → f n = 0)
    (hdel : ∀ n, Squarefree n → ∀ p ∈ n.primeFactors, f n ≤ f (n/p)) :
    (∑ n ∈ Finset.Icc 1 X, f n * Real.log n) ≤
      Real.log 4 * X * ∑ m ∈ Finset.Icc 1 X, f m / m := by
  classical
  let I := Finset.Icc 1 X
  let S := I.sigma (fun n => n.primeFactors)
  let T := I.sigma (fun m => Nat.primesLE (X/m))
  let g (i : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ := ⟨i.1/i.2, i.2⟩
  let F (i : Σ _ : ℕ, ℕ) := f i.1 * Real.log i.2
  have memS {n p : ℕ} (h : (⟨n,p⟩ : Σ _ : ℕ, ℕ) ∈ S) :
      (1 ≤ n ∧ n ≤ X) ∧ p ∈ n.primeFactors := by simpa [S,I] using h
  have hinj : Set.InjOn g S := by
    rintro ⟨n,p⟩ hn ⟨m,q⟩ hm he
    obtain hpq : p = q := congrArg Sigma.snd he
    subst q
    have hd : n/p = m/p := congrArg Sigma.fst he
    have hn' := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors (memS hn).2)
    have hm' := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors (memS hm).2)
    have : n = m := by rw [← hn',hd,hm']
    subst m
    rfl
  have hsub : S.image g ⊆ T := by
    intro i hi
    obtain ⟨⟨n,p⟩,hn,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨⟨hn1,hnX⟩,hp⟩ := memS hn
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hm : 0 < n/p := Nat.div_pos (Nat.le_of_dvd hn1 hd) hpr.pos
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hm,(Nat.div_le_self ..).trans hnX⟩,
      Nat.mem_primesLE.mpr ⟨(Nat.le_div_iff_mul_le hm).2 (by change p * (n/p) ≤ X; rwa [Nat.mul_div_cancel' hd]),hpr⟩⟩
  calc
    _ ≤ ∑ n ∈ I, ∑ p ∈ n.primeFactors, f (n/p) * Real.log p := by
      apply Finset.sum_le_sum
      intro n _
      by_cases hn : Squarefree n
      · have he : Real.log n = ∑ p ∈ n.primeFactors, Real.log p := by
          conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hn, Nat.cast_prod]
          exact Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
        rw [he, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro p hp
        apply mul_le_mul_of_nonneg_right (hdel n hn p hp)
        exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
      · rw [hs n hn, zero_mul]
        exact Finset.sum_nonneg fun p hp => mul_nonneg (hf _) (Real.log_nonneg
          (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    _ = ∑ i ∈ S.image g, F i := by rw [Finset.sum_image hinj]; exact Finset.sum_sigma' ..
    _ ≤ ∑ i ∈ T, F i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro i hi _
      exact mul_nonneg (hf _) (Real.log_nonneg (by exact_mod_cast
        (Nat.mem_primesLE.mp (Finset.mem_sigma.mp hi).2).2.one_le))
    _ = ∑ m ∈ I, f m * Chebyshev.theta (X/m : ℕ) := by
      simp only [T,F,Finset.sum_sigma,Chebyshev.theta_eq_sum_primesLE_log,Finset.mul_sum]
    _ ≤ ∑ m ∈ I, Real.log 4 * X * (f m / m) := by
      apply Finset.sum_le_sum
      intro m hm
      have hm1 := (Finset.mem_Icc.mp hm).1
      have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm1
      have hc : ((X/m : ℕ):ℝ) ≤ X / (m:ℝ) := Nat.cast_div_le
      calc
        _ ≤ f m * (Real.log 4 * ((X/m : ℕ):ℝ)) :=
          mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x (by positivity)) (hf _)
        _ ≤ f m * (Real.log 4 * (X/(m:ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by positivity)) (hf _)
        _ = _ := by ring
    _ = _ := (Finset.mul_sum ..).symm

noncomputable def squareWeight (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  if Squarefree n then ∏ p ∈ n.primeFactors, a p else 0

theorem squareWeight_harmonic (X : ℕ) (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p) :
    (∑ n ∈ Finset.Icc 1 X, squareWeight a n / n) ≤
      ∏ p ∈ Nat.primesLE X, (1 + a p / p) := by
  classical
  let S := (Finset.Icc 1 X).filter Squarefree
  let w (s : Finset ℕ) := ∏ p ∈ s, a p / (p:ℝ)
  have hinj : Set.InjOn Nat.primeFactors S := by
    intro m hm n hn h
    have hm' : Squarefree m := (Finset.mem_filter.mp hm).2
    have hn' : Squarefree n := (Finset.mem_filter.mp hn).2
    exact (Nat.prod_primeFactors_of_squarefree hm').symm.trans
      ((congrArg (fun s : Finset ℕ => ∏ p ∈ s, p) h).trans (Nat.prod_primeFactors_of_squarefree hn'))
  have hsub : S.image Nat.primeFactors ⊆ (Nat.primesLE X).powerset := by
    intro t ht
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp ht
    apply Finset.mem_powerset.mpr
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2, Nat.prime_of_mem_primeFactors hp⟩
  calc
    _ = ∑ n ∈ S, w n.primeFactors := by
      dsimp only [S]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n _
      by_cases hn : Squarefree n
      · simp only [w, squareWeight, if_pos hn, Finset.prod_div_distrib]
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hn]
      · simp [squareWeight, hn]
    _ = ∑ t ∈ S.image Nat.primeFactors, w t := (Finset.sum_image hinj).symm
    _ ≤ ∑ t ∈ (Nat.primesLE X).powerset, w t :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
        Finset.prod_nonneg (fun p _ => div_nonneg (ha p) (Nat.cast_nonneg _)))
    _ = _ := (Finset.prod_one_add _).symm

theorem weighted_log_sum (X : ℕ) (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1) :
    (∑ n ∈ Finset.Icc 1 X, squareWeight a n * Real.log n) ≤
      Real.log 4 * X * ∏ p ∈ Nat.primesLE X, (1 + a p / p) := by
  refine (log_mean_le X (squareWeight a) ?_ ?_ ?_).trans ?_
  · intro n
    unfold squareWeight
    split
    · exact Finset.prod_nonneg (fun p _ => ha p)
    · rfl
  · intro n hn
    simp [squareWeight, hn]
  · intro n hn p hp
    have hd := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
    simp only [squareWeight, if_pos hn, if_pos (hn.squarefree_of_dvd hd)]
    exact Finset.prod_le_prod_of_subset_of_le_one (Nat.primeFactors_mono hd hn.ne_zero)
      (fun i _ => ha i) (fun i _ _ => ha' i)

  · exact mul_le_mul_of_nonneg_left (squareWeight_harmonic X a ha) (by positivity)

/-- A uniform finite exponential-moment bound for divisibility by distinct
primes. Taking constant local weight z−1 gives the upper tail of the number
of small prime factors. -/
theorem prime_moment (X : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p) :
    (∑ i ∈ Finset.range X, ∏ p ∈ P, (1 + if p ∣ i+1 then a p else 0)) ≤
      X * ∏ p ∈ P, (1 + a p / p) := by
  classical
  have hlocal (D : Finset ℕ) (hD : D ∈ P.powerset) (i : ℕ) :
      (∏ p ∈ D, (if p ∣ i+1 then a p else 0)) =
        if (∏ p ∈ D, p) ∣ i+1 then ∏ p ∈ D, a p else 0 := by
    by_cases h : ∀ p ∈ D, p ∣ i+1
    · have hsub : D ⊆ (i+1).primeFactors :=
        fun p hp => Nat.mem_primeFactors.mpr ⟨hP p (Finset.mem_powerset.mp hD hp),h p hp,by omega⟩
      have hdiv := (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hsub).trans
        (Nat.prod_primeFactors_dvd _)
      rw [if_pos hdiv]
      exact Finset.prod_congr rfl fun p hp => if_pos (h p hp)
    · push Not at h
      obtain ⟨p,hp,hnd⟩ := h
      have hnot : ¬(∏ p ∈ D, p) ∣ i+1 := fun hd =>
        hnd ((Finset.dvd_prod_of_mem (fun k : ℕ => k) hp).trans hd)
      rw [if_neg hnot]
      exact Finset.prod_eq_zero hp (if_neg hnd)
  simp_rw [Finset.prod_one_add]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro D hD
  simp_rw [hlocal D hD, ← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_multiples, Finset.prod_div_distrib, ← Nat.cast_prod]
  calc
    _ ≤ ((X:ℝ) / (∏ p ∈ D, p : ℕ)) * ∏ p ∈ D, a p :=
      mul_le_mul_of_nonneg_right Nat.cast_div_le (Finset.prod_nonneg fun p _ => ha p)
    _ = _ := by ring

end OMA.HT448

namespace OMA.HT448.Mertens

open scoped Classical
open Real Finset

theorem log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

theorem real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

theorem log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

theorem log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hNp.ne' hf.ne', Real.log_pow] at h2
  linarith


theorem summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (Real.log_nonneg (by linarith))
      nlinarith
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        Real.log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← Real.rpow_add hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ Real.log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

/-- Mertens' first theorem, upper half, over the naturals. -/
theorem sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

/-- The convergent sum over primes of `log p / (p (p - 1))`, which bounds the contribution of
higher prime powers in Legendre's formula. -/
noncomputable def primePowerConst : ℝ := ∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))

theorem sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (Real.log_nonneg (by linarith))
    nlinarith

/-- Mertens' first theorem, lower half, over the naturals. -/
theorem sum_log_div_ge_nat (N : ℕ) :
    Real.log N - 1 - primePowerConst ≤ ∑ p ∈ Nat.primesLE N, Real.log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : Real.log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ Nat.primesLE N, Real.log p / p +
        ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (Nat.primesLE N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (Real.log N - 1 - primePowerConst) ≤ N * ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr


theorem primePowerConst_nonneg : 0 ≤ primePowerConst := by
  have := sum_log_div_mul_sub_one_le ∅
  simpa using this

/-- The constant in Mertens' first theorem proved here. -/
noncomputable def mertens1Const : ℝ := Real.log 4 + 1 + primePowerConst

theorem abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, Real.log p / p - Real.log N| ≤ mertens1Const := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]; unfold mertens1Const; constructor <;> linarith

theorem sum_succ_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE (N + 1), f p =
      (∑ p ∈ Nat.primesLE N, f p) + if (N + 1).Prime then f (N + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [Finset.sum_insert, add_comm]
    intro hm
    have := (Nat.mem_primesLE.mp hm).1
    omega
  · simp

theorem recip_step (N : ℕ) :
    (∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p) - ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p =
      ((∑ p ∈ Nat.primesLE (N + 1), Real.log p / p) - ∑ p ∈ Nat.primesLE N, Real.log p / p) /
        Real.log ((N + 1 : ℕ) : ℝ) := by
  rw [sum_succ_eq, sum_succ_eq]
  split_ifs with h
  · have hl : 0 < Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast h.one_lt)
    field_simp
    ring
  · simp


/-- Elementary comparison of `log b - log a` with `(b - a) / b`, for `0 < a ≤ b ≤ a + 1`. -/
theorem abs_log_sub_log_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ a + 1) :
    |(b - a) / b - (Real.log b - Real.log a)| ≤ 1 / a - 1 / b := by
  have hb : 0 < b := by linarith
  have hq : 0 < b / a := div_pos hb ha
  have hlog : Real.log b - Real.log a = Real.log (b / a) := (Real.log_div hb.ne' ha.ne').symm
  have hup := Real.log_le_sub_one_of_pos hq
  have hlo := Real.one_sub_inv_le_log_of_pos hq
  rw [inv_div] at hlo
  rw [hlog]
  have e1 : (b - a) / b = 1 - a / b := by field_simp
  have e2 : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
  have e3 : b / a - 1 - (1 - a / b) = (b - a) * ((b - a) / (a * b)) := by field_simp
  have hnn : 0 ≤ (b - a) / (a * b) := div_nonneg (by linarith) (by positivity)
  have e4 : (b - a) * ((b - a) / (a * b)) ≤ (b - a) / (a * b) := by
    have : b - a ≤ 1 := by linarith
    nlinarith
  rw [abs_le, e2, e1]
  constructor <;> nlinarith

/-- Partial sums used in the proof of Mertens' second theorem. -/
noncomputable def mertensG (N : ℕ) : ℝ :=
  (∑ p ∈ Nat.primesLE N, (1 : ℝ) / p) - Real.log (Real.log N) -
    ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N

theorem mertensG_step (N : ℕ) (hN : 2 ≤ N) :
    |mertensG (N + 1) - mertensG N| ≤
      (mertens1Const + 1) * (1 / Real.log N - 1 / Real.log ((N + 1 : ℕ) : ℝ)) := by
  set a := Real.log N with ha_def
  set b := Real.log ((N + 1 : ℕ) : ℝ) with hb_def
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < a := Real.log_pos (by linarith)
  have hab : a ≤ b := Real.log_le_log (by linarith) (by push_cast; linarith)
  have hb : 0 < b := by linarith
  have hb1 : b ≤ a + 1 := by
    have h1 : b - a = Real.log (((N + 1 : ℕ) : ℝ) / N) :=
      (Real.log_div (by positivity) (by positivity)).symm
    have h2 := Real.log_le_sub_one_of_pos (x := ((N + 1 : ℕ) : ℝ) / N) (by positivity)
    have h3 : ((N + 1 : ℕ) : ℝ) / N - 1 ≤ 1 := by
      push_cast
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      linarith
    linarith
  set S0 := ∑ p ∈ Nat.primesLE N, Real.log p / p
  set S1 := ∑ p ∈ Nat.primesLE (N + 1), Real.log p / p
  set F0 := ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p
  set F1 := ∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p
  have hstep : F1 - F0 = (S1 - S0) / b := recip_step N
  have hR : |S0 - a| ≤ mertens1Const := abs_sum_log_div_sub_log_le_nat N
  have hdiff : mertensG (N + 1) - mertensG N =
      (S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a)) := by
    have e : mertensG (N + 1) - mertensG N =
        (F1 - F0) - (Real.log b - Real.log a) - (S1 - b) / b + (S0 - a) / a := by
      simp only [mertensG]
      ring
    rw [e, hstep]
    field_simp
    ring
  have hE := abs_log_sub_log_sub_le ha hab hb1
  have hpos : 0 ≤ 1 / a - 1 / b := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
  rw [hdiff]
  calc |(S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a))|
      ≤ |(S0 - a) * (1 / a - 1 / b)| + |(b - a) / b - (Real.log b - Real.log a)| := abs_add_le _ _
    _ ≤ mertens1Const * (1 / a - 1 / b) + (1 / a - 1 / b) := by
      rw [abs_mul, abs_of_nonneg hpos]
      gcongr
    _ = (mertens1Const + 1) * (1 / a - 1 / b) := by ring

theorem abs_mertensG_sub_le (N : ℕ) (hN : 2 ≤ N) :
    |mertensG N - mertensG 2| ≤ (mertens1Const + 1) * (1 / Real.log 2 - 1 / Real.log N) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hs := mertensG_step n hn
    calc |mertensG (n + 1) - mertensG 2|
        = |(mertensG (n + 1) - mertensG n) + (mertensG n - mertensG 2)| := by ring_nf
      _ ≤ |mertensG (n + 1) - mertensG n| + |mertensG n - mertensG 2| := abs_add_le _ _
      _ ≤ _ := add_le_add hs ih
      _ = _ := by push_cast; ring


/-- The constant in Mertens' second theorem over the naturals. -/
noncomputable def mertens2NatConst : ℝ :=
  |mertensG 2| + (2 * mertens1Const + 1) / Real.log 2

theorem mertens1Const_nonneg : 0 ≤ mertens1Const := by
  have := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  unfold mertens1Const; linarith

/-- **Mertens' second theorem** over the naturals: for `N ≥ 2`,
`|∑_{p ≤ N} 1 / p - log log N| ≤ mertens2NatConst`. -/
theorem abs_sum_inv_sub_log_log_le_nat (N : ℕ) (hN : 2 ≤ N) :
    |∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - Real.log (Real.log N)| ≤ mertens2NatConst := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN2
  have hlN0 : 0 < Real.log N := by linarith
  have hG := abs_mertensG_sub_le N hN
  have hR := abs_sum_log_div_sub_log_le_nat N
  have hC := mertens1Const_nonneg
  have e : ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - Real.log (Real.log N) =
      mertensG 2 + (mertensG N - mertensG 2) +
        ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N := by
    rw [show mertensG 2 + (mertensG N - mertensG 2) = mertensG N by ring]
    unfold mertensG; ring
  rw [e]
  have h1 : |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| ≤
      mertens1Const / Real.log 2 := by
    rw [abs_div, abs_of_pos hlN0]
    calc _ ≤ mertens1Const / Real.log N := div_le_div_of_nonneg_right hR hlN0.le
      _ ≤ mertens1Const / Real.log 2 := div_le_div_of_nonneg_left hC hl2 hlN
  have h2 : (mertens1Const + 1) * (1 / Real.log 2 - 1 / Real.log N) ≤
      (mertens1Const + 1) / Real.log 2 := by
    have : 0 ≤ 1 / Real.log N := by positivity
    have : (mertens1Const + 1) * (1 / Real.log 2 - 1 / Real.log N) ≤
        (mertens1Const + 1) * (1 / Real.log 2) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
    rw [div_eq_mul_one_div (mertens1Const + 1)]
    exact this
  have h3 : mertens2NatConst =
      |mertensG 2| + (mertens1Const + 1) / Real.log 2 + mertens1Const / Real.log 2 := by
    unfold mertens2NatConst; ring
  rw [h3]
  calc _ ≤ |mertensG 2 + (mertensG N - mertensG 2)| +
        |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| := abs_add_le _ _
    _ ≤ |mertensG 2| + |mertensG N - mertensG 2| +
        |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| := by
      gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith


end OMA.HT448.Mertens

namespace OMA.HT448

/-- Euler-product saving from downweighting primes up to Y. The exponential
form keeps both prime cutoffs visible. -/
theorem cutoff_product {X Y : ℕ} (hY : 2 ≤ Y) (hYX : Y ≤ X) {q : ℝ}
    (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    (∏ p ∈ Nat.primesLE X, (1 + (if p ≤ Y then q else 1) / p)) ≤
      Real.exp (Real.log (Real.log X) - (1-q) * Real.log (Real.log Y) +
        (2-q)*Mertens.mertens2NatConst) := by
  apply (Real.prod_one_add_le_exp_sum _ (fun p : ℕ =>
    div_nonneg (show 0 ≤ (if p ≤ Y then q else 1) by split <;> positivity) (Nat.cast_nonneg _))).trans
  apply Real.exp_le_exp.mpr
  have heq : (Nat.primesLE X).filter (fun p => p ≤ Y) = Nat.primesLE Y := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hYX, h.2⟩,h.1⟩⟩
  have hsplit : (∑ p ∈ Nat.primesLE X, (if p ≤ Y then q else 1) / p) =
      (∑ p ∈ Nat.primesLE X, (1:ℝ)/p) - (1-q) * ∑ p ∈ Nat.primesLE Y, (1:ℝ)/p := by
    rw [← heq, Finset.mul_sum, Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    split <;> ring
  rw [hsplit]
  have hx := (abs_le.mp (Mertens.abs_sum_inv_sub_log_log_le_nat X (hY.trans hYX))).2
  have hy := (abs_le.mp (Mertens.abs_sum_inv_sub_log_log_le_nat Y hY)).1
  nlinarith [mul_nonneg (sub_nonneg.mpr hq1)
    (sub_nonneg.mpr hy)]

/-- Remove the logarithm in the weighted mean by splitting at the square root.
All cutoffs and constants here are finite. -/
theorem weighted_count {X : ℕ} (hX : 2 ≤ X) (a : ℕ → ℝ)
    (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1) :
    (∑ n ∈ Finset.Icc 1 X, squareWeight a n) ≤
      Real.sqrt X + (2 / Real.log X) * (Real.log 4 * X *
        ∏ p ∈ Nat.primesLE X, (1 + a p / p)) := by
  classical
  let I := Finset.Icc 1 X
  let M := ⌊Real.sqrt X⌋₊
  have hlog : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hsmall : (∑ n ∈ I, (if n ≤ M then (1:ℝ) else 0)) ≤ Real.sqrt X := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    apply le_trans (b := (M:ℝ)) _ (Nat.floor_le (Real.sqrt_nonneg _))
    exact_mod_cast (show (I.filter (fun n => n ≤ M)).card ≤ M by
      have hsub : I.filter (fun n => n ≤ M) ⊆ Finset.Icc 1 M :=
        fun n hn => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1,
          (Finset.mem_filter.mp hn).2⟩
      simpa using Finset.card_le_card hsub)
  have hmajor (n : ℕ) (hn : n ∈ I) : squareWeight a n ≤
      (if n ≤ M then (1:ℝ) else 0) + (2 / Real.log X) * (squareWeight a n * Real.log n) := by
    have hn1 := (Finset.mem_Icc.mp hn).1
    have hwn : 0 ≤ squareWeight a n := by
      unfold squareWeight
      split
      · exact Finset.prod_nonneg (fun p _ => ha p)
      · rfl
    by_cases h : n ≤ M
    · rw [if_pos h]
      have hw1 : squareWeight a n ≤ 1 := by
        unfold squareWeight
        split
        · exact Finset.prod_le_one (fun p _ => ha p) (fun p _ => ha' p)
        · norm_num
      have hl := Real.log_nonneg (by exact_mod_cast hn1 : (1:ℝ) ≤ n)
      exact hw1.trans (le_add_of_nonneg_right (by positivity))
    · rw [if_neg h, zero_add]
      have hn' : Real.sqrt X < n := (Nat.floor_lt' (by omega)).mp (lt_of_not_ge h)
      have hl := Real.log_le_log (Real.sqrt_pos.mpr (by positivity)) hn'.le
      rw [Real.log_sqrt (Nat.cast_nonneg _)] at hl
      have hc : 1 ≤ 2/Real.log X * Real.log n := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
        linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) hwn]
  have h := Finset.sum_le_sum hmajor
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  exact h.trans (add_le_add hsmall
    (mul_le_mul_of_nonneg_left (weighted_log_sum X a ha ha') (by positivity)))

/-- The Rankin tilt used for large divisor supports costs only an absolute
constant in the Euler product, uniformly for h log Y at most two. -/
theorem rankin_product {Y : ℕ} (hY : 2 ≤ Y) {h : ℝ} (hh : 0 ≤ h)
    (ht : h * Real.log Y ≤ 2) :
    (∏ p ∈ Nat.primesLE Y, (1 + (p:ℝ)^h / p)) ≤
      Real.exp (Mertens.mertens2NatConst + 6 * Real.exp 2) * Real.log Y := by
  have hy : (2:ℝ) ≤ Y := by exact_mod_cast hY
  have hlog : 0 < Real.log Y := Real.log_pos (by linarith)
  apply (Real.prod_one_add_le_exp_sum _ (fun p : ℕ =>
    div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))).trans
  rw [← Real.exp_log hlog, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hl (p : ℕ) (hp : p ∈ Nat.primesLE Y) :
      (p:ℝ)^h / p ≤ 1/p + Real.exp 2 * h * (Real.log p / p) := by
    obtain ⟨hpY,hpr⟩ := Nat.mem_primesLE.mp hp
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
    have hz : 0 ≤ Real.log p * h :=
      mul_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le)) hh
    have hz2 : Real.log p * h ≤ 2 := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (Real.log_le_log hp0 (by exact_mod_cast hpY)) hh).trans ht
    let z := Real.log p * h
    have he : Real.exp z ≤ 1 + Real.exp 2 * z := by
      have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-z)) (Real.exp_nonneg z)
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
      nlinarith [mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hz2) hz]
    rw [Real.rpow_def_of_pos hp0]
    calc
      _ ≤ (1 + Real.exp 2 * z) / p := div_le_div_of_nonneg_right he hp0.le
      _ = _ := by dsimp [z]; ring
  have hs := Finset.sum_le_sum hl
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have hM := (abs_le.mp (Mertens.abs_sum_inv_sub_log_log_le_nat Y hY)).2
  have h4 : Real.log 4 ≤ 2 * Real.log Y := by
    have hl2 := Real.log_le_log (by norm_num : (0:ℝ)<2) hy
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num at *
    linarith
  have hweighted : Real.exp 2 * h * (∑ p ∈ Nat.primesLE Y, Real.log p / p) ≤ 6 * Real.exp 2 := by
    have hp := (Mertens.sum_log_div_le_nat Y).trans (show Real.log Y + Real.log 4 ≤ 3 * Real.log Y by linarith)
    have h3 : h * (∑ p ∈ Nat.primesLE Y, Real.log p / p) ≤ 6 := by
      nlinarith [mul_le_mul_of_nonneg_left hp hh]
    nlinarith [mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg 2)]
  linarith

/-- The number of distinct prime divisors of n at most Y. -/
def omegaLE (Y n : ℕ) : ℕ := ((Nat.primesLE Y).filter (fun p => p ∣ n)).card

/-- Uniform finite tail estimate for the exceptional set, in exponential
form. Its exponent is strictly negative when z = b = 5/4. -/
theorem exceptional_count (X Y : ℕ) (hY : 2 ≤ Y) {z : ℝ} (hz : 1 < z) (b : ℝ) :
    (((Finset.range X).filter (fun i =>
      b * Real.log (Real.log Y) < omegaLE Y (i+1))).card : ℝ) ≤
      X * Real.exp ((z-1) * Mertens.mertens2NatConst +
        (z-1-b*Real.log z) * Real.log (Real.log Y)) := by
  classical
  let P := Nat.primesLE Y
  let I := (Finset.range X).filter (fun i => b * Real.log (Real.log Y) < omegaLE Y (i+1))
  let u := b * Real.log (Real.log Y) * Real.log z
  have hz0 : 0 < z := by linarith
  have hzlog := Real.log_pos hz
  have hmoment := prime_moment X P (fun _ hp => (Nat.mem_primesLE.mp hp).2)
    (fun _ => z-1) (fun _ => by linarith)
  have he (i : ℕ) : (∏ p ∈ P, (1 + if p ∣ i+1 then z-1 else 0)) =
      z^(omegaLE Y (i+1)) := by
    unfold omegaLE
    rw [← Finset.prod_const]
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p _
    split <;> ring
  simp_rw [he] at hmoment
  have hmark : (I.card:ℝ) * Real.exp u ≤ ∑ i ∈ Finset.range X, z^(omegaLE Y (i+1)) := by
    calc
      _ = ∑ _i ∈ I, Real.exp u := by simp
      _ ≤ ∑ i ∈ I, z^(omegaLE Y (i+1)) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hz0]
        apply Real.exp_le_exp.mpr
        dsimp [u]
        simpa [mul_comm (Real.log z)] using
          (mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hi).2.le hzlog.le)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
        (fun i _ _ => pow_nonneg hz0.le _)
  have hp := Real.prod_one_add_le_exp_sum P (f := fun p => (z-1)/p)
    (fun p => div_nonneg (by linarith) (Nat.cast_nonneg _))
  have hsum : (∑ p ∈ P, (z-1)/(p:ℝ)) ≤ (z-1)*(Mertens.mertens2NatConst + Real.log (Real.log Y)) := by
    have hm := (abs_le.mp (Mertens.abs_sum_inv_sub_log_log_le_nat Y hY)).2
    calc
      _ = (z-1)*∑ p ∈ P, (1:ℝ)/p := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp [P]; linarith) (by linarith)
  have hall := (hmark.trans hmoment).trans
    (mul_le_mul_of_nonneg_left (hp.trans (Real.exp_le_exp.mpr hsum)) (Nat.cast_nonneg X))
  change (I.card:ℝ) ≤ _
  apply (mul_le_mul_iff_left₀ (Real.exp_pos u)).mp
  calc
    _ ≤ (X:ℝ) * Real.exp ((z-1)*(Mertens.mertens2NatConst + Real.log (Real.log Y))) := hall
    _ = ((X:ℝ) * Real.exp ((z-1)*Mertens.mertens2NatConst +
        (z-1-b*Real.log z)*Real.log (Real.log Y))) * Real.exp u := by
      rw [mul_assoc (X:ℝ) _ (Real.exp u), ← Real.exp_add]
      congr 2
      dsimp [u]
      ring

/-- Choose a support D and then the primes of D placed on the first side of
an ordered coprime pair. The number of orientations cancels the pair weight. -/
theorem sum_orientations (P : Finset ℕ) (w : ℕ → ℝ) :
    (∑ D ∈ P.powerset, ∑ _A ∈ D.powerset, (1/2 : ℝ)^D.card * ∏ p ∈ D, w p) =
      ∏ p ∈ P, (1+w p) := by
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro D _
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat,
    ← mul_assoc, ← mul_pow]
  norm_num

theorem decay_exponents :
    0 < (5/4 : ℝ) * Real.log (5/4) - 1/4 ∧
    1/12 < (1/2 : ℝ) + (5/4) * Real.log (3/4) := by
  constructor
  · have h := Real.log_lt_sub_one_of_pos (by norm_num : 0 < (5/4 : ℝ)⁻¹) (by norm_num)
    rw [Real.log_inv] at h
    norm_num at h
    linarith
  · have h := Real.log_lt_sub_one_of_pos (by norm_num : 0 < (3/4 : ℝ)⁻¹) (by norm_num)
    rw [Real.log_inv] at h
    norm_num at h
    linarith

end OMA.HT448
