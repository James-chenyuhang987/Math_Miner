/- Adapted for Lean 4.30 from plby/lean-proofs (8822f7ddef30fadbd92e1c6ab4ed897af356af5e),
   src/latest/ErdosProblems/Erdos733. Copyright (c) 2026 The Formal Conjectures Authors.
   Apache-2.0. See LICENSE.upstream and the case README for sources and changes. -/
import Miner733.Profiles
/-!
# Erdős Problem 733: analytic estimates for the dyadic code

This file records the analytic part of the stars-and-bars estimate.  We use
integer division rather than a ceiling of a positive real expression.  This
is important: a ceiling would contribute one dummy line in every remote
dyadic bucket, while the integer cap below is eventually zero.
-/

namespace Miner733
open Erdos733

noncomputable section

/-- A piecewise integral majorant for the usual rich-line estimate.  In the
range `q² ≤ n` its first summand dominates, and in the complementary range
its second summand dominates. -/
def dyadicAnalyticCap (A n i : ℕ) : ℕ :=
  let q := dyadicScale i
  if q ^ 2 ≤ n then A * n ^ 2 / q ^ 3 else A * n / q

lemma dyadicAnalyticCap_of_sq_le {A n i : ℕ}
    (h : dyadicScale i ^ 2 ≤ n) :
    dyadicAnalyticCap A n i = A * n ^ 2 / dyadicScale i ^ 3 := by
  simp [dyadicAnalyticCap, h]

lemma dyadicAnalyticCap_of_lt_sq {A n i : ℕ}
    (h : n < dyadicScale i ^ 2) :
    dyadicAnalyticCap A n i = A * n / dyadicScale i := by
  simp [dyadicAnalyticCap, Nat.not_le_of_lt h]

/-- The standard `e N/k` upper bound for a binomial coefficient. -/
lemma choose_cast_le_exp_mul_log (N k : ℕ) (hk : 0 < k) (hkN : k ≤ N) :
    (N.choose k : ℝ) ≤
      Real.exp ((k : ℝ) * Real.log (Real.exp 1 * (N : ℝ) / k)) := by
  have hchoose : 0 < (N.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos hkN
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hN : 0 < N := hk.trans_le hkN
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← Real.log_le_iff_le_exp hchoose]
  calc
    Real.log (N.choose k : ℝ) ≤
        Real.log ((N : ℝ) ^ k / (k.factorial : ℝ)) :=
      Real.log_le_log hchoose (Nat.choose_le_pow_div k N)
    _ = (k : ℝ) * Real.log N - Real.log (k.factorial : ℝ) := by
      rw [Real.log_div (pow_ne_zero _ hNR.ne') (by positivity), Real.log_pow]
    _ ≤ (k : ℝ) * Real.log N -
        ((k : ℝ) * Real.log k - k) := by
      have hstirling := Stirling.le_log_factorial_stirling hk.ne'
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hpi1 : (1 : ℝ) ≤ 2 * Real.pi := by
        nlinarith [Real.pi_gt_three]
      linarith [Real.log_nonneg hk1, Real.log_nonneg hpi1]
    _ = (k : ℝ) * Real.log (Real.exp 1 * (N : ℝ) / k) := by
      rw [Real.log_div (mul_pos (Real.exp_pos 1) hNR).ne' hkR.ne',
        Real.log_mul (Real.exp_ne_zero 1) hNR.ne',
        Real.log_exp]
      ring

/-- A logarithm-free consequence of `choose_cast_le_exp_mul_log`, useful
with a small fixed value of `ε` on each side of the square-root cutoff. -/
lemma choose_cast_le_exp_rpow (N k : ℕ) (hk : 0 < k) (hkN : k ≤ N)
    {ε : ℝ} (hε : 0 < ε) :
    (N.choose k : ℝ) ≤
      Real.exp ((k : ℝ) *
        ((Real.exp 1 * (N : ℝ) / k) ^ ε / ε)) := by
  refine (choose_cast_le_exp_mul_log N k hk hkN).trans ?_
  apply Real.exp_le_exp.mpr
  gcongr
  exact Real.log_le_rpow_div (by positivity) hε

/-- Coordinatewise exponential estimates multiply to the exponential of
their sum. -/
lemma cast_prod_choose_le_exp_sum {b : ℕ} (cap : Fin b → ℕ)
    (g : Fin b → ℝ)
    (h : ∀ i : Fin b,
      ((dyadicScale i + cap i).choose (cap i) : ℝ) ≤ Real.exp (g i)) :
    ((∏ i : Fin b, (dyadicScale i + cap i).choose (cap i) : ℕ) : ℝ) ≤
      Real.exp (∑ i : Fin b, g i) := by
  rw [Nat.cast_prod, Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ ↦ by positivity) (fun i _ ↦ h i)

/-- The exponent used for a single dyadic coordinate.  Below the square-root
cutoff we use symmetry and choose the `q` objects; above the cutoff we choose
the `cap` objects.  Exponents `1/8` and `1/4` leave geometrically summable
majorants on the two respective sides. -/
def dyadicAnalyticExponent (A n i : ℕ) : ℝ :=
  let q := dyadicScale i
  let c := dyadicAnalyticCap A n i
  if c = 0 then 0
  else if q ^ 2 ≤ n then
    (q : ℝ) *
      ((Real.exp 1 * ((q + c : ℕ) : ℝ) / q) ^ (1 / 8 : ℝ) / (1 / 8 : ℝ))
  else
    (c : ℝ) *
      ((Real.exp 1 * ((q + c : ℕ) : ℝ) / c) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ))

lemma rpow_one_eighth_mul_sq_div_fourth {K x y : ℝ}
    (hK : 0 ≤ K) (hx : 0 ≤ x) (hy : 0 < y) :
    (K * x ^ 2 / y ^ 4) ^ (1 / 8 : ℝ) =
      K ^ (1 / 8 : ℝ) * x ^ (1 / 4 : ℝ) / Real.sqrt y := by
  rw [Real.div_rpow (mul_nonneg hK (sq_nonneg x)) (by positivity),
    Real.mul_rpow hK (sq_nonneg x),
    ← Real.rpow_natCast_mul hx 2 (1 / 8 : ℝ),
    ← Real.rpow_natCast_mul hy.le 4 (1 / 8 : ℝ),
    Real.sqrt_eq_rpow]
  norm_num

lemma rpow_one_fourth_mul_sq_div {K x y : ℝ}
    (hK : 0 ≤ K) (hx : 0 ≤ x) (hy : 0 < y) :
    (K * x ^ 2 / y) ^ (1 / 4 : ℝ) =
      K ^ (1 / 4 : ℝ) * Real.sqrt x / y ^ (1 / 4 : ℝ) := by
  rw [Real.div_rpow (mul_nonneg hK (sq_nonneg x)) hy.le,
    Real.mul_rpow hK (sq_nonneg x),
    ← Real.rpow_natCast_mul hx 2 (1 / 4 : ℝ),
    Real.sqrt_eq_rpow]
  norm_num

lemma dyadicScale_succ (i : ℕ) :
    dyadicScale (i + 1) = 2 * dyadicScale i := by
  simp [dyadicScale, pow_succ, Nat.mul_comm]

private lemma four_thirds_mul_sqrt_le_sqrt_two_mul (x : ℝ) :
    (4 / 3 : ℝ) * Real.sqrt x ≤ Real.sqrt (2 * x) := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hs2 : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_nonneg 2]
  exact mul_le_mul_of_nonneg_right hs2 (Real.sqrt_nonneg x)

private lemma sqrt_dyadicScale_growth (i : ℕ) :
    (4 / 3 : ℝ) * Real.sqrt (dyadicScale i) ≤
      Real.sqrt (dyadicScale (i + 1)) := by
  rw [dyadicScale_succ]
  convert four_thirds_mul_sqrt_le_sqrt_two_mul (dyadicScale i : ℝ) using 1
  all_goals norm_num

private lemma inv_sqrt_dyadicScale_decay (i : ℕ) :
    (Real.sqrt (dyadicScale (i + 1) : ℝ))⁻¹ ≤
      (3 / 4 : ℝ) * (Real.sqrt (dyadicScale i : ℝ))⁻¹ := by
  have hg := sqrt_dyadicScale_growth i
  have h0 : 0 < Real.sqrt (dyadicScale i : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast dyadicScale_pos i)
  have h1 : 0 < Real.sqrt (dyadicScale (i + 1) : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast dyadicScale_pos (i + 1))
  have h43 : 0 < (4 / 3 : ℝ) * Real.sqrt (dyadicScale i : ℝ) :=
    mul_pos (by norm_num) h0
  calc
    (Real.sqrt (dyadicScale (i + 1) : ℝ))⁻¹ ≤
        ((4 / 3 : ℝ) * Real.sqrt (dyadicScale i : ℝ))⁻¹ :=
      (inv_le_inv₀ h1 h43).2 hg
    _ = (3 / 4 : ℝ) * (Real.sqrt (dyadicScale i : ℝ))⁻¹ := by
      field_simp

/-- A geometric-prefix estimate with a rational constant. -/
lemma sum_sqrt_dyadicScale_range (b : ℕ) :
    ∑ i ∈ Finset.range b, Real.sqrt (dyadicScale i : ℝ) ≤
      if b = 0 then 0 else 4 * Real.sqrt (dyadicScale (b - 1) : ℝ) := by
  induction b with
  | zero => simp
  | succ b ih =>
      by_cases hb : b = 0
      · subst b
        simp
        have : 0 ≤ Real.sqrt (dyadicScale 0 : ℝ) := Real.sqrt_nonneg _
        linarith
      · rw [Finset.sum_range_succ, if_neg (Nat.succ_ne_zero b), Nat.succ_sub_one]
        rw [if_neg hb] at ih
        have hg := sqrt_dyadicScale_growth (b - 1)
        have hs : dyadicScale ((b - 1) + 1) = dyadicScale b := by
          congr 1
          omega
        rw [hs] at hg
        calc
          ∑ i ∈ Finset.range b, Real.sqrt (dyadicScale i : ℝ) +
                Real.sqrt (dyadicScale b : ℝ)
              ≤ 4 * Real.sqrt (dyadicScale (b - 1) : ℝ) +
                Real.sqrt (dyadicScale b : ℝ) := by gcongr
          _ ≤ 4 * Real.sqrt (dyadicScale b : ℝ) := by nlinarith

/-- A finite geometric-tail estimate, uniform in the length of the tail. -/
lemma sum_inv_sqrt_dyadicScale_tail (a b : ℕ) :
    ∑ j ∈ Finset.range b,
        (Real.sqrt (dyadicScale (a + j) : ℝ))⁻¹ ≤
      4 * (Real.sqrt (dyadicScale a : ℝ))⁻¹ := by
  induction b generalizing a with
  | zero => positivity
  | succ b ih =>
      rw [Finset.sum_range_succ']
      have htail :
          ∑ j ∈ Finset.range b,
              (Real.sqrt (dyadicScale (a + (j + 1)) : ℝ))⁻¹ ≤
            4 * (Real.sqrt (dyadicScale (a + 1) : ℝ))⁻¹ := by
        simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih (a + 1)
      have hdecay := inv_sqrt_dyadicScale_decay a
      calc
        ∑ j ∈ Finset.range b,
              (Real.sqrt (dyadicScale (a + (j + 1)) : ℝ))⁻¹ +
              (Real.sqrt (dyadicScale (a + 0) : ℝ))⁻¹
            ≤ 4 * (Real.sqrt (dyadicScale (a + 1) : ℝ))⁻¹ +
                (Real.sqrt (dyadicScale a : ℝ))⁻¹ := by
              simp only [Nat.add_zero]
              gcongr
        _ ≤ 4 * (Real.sqrt (dyadicScale a : ℝ))⁻¹ := by nlinarith

lemma sqrt_sqrt_natCast_eq_rpow_quarter (n : ℕ) :
    Real.sqrt (Real.sqrt n) = (n : ℝ) ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

lemma rpow_quarter_mul_self (n : ℕ) :
    (n : ℝ) ^ (1 / 4 : ℝ) * n ^ (1 / 4 : ℝ) = Real.sqrt n := by
  obtain rfl | hn := n.eq_zero_or_pos
  · norm_num
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.rpow_add hnR, Real.sqrt_eq_rpow]
  norm_num

lemma rpow_three_quarters_mul_inv_quarter {n : ℕ} (hn : 0 < n) :
    (n : ℝ) ^ (3 / 4 : ℝ) * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ = Real.sqrt n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.rpow_neg hnR.le, ← Real.rpow_add hnR, Real.sqrt_eq_rpow]
  norm_num

/-- An explicit positive constant for the dyadic product estimate. -/
def dyadicAnalyticConstant (A : ℕ) : ℝ :=
  32 * (Real.exp 1 * ((A : ℝ) + 1)) ^ (1 / 8 : ℝ) +
    16 * (A : ℝ) * (3 * Real.exp 1) ^ (1 / 4 : ℝ)

lemma dyadicAnalyticConstant_pos (A : ℕ) : 0 < dyadicAnalyticConstant A := by
  unfold dyadicAnalyticConstant
  positivity

end
end Miner733
