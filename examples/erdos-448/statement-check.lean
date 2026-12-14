import Solution
import TargetSpec

open Erdos448 Miner448 OMA.HT448

example : Erdos448Target.negative := erdos_448
example : Erdos448Target.negativeC4 := no_zero_density_exception
example : Erdos448Target.intervalNegative := negative_answer
example : Erdos448Target.uniformGap := fixed_gap
example : Erdos448Target.theoremOne := theorem_one
example : Erdos448Target.hallTenenbaum := hall_tenenbaum

example : tauPlus 6 = 3 := by decide
example : tauPlus 12 = 4 := by decide
example (t : ℝ) : 0 ∉ bad t := by simp [bad, tauPlus]
example : 1 ∉ bad 1 ∧ 1 ∈ low 1 := by norm_num [low, bad, tauPlus]
example : 6 ∉ bad (3/4) ∧ 6 ∈ low (3/4) := by
  have h : tauPlus 6 = 3 := by decide
  have d : (Nat.divisors 6).card = 4 := by decide
  norm_num [low, bad, h, d]
example (k : ℕ) : Nat.log 2 (2 ^ k) = k := by
  exact Nat.log_eq_of_pow_le_of_lt_pow le_rfl (pow_lt_pow_right₀ (by decide) (by omega))
example (n : Stage4.PosNat) : Stage4.tauPlus n 2 = tauPlus n.1 :=
  congrArg Finset.card (bins_eq n)
example (t : ℝ) : (bad t).partialDensity Set.univ 0 = 0 := by
  simp [strict_prefix]
