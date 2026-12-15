import Solution
import TargetSpec

open Tail448 OMA.Distribution Erdos448

example : AsymptoticTarget.power := @Tail448.lower_power
example : AsymptoticTarget.erdosTenenbaum := @Tail448.erdos_tenenbaum
example : AsymptoticTarget.strictLower := @Tail448.strict_lower_exponent
example : AsymptoticTarget.weakUpper := @Tail448.weak_upper_exponent
example : AsymptoticTarget.weakLower := @Tail448.cdf_exponent
example : AsymptoticTarget.interval := @Tail448.interval_exponent
example : AsymptoticTarget.distribution := @Tail448.hall_tenenbaum_distribution
example : AsymptoticTarget.exceptional := @Tail448.exceptional_countable
example : AsymptoticTarget.probability := @Tail448.probability_limit
example : AsymptoticTarget.bracket := @Tail448.law_bracket
example : AsymptoticTarget.common := @Tail448.common_density
example : AsymptoticTarget.uniqueLaw := @Tail448.unique_distribution
example : AsymptoticTarget.bounds := @Tail448.all_law_bounds

example : ratio 0 = 0 := by simp [ratio,tauPlus]
example (x : ℝ) : 0 ∉ OMA.Erdos448Bound.smallRatio x := by
  simp [OMA.Erdos448Bound.smallRatio,tauPlus]
example : 0 ∈ AsymptoticTarget.weak 0 := by simp [AsymptoticTarget.weak]
example : 6 ∉ AsymptoticTarget.strict (3/4) ∧ 6 ∈ AsymptoticTarget.weak (3/4) := by
  have h : ((Nat.divisors 6).image (Nat.log 2)).card = 3 := by decide
  have d : (Nat.divisors 6).card = 4 := by decide
  norm_num [AsymptoticTarget.strict,AsymptoticTarget.weak,h,d]
example : law 0 = 0 := law_zero.1
example : cdf 1 = 1 := cdf_one le_rfl
