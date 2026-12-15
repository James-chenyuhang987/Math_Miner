import Solution
import TargetSpec

open Filter Erdos745 Fixed745 Rank745
open scoped Topology BigOperators Classical

example : RanksTarget.threshold := @Rank745.threshold
example : RanksTarget.antitoneRank := @Rank745.antitone_rank
example : RanksTarget.countBudget := @Rank745.count_budget
example : RanksTarget.fixedEach := @Rank745.fixed_ranks
example : RanksTarget.independentEach := @Rank745.independent_ranks
example : RanksTarget.fixedProfile := @Rank745.fixed_profile
example : RanksTarget.fixedJoint := @Rank745.fixed_simultaneous
example : RanksTarget.independentJoint := @Rank745.independent_simultaneous
example : RanksTarget.independentProfile := @Rank745.independent_profile
example : RanksTarget.sameLaw := @Rank745.joint_distribution
example : RanksTarget.pairSequence := @Rank745.pair_sequence

example {n : ℕ} (G : SimpleGraph (Fin n)) : order G 0 = 0 := rfl
example {n : ℕ} (G : SimpleGraph (Fin n)) : order G 1 = largestComponentOrder G := rfl
example {n : ℕ} (G : SimpleGraph (Fin n)) : order G 2 = secondLargestComponentOrder G := rfl

example (G : SimpleGraph (Fin 0)) (r : ℕ) (hr : 0 < r) : order G r = 0 :=
  Nat.eq_zero_of_le_zero (rank_bound G hr)

example {n : ℕ} (G : SimpleGraph (Fin n)) : order G (n+1) = 0 := by
  have ha := order_max G (Nat.succ_pos n)
  have h : order G (n+1) * (n+1) ≤ n := by exact_mod_cast ha
  by_contra! hp
  have := Nat.le_mul_of_pos_left (n+1) (Nat.pos_of_ne_zero hp)
  omega

example : order (⊥ : SimpleGraph (Fin 3)) 3 = 1 := by
  have h := order_min (⊥ : SimpleGraph (Fin 3)) (by decide : 0 < 3) (by simp [size])
  have hu := order_max (⊥ : SimpleGraph (Fin 3)) (by decide : 0 < 3)
  have hle : order (⊥ : SimpleGraph (Fin 3)) 3 * 3 ≤ 3 := by exact_mod_cast hu
  omega

example : RanksTarget.rank (⊥ : SimpleGraph (Fin 3)) 2 = 1 := by
  have h := order_min (⊥ : SimpleGraph (Fin 3)) (by decide : 0 < 2) (by simp [size])
  have hu := order_max (⊥ : SimpleGraph (Fin 3)) (by decide : 0 < 2)
  have hle : order (⊥ : SimpleGraph (Fin 3)) 2 * 2 ≤ 3 := by exact_mod_cast hu
  change order (⊥ : SimpleGraph (Fin 3)) 2 = 1
  omega
