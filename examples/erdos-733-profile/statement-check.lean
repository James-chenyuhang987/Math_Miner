import Solution
import TargetSpec

open Filter Set EuclideanGeometry Erdos733 Erdos211 Miner733 Lower733 Profile733
open scoped Topology Classical

example : ProfileTarget.pairs := @Profile733.pair_total
example : ProfileTarget.reconstruct := @Profile733.reconstruct
example : ProfileTarget.noLoss := @Profile733.core_inj
example : ProfileTarget.count := @Profile733.core_count
example : ProfileTarget.nested := @Profile733.nested
example : ProfileTarget.pad := @Profile733.pad
example : ProfileTarget.increasing := @Profile733.increasing
example : ProfileTarget.strict := @Profile733.strict
example : ProfileTarget.small := @Profile733.small
example : ProfileTarget.gap := @Profile733.drop_bound
example : ProfileTarget.sampling := @Profile733.transfer_limit
example : ProfileTarget.sampleLimits := @Profile733.sample_interval
example : ProfileTarget.powers := @Profile733.power_limit
example : ProfileTarget.powerLimits := @Profile733.power_interval
example : ProfileTarget.allLimits := @Profile733.limit_interval
example : ProfileTarget.closedInterval := @Profile733.closed_interval

example : f 0 = 1 ∧ f 1 = 1 ∧ f 2 = 1 :=
  ⟨(small _).mpr (by decide), (small _).mpr (by decide), (small _).mpr (by decide)⟩

example : f 2 < f 3 := strict (by decide) le_rfl

example : [2, 2] ∉ allLinesSequences 3 := by
  intro h
  have e := pair_total h
  norm_num [total, weight] at e

example {X : List ℕ} (hX : X ∈ allLinesSequences 3) :
    ∃ Y ∈ allLinesSequences 4, (Y : Multiset ℕ) = (X : Multiset ℕ) + Multiset.replicate 3 2 :=
  pad (by decide : 3 ≤ 4) hX

example : (∃ c : ℝ, Tendsto rate atTop (𝓝 c)) ↔
    ∃ c : ℝ, Tendsto (fun i : ℕ => rate (i^2)) atTop (𝓝 c) :=
  exists_congr (power_limit (by decide : 0 < 2))

example (x : ℝ) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (rate ∘ φ) atTop (𝓝 x)) ↔
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun i => rate ((ψ i)^3)) atTop (𝓝 x) :=
  (limit_interval x).trans (power_interval (by decide : 0 < 3) x).symm
