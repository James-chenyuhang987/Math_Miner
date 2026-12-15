import Solution
import TargetSpec

open Filter Set EuclideanGeometry Erdos733 Erdos211 Miner733 Lower733 Profile733 Pencil733
open scoped Topology Classical

example : PencilTarget.construction := @Pencil733.build
example : PencilTarget.cost := @Pencil733.cost_bound
example : PencilTarget.injection := @Pencil733.encode_inj
example : PencilTarget.realize := @Pencil733.encoded_realization
example : PencilTarget.criterion := @Pencil733.characterize
example : PencilTarget.image := @Pencil733.image_core
example : PencilTarget.exactNumber := @Pencil733.pencil_count
example : PencilTarget.lower := @Pencil733.full_lower
example : PencilTarget.exactLimit := @Pencil733.pencil_limit
example : PencilTarget.liminfBound := @Pencil733.liminf_bound
example : PencilTarget.exponential := @Pencil733.lower_exp
example : PencilTarget.improved := @Pencil733.improvement
example : PencilTarget.subsequences := @Pencil733.all_subsequences
example : PencilTarget.ratio := @Pencil733.ratio_criterion
example : PencilTarget.equality := @Pencil733.equality_criterion

example : (pencils 1).ncard = 1 := by
  rw [(pencil_count 0).2]
  simp [Fintype.card_unique]

example : encode {1, 1, 2, 2, 4} = {3, 3, 5} := by decide

example : cost {3, 3, 5} = 8 := by decide

example : ∃ X ∈ pencils 5, core X = {3, 3} := by
  let q : (4 : ℕ).Partition := ⟨{2,2}, by simp, by simp⟩
  exact encoded_realization q

example : ∀ᶠ n : ℕ in atTop, Real.exp (2 * Real.sqrt n) < (f n : ℝ) :=
  lower_exp improvement.2

example {x : ℝ} (h : Tendsto rate atTop (𝓝 x)) : 2 < x :=
  improvement.2.trans_le (all_subsequences (φ := id) strictMono_id h)
