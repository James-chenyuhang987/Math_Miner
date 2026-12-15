import Solution
import TargetSpec

open Filter Set EuclideanGeometry Erdos733 Erdos211 Miner733 Lower733 Profile733 Pencil733 Cross733 Square733 Sparse733
open scoped Topology Classical

example : SparseTarget.noExceptions := @Sparse733.zero_family
example : SparseTarget.allExceptions := @Sparse733.full_family
example : SparseTarget.bounds := @Sparse733.compare_counts
example : SparseTarget.exactSet := @Sparse733.bad_set
example : SparseTarget.rich := @Sparse733.not_cheap
example : SparseTarget.budget := @Sparse733.charge
example : SparseTarget.dilation := @Sparse733.scaled_rich
example : SparseTarget.finite := @Sparse733.finite_bound
example : SparseTarget.uniform := @Sparse733.uniform_upper
example : SparseTarget.growth := @Sparse733.sparse_limit
example : SparseTarget.fixed := @Sparse733.fixed_limit
example : SparseTarget.squareRoot := @Sparse733.sqrt_limit
example : SparseTarget.criterion := @Sparse733.criterion
example : SparseTarget.concentration := @Sparse733.concentration
example : SparseTarget.alternative := @Sparse733.alternative_iff

example : rare 0 0 = allLinesSequences 0 := full_family 0

example : rare 9 0 = boundedLists 9 := zero_family 9

example : room 101 5 = 242 := by decide

example : factor 2 = 62208 := by decide

example : Nat.sqrt 10000 = 100 := by norm_num

example : Tendsto (fun n : ℕ => Real.log (countLists n 27) / Real.sqrt n)
    atTop (𝓝 (2 * Real.pi / Real.sqrt 3)) := fixed_limit 27

example : Tendsto (sparseRate Nat.sqrt) atTop (𝓝 (2 * Real.pi / Real.sqrt 3)) :=
  sqrt_limit

example (h : ∀ᶠ n : ℕ in atTop, allLinesSequences n ⊆ rare n n.sqrt) :
    Tendsto rate atTop (𝓝 (2 * Real.pi / Real.sqrt 3)) := criterion (e := Nat.sqrt) sqrt_fraction h
