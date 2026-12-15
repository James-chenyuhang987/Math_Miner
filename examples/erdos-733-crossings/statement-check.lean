import Solution
import TargetSpec

open Filter Set EuclideanGeometry Erdos733 Erdos211 Miner733 Lower733 Profile733 Pencil733 Cross733
open scoped Topology Classical

example : CrossTarget.transversal := @Cross733.transverse
example : CrossTarget.appendLine := @Cross733.insert_line
example : CrossTarget.configuration := @Cross733.build_lines
example : CrossTarget.lists := @Cross733.realize_pair
example : CrossTarget.inclusion := @Cross733.sandwich
example : CrossTarget.incidences := @Cross733.incidence
example : CrossTarget.budget := @Cross733.incidence_core
example : CrossTarget.compression := @Cross733.list_partition
example : CrossTarget.cap := @Cross733.upper
example : CrossTarget.counting := @Cross733.pair_count
example : CrossTarget.witness := @Cross733.triangle
example : CrossTarget.separation := @Cross733.strict_pencil

example : (boundedLists 0).Nonempty :=
  Set.ncard_pos (sandwich 0).1 |>.mp (sandwich 0).2.1

example : 1 ≤ g 1 := (sandwich 1).2.1

example : ∃ X ∈ boundedLists 12, core X = {5,5,5} ∧ X ∉ pencils 12 := triangle 0

example : Fintype.card (11 : ℕ).Partition < f 12 := (strict_pencil (by decide : 12 ≤ 12)).2

example : ∃ X ∈ boundedLists 13, core X = {5,5,6} ∧ X ∉ pencils 13 := triangle 1

example : ∃ X ∈ boundedLists 15, core X = {3,3} := by
  simpa [small, big, columns] using
    (realize_pair (k := 0) (A := 0) (B := {0,0}) (v := 3) (by decide) (by simp) (by simp)
      (by intro i; simp [height]) (n := 15) (by decide))
