import Solution
import TargetSpec

open Filter Set EuclideanGeometry Erdos733 Erdos211 Miner733 Lower733 Profile733 Pencil733 Cross733 Square733 Sparse733 Grid733
open scoped Topology Classical

example : GridTarget.second := @Grid733.second_moment
example : GridTarget.first := @Grid733.first_moment
example : GridTarget.incidence := @Grid733.restricted_incidence
example : GridTarget.test := @Grid733.mass_upper
example : GridTarget.points := @Grid733.board_card
example : GridTarget.four := @Grid733.four_covers
example : GridTarget.heavy := @Grid733.grid_mass
example : GridTarget.obstruction := @Grid733.obstruction
example : GridTarget.everyRealization := @Grid733.force_many
example : GridTarget.strict := @Grid733.strict_count
example : GridTarget.tenth := @Grid733.strict_tenth
example : GridTarget.ninth := @Grid733.ninth
example : GridTarget.uniform := @Grid733.uniform_deficit
example : GridTarget.impossible := @Grid733.no_cover
example : GridTarget.remainder := @Grid733.decompose
example : GridTarget.comparison := @Grid733.difference_zero
example : GridTarget.limit := @Grid733.limit_iff

example : mass [2,2,3,6,9] 3 = 9 := by decide
example : mass [2,2,2,3,3] 2 = 2 := by decide
example : (board 8).card = 64 := by norm_num [board_card]
example : threshold 49 = 2 := by norm_num [threshold]
example : threshold 6400 = 26 := by norm_num [threshold]
example : countLists 49 4 < f 49 := strict_count (by decide) (by norm_num [threshold])
example : countLists 6400 640 < f 6400 := strict_tenth (by decide : 6400 ≤ (6400 : ℕ))
example : ∀ᶠ n : ℕ in atTop, ¬allLinesSequences n ⊆ rare n 12 :=
  no_cover (e := fun _ => 12) (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
