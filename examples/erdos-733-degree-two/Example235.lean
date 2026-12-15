import Solution

open Erdos733 Lower733 Profile733 Cross733 Square733
open scoped Classical

namespace TwoExamples
def A : Multiset ℕ := {6,6,8,8,9,9,9,9,9}
def B : Multiset ℕ := {5,5,7,7,9,10,10,10,10}
def M : Multiset ℕ := A + Multiset.replicate 60 0
def N : Multiset ℕ := B + Multiset.replicate 60 0

example : key 2 5 M = key 2 5 N := by
  unfold key
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    fin_cases i <;> decide
  · funext i
    fin_cases i <;> decide

example : M = tags 64 {4,4,4,2,0} {5,5,5,5,5} := by decide +kernel
example : N = tags 64 {4,4,4,4,4} {5,4,4,3,3} := by decide +kernel
example : bill 13 5 A (shiftDown 2 B) = 235 := by decide
example : big 13 A = {24,24,24,24,24,24,22,22,20,15,15,15,15} := by decide
example : small 5 (shiftDown 2 B) = {8,8,10,10,12,13,13,13,13} := by decide

example : ∃ X ∈ boundedLists 235, core X = small 5 (shiftDown 2 B) + big 13 A := by
  apply realize_pair (by decide) (by simp [A]) (by simp [shiftDown,B]) _ (by decide)
  intro i
  by_cases hi : i ≤ 8
  · interval_cases i <;> decide
  · have h : height (shiftDown 2 B) i = 0 := by
      apply Multiset.card_eq_zero.mpr
      apply Multiset.filter_eq_nil.mpr
      have hb : ∀ j ∈ shiftDown 2 B, j ≤ 8 := by simp [shiftDown,B]
      exact fun j hj => not_lt.mpr ((hb j hj).trans (by omega))
    simp [h]
end TwoExamples
