import Solution
import TargetSpec

open Finset
open scoped Classical
open HC

example : HTarget.decrease := @HC.fewer
example : HTarget.potential := @HC.gain
example : HTarget.decoding := @HC.stable
example : HTarget.theoremA := @HC.theorem_A
example : HTarget.small := @HC.small_count
example : HTarget.family := @HC.containers

example : (univ.powerset.filter fun S : Finset (Fin 4) => S.card ≤ 2).card = 11 := by decide
example : (univ.powerset.filter fun S : Finset (Fin 4) => S.card ≤ 0).card = 1 := by decide
example : (out (univ : Finset (Fin 3)) {{0},{1,2}}) = {1,2} := by decide
example : tailSet ({{0,1},{0,2}} : Fam (Fin 3)) 2 {0} = {{1},{2}} := by decide
example : (⌊8 * (2:ℝ)^2 * (1/32) * 3⌋₊ : ℕ) = 3 := by norm_num
example : ∃ A : Fam (Fin 3), A.card ≤ 1 ∧
    (∀ C ∈ A, certified univ 2 (1/128) {{0,1},{1,2}} C) ∧
    ∀ I ⊆ univ, free {{0,1},{1,2}} I → ∃ C ∈ A, I ⊆ C := by
  have h := HC.containers (U:=univ) (r:=2) (p:=1/128)
    (H:=({{0,1},{1,2}} : Fam (Fin 3))) (by decide) (by norm_num) (by norm_num) (by decide)
  norm_num at h ⊢
  exact h
