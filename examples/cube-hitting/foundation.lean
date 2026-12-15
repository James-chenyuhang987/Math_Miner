import Mathlib

open Finset Real
open scoped Classical

namespace CubeHit

noncomputable def miss {α : Type} (p : ℝ) (F X : Finset α) : ℝ :=
  if Disjoint X F then p * 2 ^ F.card else 0

noncomputable def weight {α ι : Type} (p : ℝ) (S : ι → Finset α) (I : Finset ι)
    (X : Finset α) : ℝ := ∏ i ∈ I, (1 - miss p (S i) X)

noncomputable def near {α ι : Type} [DecidableEq α] (S : ι → Finset α) (I : Finset ι) (i : ι) : Finset ι :=
  I.filter fun j => ¬ Disjoint (S i) (S j)

def hits {α ι : Type} [DecidableEq α] (U : Finset α) (S : ι → Finset α) (I : Finset ι) :=
  U.powerset.filter fun X => ∀ i ∈ I, ¬ Disjoint X (S i)

end CubeHit
