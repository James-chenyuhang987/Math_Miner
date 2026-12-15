import CheckedHC

open Finset HC
open scoped Classical

namespace LineBox
noncomputable section

def edges {α ι : Type} [DecidableEq α] (r : ℕ) (U : Finset α)
    (J : Finset ι) (L : ι → Finset α) : Fam α :=
  (powersetCard r U).filter fun E => ∃ j ∈ J, E ⊆ L j

def thin {α ι : Type} [DecidableEq α] (r : ℕ) (I : Finset α)
    (J : Finset ι) (L : ι → Finset α) :=
  ∀ j ∈ J, (I ∩ L j).card < r

def linear {α ι : Type} [DecidableEq α] (J : Finset ι) (L : ι → Finset α) :=
  ∀ i ∈ J, ∀ j ∈ J, i ≠ j → (L i ∩ L j).card ≤ 1

def dense {α ι : Type} [DecidableEq α] (q : ℕ) (U : Finset α)
    (J : Finset ι) (L : ι → Finset α) :=
  ∀ X ⊆ U, q * X.card ≤ ∑ j ∈ J, (X ∩ L j).card

def localEdges {α : Type} [DecidableEq α] (G : Fam α) (B : Finset α) :=
  G.filter fun E => E ⊆ B

def width (q r : ℕ) (z : ℝ) := ⌊64 * (r:ℝ)^3 * q / z⌋₊

end
end LineBox
