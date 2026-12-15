import PriorWindow
import Mathlib.Combinatorics.SimpleGraph.Acyclic
open Erdos745 Fixed745
open scoped Topology BigOperators Classical

namespace Rank745
noncomputable section

def order {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) : ℕ :=
  if r = 0 then 0 else (rankedComponentOrders G).getD (r-1) 0

def lengthScale (n r : ℕ) : ℝ := rootScale n / rootScale r
def rankScale (n r : ℕ) : ℝ := criticalScale n / criticalScale r

def high (A : ℝ) : ℝ := Real.exp (width A) * (1/pathHeightDecay + 1)
def low (A : ℝ) : ℝ :=
  Real.exp (-(4*(width A)^2 + 8*width A)) * Real.exp (-19) / (4 * Real.sqrt 2)

end
end Rank745

namespace Rank745
open Erdos745 Fixed745
noncomputable section

def groupOf {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) :=
  (G.connectedComponentMk v).supp.toFinset

def outside {n : ℕ} (S : Finset (Fin n)) (G : SimpleGraph (Fin n)) :=
  Erdos746.graphOfEdges (edgeCoordinates G ∩ internalEdges Sᶜ)

def chunk (n k b : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
  ((Finset.univ.filter fun v : Fin n ↦
    k ≤ rootComponentOrder G v ∧ rootComponentOrder G v < b).card : ℝ)

end
end Rank745

namespace Rank745

def dense (n r : ℕ) (a C : ℝ) (G : SimpleGraph (Fin n)) : Prop :=
  2 ≤ a^2 * rankScale n r →
    (8*(C+1)*rootScale r) * criticalScale n <
      volume n ⌊a^2 * rankScale n r⌋₊ G

def sparse (n r : ℕ) (C : ℝ) (G : SimpleGraph (Fin n)) : Prop :=
  volume n ⌈rankScale n r⌉₊ G ≤ C * rootScale r * criticalScale n

def profile (n : ℕ) (c C : ℝ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ r : ℕ, 0 < r → r ≤ n → 0 < order G r →
    c * ((n:ℝ)/r)^(2/3:ℝ) ≤ order G r ∧ (order G r : ℝ) ≤ C * ((n:ℝ)/r)^(2/3:ℝ)

end Rank745
