import PriorProfile
import PriorGrowth

open Filter Set EuclideanGeometry Erdos733 Erdos211 Miner733 Lower733 Profile733
open scoped Topology Classical

namespace Pencil733
noncomputable section

/-- Add the common center to each non-singleton part and ignore ordinary lines. -/
def encode (M : Multiset ℕ) : Multiset ℕ := (M.filter (2 ≤ ·)).map Nat.succ

def centered (P : Finset Point) (o : Point) : Prop :=
  ∀ l : Line, 3 ≤ lineCount P l → o ∈ l.val

/-- Full lists with a witness where every line of size at least three
    passes through the same point of the configuration. -/
def pencils (n : ℕ) : Set (List ℕ) :=
  {X | ∃ P : Finset Point, P.card = n ∧ (∃ o ∈ P, centered P o) ∧
    ∃ L : Finset Line, (∀ l : Line, l ∈ L ↔ 2 ≤ lineCount P l) ∧ X = lineSizeSequence P L}

/-- A line of size k through the center uses k - 1 other points. -/
def cost (M : Multiset ℕ) : ℕ := (M.map Nat.pred).sum

end
end Pencil733
