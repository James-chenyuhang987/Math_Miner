import CheckedPG
import CheckedHits
import CheckedLines

open Finset Real Erdos664BlockDesign Design664 LineBox
open scoped Classical

namespace Log664
noncomputable section

def orderMin (k : ℕ) := k ^ (24 * k)
def stop (k : ℕ) := k ^ 3
def zeta (k : ℕ) := (k:ℝ) ^ 20
def memory (q k : ℕ) := width q (k+1) (zeta k)
def num (q k : ℕ) := (planeN q + 1) ^ (memory q k * stop k)
def rate (q k : ℕ) := 1 / ((q:ℝ) * (k:ℝ)^4)
def penalty (q k : ℕ) := (q:ℝ) / (4 * (k:ℝ)^4)

def lightLines {q : ℕ} [Fact q.Prime] (k : ℕ) (C : Finset (PG q)) :=
  (univ : Finset (PG q)).filter fun l => (C ∩ linePts l).card ≤ 64*k

def tags {q : ℕ} [Fact q.Prime] (s : ℕ) (C : Finset (PG q)) (l : PG q) : Samples (PG q) s :=
  (C ∩ linePts l) ×ˢ univ

end
end Log664
