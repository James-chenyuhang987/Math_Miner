/- Independent restatement based on Formal Conjectures, Erdős #733 and Erdős (1981),
   formula (2). Plane and full-list definitions adapted from the Formal Conjectures
   Authors (2026), Apache-2.0. The additional estimates are project extensions. -/
import Mathlib

namespace DenseTarget
open Filter
open scoped Topology Classical
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Line := {l : AffineSubspace ℝ Plane //
  (l : Set Plane).Nonempty ∧ Module.finrank ℝ l.direction = 1}

def sizeOn (P : Finset Plane) (l : Line) := (P.filter fun x => x ∈ l.val).card

def lists (P : Finset Plane) (X : List ℕ) : Prop :=
  ∃ L : Finset Line, (∀ l : Line, l ∈ L ↔ 2 ≤ sizeOn P l) ∧
    X = (L.val.map (sizeOn P)).sort (· ≤ ·)

def full (n : ℕ) := {X | ∃ P : Finset Plane, P.card = n ∧ lists P X}

def regular (P : Finset Plane) (x : Plane) : Prop :=
  ∀ R : Finset Line, (∀ l ∈ R, 3 ≤ sizeOn P l ∧ x ∈ l.val) → R.card ≤ 2

def restricted (n : ℕ) := {X | ∃ P : Finset Plane, P.card = n ∧
  (∀ x ∈ P, regular P x) ∧ lists P X}

def family (n e : ℕ) := {X | ∃ P E : Finset Plane, P.card = n ∧ E ⊆ P ∧ E.card ≤ e ∧
    (∀ x ∈ P \ E, regular P x) ∧ lists P X}

def M (X : List ℕ) (t : ℕ) := (X.map (·-t)).sum
def B (n e : ℕ) := (full n \ family n e).ncard
def f (n : ℕ) := (full n).ncard
def h (n : ℕ) := (restricted n).ncard
def small (e : ℕ → ℕ) := Tendsto (fun n : ℕ => (e n:ℝ)/n) atTop (𝓝 0)
def rate (n : ℕ) := Real.log (f n) / Real.sqrt n
def remainder (e : ℕ → ℕ) (n : ℕ) := Real.log (B n (e n)) / Real.sqrt n
def C := Real.pi * Real.sqrt (2/3)
def K := 2 * Real.pi / Real.sqrt 3
def short (M : Multiset ℕ) (t j : ℕ) :=
  ∑ i ∈ Finset.range (t+2), Multiset.replicate (M.count i / j) i
def residues (M : Multiset ℕ) (t j : ℕ) : Fin (t+2) → Fin (j+1) :=
  fun i => Fin.ofNat _ (M.count i.val % j)
def high (M : Multiset ℕ) (t : ℕ) := (M.filter (t+2 ≤ ·)).map (· - t)
def recovery : Prop := ∀ {M N : Multiset ℕ} {t j : ℕ}, 0 < j →
    high M t = high N t → short M t j = short N t j →
    residues M t j = residues N t j → M = N

def price (n t b j : ℕ) := Fintype.card b.Partition *
    Fintype.card (2*n/j).Partition * (j+1)^(t+2)
def lightCount : Prop := ∀ {n t b j : ℕ}, 2 ≤ t → 0 < j →
    {X ∈ restricted n | M X t < b}.ncard ≤ price n t b j
def combine : Prop := ∀ {m r t e j : ℕ}, 0 < j → 2 ≤ t → e ≤ t^2 →
    t*(6*(r.sqrt+1)) < r → h m ≤ price m t (2*m-r) j + B (m+r) e
def T (e : ℕ → ℕ) (n : ℕ) := (e n).sqrt + 2
def cutoff : Prop := ∀ {e}, small e →
    Tendsto (fun n : ℕ => (T e n : ℝ)/Real.sqrt n) atTop (𝓝 0)
def room : Prop := ∀ {e} {d : ℕ}, 2 ≤ d → small e →
    ∀ᶠ n : ℕ in atTop, T e n * (6*((n/d).sqrt+1)) < n/d
def m (n d : ℕ) := n - n / d
def s (d : ℕ) := 1 - 1 / (d:ℝ)
def cost : Prop := ∀ {e} {d j : ℕ}, 2 ≤ d → 0 < j → small e →
    Tendsto (fun n : ℕ => Real.log (price (m n d) (T e n) (2*m n d - n/d) j) / Real.sqrt n)
      atTop (𝓝 (C * Real.sqrt (2*s d - 1/d) + C * Real.sqrt (2*s d/j)))
def gap : Prop := ∀ {d : ℕ}, 2 ≤ d →
    C * Real.sqrt (2*s d - 1 / d) < K * Real.sqrt (s d)
def half : Prop := ∀ {e} {d : ℕ}, 2 ≤ d → small e →
    ∀ᶠ n : ℕ in atTop, h (m n d) < 2 * B n (e n)
def abundance : Prop := ∀ {e} {a : ℝ}, a < K → small e →
    ∀ᶠ n : ℕ in atTop, Real.exp (a * Real.sqrt n) < (B n (e n) : ℝ)
def difference : Prop := ∀ {e}, small e →
    Tendsto (fun n => rate n - remainder e n) atTop (𝓝 0)
def limit : Prop := ∀ {e} {L : ℝ}, small e →
    (Tendsto rate atTop (𝓝 L) ↔ Tendsto (remainder e) atTop (𝓝 L))
def logShare : Prop := ∀ {e}, small e →
    Tendsto (fun n : ℕ => Real.log ((B n (e n) : ℝ)/f n) / Real.sqrt n) atTop (𝓝 0)
def lower : Prop := ∀ {e} {a : ℝ}, 0 < a → small e →
    ∀ᶠ n : ℕ in atTop, Real.exp (-a * Real.sqrt n) < (B n (e n) : ℝ) / f n
def uniform : Prop := ∀ {a : ℝ}, a < K →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ δ*n →
      Real.exp (a * Real.sqrt n) < (B n k : ℝ)
def uniformShare : Prop := ∀ {a : ℝ}, 0 < a →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ δ*n →
      Real.exp (-a * Real.sqrt n) < (B n k : ℝ) / f n

end
end DenseTarget
