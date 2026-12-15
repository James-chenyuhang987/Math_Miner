import LeanProject.ErdosProblems.P732.Basic

open Real Filter Finset ErdosProblems.P732
open scoped Topology Classical

namespace SharpTarget
noncomputable section

def F (n : ℕ) : ℝ := Set.ncard {xs : List ℕ | BlockCompatibleSequence n xs}

def squares : Prop :=
  ∀ {n : ℕ} {x : List ℕ}, BlockCompatibleSequence n x →
    (∑ i, (x.get i)^2) ≤ 2*n^2

def overflow : Prop :=
  ∀ {n s : ℕ} {x : List ℕ}, BlockCompatibleSequence n x → n ≤ s^2 →
    (∑ i, (x.get i - s)) ≤ n

def radix (s k : ℕ) := if k ≤ s then s^2 / k + 1 else 1

def packet : Prop :=
  ∀ {n s : ℕ} {x : List ℕ}, BlockCompatibleSequence n x → 0 < n → n ≤ s^2 →
    (∑ k ∈ range (n+1), Multiset.replicate (x.count k / radix s k)
      (if k ≤ s then 2*k-1 else 2*(k-s))).sum ≤ 6*n

def digits (s : ℕ) := Fintype.card (∀ i : Fin s, Fin (radix s (i.val+1)))

def code : Prop :=
  ∀ {n s : ℕ}, 0 < n → n ≤ s^2 →
    Set.ncard {xs : List ℕ | BlockCompatibleSequence n xs} ≤
      digits s * Fintype.card (6*n).Partition

def product : Prop := ∀ s, digits s * s.factorial ≤ (2*s^2)^s

def rawBound : Prop :=
  ∀ {n s : ℕ}, 0 < n → n ≤ s^2 →
    F n ≤ exp ((s:ℝ)*log (2*s) + s + π*√(2/3)*√(6*(n:ℝ)))

def interval : Prop :=
  ∀ {a b : ℝ}, 0 < a → a < b →
    ∀ᶠ x : ℝ in atTop, ∃ q : ℕ, q.Prime ∧ a*x < q ∧ (q:ℝ) ≤ b*x

def plane : Prop :=
  ∀ {a : ℝ}, 0 < a → a < 1 →
    ∀ᶠ n : ℕ in atTop, ∃ q : ℕ, q.Prime ∧ q^2+q+1 ≤ n ∧ a*√(n:ℝ)+2 ≤ q

def powerBound : Prop :=
  ∀ {n q : ℕ}, q.Prime → q^2+q+1 ≤ n → (q:ℝ)^(q-2) ≤ F n

def parameterLower : Prop :=
  ∀ {a : ℝ}, 0 < a → a < 1 →
    ∀ᶠ n : ℕ in atTop, exp (√(n:ℝ)*(a/2*log n + a*log a)) ≤ F n

def lower : Prop :=
  ∀ {c : ℝ}, c < 1/2 → ∀ᶠ n : ℕ in atTop, exp (c*√(n:ℝ)*log n) < F n

def upperFinite : Prop :=
  ∀ {n : ℕ}, 0 < n → F n ≤ exp (√(n:ℝ)*(log n/2 + 2*log 4 + 3 + 2*π))

def upper : Prop :=
  ∀ {c : ℝ}, 1/2 < c → ∀ᶠ n : ℕ in atTop, F n < exp (c*√(n:ℝ)*log n)

def limit : Prop :=
  Tendsto (fun n : ℕ => log (F n)/(√(n:ℝ)*log n)) atTop (𝓝 (1/2))

end
end SharpTarget
