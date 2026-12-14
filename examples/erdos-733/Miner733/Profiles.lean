/- Adapted for Lean 4.30 from plby/lean-proofs (8822f7ddef30fadbd92e1c6ab4ed897af356af5e),
   src/latest/ErdosProblems/Erdos733. Copyright (c) 2026 The Formal Conjectures Authors.
   Apache-2.0. See LICENSE.upstream and the case README for sources and changes. -/
import Mathlib
/-!
# Erdős Problem 733: definitions

The witnesses use a `Finset` of affine lines.  Thus the geometric lines are
distinct, while equal line cardinalities retain their multiplicity in the
resulting multiset.
-/

namespace Erdos733

noncomputable section

/-- The real Euclidean plane used in the incidence theorem. -/
abbrev Point := EuclideanSpace ℝ (Fin 2)

/-- A nonempty affine subspace of real dimension one. -/
abbrev Line := {ℓ : AffineSubspace ℝ Point // (ℓ : Set Point).Nonempty ∧ Module.finrank ℝ ℓ.direction = 1}

open Classical in
/-- The number of points of `P` lying on `ℓ`. -/
def lineCount (P : Finset Point) (ℓ : Line) : ℕ :=
  (P.filter fun p ↦ p ∈ (ℓ.1 : AffineSubspace ℝ Point)).card

/-- The multiset of cardinalities of the distinct lines in `L`. -/
def lineSizeMultiset (P : Finset Point) (L : Finset Line) : Multiset ℕ :=
  L.1.map (lineCount P)

/-- The canonical nondecreasing list representing the line-size multiset. -/
def lineSizeSequence (P : Finset Point) (L : Finset Line) : List ℕ :=
  (lineSizeMultiset P L).sort (· ≤ ·)

/-- Exact line compatibility from Erdős Problem 733.

The finset `L` enforces that the witnessing geometric lines are distinct.
Different members of `L` may have the same value of `lineCount`, which is
why the output is a list (equivalently a multiset) with repetitions. -/
def LineCompatible (n : ℕ) (X : List ℕ) : Prop :=
  ∃ P : Finset Point, P.card = n ∧
    ∃ L : Finset Line,
      (∀ ℓ ∈ L, 2 ≤ lineCount P ℓ) ∧
        X = lineSizeSequence P L

/-- The set counted in the statement of Problem 733. -/
def compatibleSequences (n : ℕ) : Set (List ℕ) :=
  {X | LineCompatible n X}

@[simp]
lemma lineSizeSequence_toMultiset (P : Finset Point) (L : Finset Line) :
    ((lineSizeSequence P L : List ℕ) : Multiset ℕ) = lineSizeMultiset P L := by
  classical
  exact Multiset.sort_eq _ _

lemma lineSizeSequence_sorted (P : Finset Point) (L : Finset Line) :
    (lineSizeSequence P L).Pairwise (· ≤ ·) := by
  classical
  exact Multiset.pairwise_sort _ _

lemma lineCount_le_card (P : Finset Point) (ℓ : Line) :
    lineCount P ℓ ≤ P.card := by
  classical
  exact Finset.card_filter_le _ _

lemma lineSizeMultiset_mem_bounds {P : Finset Point} {L : Finset Line}
    (hL : ∀ ℓ ∈ L, 2 ≤ lineCount P ℓ) {x : ℕ}
    (hx : x ∈ lineSizeMultiset P L) :
    2 ≤ x ∧ x ≤ P.card := by
  classical
  rw [lineSizeMultiset, Multiset.mem_map] at hx
  obtain ⟨ℓ, hℓ, rfl⟩ := hx
  have hℓL : ℓ ∈ L := by simpa using hℓ
  exact ⟨hL ℓ hℓL, lineCount_le_card P ℓ⟩

lemma LineCompatible.sorted {n : ℕ} {X : List ℕ}
    (hX : LineCompatible n X) : X.Pairwise (· ≤ ·) := by
  classical
  obtain ⟨P, _hP, L, _hL, rfl⟩ := hX
  exact lineSizeSequence_sorted P L

lemma LineCompatible.mem_bounds {n : ℕ} {X : List ℕ}
    (hX : LineCompatible n X) {x : ℕ} (hx : x ∈ X) :
    2 ≤ x ∧ x ≤ n := by
  classical
  obtain ⟨P, hP, L, hL, rfl⟩ := hX
  have hx' : x ∈ lineSizeMultiset P L := by
    rw [← lineSizeSequence_toMultiset]
    exact Multiset.mem_coe.mpr hx
  simpa only [hP] using lineSizeMultiset_mem_bounds hL hx'

end

end Erdos733

/-!
# Erdős Problem 733: the finite dyadic encoding

This file contains the purely combinatorial part of the proof.  A multiset
whose entries belong to the first `b` dyadic intervals and whose `i`th
interval contains at most `cap i` entries is encoded injectively in

`(i : Fin b) → Sym (Fin (dyadicScale i + 1)) (cap i)`.

In the `i`th coordinate an entry `x` is relabelled by `x - dyadicScale i`.
Unused positions are padded by the extra label `dyadicScale i`.  Filtering
out that extra label recovers each dyadic bucket, so the encoding is
injective.  Stars and bars then gives the product of binomial coefficients.
-/

namespace Erdos733

open Function

noncomputable section

/-- The left endpoint of the `i`th dyadic bucket: `2^(i+1)`. -/
def dyadicScale (i : ℕ) : ℕ :=
  2 ^ (i + 1)

lemma dyadicScale_pos (i : ℕ) : 0 < dyadicScale i := by
  simp [dyadicScale]

/-- Membership in the half-open dyadic interval `[2^(i+1), 2^(i+2))`. -/
def InDyadicBucket (i x : ℕ) : Prop :=
  dyadicScale i ≤ x ∧ x < 2 * dyadicScale i

instance (i x : ℕ) : Decidable (InDyadicBucket i x) :=
  by
    unfold InDyadicBucket
    infer_instance

/-- The part of a multiset lying in the `i`th dyadic bucket. -/
def dyadicBucket (i : ℕ) (M : Multiset ℕ) : Multiset ℕ :=
  M.filter (InDyadicBucket i)

@[simp]
lemma mem_dyadicBucket {i x : ℕ} {M : Multiset ℕ} :
    x ∈ dyadicBucket i M ↔ x ∈ M ∧ InDyadicBucket i x := by
  simp [dyadicBucket]

/-- Every entry of `M` lies in one of the first `b` dyadic buckets. -/
def SupportedInDyadicBuckets (b : ℕ) (M : Multiset ℕ) : Prop :=
  ∀ x ∈ M, ∃ i : Fin b, InDyadicBucket i x

/-- Multisets supported in the first `b` dyadic buckets and obeying the
prescribed bucket-cardinality caps. -/
def CappedDyadicMultisets (b : ℕ) (cap : Fin b → ℕ) :=
  {M : Multiset ℕ //
    SupportedInDyadicBuckets b M ∧
      ∀ i : Fin b, (dyadicBucket i M).card ≤ cap i}

/-- Relabel a member of the `i`th bucket by its offset from the bucket's
left endpoint.  Its value is strictly below `dyadicScale i`; the final
point of `Fin (dyadicScale i + 1)` is reserved for padding. -/
def dyadicLabel (i x : ℕ) (hx : InDyadicBucket i x) :
    Fin (dyadicScale i + 1) :=
  ⟨x - dyadicScale i, by
    have hlt : x - dyadicScale i < 2 * dyadicScale i - dyadicScale i :=
      Nat.sub_lt_sub_right hx.1 hx.2
    have htwo : 2 * dyadicScale i - dyadicScale i = dyadicScale i := by
      omega
    rw [htwo] at hlt
    exact hlt.trans (Nat.lt_succ_self _)⟩

@[simp]
lemma dyadicLabel_val (i x : ℕ) (hx : InDyadicBucket i x) :
    (dyadicLabel i x hx : ℕ) = x - dyadicScale i :=
  rfl

lemma dyadicLabel_lt (i x : ℕ) (hx : InDyadicBucket i x) :
    (dyadicLabel i x hx : ℕ) < dyadicScale i := by
  have hlt : x - dyadicScale i < 2 * dyadicScale i - dyadicScale i :=
    Nat.sub_lt_sub_right hx.1 hx.2
  have htwo : 2 * dyadicScale i - dyadicScale i = dyadicScale i := by
    omega
  simpa only [dyadicLabel_val, htwo] using hlt

/-- The extra label used to pad a bucket code to its cap. -/
def dyadicDummy (i : ℕ) : Fin (dyadicScale i + 1) :=
  ⟨dyadicScale i, Nat.lt_succ_self _⟩

@[simp]
lemma dyadicDummy_val (i : ℕ) : (dyadicDummy i : ℕ) = dyadicScale i :=
  rfl

/-- Relabel all entries in one dyadic bucket. -/
def relabelDyadicBucket (i : ℕ) (M : Multiset ℕ) :
    Multiset (Fin (dyadicScale i + 1)) :=
  Multiset.pmap (dyadicLabel i) (dyadicBucket i M)
    (fun _x hx ↦ (mem_dyadicBucket.mp hx).2)

@[simp]
lemma card_relabelDyadicBucket (i : ℕ) (M : Multiset ℕ) :
    (relabelDyadicBucket i M).card = (dyadicBucket i M).card := by
  simp [relabelDyadicBucket, Multiset.card_pmap]

lemma relabelDyadicBucket_mem_lt {i : ℕ} {M : Multiset ℕ}
    {y : Fin (dyadicScale i + 1)} (hy : y ∈ relabelDyadicBucket i M) :
    (y : ℕ) < dyadicScale i := by
  rw [relabelDyadicBucket, Multiset.mem_pmap] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact dyadicLabel_lt i x _

/-- Inverse arithmetic map for genuine (non-padding) bucket labels. -/
def decodeDyadicLabel (i : ℕ) (y : Fin (dyadicScale i + 1)) : ℕ :=
  dyadicScale i + y

lemma map_decode_relabelDyadicBucket (i : ℕ) (M : Multiset ℕ) :
    (relabelDyadicBucket i M).map (decodeDyadicLabel i) = dyadicBucket i M := by
  rw [relabelDyadicBucket, Multiset.map_pmap]
  let hB : ∀ x ∈ dyadicBucket i M, InDyadicBucket i x :=
    fun _x hx ↦ (mem_dyadicBucket.mp hx).2
  change Multiset.pmap
      (fun x hx ↦ decodeDyadicLabel i (dyadicLabel i x hx))
      (dyadicBucket i M) hB = dyadicBucket i M
  calc
    Multiset.pmap
          (fun x hx ↦ decodeDyadicLabel i (dyadicLabel i x hx))
          (dyadicBucket i M) hB =
        Multiset.pmap (fun x (_ : InDyadicBucket i x) ↦ x)
          (dyadicBucket i M) hB := by
      apply Multiset.pmap_congr
      intro x hx h₁ h₂
      simp only [decodeDyadicLabel, dyadicLabel_val]
      exact Nat.add_sub_of_le h₁.1
    _ = (dyadicBucket i M).map id := by
      exact Multiset.pmap_eq_map _ _ _ hB
    _ = dyadicBucket i M := by
      simpa only using (Multiset.map_id (dyadicBucket i M))

/-- The padded multiset underlying the code of one bucket. -/
def paddedDyadicBucket (i : ℕ) (M : Multiset ℕ) (c : ℕ) :
    Multiset (Fin (dyadicScale i + 1)) :=
  relabelDyadicBucket i M +
    Multiset.replicate (c - (dyadicBucket i M).card) (dyadicDummy i)

lemma card_paddedDyadicBucket {i c : ℕ} {M : Multiset ℕ}
    (hcap : (dyadicBucket i M).card ≤ c) :
    (paddedDyadicBucket i M c).card = c := by
  simp [paddedDyadicBucket, Nat.add_sub_of_le hcap]

/-- The fixed-length symmetric-power code for one capped bucket. -/
def encodeDyadicBucket (i : ℕ) (M : Multiset ℕ) (c : ℕ)
    (hcap : (dyadicBucket i M).card ≤ c) :
    Sym (Fin (dyadicScale i + 1)) c :=
  Sym.mk (paddedDyadicBucket i M c) (card_paddedDyadicBucket hcap)

lemma filter_paddedDyadicBucket (i : ℕ) (M : Multiset ℕ) (c : ℕ) :
    (paddedDyadicBucket i M c).filter
        (fun y : Fin (dyadicScale i + 1) ↦ (y : ℕ) < dyadicScale i) =
      relabelDyadicBucket i M := by
  rw [paddedDyadicBucket, Multiset.filter_add]
  rw [Multiset.filter_eq_self.mpr]
  · rw [Multiset.filter_eq_nil.mpr, add_zero]
    intro y hy
    simp only [Multiset.mem_replicate] at hy
    rcases hy with ⟨-, rfl⟩
    simp
  · intro y hy
    exact relabelDyadicBucket_mem_lt hy

/-- Simultaneously encode all capped dyadic buckets. -/
def encodeCappedDyadicMultiset {b : ℕ} {cap : Fin b → ℕ}
    (M : CappedDyadicMultisets b cap) :
    (i : Fin b) → Sym (Fin (dyadicScale i + 1)) (cap i) :=
  fun i ↦ encodeDyadicBucket i M.1 (cap i) (M.2.2 i)

end
end Erdos733
