/-
Generic fair-bit estimates adapted from plby/lean-proofs, commit
8822f7ddef30fadbd92e1c6ab4ed897af356af5e, Erdős #664 Probability/Analysis.
See the upstream source notice in LICENSE.upstream.
-/
import Mathlib

namespace Miner664
open scoped BigOperators ENNReal NNReal
open Finset MeasureTheory ProbabilityTheory

attribute [local instance] Classical.propDecidable Classical.decEq

noncomputable def incidenceSet {L P : Type*} [Fintype L] [DecidableEq P]
    (A : L → Finset P) (p : P) : Finset L :=
  Finset.univ.filter fun l => p ∈ A l

lemma sum_card_inter_eq_sum_degrees {L P : Type*} [Fintype L]
    [DecidableEq P] (A : L → Finset P) (T : Finset P) :
    ∑ l, #(T ∩ A l) =
      ∑ p ∈ T, #(Finset.univ.filter fun l => p ∈ A l) := by
  classical
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  simp

noncomputable def fairBitMeasure : Measure Bool :=
  (PMF.uniformOfFintype Bool).toMeasure

instance : IsProbabilityMeasure fairBitMeasure := by
  rw [fairBitMeasure]
  infer_instance

noncomputable def fairVectorMeasure (ι : Type*) [Fintype ι] : Measure (ι → Bool) :=
  Measure.pi fun _ : ι => fairBitMeasure

instance (ι : Type*) [Fintype ι] : IsProbabilityMeasure (fairVectorMeasure ι) := by
  rw [fairVectorMeasure]
  infer_instance

@[simp] lemma fairBitMeasure_singleton (b : Bool) :
    fairBitMeasure {b} = (1 : ℝ≥0∞) / 2 := by
  rw [fairBitMeasure,
    PMF.toMeasure_apply (PMF.uniformOfFintype Bool) (MeasurableSet.singleton b)]
  simp [PMF.uniformOfFintype_apply]

lemma fairVectorMeasure_coord {ι : Type*} [Fintype ι] (i : ι) (b : Bool) :
    fairVectorMeasure ι {ω | ω i = b} = (1 : ℝ≥0∞) / 2 := by
  change fairVectorMeasure ι (Function.eval i ⁻¹' {b}) = _
  calc
    fairVectorMeasure ι (Function.eval i ⁻¹' {b}) =
        (fairVectorMeasure ι).map (Function.eval i) {b} := by
      rw [Measure.map_apply (by fun_prop) (MeasurableSet.singleton b)]
    _ = fairBitMeasure {b} := by
      rw [fairVectorMeasure,
        (measurePreserving_eval (μ := fun _ : ι => fairBitMeasure) i).map_eq]
    _ = _ := fairBitMeasure_singleton b

lemma fairVector_iIndep_eval {ι : Type*} [Fintype ι] :
    iIndepFun (fun i : ι => Function.eval i) (fairVectorMeasure ι) := by
  rw [fairVectorMeasure]
  exact iIndepFun_pi (μ := fun _ : ι => fairBitMeasure)
    (X := fun _ b => b) (by fun_prop)

/-- The probability that all coordinates in `s` are false is exactly `2⁻ˢ`. -/
lemma fairVector_measure_all_false {ι : Type*} [Fintype ι] (s : Finset ι) :
    fairVectorMeasure ι (⋂ i ∈ s, Function.eval i ⁻¹' ({false} : Set Bool)) =
      ((1 : ℝ≥0∞) / 2) ^ s.card := by
  rw [(fairVector_iIndep_eval (ι := ι)).measure_inter_preimage_eq_mul s
    (sets := fun _ => ({false} : Set Bool)) (by simp)]
  calc
    (∏ i ∈ s, fairVectorMeasure ι (Function.eval i ⁻¹' ({false} : Set Bool))) =
        ∏ _i ∈ s, ((1 : ℝ≥0∞) / 2) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact fairVectorMeasure_coord i false
    _ = _ := by simp

def rowHits {ι : Type*} (s : Finset ι) (ω : ι → Bool) : Prop :=
  ∃ i ∈ s, ω i = true

lemma rowHits_compl {ι : Type*} (s : Finset ι) :
    {ω : ι → Bool | rowHits s ω}ᶜ =
      ⋂ i ∈ s, Function.eval i ⁻¹' ({false} : Set Bool) := by
  ext ω
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq, rowHits, Set.mem_iInter,
    Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · intro h i hi
    by_contra hfalse
    have htrue : ω i = true := Bool.eq_true_of_not_eq_false hfalse
    exact h ⟨i, hi, htrue⟩
  · intro h hhit
    obtain ⟨i, hi, htrue⟩ := hhit
    simpa [htrue] using h i hi

lemma fairVector_measure_rowHits {ι : Type*} [Fintype ι] (s : Finset ι) :
    (fairVectorMeasure ι).real {ω | rowHits s ω} =
      1 - ((1 : ℝ) / 2) ^ s.card := by
  have hmeas : MeasurableSet {ω : ι → Bool | rowHits s ω} :=
    MeasurableSet.of_discrete
  have hc := measureReal_compl (μ := fairVectorMeasure ι) hmeas
  have hfalse : (fairVectorMeasure ι).real {ω : ι → Bool | rowHits s ω}ᶜ =
      ((1 : ℝ) / 2) ^ s.card := by
    rw [rowHits_compl, Measure.real, fairVector_measure_all_false]
    norm_num
  rw [hfalse] at hc
  have huniv : (fairVectorMeasure ι).real Set.univ = 1 := by simp
  rw [huniv] at hc
  linarith

def rademacher {ι : Type*} (i : ι) (ω : ι → Bool) : ℝ :=
  if ω i = true then 1 else -1

lemma fairBit_integral_rademacher :
    ∫ b : Bool, (if b then (1 : ℝ) else -1) ∂fairBitMeasure = 0 := by
  rw [fairBitMeasure, PMF.integral_eq_sum]
  norm_num [PMF.uniformOfFintype_apply]

lemma fairVector_integral_rademacher {ι : Type*} [Fintype ι] (i : ι) :
    ∫ ω, rademacher i ω ∂fairVectorMeasure ι = 0 := by
  rw [fairVectorMeasure]
  exact (MeasureTheory.integral_comp_eval (i := i) (μ := fun _ : ι => fairBitMeasure)
    (f := fun b : Bool => if b then (1 : ℝ) else -1) (by fun_prop)).trans
      fairBit_integral_rademacher

lemma fairVector_iIndep_rademacher {ι : Type*} [Fintype ι] :
    iIndepFun (fun i : ι => rademacher i) (fairVectorMeasure ι) := by
  rw [fairVectorMeasure]
  change iIndepFun (fun i ω => if ω i = true then (1 : ℝ) else -1)
    (Measure.pi fun _ : ι => fairBitMeasure)
  exact iIndepFun_pi (μ := fun _ : ι => fairBitMeasure)
    (X := fun _ b => if b = true then (1 : ℝ) else -1) (by fun_prop)

lemma fairVector_subgaussian_rademacher {ι : Type*} [Fintype ι] (i : ι) :
    HasSubgaussianMGF (rademacher i) 1 (fairVectorMeasure ι) := by
  convert hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (μ := fairVectorMeasure ι) (X := rademacher i) (a := (-1 : ℝ)) (b := 1)
    (by fun_prop) (Filter.Eventually.of_forall fun ω => by
      simp only [rademacher]
      split <;> norm_num) (fairVector_integral_rademacher i) using 1; norm_num

lemma fairVector_sum_le_neg {ι : Type*} [Fintype ι] (s : Finset ι)
    (t : ℝ) (ht : 0 ≤ t) :
    (fairVectorMeasure ι).real {ω | ∑ i ∈ s, rademacher i ω ≤ -t} ≤
      Real.exp (-t ^ 2 / (2 * s.card)) := by
  let X : ι → (ι → Bool) → ℝ := fun i ω => -rademacher i ω
  have h_indep : iIndepFun X (fairVectorMeasure ι) := by
    have h := (fairVector_iIndep_rademacher (ι := ι)).comp
      (fun _ => fun x : ℝ => -x) (fun _ => measurable_neg)
    exact h.congr (fun i => Filter.Eventually.of_forall fun ω => by rfl)
  have h_subG : ∀ i ∈ s, HasSubgaussianMGF (X i) 1 (fairVectorMeasure ι) := by
    intro i hi
    exact (fairVector_subgaussian_rademacher (ι := ι) i).neg.congr
      (Filter.Eventually.of_forall fun ω => by rfl)
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun h_indep
    (c := fun _ => (1 : ℝ≥0)) (s := s) h_subG
  have h := hsum.measure_ge_le ht
  have hevent :
      {ω | ∑ i ∈ s, rademacher i ω ≤ -t} =
        {ω | t ≤ ∑ i ∈ s, X i ω} := by
    ext ω
    change (∑ i ∈ s, rademacher i ω) ≤ -t ↔ t ≤ ∑ i ∈ s, X i ω
    rw [show (∑ i ∈ s, X i ω) = -(∑ i ∈ s, rademacher i ω) by simp [X]]
    constructor <;> intro hω <;> linarith
  rw [hevent]
  convert h using 1; norm_num

lemma sum_rademacher_eq_two_card_sub_card {ι : Type*}
    (s : Finset ι) (ω : ι → Bool) :
    ∑ i ∈ s, rademacher i ω =
      2 * (#(s.filter fun i => ω i = true) : ℝ) - s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      by_cases hω : ω a = true
      · have hf : (insert a s).filter (fun i => ω i = true) =
            insert a (s.filter fun i => ω i = true) := by
          ext i
          simp only [mem_filter, mem_insert]
          constructor
          · rintro ⟨hi, hit⟩
            exact hi.imp_right fun his => ⟨his, hit⟩
          · rintro (rfl | ⟨his, hit⟩)
            · exact ⟨Or.inl rfl, hω⟩
            · exact ⟨Or.inr his, hit⟩
        have haf : a ∉ s.filter (fun i => ω i = true) := by simp [ha]
        rw [sum_insert ha, rademacher, if_pos hω, ih, hf,
          Finset.card_insert_of_notMem haf, Finset.card_insert_of_notMem ha]
        push_cast
        ring
      · have hf : (insert a s).filter (fun i => ω i = true) =
            s.filter fun i => ω i = true := by
          ext i
          simp only [mem_filter, mem_insert]
          constructor
          · rintro ⟨hi, hit⟩
            rcases hi with rfl | his
            · exact False.elim (hω hit)
            · exact ⟨his, hit⟩
          · rintro ⟨his, hit⟩
            exact ⟨Or.inr his, hit⟩
        rw [sum_insert ha, rademacher, if_neg hω, ih, hf,
          Finset.card_insert_of_notMem ha]
        push_cast
        ring

lemma fairVector_card_filter_lower_tail {ι : Type*} [Fintype ι]
    (s : Finset ι) :
    (fairVectorMeasure ι).real
        {ω | (#(s.filter fun i => ω i = true) : ℝ) ≤ (2 / 5 : ℝ) * s.card} ≤
      Real.exp (-(s.card : ℝ) / 50) := by
  have hsub :
      {ω | (#(s.filter fun i => ω i = true) : ℝ) ≤ (2 / 5 : ℝ) * s.card} ⊆
        {ω | ∑ i ∈ s, rademacher i ω ≤ -((s.card : ℝ) / 5)} := by
    intro ω hω
    change (#(s.filter fun i => ω i = true) : ℝ) ≤ (2 / 5 : ℝ) * s.card at hω
    change (∑ i ∈ s, rademacher i ω) ≤ -((s.card : ℝ) / 5)
    rw [sum_rademacher_eq_two_card_sub_card]
    linarith
  refine (measureReal_mono hsub).trans ?_
  refine (fairVector_sum_le_neg s ((s.card : ℝ) / 5) (by positivity)).trans_eq ?_
  by_cases hs : s.card = 0
  · simp [hs]
  · field_simp
    ring_nf

/-! ### Random subfamilies of a finite incidence structure -/

noncomputable def fairMatrixMeasure (L P : Type*) [Fintype L] [Fintype P] :
    Measure (L → P → Bool) :=
  Measure.pi fun _ : L => fairVectorMeasure P

instance (L P : Type*) [Fintype L] [Fintype P] :
    IsProbabilityMeasure (fairMatrixMeasure L P) := by
  rw [fairMatrixMeasure]
  infer_instance

lemma fairMatrix_iIndep_rows (L P : Type*) [Fintype L] [Fintype P] :
    iIndepFun (fun l : L => Function.eval l) (fairMatrixMeasure L P) := by
  rw [fairMatrixMeasure]
  exact iIndepFun_pi (μ := fun _ : L => fairVectorMeasure P)
    (X := fun _ row => row) (by fun_prop)

lemma fairMatrixMeasure_row {L P : Type*} [Fintype L] [Fintype P]
    (l : L) {E : Set (P → Bool)} (hE : MeasurableSet E) :
    fairMatrixMeasure L P (Function.eval l ⁻¹' E) = fairVectorMeasure P E := by
  calc
    fairMatrixMeasure L P (Function.eval l ⁻¹' E) =
        (fairMatrixMeasure L P).map (Function.eval l) E := by
      rw [Measure.map_apply (by fun_prop) hE]
    _ = fairVectorMeasure P E := by
      rw [fairMatrixMeasure,
        (measurePreserving_eval (μ := fun _ : L => fairVectorMeasure P) l).map_eq]

def matrixRademacher {L P : Type*} (p : P) (l : L)
    (ω : L → P → Bool) : ℝ :=
  rademacher p (ω l)

lemma fairMatrix_iIndep_rademacher {L P : Type*} [Fintype L] [Fintype P]
    (p : P) :
    iIndepFun (fun l : L => matrixRademacher p l) (fairMatrixMeasure L P) := by
  have h := (fairMatrix_iIndep_rows L P).comp
    (mγ := fun _ => Real.measurableSpace)
    (fun _ : L => (rademacher p : (P → Bool) → ℝ)) (fun _ => by fun_prop)
  exact h.congr (fun l => Filter.Eventually.of_forall fun ω => by rfl)

lemma fairMatrix_integral_rademacher {L P : Type*} [Fintype L] [Fintype P]
    (p : P) (l : L) :
    ∫ ω, matrixRademacher p l ω ∂fairMatrixMeasure L P = 0 := by
  rw [fairMatrixMeasure]
  exact (MeasureTheory.integral_comp_eval (i := l)
    (μ := fun _ : L => fairVectorMeasure P) (f := rademacher p)
    (by fun_prop)).trans (fairVector_integral_rademacher p)

lemma fairMatrix_subgaussian_rademacher {L P : Type*} [Fintype L] [Fintype P]
    (p : P) (l : L) :
    HasSubgaussianMGF (matrixRademacher p l) 1 (fairMatrixMeasure L P) := by
  convert hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (μ := fairMatrixMeasure L P) (X := matrixRademacher p l)
    (a := (-1 : ℝ)) (b := 1) (by fun_prop)
    (Filter.Eventually.of_forall fun ω => by
      simp only [matrixRademacher, rademacher]
      split <;> norm_num)
    (fairMatrix_integral_rademacher p l) using 1; norm_num

lemma fairMatrix_sum_le_neg {L P : Type*} [Fintype L] [Fintype P]
    (p : P) (s : Finset L) (t : ℝ) (ht : 0 ≤ t) :
    (fairMatrixMeasure L P).real
        {ω | ∑ l ∈ s, matrixRademacher p l ω ≤ -t} ≤
      Real.exp (-t ^ 2 / (2 * s.card)) := by
  let X : L → (L → P → Bool) → ℝ := fun l ω => -matrixRademacher p l ω
  have h_indep : iIndepFun X (fairMatrixMeasure L P) := by
    have h := (fairMatrix_iIndep_rademacher (L := L) p).comp
      (fun _ => fun x : ℝ => -x) (fun _ => measurable_neg)
    exact h.congr (fun l => Filter.Eventually.of_forall fun ω => by rfl)
  have h_subG : ∀ l ∈ s, HasSubgaussianMGF (X l) 1 (fairMatrixMeasure L P) := by
    intro l hl
    exact (fairMatrix_subgaussian_rademacher p l).neg.congr
      (Filter.Eventually.of_forall fun ω => by rfl)
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun h_indep
    (c := fun _ => (1 : ℝ≥0)) (s := s) h_subG
  have h := hsum.measure_ge_le ht
  have hevent :
      {ω | ∑ l ∈ s, matrixRademacher p l ω ≤ -t} =
        {ω | t ≤ ∑ l ∈ s, X l ω} := by
    ext ω
    change (∑ l ∈ s, matrixRademacher p l ω) ≤ -t ↔ t ≤ ∑ l ∈ s, X l ω
    rw [show (∑ l ∈ s, X l ω) = -(∑ l ∈ s, matrixRademacher p l ω) by
      simp [X]]
    constructor <;> intro hω <;> linarith
  rw [hevent]
  convert h using 1; norm_num

lemma fairMatrix_card_filter_lower_tail {L P : Type*} [Fintype L] [Fintype P]
    (p : P) (s : Finset L) :
    (fairMatrixMeasure L P).real
        {ω | (#(s.filter fun l => ω l p = true) : ℝ) ≤ (1 / 4 : ℝ) * s.card} ≤
      Real.exp (-(s.card : ℝ) / 8) := by
  have hsub :
      {ω | (#(s.filter fun l => ω l p = true) : ℝ) ≤ (1 / 4 : ℝ) * s.card} ⊆
        {ω | ∑ l ∈ s, matrixRademacher p l ω ≤ -((s.card : ℝ) / 2)} := by
    intro ω hω
    change (#(s.filter fun l => ω l p = true) : ℝ) ≤ (1 / 4 : ℝ) * s.card at hω
    change (∑ l ∈ s, rademacher l (fun l => ω l p)) ≤ -((s.card : ℝ) / 2)
    rw [sum_rademacher_eq_two_card_sub_card]
    linarith
  refine (measureReal_mono hsub).trans ?_
  refine (fairMatrix_sum_le_neg p s ((s.card : ℝ) / 2) (by positivity)).trans_eq ?_
  by_cases hs : s.card = 0
  · simp [hs]
  · field_simp
    ring_nf

def rowsHit {L P : Type*} [DecidableEq P] (A : L → Finset P) (T : Finset P)
    (S : Finset L) (ω : L → P → Bool) : Prop :=
  ∀ l ∈ S, rowHits (T ∩ A l) (ω l)

lemma rowsHit_event_eq {L P : Type*} [DecidableEq P] (A : L → Finset P) (T : Finset P)
    (S : Finset L) :
    {ω : L → P → Bool | rowsHit A T S ω} =
      ⋂ l ∈ S, Function.eval l ⁻¹' {row | rowHits (T ∩ A l) row} := by
  ext ω
  simp [rowsHit]

lemma fairMatrix_measure_rowsHit {L P : Type*} [Fintype L] [Fintype P] [DecidableEq P]
    (A : L → Finset P) (T : Finset P) (S : Finset L) :
    (fairMatrixMeasure L P).real {ω | rowsHit A T S ω} =
      ∏ l ∈ S, (1 - ((1 : ℝ) / 2) ^ #(T ∩ A l)) := by
  have hprod := (fairMatrix_iIndep_rows L P).measure_inter_preimage_eq_mul S
    (sets := fun l => {row | rowHits (T ∩ A l) row})
    (by intro l hl; exact MeasurableSet.of_discrete)
  rw [rowsHit_event_eq, Measure.real, hprod]
  simp only [ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro l hl
  rw [fairMatrixMeasure_row l MeasurableSet.of_discrete]
  exact fairVector_measure_rowHits (T ∩ A l)

lemma half_pow_antitone {d r : ℕ} (hdr : d ≤ r) :
    ((1 : ℝ) / 2) ^ r ≤ ((1 : ℝ) / 2) ^ d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hdr
  rw [pow_add]
  have hk0 : 0 ≤ ((1 : ℝ) / 2) ^ k := by positivity
  have hk1 : ((1 : ℝ) / 2) ^ k ≤ 1 := by
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hd0 : 0 ≤ ((1 : ℝ) / 2) ^ d := by positivity
  nlinarith

noncomputable def functionRangeFinset {P : Type*} [DecidableEq P] {s : ℕ}
    (f : Fin s → P) : Finset P :=
  Finset.univ.image f

lemma card_functionRangeFinset_le {P : Type*} [DecidableEq P] {s : ℕ}
    (f : Fin s → P) : #(functionRangeFinset f) ≤ s := by
  rw [functionRangeFinset]
  exact (Finset.card_image_le.trans_eq (by simp))

lemma exists_subset_functionRangeFinset {P : Type*} [DecidableEq P] [Nonempty P]
    (T : Finset P) {s : ℕ} (hT : T.card ≤ s) :
    ∃ f : Fin s → P, T ⊆ functionRangeFinset f := by
  have hcard : Fintype.card T ≤ s := by simpa using hT
  let e : T ↪ Fin s :=
    (Fintype.equivFin T).toEmbedding.trans (Fin.castLEEmb hcard)
  let p₀ : P := Classical.choice ‹Nonempty P›
  let f : Fin s → P := fun k =>
    if h : ∃ x : T, e x = k then (Classical.choose h : T).1 else p₀
  refine ⟨f, ?_⟩
  intro p hp
  rw [functionRangeFinset, Finset.mem_image]
  let x : T := ⟨p, hp⟩
  refine ⟨e x, by simp, ?_⟩
  have hex : ∃ y : T, e y = e x := ⟨x, rfl⟩
  have hey : e (Classical.choose hex) = e x := Classical.choose_spec hex
  have hyx : Classical.choose hex = x := e.injective hey
  simp only [f, dif_pos hex, hyx, x]

lemma rowHits_mono {P : Type*} {S T : Finset P} (hST : S ⊆ T)
    {ω : P → Bool} (h : rowHits S ω) : rowHits T ω := by
  obtain ⟨p, hp, hω⟩ := h
  exact ⟨p, hST hp, hω⟩

def HasSmallTransversal {L P : Type*} [Fintype L] [DecidableEq P] (A : L → Finset P) (s : ℕ)
    (ω : L → P → Bool) : Prop :=
  ∃ T : Finset P, T.card ≤ s ∧ rowsHit A T Finset.univ ω

noncomputable def selectedSet {L P : Type*} [DecidableEq P] (A : L → Finset P)
    (ω : L → P → Bool) (l : L) : Finset P :=
  (A l).filter fun p => ω l p = true

noncomputable def selectedDegree {L P : Type*} [Fintype L] [DecidableEq P]
    (A : L → Finset P) (ω : L → P → Bool) (p : P) : ℕ :=
  #(Finset.univ.filter fun l => p ∈ selectedSet A ω l)

lemma selectedDegree_eq_filter {L P : Type*} [Fintype L] [DecidableEq P]
    (A : L → Finset P) (ω : L → P → Bool) (p : P) :
    selectedDegree A ω p = #((incidenceSet A p).filter fun l => ω l p = true) := by
  classical
  simp only [selectedDegree, incidenceSet, selectedSet, Finset.mem_filter]
  congr 1
  ext l
  simp

lemma fairMatrix_selectedSet_lower_tail {L P : Type*} [Fintype L] [Fintype P]
    [DecidableEq P] (A : L → Finset P) (l : L) :
    (fairMatrixMeasure L P).real
        {ω | (#(selectedSet A ω l) : ℝ) ≤ (2 / 5 : ℝ) * #(A l)} ≤
      Real.exp (-(#(A l) : ℝ) / 50) := by
  let E : Set (P → Bool) :=
    {row | (#((A l).filter fun p => row p = true) : ℝ) ≤ (2 / 5 : ℝ) * #(A l)}
  have hE : MeasurableSet E := MeasurableSet.of_discrete
  have hset : {ω | (#(selectedSet A ω l) : ℝ) ≤ (2 / 5 : ℝ) * #(A l)} =
      Function.eval l ⁻¹' E := by
    rfl
  rw [hset, Measure.real, fairMatrixMeasure_row l hE]
  exact fairVector_card_filter_lower_tail (A l)

lemma fairMatrix_selectedDegree_lower_tail {L P : Type*} [Fintype L] [Fintype P]
    [DecidableEq P] (A : L → Finset P) (p : P) :
    (fairMatrixMeasure L P).real
        {ω | (selectedDegree A ω p : ℝ) ≤ (1 / 4 : ℝ) * #(incidenceSet A p)} ≤
      Real.exp (-(#(incidenceSet A p) : ℝ) / 8) := by
  have hset :
      {ω | (selectedDegree A ω p : ℝ) ≤ (1 / 4 : ℝ) * #(incidenceSet A p)} =
        {ω | (#((incidenceSet A p).filter fun l => ω l p = true) : ℝ) ≤
          (1 / 4 : ℝ) * #(incidenceSet A p)} := by
    ext ω
    change ((selectedDegree A ω p : ℝ) ≤ (1 / 4 : ℝ) * #(incidenceSet A p)) ↔
      ((#((incidenceSet A p).filter fun l => ω l p = true) : ℝ) ≤
        (1 / 4 : ℝ) * #(incidenceSet A p))
    rw [selectedDegree_eq_filter]
  rw [hset]
  exact fairMatrix_card_filter_lower_tail p (incidenceSet A p)

lemma fairMatrix_exists_small_selectedSet {L P : Type*} [Fintype L] [Fintype P]
    [DecidableEq P] (A : L → Finset P) :
    (fairMatrixMeasure L P).real
        {ω | ∃ l, (#(selectedSet A ω l) : ℝ) ≤ (2 / 5 : ℝ) * #(A l)} ≤
      ∑ l, Real.exp (-(#(A l) : ℝ) / 50) := by
  have hset :
      {ω | ∃ l, (#(selectedSet A ω l) : ℝ) ≤ (2 / 5 : ℝ) * #(A l)} =
        ⋃ l, {ω | (#(selectedSet A ω l) : ℝ) ≤ (2 / 5 : ℝ) * #(A l)} := by
    ext ω
    simp
  rw [hset]
  exact (measureReal_iUnion_fintype_le _).trans
    (Finset.sum_le_sum fun l hl => fairMatrix_selectedSet_lower_tail A l)

lemma fairMatrix_exists_small_selectedDegree {L P : Type*} [Fintype L] [Fintype P]
    [DecidableEq P] (A : L → Finset P) :
    (fairMatrixMeasure L P).real
        {ω | ∃ p, (selectedDegree A ω p : ℝ) ≤
          (1 / 4 : ℝ) * #(incidenceSet A p)} ≤
      ∑ p, Real.exp (-(#(incidenceSet A p) : ℝ) / 8) := by
  have hset :
      {ω | ∃ p, (selectedDegree A ω p : ℝ) ≤
          (1 / 4 : ℝ) * #(incidenceSet A p)} =
        ⋃ p, {ω | (selectedDegree A ω p : ℝ) ≤
          (1 / 4 : ℝ) * #(incidenceSet A p)} := by
    ext ω
    simp
  rw [hset]
  exact (measureReal_iUnion_fintype_le _).trans
    (Finset.sum_le_sum fun p hp => fairMatrix_selectedDegree_lower_tail A p)

lemma sum_card_inter_selected_eq_sum_selectedDegree
    {L P : Type*} [Fintype L] [DecidableEq P]
    (A : L → Finset P) (ω : L → P → Bool) (T : Finset P) :
    ∑ l, #(T ∩ selectedSet A ω l) =
      ∑ p ∈ T, selectedDegree A ω p := by
  exact sum_card_inter_eq_sum_degrees (fun l => selectedSet A ω l) T

end Miner664
