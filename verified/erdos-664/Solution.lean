import Reuse

open scoped BigOperators ENNReal NNReal Topology
open Finset MeasureTheory ProbabilityTheory ErdosProblems.P732 Miner664
attribute [local instance] Classical.propDecidable

theorem Miner664.plane_inter_le_one {q : ℕ} (π : ProjectivePlane q)
    {i j : Fin (q ^ 2 + q + 1)} (hij : i ≠ j) :
    #((π.line i) ∩ (π.line j)) ≤ 1 := (
  by
    rw [Finset.card_le_one_iff]
    intro a b ha hb
    by_contra hne
    obtain ⟨l, _, huniq⟩ := π.pair_unique_line hne
    exact hij ((huniq i ⟨(mem_inter.mp ha).1, (mem_inter.mp hb).1⟩).trans
      (huniq j ⟨(mem_inter.mp ha).2, (mem_inter.mp hb).2⟩).symm)
)

theorem Miner664.plane_degree {q : ℕ} (hq : 0 < q) (π : ProjectivePlane q)
    (p : π.Point) : #(incidenceSet π.line p) = q + 1 := (
  by
    let S := incidenceSet π.line p
    have hp {i} (hi : i ∈ S) : p ∈ π.line i := (mem_filter.mp hi).2
    have hcover : S.biUnion (fun i => (π.line i).erase p) = Finset.univ.erase p := by
      ext x
      simp only [mem_biUnion, mem_erase, mem_univ, and_true]
      constructor
      · rintro ⟨i, hi, hne, hx⟩
        exact hne
      · intro hne
        obtain ⟨i, ⟨hpi, hxi⟩, _⟩ := π.pair_unique_line hne.symm
        exact ⟨i, mem_filter.mpr ⟨mem_univ _, hpi⟩, hne, hxi⟩
    have hpair : (S : Set (Fin (q ^ 2 + q + 1))).PairwiseDisjoint
        (fun i => (π.line i).erase p) := by
      intro i hi j hj hij
      apply Finset.disjoint_left.mpr
      intro x hxi hxj
      obtain ⟨l, _, huniq⟩ := π.pair_unique_line (ne_of_mem_erase hxi).symm
      exact hij ((huniq i ⟨hp hi, mem_of_mem_erase hxi⟩).trans
        (huniq j ⟨hp hj, mem_of_mem_erase hxj⟩).symm)
    have hsum := congrArg Finset.card hcover
    rw [Finset.card_biUnion hpair, Finset.card_erase_of_mem (mem_univ p),
      Finset.card_univ, π.card_points] at hsum
    calc
      S.card = q + 1 := by
        apply Nat.eq_of_mul_eq_mul_left hq
        calc
          q * S.card = ∑ _i ∈ S, q := by simp [Nat.mul_comm]
          _ = ∑ i ∈ S, #((π.line i).erase p) := by
            exact Finset.sum_congr rfl fun i hi => by
              rw [Finset.card_erase_of_mem (hp hi), π.line_card, Nat.add_sub_cancel]
          _ = q * (q + 1) := by rw [hsum, Nat.add_sub_cancel]; ring
)

theorem Miner664.plane_size_bounds (q : ℕ) :
    q ^ 2 + q + 1 ≤ (q + 1) ^ 2 ∧ (q + 1) ^ 2 ≤ 2 * (q ^ 2 + q + 1) := (
  by
    constructor <;> nlinarith
)

theorem Miner664.many_thin_rows {L P : Type*} [Fintype L] [DecidableEq P]
    (A : L → Finset P) (T : Finset P) (u : ℕ)
    (hsum : ∑ l, #(T ∩ A l) ≤ 8 * u * Fintype.card L) :
    Fintype.card L ≤ 2 * #(Finset.univ.filter fun l => #(T ∩ A l) ≤ 16 * u) := (
  by
    let S := Finset.univ.filter fun l => #(T ∩ A l) ≤ 16 * u
    let D := Finset.univ.filter fun l => 16 * u < #(T ∩ A l)
    have hpart : S.card + D.card = Fintype.card L := by
      rw [← Finset.card_union_of_disjoint]
      · rw [← Finset.card_univ (α := L)]
        congr 1
        ext l
        simp [S, D]
        omega
      · rw [Finset.disjoint_left]
        intro l hlS hlD
        simp [S, D] at hlS hlD
        omega
    have hDsum : (16 * u + 1) * D.card ≤ ∑ l, #(T ∩ A l) := by
      calc
        (16 * u + 1) * D.card = ∑ _l ∈ D, (16 * u + 1) := by
          simp [Nat.mul_comm]
        _ ≤ ∑ l ∈ D, #(T ∩ A l) := by
          apply Finset.sum_le_sum
          intro l hl
          simp [D] at hl
          omega
        _ ≤ ∑ l : L, #(T ∩ A l) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    change _ ≤ 2 * S.card
    by_contra hsmall
    have hlarge : Fintype.card L < 2 * D.card := by omega
    have hbad := Nat.mul_le_mul_left (8 * u) hlarge.le
    have hp := (hDsum.trans hsum)
    have hpos : 0 < D.card := by omega
    nlinarith
)

theorem Miner664.quadratic_exponential_decay {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun r : ℕ => (r : ℝ) ^ 2 * Real.exp (-(r : ℝ) / c))
      Filter.atTop (nhds 0) := (
  by
    have htop : Filter.Tendsto (fun r : ℕ => (r : ℝ) / c) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_div_const hc
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp htop
    convert h.const_mul (c ^ 2) using 1
    · ext r
      simp only [Function.comp_apply]
      field_simp
    · simp
)

theorem Miner664.transversal_error_lt {u r : ℕ} (hr : 1 ≤ r)
    (hlog : Real.log (r : ℝ) / r <
      ((1 : ℝ) / 2) ^ (16 * u) / (64 * (u + 1)))
    (hexp : Real.exp (-(((1 : ℝ) / 2) ^ (16 * u)) * (r : ℝ) / 8) < 1 / 3) :
    ((r : ℝ) ^ 2) ^ (4 * r * u) *
      Real.exp (-(((1 : ℝ) / 2) ^ (16 * u)) * (r : ℝ) ^ 2 / 4) < 1 / 3 := (
  by
    let x : ℝ := r
    let a : ℝ := ((1 : ℝ) / 2) ^ (16 * u)
    have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast hr
    have hx : 0 < x := by linarith
    have ha : 0 < a := by positivity
    have hc : 0 < (64 : ℝ) * (u + 1) := by positivity
    have hlogxa : Real.log x / x < a / (64 * (u + 1)) := hlog
    have hlog' := (div_lt_div_iff₀ hx hc).mp hlogxa
    have hlog'' := mul_lt_mul_of_pos_right hlog' hx
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hmain : 8 * (u : ℝ) * x * Real.log x ≤ a * x ^ 2 / 8 := by
      nlinarith [mul_nonneg hx.le hlog0]
    have hsq : x ≤ x ^ 2 := by nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hx1)]
    have hdecay : (-a) * x ^ 2 ≤ (-a) * x :=
      mul_le_mul_of_nonpos_left hsq (by linarith)
    have hpow : (x ^ 2) ^ (4 * r * u) = Real.exp (8 * (u : ℝ) * x * Real.log x) := by
      calc
        (x ^ 2) ^ (4 * r * u) =
            (Real.exp (Real.log (x ^ 2))) ^ (4 * r * u) := by
              rw [Real.exp_log (by positivity : 0 < x ^ 2)]
        _ = Real.exp ((4 * r * u : ℕ) * Real.log (x ^ 2)) := by
              rw [Real.exp_nat_mul]
        _ = Real.exp (8 * (u : ℝ) * x * Real.log x) := by
              rw [Real.log_pow]
              push_cast
              dsimp [x]
              ring_nf
    change (x ^ 2) ^ (4 * r * u) * Real.exp (-a * x ^ 2 / 4) < 1 / 3
    rw [hpow, ← Real.exp_add]
    refine lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) hexp
    linarith
)

theorem Miner664.degree_two_fifths_tail {L P : Type*} [Fintype L] [Fintype P]
    [DecidableEq P] (A : L → Finset P) :
    (fairMatrixMeasure L P).real
        {ω | ∃ p, (selectedDegree A ω p : ℝ) ≤ (2 / 5 : ℝ) * #(incidenceSet A p)} ≤
      ∑ p, Real.exp (-(#(incidenceSet A p) : ℝ) / 50) := (
  by
    have hevent :
        {ω | ∃ p, (selectedDegree A ω p : ℝ) ≤ (2 / 5 : ℝ) * #(incidenceSet A p)} =
          ⋃ p, {ω | (selectedDegree A ω p : ℝ) ≤ (2 / 5 : ℝ) * #(incidenceSet A p)} := by
      ext ω
      simp
    rw [hevent]
    refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun p _ => ?_)
    let s := incidenceSet A p
    have hsub :
        {ω | (selectedDegree A ω p : ℝ) ≤ (2 / 5 : ℝ) * s.card} ⊆
          {ω | ∑ l ∈ s, matrixRademacher p l ω ≤ -((s.card : ℝ) / 5)} := by
      intro ω hω
      change (selectedDegree A ω p : ℝ) ≤ (2 / 5 : ℝ) * s.card at hω
      rw [selectedDegree_eq_filter] at hω
      change (∑ l ∈ s, rademacher l (fun i => ω i p)) ≤ -((s.card : ℝ) / 5)
      rw [sum_rademacher_eq_two_card_sub_card]
      dsimp [s] at *
      linarith
    refine (measureReal_mono hsub).trans ?_
    refine (fairMatrix_sum_le_neg p s ((s.card : ℝ) / 5) (by positivity)).trans_eq ?_
    by_cases hs : s.card = 0
    · simp [hs, s] at *
    · change Real.exp (-((s.card : ℝ) / 5) ^ 2 / (2 * s.card)) =
          Real.exp (-(s.card : ℝ) / 50)
      congr 1
      field_simp
      ring
)

theorem Miner664.thin_rows_fraction {L P : Type*} [Fintype L] [DecidableEq P]
    (A : L → Finset P) (T : Finset P) {b : ℝ} (hb : 0 < b)
    (hsum : (∑ l, (#(T ∩ A l) : ℝ)) ≤ (4 / 5 : ℝ) * b * Fintype.card L) :
    (Fintype.card L : ℝ) ≤ 5 * (#(Finset.univ.filter
      fun l => (#(T ∩ A l) : ℝ) ≤ b) : ℝ) := (
  by
    let S := Finset.univ.filter fun l => (#(T ∩ A l) : ℝ) ≤ b
    let D := Finset.univ.filter fun l => b < (#(T ∩ A l) : ℝ)
    have hpart : S.card + D.card = Fintype.card L := by
      rw [← Finset.card_union_of_disjoint]
      · rw [← Finset.card_univ (α := L)]
        congr 1
        ext l
        simp [S, D, le_or_gt]
      · rw [Finset.disjoint_left]
        intro l hlS hlD
        simp [S, D] at hlS hlD
        exact (not_lt_of_ge hlS) hlD
    have hpartR : (S.card : ℝ) + D.card = Fintype.card L := by exact_mod_cast hpart
    have hlarge : b * D.card ≤ ∑ l, (#(T ∩ A l) : ℝ) := by
      calc
        b * D.card = ∑ _l ∈ D, b := by simp [mul_comm]
        _ ≤ ∑ l ∈ D, (#(T ∩ A l) : ℝ) := by
          exact Finset.sum_le_sum fun l hl => (Finset.mem_filter.mp hl).2.le
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
    have hD : (D.card : ℝ) ≤ (4 / 5 : ℝ) * Fintype.card L := by
      apply le_of_mul_le_mul_left _ hb
      calc
        b * D.card ≤ _ := hlarge
        _ ≤ (4 / 5 : ℝ) * b * Fintype.card L := hsum
        _ = _ := by ring
    change _ ≤ 5 * (S.card : ℝ)
    linarith
)

theorem Miner664.transversal_measure_le {L P : Type*} [Fintype L] [Fintype P]
    [DecidableEq P] [Nonempty P] (A : L → Finset P) (s : ℕ) (ε : ℝ)
    (h : ∀ T : Finset P, T.card ≤ s →
      (fairMatrixMeasure L P).real {ω | rowsHit A T Finset.univ ω} ≤ ε) :
    (fairMatrixMeasure L P).real {ω | HasSmallTransversal A s ω} ≤
      (Fintype.card P : ℝ) ^ s * ε := (
  by
    let E : (Fin s → P) → Set (L → P → Bool) :=
      fun f => {ω | rowsHit A (functionRangeFinset f) Finset.univ ω}
    have hsub : {ω | HasSmallTransversal A s ω} ⊆ ⋃ f, E f := by
      intro ω hω
      obtain ⟨T, hTs, hhit⟩ := hω
      obtain ⟨f, hTf⟩ := exists_subset_functionRangeFinset T hTs
      refine Set.mem_iUnion.mpr ⟨f, ?_⟩
      intro l hl
      exact rowHits_mono (Finset.inter_subset_inter_right hTf) (hhit l hl)
    refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
    calc
      _ ≤ ∑ _f : Fin s → P, ε := Finset.sum_le_sum fun f _ =>
        h _ (card_functionRangeFinset_le f)
      _ = _ := by simp
)

theorem Miner664.logarithmic_error_eventually :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ s : ℕ, (s : ℝ) ≤ (3 / 10 : ℝ) * Real.sqrt n * Real.logb 2 n →
        (n : ℝ) ^ s * Real.exp (-((n : ℝ) ^ (3 / 5 : ℝ)) / 5) < 1 / 3 := (
  by
    have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hlog := hcast.eventually
      ((isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 1 / 10 by norm_num)).bound
        (show 0 < Real.log (2 : ℝ) / 3 by positivity))
    have hpowLim := (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 5 by norm_num)).comp hcast
    have hexpLim : Filter.Tendsto
        (fun n : ℕ => Real.exp (-((n : ℝ) ^ (3 / 5 : ℝ)) / 10))
        Filter.atTop (nhds 0) := by
      apply Real.tendsto_exp_atBot.comp
      convert hpowLim.atTop_mul_const_of_neg (show (-1 / 10 : ℝ) < 0 by norm_num) using 1
      ext n
      simp only [Function.comp_apply]
      ring
    have hexp := hexpLim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), hlog, hexp] with n hn hlog hexp
    intro s hs
    let x : ℝ := n
    have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast hn
    have hx : 0 < x := by linarith
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hlog' : Real.log x ^ 2 ≤ Real.log (2 : ℝ) / 3 * x ^ (1 / 10 : ℝ) := by
      change ‖Real.log x ^ (2 : ℝ)‖ ≤ Real.log (2 : ℝ) / 3 * ‖x ^ (1 / 10 : ℝ)‖ at hlog
      rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg (Real.log x)),
        Real.norm_of_nonneg (Real.rpow_nonneg hx.le (1 / 10))] at hlog
      exact hlog
    have hmain : (s : ℝ) * Real.log x ≤ x ^ (3 / 5 : ℝ) / 10 := by
      calc
        (s : ℝ) * Real.log x ≤ ((3 / 10 : ℝ) * Real.sqrt x * Real.logb 2 x) * Real.log x :=
          mul_le_mul_of_nonneg_right hs hlog0
        _ = Real.sqrt x * ((3 / 10 : ℝ) / Real.log 2 * Real.log x ^ 2) := by
          unfold Real.logb
          ring
        _ ≤ Real.sqrt x * ((3 / 10 : ℝ) / Real.log 2 * (Real.log 2 / 3 * x ^ (1 / 10 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog' (by positivity))
            (Real.sqrt_nonneg _)
        _ = (Real.sqrt x * x ^ (1 / 10 : ℝ)) / 10 := by
          field_simp
        _ = _ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]
          congr 2
          norm_num
    have hpow : x ^ s = Real.exp ((s : ℝ) * Real.log x) := by
      rw [Real.exp_nat_mul, Real.exp_log hx]
    change x ^ s * Real.exp (-(x ^ (3 / 5 : ℝ)) / 5) < 1 / 3
    rw [hpow, ← Real.exp_add]
    refine (Real.exp_le_exp.mpr ?_).trans_lt hexp
    linarith
)

theorem Miner664.plane_small_family_incidence_bound {q : ℕ} (hq : 0 < q)
    (π : ProjectivePlane q) (u : ℕ) (T : Finset π.Point)
    (hT : T.card ≤ 4 * (q + 1) * u) :
    ∑ l, #(T ∩ π.line l) ≤ 8 * u * Fintype.card (Fin (q ^ 2 + q + 1)) := (
  by
    calc
      (∑ l, #(T ∩ π.line l)) = T.card * (q + 1) := by
        rw [sum_card_inter_eq_sum_degrees]
        change (∑ p ∈ T, #(incidenceSet π.line p)) = _
        simp_rw [plane_degree hq]
        simp
      _ ≤ 4 * u * (q + 1) ^ 2 := by
        calc
          _ ≤ (4 * (q + 1) * u) * (q + 1) := Nat.mul_le_mul_right _ hT
          _ = _ := by ring
      _ ≤ _ := by
        rw [Fintype.card_fin, show 8 * u * (q ^ 2 + q + 1) =
          (4 * u) * (2 * (q ^ 2 + q + 1)) by ring]
        exact Nat.mul_le_mul_left _ (plane_size_bounds q).2
)

theorem Miner664.transversal_large_intersection {q : ℕ} (π : ProjectivePlane q)
    (K : ℕ) (ω : Fin (q ^ 2 + q + 1) → π.Point → Bool)
    (hdegree : ∀ p, (1 / 4 : ℝ) * (q + 1) < selectedDegree π.line ω p)
    (hsmall : ¬ HasSmallTransversal π.line (4 * (q + 1) * (K + 1)) ω)
    (B : Finset π.Point) (hB : ∀ l, (B ∩ selectedSet π.line ω l).Nonempty) :
    ∃ l, K < #(B ∩ selectedSet π.line ω l) := (
  by
    by_contra! hbounded
    let r : ℝ := (q : ℝ) + 1
    have hr : 0 < r := by dsimp [r]; positivity
    have hsize : (q : ℝ) ^ 2 + q + 1 ≤ r ^ 2 := by
      dsimp [r]
      exact_mod_cast (plane_size_bounds q).1
    have hsum : ∑ p ∈ B, (selectedDegree π.line ω p : ℝ) =
        ∑ l, (#(B ∩ selectedSet π.line ω l) : ℝ) := by
      exact_mod_cast (sum_card_inter_selected_eq_sum_selectedDegree π.line ω B).symm
    have hlower : r / 4 * B.card ≤ ∑ p ∈ B, (selectedDegree π.line ω p : ℝ) := by
      calc
        r / 4 * B.card = ∑ _p ∈ B, (r / 4) := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun p _ => by
          have h := (hdegree p).le
          dsimp [r]
          linarith
    have hupper : (∑ l, (#(B ∩ selectedSet π.line ω l) : ℝ)) ≤ r ^ 2 * K := by
      calc
        (∑ l, (#(B ∩ selectedSet π.line ω l) : ℝ)) ≤ ∑ _l, (K : ℝ) :=
          Finset.sum_le_sum fun l _ => by exact_mod_cast hbounded l
        _ = ((q : ℝ) ^ 2 + q + 1) * K := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hsize (by positivity)
    have hcardReal : (B.card : ℝ) ≤ 4 * ((q : ℝ) + 1) * K := by
      rw [hsum] at hlower
      by_contra! h
      have hmul := mul_lt_mul_of_pos_left h hr
      dsimp [r] at hlower hupper hmul
      nlinarith
    have hcard : B.card ≤ 4 * (q + 1) * K := by exact_mod_cast hcardReal
    apply hsmall
    refine ⟨B, hcard.trans (Nat.mul_le_mul_left _ (Nat.le_succ K)), ?_⟩
    intro l hl
    obtain ⟨p, hp⟩ := hB l
    obtain ⟨hpB, hpA⟩ := mem_inter.mp hp
    obtain ⟨hpLine, hpBit⟩ := mem_filter.mp hpA
    exact ⟨p, mem_inter.mpr ⟨hpB, hpLine⟩, hpBit⟩
)

theorem Miner664.logarithmic_incidence_bound {q : ℕ} (hq : 15 ≤ q)
    (π : ProjectivePlane q) (T : Finset π.Point)
    (hT : (T.card : ℝ) ≤ (3 / 10 : ℝ) * Real.sqrt (q ^ 2 + q + 1 : ℕ) *
      Real.logb 2 (q ^ 2 + q + 1 : ℕ)) :
    (∑ l, (#(T ∩ π.line l) : ℝ)) ≤
      (4 / 5 : ℝ) * ((2 / 5 : ℝ) * Real.logb 2 (q ^ 2 + q + 1 : ℕ)) *
        Fintype.card (Fin (q ^ 2 + q + 1)) := (
  by
    let n : ℕ := q ^ 2 + q + 1
    let r : ℝ := (q : ℝ) + 1
    have hqR : (15 : ℝ) ≤ q := by exact_mod_cast hq
    have hn : (1 : ℝ) < n := by
      have hnNat : 1 < n := by dsimp [n]; omega
      exact_mod_cast hnNat
    have hlog : 0 ≤ Real.logb 2 (n : ℝ) := (Real.logb_pos (by norm_num) hn).le
    have hr0 : 0 ≤ r := by dsimp [r]; positivity
    have hr : r ≤ (16 / 15 : ℝ) * Real.sqrt n := by
      have hsq : (15 / 16 * r : ℝ) ≤ Real.sqrt n := by
        apply Real.le_sqrt_of_sq_le
        dsimp [r, n]
        push_cast
        nlinarith [mul_nonneg (sub_nonneg.mpr hqR) (show (0 : ℝ) ≤ q by positivity)]
      linarith
    have hcount : ∑ l, #(T ∩ π.line l) = T.card * (q + 1) := by
      rw [sum_card_inter_eq_sum_degrees]
      change (∑ p ∈ T, #(incidenceSet π.line p)) = _
      simp_rw [Miner664.plane_degree (by omega : 0 < q)]
      simp
    have hsum : (∑ l, (#(T ∩ π.line l) : ℝ)) = T.card * r := by
      dsimp [r]
      exact_mod_cast hcount
    have hcut : (T.card : ℝ) ≤ (3 / 10 : ℝ) * Real.sqrt n * Real.logb 2 n := hT
    rw [hsum, Fintype.card_fin]
    change T.card * r ≤ (4 / 5 : ℝ) * ((2 / 5 : ℝ) * Real.logb 2 n) * n
    calc
      (T.card : ℝ) * r ≤ ((3 / 10 : ℝ) * Real.sqrt n * Real.logb 2 n) * r :=
        mul_le_mul_of_nonneg_right hcut hr0
      _ ≤ ((3 / 10 : ℝ) * Real.sqrt n * Real.logb 2 n) * ((16 / 15 : ℝ) * Real.sqrt n) := by
        exact mul_le_mul_of_nonneg_left hr (by positivity)
      _ = _ := by
        linear_combination ((8 / 25 : ℝ) * Real.logb 2 n) *
          (Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity))
)

theorem Miner664.logarithmic_intersection {q : ℕ} (hq : 0 < q) (π : ProjectivePlane q)
    (ω : Fin (q ^ 2 + q + 1) → π.Point → Bool) (B : Finset π.Point)
    (hdegree : ∀ p, (2 / 5 : ℝ) * (q + 1) < selectedDegree π.line ω p)
    (hB : (3 / 10 : ℝ) * Real.sqrt (q ^ 2 + q + 1 : ℕ) *
      Real.logb 2 (q ^ 2 + q + 1 : ℕ) < B.card) :
    ∃ l, (1 / 10 : ℝ) * Real.logb 2 (q ^ 2 + q + 1 : ℕ) ≤ #(B ∩ selectedSet π.line ω l) := (
  by
    let n : ℕ := q ^ 2 + q + 1
    let L := Fin n
    let x := Real.sqrt (n : ℝ)
    let logn := Real.logb 2 (n : ℝ)
    have hx : 0 ≤ x := Real.sqrt_nonneg _
    have hxSq : x ^ 2 = n := Real.sq_sqrt (by positivity)
    have hn : (1 : ℝ) < n := by
      have hn' : 1 < n := by dsimp [n]; omega
      exact_mod_cast hn'
    have hlog : 0 < logn := Real.logb_pos (by norm_num) hn
    have hsqrt : x ≤ (q : ℝ) + 1 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      exact_mod_cast (Miner664.plane_size_bounds q).1
    have hsum : (∑ l : L, (#(B ∩ selectedSet π.line ω l) : ℝ)) =
        ∑ p ∈ B, (selectedDegree π.line ω p : ℝ) := by
      exact_mod_cast sum_card_inter_selected_eq_sum_selectedDegree π.line ω B
    have hlower : (3 / 25 : ℝ) * (n : ℝ) * logn ≤
        ∑ l : L, (#(B ∩ selectedSet π.line ω l) : ℝ) := by
      calc
        (3 / 25 : ℝ) * (n : ℝ) * logn = ((3 / 10 : ℝ) * x * logn) * ((2 / 5 : ℝ) * x) := by
          linear_combination (- (3 / 25 : ℝ) * logn) * hxSq
        _ ≤ (B.card : ℝ) * ((2 / 5 : ℝ) * x) :=
          mul_le_mul_of_nonneg_right hB.le (by positivity)
        _ = ∑ _p ∈ B, ((2 / 5 : ℝ) * x) := by simp
        _ ≤ ∑ p ∈ B, (selectedDegree π.line ω p : ℝ) := by
          apply Finset.sum_le_sum
          intro p _
          exact (mul_le_mul_of_nonneg_left hsqrt (by norm_num)).trans (hdegree p).le
        _ = _ := hsum.symm
    by_contra! hall
    have hupper : (∑ l : L, (#(B ∩ selectedSet π.line ω l) : ℝ)) ≤
        (n : ℝ) * ((1 / 10 : ℝ) * logn) := by
      calc
        _ ≤ ∑ _l : L, (1 / 10 : ℝ) * logn := Finset.sum_le_sum fun l _ => (hall l).le
        _ = _ := by simp [L]
    have hpos : 0 < (n : ℝ) * logn := mul_pos (by linarith) hlog
    linarith [hlower.trans hupper]
)

theorem Miner664.fixed_transversal_bound {L P : Type*} [Fintype L] [Fintype P]
    [DecidableEq P] (A : L → Finset P) (T : Finset P) (u : ℕ)
    (hsum : ∑ l, #(T ∩ A l) ≤ 8 * u * Fintype.card L) :
    (fairMatrixMeasure L P).real {ω | rowsHit A T Finset.univ ω} ≤
      Real.exp (-(((1 : ℝ) / 2) ^ (16 * u)) * ((Fintype.card L : ℝ) / 2)) := (
  by
    let S := Finset.univ.filter fun l => #(T ∩ A l) ≤ 16 * u
    let a : ℝ := ((1 : ℝ) / 2) ^ (16 * u)
    have hsubset :
        {ω | rowsHit A T Finset.univ ω} ⊆ {ω | rowsHit A T S ω} := by
      intro ω hω l hl
      exact hω l (mem_univ _)
    calc
      (fairMatrixMeasure L P).real {ω | rowsHit A T Finset.univ ω}
          ≤ (fairMatrixMeasure L P).real {ω | rowsHit A T S ω} :=
        measureReal_mono hsubset
      _ = ∏ l ∈ S, (1 - ((1 : ℝ) / 2) ^ #(T ∩ A l)) :=
        Miner664.hit_product A T S
      _ ≤ ∏ _l ∈ S, Real.exp (-a) := by
        apply Finset.prod_le_prod
        · intro l hl
          exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
        · intro l hl
          have hcard : #(T ∩ A l) ≤ 16 * u := (mem_filter.mp hl).2
          have hp := half_pow_antitone hcard
          have hexp := Real.add_one_le_exp (-a)
          dsimp [a] at hexp
          linarith
      _ = Real.exp (-a * S.card) := by
        simp only [Finset.prod_const]
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      _ ≤ Real.exp (-a * ((Fintype.card L : ℝ) / 2)) := by
        apply Real.exp_le_exp.mpr
        have hmany : (Fintype.card L : ℝ) ≤ 2 * S.card := by
          exact_mod_cast Miner664.many_thin_rows A T u hsum
        have ha : 0 ≤ a := by positivity
        exact mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr ha)
)

theorem Miner664.error_sum_eventually (u : ℕ) :
    ∀ᶠ r : ℕ in Filter.atTop,
      (r : ℝ) ^ 2 * Real.exp (-(r : ℝ) / 50) +
      (r : ℝ) ^ 2 * Real.exp (-(r : ℝ) / 8) +
      ((r : ℝ) ^ 2) ^ (4 * r * u) *
        Real.exp (-(((1 : ℝ) / 2) ^ (16 * u)) * (r : ℝ) ^ 2 / 4) < 1 := (
  by
    let a : ℝ := ((1 : ℝ) / 2) ^ (16 * u)
    have ha : 0 < a := by positivity
    have hthird : (0 : ℝ) < 1 / 3 := by norm_num
    have hline := (quadratic_exponential_decay (c := 50) (by norm_num)).eventually
      (Iio_mem_nhds hthird)
    have hpoint := (quadratic_exponential_decay (c := 8) (by norm_num)).eventually
      (Iio_mem_nhds hthird)
    have hloglim :=
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
    have hlog := hloglim.eventually
      (Iio_mem_nhds (by positivity : 0 < a / (64 * (u + 1))))
    have hexplim : Filter.Tendsto
        (fun r : ℕ => Real.exp (-a * (r : ℝ) / 8))
        Filter.atTop (nhds 0) := by
      apply Real.tendsto_exp_atBot.comp
      have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
      have hneg : -a / 8 < 0 := by linarith
      convert hcast.atTop_mul_const_of_neg hneg using 1
      ext r
      ring
    have hexp := hexplim.eventually (Iio_mem_nhds hthird)
    have hre : ∀ᶠ r : ℕ in Filter.atTop, 1 ≤ r :=
      Filter.eventually_atTop.2 ⟨1, fun _ hr => hr⟩
    filter_upwards [hre, hline, hpoint, hlog, hexp] with r hr hline hpoint hlog hexp
    have hlog' : Real.log (r : ℝ) / r < a / (64 * (u + 1)) := by
      simpa only [Set.mem_Iio, Function.comp_apply, pow_one, one_mul, add_zero] using hlog
    have htrans := transversal_error_lt hr hlog' hexp
    linarith
)

theorem Miner664.logarithmic_rows_hit_bound {L P : Type*} [Fintype L] [Fintype P]
    [DecidableEq P] (A : L → Finset P) (T : Finset P) (n : ℕ)
    (hn : 1 < n) (hL : Fintype.card L = n)
    (hsum : (∑ l, (#(T ∩ A l) : ℝ)) ≤
      (4 / 5 : ℝ) * ((2 / 5 : ℝ) * Real.logb 2 n) * Fintype.card L) :
    (fairMatrixMeasure L P).real {ω | rowsHit A T Finset.univ ω} ≤
      Real.exp (-((n : ℝ) ^ (3 / 5 : ℝ)) / 5) := (
  by
    let b : ℝ := (2 / 5 : ℝ) * Real.logb 2 n
    let a : ℝ := (n : ℝ) ^ (-(2 / 5) : ℝ)
    let S := Finset.univ.filter fun l => (#(T ∩ A l) : ℝ) ≤ b
    have hnR : (1 : ℝ) < n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hb : 0 < b := by
      unfold b Real.logb
      exact mul_pos (by norm_num) (div_pos (Real.log_pos hnR) hlog2)
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hthin : (n : ℝ) ≤ 5 * S.card := by
      simpa only [hL] using Miner664.thin_rows_fraction A T hb hsum
    have hmiss (l : L) (hl : l ∈ S) :
        a ≤ ((1 : ℝ) / 2) ^ #(T ∩ A l) := by
      have hd : (#(T ∩ A l) : ℝ) ≤ b := (mem_filter.mp hl).2
      have hpow : ((1 : ℝ) / 2) ^ #(T ∩ A l) =
          Real.exp (-(#(T ∩ A l) : ℝ) * Real.log 2) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
        congr 1
        ring
      rw [hpow]
      dsimp [a]
      rw [Real.rpow_def_of_pos hn0]
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_right hd hlog2.le
      have hb' : b * Real.log 2 = (2 / 5 : ℝ) * Real.log n := by
        unfold b Real.logb
        field_simp
      rw [hb'] at hmul
      linarith
    have hmul : a * (n : ℝ) = (n : ℝ) ^ (3 / 5 : ℝ) := by
      calc
        a * (n : ℝ) = (n : ℝ) ^ (-(2 / 5) : ℝ) * (n : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        _ = _ := by
          rw [← Real.rpow_add hn0]
          congr 1
          norm_num
    calc
      (fairMatrixMeasure L P).real {ω | rowsHit A T Finset.univ ω} ≤
          (fairMatrixMeasure L P).real {ω | rowsHit A T S ω} :=
        measureReal_mono fun ω hω l _ => hω l (Finset.mem_univ _)
      _ = ∏ l ∈ S, (1 - ((1 : ℝ) / 2) ^ #(T ∩ A l)) := Miner664.hit_product A T S
      _ ≤ ∏ _l ∈ S, Real.exp (-a) := by
        refine Finset.prod_le_prod (fun l _ => sub_nonneg.mpr
          (pow_le_one₀ (by norm_num) (by norm_num))) fun l hl => ?_
        linarith [hmiss l hl, Real.add_one_le_exp (-a)]
      _ = Real.exp (-a * S.card) := by
        rw [Finset.prod_const, ← Real.exp_nat_mul]
        congr 1
        ring
      _ ≤ Real.exp (-((n : ℝ) ^ (3 / 5 : ℝ)) / 5) := by
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_left hthin ha
        rw [hmul] at h
        linarith
)

theorem Miner664.small_transversal_bound {L P : Type*} [Fintype L] [Fintype P]
    [DecidableEq P] [Nonempty P] (A : L → Finset P) (s u : ℕ)
    (hsum : ∀ T : Finset P, T.card ≤ s → ∑ l, #(T ∩ A l) ≤ 8 * u * Fintype.card L) :
    (fairMatrixMeasure L P).real {ω | HasSmallTransversal A s ω} ≤
      (Fintype.card P : ℝ) ^ s *
        Real.exp (-(((1 : ℝ) / 2) ^ (16 * u)) * ((Fintype.card L : ℝ) / 2)) := (
  by
    have hsubset :
        {ω | HasSmallTransversal A s ω} ⊆
          ⋃ f : Fin s → P, {ω | rowsHit A (functionRangeFinset f) Finset.univ ω} := by
      intro ω hω
      obtain ⟨T, hTs, hhit⟩ := hω
      obtain ⟨f, hTf⟩ := exists_subset_functionRangeFinset T hTs
      simp only [Set.mem_iUnion]
      refine ⟨f, ?_⟩
      intro l hl
      exact rowHits_mono (inter_subset_inter_right hTf) (hhit l hl)
    calc
      (fairMatrixMeasure L P).real {ω | HasSmallTransversal A s ω}
          ≤ (fairMatrixMeasure L P).real
              (⋃ f : Fin s → P, {ω | rowsHit A (functionRangeFinset f) Finset.univ ω}) :=
        measureReal_mono hsubset
      _ ≤ ∑ _f : Fin s → P,
            Real.exp (-(((1 : ℝ) / 2) ^ (16 * u)) * ((Fintype.card L : ℝ) / 2)) := by
        refine (measureReal_iUnion_fintype_le _).trans ?_
        exact Finset.sum_le_sum fun f _ =>
          Miner664.fixed_transversal_bound A _ u (hsum _ (card_functionRangeFinset_le f))
      _ = _ := by simp
)

theorem Miner664.logarithmic_transversal_bound {q : ℕ} (hq : 15 ≤ q) (π : ProjectivePlane q) :
    let n : ℕ := q ^ 2 + q + 1
    let s := ⌊(3 / 10 : ℝ) * Real.sqrt n * Real.logb 2 n⌋₊
    (fairMatrixMeasure (Fin n) π.Point).real {ω | HasSmallTransversal π.line s ω} ≤
      (n : ℝ) ^ s * Real.exp (-((n : ℝ) ^ (3 / 5 : ℝ)) / 5) := (
  by
    dsimp only
    let n : ℕ := q ^ 2 + q + 1
    let s := ⌊(3 / 10 : ℝ) * Real.sqrt n * Real.logb 2 n⌋₊
    change _ ≤ (n : ℝ) ^ s * _
    have hn : 1 < n := by dsimp [n]; omega
    have hnR : (1 : ℝ) < n := by exact_mod_cast hn
    have hlog : 0 ≤ Real.logb 2 (n : ℝ) := (Real.logb_pos (by norm_num) hnR).le
    have hlim : (s : ℝ) ≤ (3 / 10 : ℝ) * Real.sqrt n * Real.logb 2 n :=
      Nat.floor_le (by positivity)
    have hcard : Fintype.card π.Point = n := π.card_points
    haveI : Nonempty π.Point := Fintype.card_pos_iff.mp (hcard ▸ hn.le)
    have hfixed (T : Finset π.Point) (hT : T.card ≤ s) :
        (fairMatrixMeasure (Fin n) π.Point).real {ω | rowsHit π.line T Finset.univ ω} ≤
          Real.exp (-((n : ℝ) ^ (3 / 5 : ℝ)) / 5) := by
      have hTR : (T.card : ℝ) ≤ s := by exact_mod_cast hT
      have hcount := Miner664.logarithmic_incidence_bound hq π T (hTR.trans hlim)
      exact Miner664.logarithmic_rows_hit_bound π.line T n hn (Fintype.card_fin n) hcount
    simpa only [hcard] using Miner664.transversal_measure_le π.line s _ hfixed
)

theorem Miner664.sample_plane {q : ℕ} (hq : 0 < q) (π : ProjectivePlane q) (u : ℕ)
    (herr :
      ((q + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-((q + 1 : ℕ) : ℝ) / 50) +
      ((q + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-((q + 1 : ℕ) : ℝ) / 8) +
      (((q + 1 : ℕ) : ℝ) ^ 2) ^ (4 * (q + 1) * u) *
        Real.exp (-(((1 : ℝ) / 2) ^ (16 * u)) * ((q + 1 : ℕ) : ℝ) ^ 2 / 4) < 1) :
    ∃ ω : Fin (q ^ 2 + q + 1) → π.Point → Bool,
      (∀ l, (2 / 5 : ℝ) * (q + 1) < #(selectedSet π.line ω l)) ∧
      (∀ p, (1 / 4 : ℝ) * (q + 1) < selectedDegree π.line ω p) ∧
      ¬ HasSmallTransversal π.line (4 * (q + 1) * u) ω := (
  by
    let r : ℕ := q + 1
    let n : ℕ := q ^ 2 + q + 1
    let L := Fin n
    let μ := fairMatrixMeasure L π.Point
    let E₁ : Set (L → π.Point → Bool) :=
      {ω | ∃ l, (#(selectedSet π.line ω l) : ℝ) ≤ (2 / 5 : ℝ) * r}
    let E₂ : Set (L → π.Point → Bool) :=
      {ω | ∃ p, (selectedDegree π.line ω p : ℝ) ≤ (1 / 4 : ℝ) * r}
    let E₃ : Set (L → π.Point → Bool) :=
      {ω | HasSmallTransversal π.line (4 * r * u) ω}
    let a : ℝ := ((1 : ℝ) / 2) ^ (16 * u)
    have hnP : Fintype.card π.Point = n := π.card_points
    letI : Nonempty π.Point := Fintype.card_pos_iff.mp (hnP ▸ (by unfold n; omega : 0 < n))
    have hupper : (n : ℝ) ≤ (r : ℝ) ^ 2 := by
      exact_mod_cast (Miner664.plane_size_bounds q).1
    have hlower : (r : ℝ) ^ 2 ≤ 2 * (n : ℝ) := by
      exact_mod_cast (Miner664.plane_size_bounds q).2
    have hE₁ : μ.real E₁ ≤ (r : ℝ) ^ 2 * Real.exp (-(r : ℝ) / 50) := by
      calc
        μ.real E₁ ≤ (n : ℝ) * Real.exp (-(r : ℝ) / 50) := by
          simpa [μ, E₁, π.line_card, L, n, r] using Miner664.row_tail π.line
        _ ≤ _ := mul_le_mul_of_nonneg_right hupper (Real.exp_nonneg _)
    have hE₂ : μ.real E₂ ≤ (r : ℝ) ^ 2 * Real.exp (-(r : ℝ) / 8) := by
      calc
        μ.real E₂ ≤ (n : ℝ) * Real.exp (-(r : ℝ) / 8) := by
          simpa [μ, E₂, Miner664.plane_degree hq π, L, n, r, hnP] using
            Miner664.degree_tail π.line
        _ ≤ _ := mul_le_mul_of_nonneg_right hupper (Real.exp_nonneg _)
    have hE₃ : μ.real E₃ ≤ ((r : ℝ) ^ 2) ^ (4 * r * u) *
        Real.exp (-a * (r : ℝ) ^ 2 / 4) := by
      calc
        μ.real E₃ ≤ (n : ℝ) ^ (4 * r * u) * Real.exp (-a * ((n : ℝ) / 2)) := by
          simpa [μ, E₃, L, n, hnP, a] using
            Miner664.small_transversal_bound π.line (4 * r * u) u
              (Miner664.plane_small_family_incidence_bound hq π u)
        _ ≤ _ := by
          apply mul_le_mul (pow_le_pow_left₀ (by positivity) hupper _) _ (Real.exp_nonneg _)
            (by positivity)
          apply Real.exp_le_exp.mpr
          have hmul := mul_le_mul_of_nonneg_left hlower (show 0 ≤ a by positivity)
          linarith
    have hbad : μ.real ((E₁ ∪ E₂) ∪ E₃) < 1 := by
      calc
        μ.real ((E₁ ∪ E₂) ∪ E₃) ≤ μ.real (E₁ ∪ E₂) + μ.real E₃ :=
          measureReal_union_le _ _
        _ ≤ (μ.real E₁ + μ.real E₂) + μ.real E₃ :=
          add_le_add (measureReal_union_le _ _) le_rfl
        _ < 1 := (add_le_add (add_le_add hE₁ hE₂) hE₃).trans_lt herr
    obtain ⟨ω, hω⟩ : ∃ ω, ω ∉ (E₁ ∪ E₂) ∪ E₃ := by
      by_contra! hall
      rw [Set.eq_univ_of_forall hall] at hbad
      simp [μ] at hbad
    exact ⟨ω, fun l => lt_of_not_ge fun h => hω (Or.inl (Or.inl ⟨l, by simpa [r] using h⟩)),
      fun p => lt_of_not_ge fun h => hω (Or.inl (Or.inr ⟨p, by simpa [r] using h⟩)),
      fun h => hω (Or.inr h)⟩
)

theorem Miner664.logarithmic_sampling :
    ∀ᶠ q : ℕ in Filter.atTop, ∀ π : ProjectivePlane q,
      let n : ℕ := q ^ 2 + q + 1
      ∃ ω : Fin n → π.Point → Bool,
        (∀ l, (2 / 5 : ℝ) * (q + 1) < #(selectedSet π.line ω l)) ∧
        (∀ p, (2 / 5 : ℝ) * (q + 1) < selectedDegree π.line ω p) ∧
        (∀ B : Finset π.Point, (∀ l, (B ∩ selectedSet π.line ω l).Nonempty) →
          (3 / 10 : ℝ) * Real.sqrt n * Real.logb 2 n < B.card) := (
  by
    have hdecay := (Miner664.quadratic_exponential_decay (c := 50) (by norm_num)).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))
    obtain ⟨R, hR⟩ := Filter.eventually_atTop.1 hdecay
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 Miner664.logarithmic_error_eventually
    refine Filter.eventually_atTop.2 ⟨max 15 (max R N), fun q hq π => ?_⟩
    dsimp only
    let n : ℕ := q ^ 2 + q + 1
    let r : ℕ := q + 1
    let cutoff : ℝ := (3 / 10 : ℝ) * Real.sqrt n * Real.logb 2 n
    let s := ⌊cutoff⌋₊
    let L := Fin n
    let μ := fairMatrixMeasure L π.Point
    let E₁ : Set (L → π.Point → Bool) :=
      {ω | ∃ l, (#(selectedSet π.line ω l) : ℝ) ≤ (2 / 5 : ℝ) * r}
    let E₂ : Set (L → π.Point → Bool) :=
      {ω | ∃ p, (selectedDegree π.line ω p : ℝ) ≤ (2 / 5 : ℝ) * r}
    let E₃ : Set (L → π.Point → Bool) := {ω | HasSmallTransversal π.line s ω}
    have ⟨hq15, hqR, hqN⟩ : 15 ≤ q ∧ R ≤ q ∧ N ≤ q := by omega
    have hn : 1 < n := by dsimp [n]; omega
    have hnR : (1 : ℝ) < n := by exact_mod_cast hn
    have hlog : 0 ≤ Real.logb 2 (n : ℝ) := (Real.logb_pos (by norm_num) hnR).le
    have hcut : 0 ≤ cutoff := by dsimp [cutoff]; positivity
    have hcard : Fintype.card π.Point = n := π.card_points
    have hupper : (n : ℝ) ≤ (r : ℝ) ^ 2 := by
      exact_mod_cast (Miner664.plane_size_bounds q).1
    have hsmall : (n : ℝ) * Real.exp (-(r : ℝ) / 50) < 1 / 3 :=
      (mul_le_mul_of_nonneg_right hupper (Real.exp_nonneg _)).trans_lt
        (hR r (hqR.trans (Nat.le_succ _)))
    have hE₁ : μ.real E₁ < 1 / 3 := by
      refine lt_of_le_of_lt ?_ hsmall
      simpa [μ, E₁, π.line_card, L, n, r] using Miner664.row_tail π.line
    have hE₂ : μ.real E₂ < 1 / 3 := by
      refine lt_of_le_of_lt ?_ hsmall
      simpa [μ, E₂, Miner664.plane_degree (by omega : 0 < q) π, L, n, r, hcard] using
        Miner664.degree_two_fifths_tail π.line
    have hE₃ : μ.real E₃ < 1 / 3 := by
      exact (Miner664.logarithmic_transversal_bound hq15 π).trans_lt
        (hN n (hqN.trans (by dsimp [n]; omega)) s (Nat.floor_le hcut))
    have hsum : μ.real ((E₁ ∪ E₂) ∪ E₃) < 1 := by
      calc
        _ ≤ μ.real (E₁ ∪ E₂) + μ.real E₃ := measureReal_union_le _ _
        _ ≤ (μ.real E₁ + μ.real E₂) + μ.real E₃ :=
          add_le_add (measureReal_union_le _ _) le_rfl
        _ < 1 := by linarith
    obtain ⟨ω, hω⟩ : ∃ ω, ω ∉ (E₁ ∪ E₂) ∪ E₃ := by
      by_contra! hall
      rw [Set.eq_univ_of_forall hall] at hsum
      simp [μ] at hsum
    refine ⟨ω, ?_, ?_, ?_⟩
    · intro l
      exact lt_of_not_ge fun h => hω (Or.inl (Or.inl ⟨l, by simpa [r] using h⟩))
    · intro p
      exact lt_of_not_ge fun h => hω (Or.inl (Or.inr ⟨p, by simpa [r] using h⟩))
    · intro B hB
      change cutoff < B.card
      by_contra! h
      apply hω
      refine Or.inr ⟨B, Nat.le_floor h, ?_⟩
      intro l _
      obtain ⟨p, hp⟩ := hB l
      obtain ⟨hpB, hpA⟩ := Finset.mem_inter.mp hp
      obtain ⟨hpLine, hpBit⟩ := Finset.mem_filter.mp hpA
      exact ⟨p, Finset.mem_inter.mpr ⟨hpB, hpLine⟩, hpBit⟩
)

theorem Miner664.projective_counterexample (K : ℕ) :
    ∃ (q : ℕ) (π : ProjectivePlane q) (ω : Fin (q ^ 2 + q + 1) → π.Point → Bool),
      (∀ l, (2 / 5 : ℝ) * (q + 1) < #(selectedSet π.line ω l)) ∧
      (∀ B : Finset π.Point, (∀ l, (B ∩ selectedSet π.line ω l).Nonempty) →
        ∃ l, K < #(B ∩ selectedSet π.line ω l)) := (
  by
    obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (Miner664.error_sum_eventually (K + 1))
    obtain ⟨q, hqR, hq⟩ := Nat.exists_infinite_primes R
    have hpower : PrimePower q := ⟨q, 1, hq, Nat.one_pos, (pow_one q).symm⟩
    obtain ⟨π⟩ := Miner664.plane_provider hpower
    obtain ⟨ω, hrows, hdegrees, hsmall⟩ :=
      Miner664.sample_plane hq.pos π (K + 1) (hR (q + 1) (hqR.trans (Nat.le_succ q)))
    exact ⟨q, π, ω, hrows, fun B hB => Miner664.transversal_large_intersection π K ω hdegrees hsmall B hB⟩
)

theorem Miner664.logarithmic_bound :
    ∀ᶠ q : ℕ in Filter.atTop, PrimePower q →
      let n : ℕ := q ^ 2 + q + 1
      ∃ A : Fin n → Finset (Fin n),
        (∀ i, (2 / 5 : ℝ) * Real.sqrt n < (A i).card) ∧
        (∀ i j, i ≠ j → (A i ∩ A j).card ≤ 1) ∧
        (∀ B : Finset (Fin n), (∀ i, (B ∩ A i).Nonempty) →
          ∃ i, (1 / 10 : ℝ) * Real.logb 2 n ≤ (B ∩ A i).card) := (
  by
    filter_upwards [Miner664.logarithmic_sampling] with q hsample
    intro hq
    obtain ⟨π⟩ := Miner664.plane_provider hq
    obtain ⟨ω, hrows, hdegrees, htrans⟩ := hsample π
    let n := q ^ 2 + q + 1
    let e : π.Point ≃ Fin n := (Fintype.equivFin _).trans (finCongr π.card_points)
    let A : Fin n → Finset (Fin n) := fun i => (selectedSet π.line ω i).map e.toEmbedding
    have hsqrt : Real.sqrt (n : ℝ) ≤ (q : ℝ) + 1 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      exact_mod_cast (Miner664.plane_size_bounds q).1
    refine ⟨A, ?_, ?_, ?_⟩
    · intro i
      have h := mul_le_mul_of_nonneg_left hsqrt (show (0 : ℝ) ≤ 2 / 5 by norm_num)
      simpa [A, n] using h.trans_lt (hrows i)
    · intro i j hij
      simp only [A, ← Finset.map_inter, Finset.card_map]
      exact (Finset.card_le_card (Finset.inter_subset_inter (filter_subset _ _) (filter_subset _ _))).trans
        (Miner664.plane_inter_le_one π hij)
    · intro B hhit
      let C := B.map e.symm.toEmbedding
      have hmap (i : Fin n) :
          (C ∩ selectedSet π.line ω i).map e.toEmbedding = B ∩ A i := by
        ext x
        simp [C, A]
      have hC (i : Fin n) : (C ∩ selectedSet π.line ω i).Nonempty := by
        obtain ⟨x, hx⟩ := hhit i
        rw [← hmap i, Finset.mem_map] at hx
        obtain ⟨p, hp, _⟩ := hx
        exact ⟨p, hp⟩
      obtain ⟨i, hi⟩ := Miner664.logarithmic_intersection (lt_of_lt_of_le (by decide) hq.two_le)
        π ω C hdegrees (htrans C hC)
      exact ⟨i, by rw [← hmap, Finset.card_map]; exact hi⟩
)

theorem Miner664.exists_counterexample (K : ℕ) :
    ∃ (n : ℕ) (A : Fin n → Finset (Fin n)),
      (∀ i, (2 / 5 : ℝ) * Real.sqrt n < (A i).card) ∧
      (∀ i j, i ≠ j → (A i ∩ A j).card ≤ 1) ∧
      (∀ B : Finset (Fin n), (∀ i, (B ∩ A i).Nonempty) →
        ∃ i, K < (B ∩ A i).card) := (
  by
    obtain ⟨q, π, ω, hrows, hB⟩ := Miner664.projective_counterexample K
    let n := q ^ 2 + q + 1
    let e : π.Point ≃ Fin n := (Fintype.equivFin _).trans (finCongr π.card_points)
    let A : Fin n → Finset (Fin n) := fun i => (selectedSet π.line ω i).map e.toEmbedding
    have hsqrt : Real.sqrt (n : ℝ) ≤ (q : ℝ) + 1 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      exact_mod_cast (Miner664.plane_size_bounds q).1
    refine ⟨n, A, ?_, ?_, ?_⟩
    · intro i
      have h := mul_le_mul_of_nonneg_left hsqrt (show (0 : ℝ) ≤ 2 / 5 by norm_num)
      simpa [A] using h.trans_lt (hrows i)
    · intro i j hij
      simp only [A, ← Finset.map_inter, Finset.card_map]
      apply Finset.card_le_card (Finset.inter_subset_inter (filter_subset _ _) (filter_subset _ _))
        |>.trans (Miner664.plane_inter_le_one π hij)
    · intro B hhit
      let C := B.map e.symm.toEmbedding
      have hmap (i : Fin n) :
          (C ∩ selectedSet π.line ω i).map e.toEmbedding = B ∩ A i := by
        ext x
        simp [C, A]
      have hC (i : Fin n) : (C ∩ selectedSet π.line ω i).Nonempty := by
        obtain ⟨x, hx⟩ := hhit i
        rw [← hmap i, Finset.mem_map] at hx
        obtain ⟨p, hp, _⟩ := hx
        exact ⟨p, hp⟩
      obtain ⟨i, hK⟩ := hB C hC
      exact ⟨i, by rw [← hmap, Finset.card_map]; exact hK⟩
)

theorem Miner664.erdos_664_two_fifths :
    ¬ ∃ K : ℕ, ∀ (n m : ℕ) (A : Fin m → Finset (Fin n)),
      (∀ i, (2 / 5 : ℝ) * Real.sqrt n < (A i).card) →
      (∀ i j, i ≠ j → (A i ∩ A j).card ≤ 1) →
      ∃ B : Finset (Fin n), (∀ i, (B ∩ A i).Nonempty) ∧
        ∀ i, (B ∩ A i).card ≤ K := (
  by
    rintro ⟨K, hK⟩
    obtain ⟨n, A, hsize, hlinear, hfail⟩ := Miner664.exists_counterexample K
    obtain ⟨B, hhit, hbound⟩ := hK n n A hsize hlinear
    obtain ⟨i, hlt⟩ := hfail B hhit
    exact (not_lt_of_ge (hbound i)) hlt
)
