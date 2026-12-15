import Reuse

open Filter Set EuclideanGeometry Erdos733 Erdos211 Miner733 Lower733 Profile733 Pencil733 Cross733 Square733 Sparse733 Grid733
open scoped Topology Classical

theorem Grid733.disjoint_pairs (L : Finset Line) (E : Finset Point) :
    (E : Set Point).PairwiseDisjoint (fun x => (incidenceSet L x).offDiag) := (
  by
    intro x _ y _ h
    apply Finset.disjoint_left.mpr
    intro a hx hy
    obtain ⟨h1,h2,hne⟩ := Finset.mem_offDiag.mp hx
    obtain ⟨h3,h4,_⟩ := Finset.mem_offDiag.mp hy
    apply hne
    apply Subtype.ext
    exact (Erdos211.line_pair_eq a.1.property.2 (Finset.mem_filter.mp h1).2
      (Finset.mem_filter.mp h3).2 h).symm.trans
      (Erdos211.line_pair_eq a.2.property.2 (Finset.mem_filter.mp h2).2
      (Finset.mem_filter.mp h4).2 h)
)

theorem Grid733.excess_card (L : Finset Line) (x : Point) :
    excess L x ^ 2 ≤ (incidenceSet L x).offDiag.card := (
  by
    rw [Finset.offDiag_card,excess]
    generalize (incidenceSet L x).card = d
    by_cases h : d ≤ 2
    · rw [Nat.sub_eq_zero_of_le h]
      simp
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ d)
    rw [ha,Nat.add_sub_cancel_left]
    apply le_tsub_of_add_le_left
    nlinarith
)

theorem Grid733.incidence_swap (P : Finset Point) (L : Finset Line) :
    ∑ l ∈ L, lineCount P l = ∑ x ∈ P, (incidenceSet L x).card := (
  by
    exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun (l : Line) (x : Point) => x ∈ l.val)
)

theorem Grid733.mass_eq (P : Finset Point) (L : Finset Line) (t : ℕ) :
    mass (lineSizeSequence P L) t = ∑ l ∈ L, (lineCount P l - t) := (
  by
    change (((lineSizeSequence P L : List ℕ) : Multiset ℕ).map (· - t)).sum = _
    rw [lineSizeSequence_toMultiset,lineSizeMultiset,Multiset.map_map,Finset.sum_map_val]
    rfl
)

theorem Grid733.grid_inj : Function.Injective gridMap := (
  by
    intro a b h
    have x := congrArg (fun p : Point => p 0) h
    have y := congrArg (fun p : Point => p 1) h
    simp [gridMap] at x y
    apply Prod.ext _ y
    simpa [y] using x
)

theorem Grid733.different {P : Finset Point} {a b : ℝ} {A B : Finset Line}
    (ha : family P a A) (hb : family P b B) (he : a ≠ b) : Disjoint A B := (
  by
    apply Finset.disjoint_left.mpr
    intro l hl hm
    obtain ⟨c,hc⟩ := ha.2 l hl
    obtain ⟨d,hd⟩ := hb.2 l hm
    have hu : ∀ u : ℝ, slopeCoord b (!₂[u,a*u+c] : Point) = d := by
      intro u
      apply (hd _).mp
      apply (hc _).mpr
      simp [slopeCoord]
    have h0 := hu 0
    have h1 := hu 1
    simp [slopeCoord] at h0 h1
    apply he
    linarith
)

theorem Grid733.threshold_bounds {n : ℕ} (hn : 49 ≤ n) :
    2 ≤ threshold n ∧ 3*(n.sqrt+1)*threshold n < n := (
  by
    have hx : 7 ≤ n.sqrt := Nat.le_sqrt.mpr hn
    have hs : 3 * threshold n + 1 ≤ n.sqrt := by unfold threshold; omega
    refine ⟨by unfold threshold; omega,?_⟩
    have h := Nat.mul_le_mul_right (n.sqrt+1) hs
    nlinarith [Nat.sqrt_le n]
)

theorem Grid733.tenth {n : ℕ} (hn : 6400 ≤ n) : n/10 ≤ threshold n ^ 2 := (
  by
    have hs : 80 ≤ n.sqrt := Nat.le_sqrt.mpr hn
    have ht : 26 ≤ threshold n := by unfold threshold; omega
    have hk : n.sqrt+1 ≤ 3*threshold n + 4 := by unfold threshold; omega
    have h : n ≤ 10 * threshold n ^ 2 := by
      refine (Nat.lt_succ_sqrt n).le.trans ((Nat.mul_le_mul hk hk).trans ?_)
      nlinarith
    omega
)

theorem Grid733.sqrt_sandwich (n : ℕ) :
    3 * (threshold n : ℝ) ≤ Real.sqrt n ∧ Real.sqrt n ≤ 3 * (threshold n : ℝ) + 4 := (
  by
    have hm : 3 * threshold n ≤ n.sqrt := by unfold threshold; omega
    have hp : n.sqrt+1 ≤ 3 * threshold n + 4 := by unfold threshold; omega
    constructor
    · apply (Real.le_sqrt (by positivity) (by positivity)).mpr
      exact_mod_cast (show (3*threshold n)^2 ≤ n from by
        rw [sq]
        exact (Nat.mul_le_mul hm hm).trans (Nat.sqrt_le n))
    · apply (Real.sqrt_le_iff).mpr
      refine ⟨by positivity,?_⟩
      exact_mod_cast (show n ≤ (3 * threshold n+4)^2 from by
        rw [sq]
        exact (Nat.lt_succ_sqrt n).le.trans (Nat.mul_le_mul hp hp))
)

theorem Grid733.log_sum {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ Real.log ((x:ℝ)+y) - max (Real.log x) (Real.log y) ∧
    Real.log ((x:ℝ)+y) - max (Real.log x) (Real.log y) ≤ Real.log 2 := (
  by
    have hh : 0 < max (x:ℝ) y := by positivity
    have hm : max (Real.log x) (Real.log y) = Real.log (max (x:ℝ) y) := by
      rcases le_total (x:ℝ) y with h|h
      · rw [max_eq_right h,max_eq_right (Real.log_le_log (by positivity) h)]
      · rw [max_eq_left h,max_eq_left (Real.log_le_log (by positivity) h)]
    rw [hm]
    constructor
    · exact sub_nonneg.mpr (Real.log_le_log hh (max_le (by simp) (by simp)))
    · rw [sub_le_iff_le_add,← Real.log_mul (by norm_num) hh.ne']
      exact Real.log_le_log (by positivity)
        (by linarith [le_max_left (x:ℝ) (y:ℝ), le_max_right (x:ℝ) (y:ℝ)])
)

theorem Grid733.change_base (a b y : ℝ) :
    |max a y - max b y| ≤ |a-b| := (
  by
    apply abs_le.mpr
    constructor
    · have h1 := le_max_left a y
      have h2 := le_max_right a y
      rcases max_choice b y with h|h <;> rw [h] <;>
        linarith [neg_le_abs (a-b),abs_nonneg (a-b)]
    · have h1 := le_max_left b y
      have h2 := le_max_right b y
      rcases max_choice a y with h|h <;> rw [h] <;>
        linarith [le_abs_self (a-b),abs_nonneg (a-b)]
)

theorem Grid733.project {P : Finset Point} {a : ℝ} {S : Finset ℝ}
    (hs : ∀ x ∈ P, slopeCoord a x ∈ S) :
    ∃ L : Finset Line, family P a L ∧ L.card ≤ S.card := (
  by
    choose j _ hj using use_graph_fiber a
    refine ⟨S.image j, ⟨?_,?_⟩,Finset.card_image_le⟩
    · intro x hx
      exact ⟨_,Finset.mem_image_of_mem j (hs x hx),(hj _ x).mpr rfl⟩
    · intro l hl
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hl
      exact ⟨b,hj b⟩
)

theorem Grid733.decompose (n e : ℕ) :
    countLists n e + (missed n e).ncard = f n := (
  by
    have h := (use_compare_counts n e).2.2.2
    unfold missed
    rw [Set.ncard_diff (use_cover n e).2 (use_compare_counts n e).1]
    exact Nat.add_sub_of_le h
)

theorem Grid733.second_moment (L : Finset Line) (E : Finset Point) :
    ∑ x ∈ E, excess L x ^ 2 ≤ L.card ^ 2 := (
  by
    refine le_trans (Finset.sum_le_sum (s:=E) (fun x _ => excess_card L x)) ?_
    rw [← Finset.card_biUnion (disjoint_pairs L E)]
    have hs : (E.biUnion fun x => (incidenceSet L x).offDiag) ⊆ L.offDiag := by
      intro a ha
      obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp ha
      exact Finset.offDiag_mono (Finset.filter_subset _ L) hx
    refine (Finset.card_le_card hs).trans ?_
    rw [Finset.offDiag_card,sq]
    exact Nat.sub_le _ _
)

theorem Grid733.family_weight {P : Finset Point} {a : ℝ} {A : Finset Line}
    (ha : family P a A) : P.card ≤ ∑ l ∈ A, lineCount P l := (
  by
    rw [incidence_swap,show P.card = ∑ _ ∈ P, 1 by simp]
    apply Finset.sum_le_sum
    intro x hx
    obtain ⟨l,hl,hi⟩ := ha.1 x hx
    exact Finset.card_pos.mpr ⟨l,Finset.mem_filter.mpr ⟨hl,hi⟩⟩
)

theorem Grid733.positive_terms (P : Finset Point) (L : Finset Line) (t : ℕ) :
    let A := L.filter (fun l => t < lineCount P l)
    mass (lineSizeSequence P L) t + t*A.card = ∑ l ∈ A, lineCount P l := (
  by
    intro A
    have h : ∑ l ∈ A, (lineCount P l - t) = ∑ l ∈ L, (lineCount P l - t) := by
      apply Finset.sum_subset (Finset.filter_subset _ L)
      intro l hl hn
      apply Nat.sub_eq_zero_of_le
      exact le_of_not_gt (fun h => hn (Finset.mem_filter.mpr ⟨hl,h⟩))
    have hcnt : t*A.card = ∑ _ ∈ A, t := by simp [mul_comm]
    rw [mass_eq,← h,hcnt,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l hl => Nat.sub_add_cancel (Finset.mem_filter.mp hl).2.le
)

theorem Grid733.test_family {P : Finset Point} {L : Finset Line}
    (hl : ∀ l : Line, l ∈ L ↔ 2 ≤ lineCount P l)
    (R : Finset Line) {t : ℕ} (ht : 2 ≤ t) :
    ∑ l ∈ R, lineCount P l ≤ mass (lineSizeSequence P L) t + t*R.card := (
  by
    have h : ∑ l ∈ R, (lineCount P l - t) ≤ mass (lineSizeSequence P L) t := by
      rw [mass_eq]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left (s₂:=L))
        (fun _ _ _ => Nat.zero_le _)) ?_
      apply le_of_eq
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro l _ hn
      exact Nat.sub_eq_zero_of_le ((le_of_not_ge (mt (hl l).mpr hn)).trans ht)
    refine le_trans ?_ (Nat.add_le_add_right h (t*R.card))
    rw [show t*R.card = ∑ _ ∈ R, t by simp [mul_comm],← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun l _ => by omega)
)

theorem Grid733.board_card (k : ℕ) : (board k).card = k^2 := (
  by
    rw [board,Finset.card_image_of_injective _ grid_inj,Finset.card_product,Finset.card_range,sq]
)

theorem Grid733.threshold_scale :
    Tendsto (fun n : ℕ => (threshold n : ℝ) / Real.sqrt n) atTop (𝓝 (1/3 : ℝ)) := (
  by
    have ht := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have h0 : Tendsto (fun n : ℕ => (4:ℝ) / Real.sqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ht
    have hl : Tendsto (fun n : ℕ => (1 - 4 / Real.sqrt n) / 3)
        atTop (𝓝 (1/3 : ℝ)) := by simpa using (h0.const_sub 1).div_const 3
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have h : 0 < Real.sqrt (n:ℝ) := by positivity
      field_simp
      linarith [(sqrt_sandwich n).2]
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have h : 0 < Real.sqrt (n:ℝ) := by positivity
      field_simp
      linarith [(sqrt_sandwich n).1]
)

theorem Grid733.row_family {P : Finset Point} {k : ℕ} (hp : P ⊆ board k) :
    ∃ A : Finset Line, family P 0 A ∧ A.card ≤ k := (
  by
    let S := (Finset.range k).image (fun i : ℕ => (i:ℝ))
    have hs : ∀ x ∈ P, slopeCoord 0 x ∈ S := by
      intro x hx
      obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp (hp hx)
      exact Finset.mem_image.mpr ⟨j,(Finset.mem_product.mp hij).2,by simp [slopeCoord,gridMap]⟩
    obtain ⟨L,h,hL⟩ := project hs
    exact ⟨L,h,hL.trans (Finset.card_image_le.trans_eq (Finset.card_range _))⟩
)

theorem Grid733.column_family {P : Finset Point} {k : ℕ} (hp : P ⊆ board k) :
    ∃ B : Finset Line, family P (1/2) B ∧ B.card ≤ k := (
  by
    let S := (Finset.range k).image (fun i : ℕ => -(i:ℝ)/2)
    have hs : ∀ x ∈ P, slopeCoord (1/2) x ∈ S := by
      intro x hx
      obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp (hp hx)
      refine Finset.mem_image.mpr ⟨i,(Finset.mem_product.mp hij).1,?_⟩
      simp [slopeCoord,gridMap]
      ring
    obtain ⟨L,h,hL⟩ := project hs
    exact ⟨L,h,hL.trans (Finset.card_image_le.trans_eq (Finset.card_range _))⟩
)

theorem Grid733.plus_family {P : Finset Point} {k : ℕ} (hp : P ⊆ board k) :
    ∃ C : Finset Line, family P 1 C ∧ C.card ≤ 2*k := (
  by
    let S := (Finset.range (2*k)).image (fun i : ℕ => -(i:ℝ))
    have hs : ∀ x ∈ P, slopeCoord 1 x ∈ S := by
      intro x hx
      obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp (hp hx)
      simp only [Finset.mem_product,Finset.mem_range] at hij
      refine Finset.mem_image.mpr ⟨i+j,Finset.mem_range.mpr (by omega),?_⟩
      simp [slopeCoord,gridMap]
      ring
    obtain ⟨L,h,hL⟩ := project hs
    exact ⟨L,h,hL.trans (Finset.card_image_le.trans_eq (Finset.card_range _))⟩
)

theorem Grid733.minus_family {P : Finset Point} {k : ℕ} (hp : P ⊆ board k) :
    ∃ D : Finset Line, family P (1/3) D ∧ D.card ≤ 2*k := (
  by
    let S := (Finset.range (2*k)).image (fun i : ℕ => ((i:ℝ)-k)/3)
    have hs : ∀ x ∈ P, slopeCoord (1/3) x ∈ S := by
      intro x hx
      obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp (hp hx)
      simp only [Finset.mem_product,Finset.mem_range] at hij
      refine Finset.mem_image.mpr ⟨j+k-i,Finset.mem_range.mpr (by omega),?_⟩
      simp [slopeCoord,gridMap,Nat.cast_sub (by omega : i ≤ j+k)]
      ring
    obtain ⟨L,h,hL⟩ := project hs
    exact ⟨L,h,hL.trans (Finset.card_image_le.trans_eq (Finset.card_range _))⟩
)

theorem Grid733.approx {n e : ℕ} (h : countLists n e < f n) :
    0 ≤ rate n - max (Real.log (countLists n e) / Real.sqrt n)
      (Real.log (missed n e).ncard / Real.sqrt n) ∧
    rate n - max (Real.log (countLists n e) / Real.sqrt n)
      (Real.log (missed n e).ncard / Real.sqrt n) ≤ Real.log 2 / Real.sqrt n := (
  by
    have hf := decompose n e
    have hp := (use_compare_counts n e).2.1
    have hm : 0 < (missed n e).ncard := by omega
    obtain ⟨hl,hu⟩ := log_sum hp hm
    have he : rate n = Real.log (f n) / Real.sqrt n := rfl
    rw [he,← hf,Nat.cast_add,max_div_div_right (Real.sqrt_nonneg _),← sub_div]
    exact ⟨div_nonneg hl (Real.sqrt_nonneg _),div_le_div_of_nonneg_right hu (Real.sqrt_nonneg _)⟩
)

theorem Grid733.first_moment (L : Finset Line) {E : Finset Point} {t : ℕ}
    (ht : E.card ≤ t^2) : ∑ x ∈ E, excess L x ≤ t * L.card := (
  by
    have h := Finset.sum_mul_sq_le_sq_mul_sq E (fun _ => (1 : ℕ)) (excess L)
    simp only [one_mul,one_pow,Finset.sum_const,smul_eq_mul,mul_one] at h
    have hh := h.trans (Nat.mul_le_mul ht (second_moment L E))
    rw [← mul_pow] at hh
    by_contra! hc
    exact (not_lt_of_ge hh) (by gcongr)
)

theorem Grid733.place {n k : ℕ} (h : n ≤ k^2) :
    ∃ P : Finset Point, P ⊆ board k ∧ P.card = n := (
  by
    rw [← board_card] at h
    exact Finset.exists_subset_card_eq h
)

theorem Grid733.ninth :
    Tendsto (fun n : ℕ => ((threshold n ^ 2 : ℕ) : ℝ) / n) atTop (𝓝 (1/9 : ℝ)) := (
  by
    have h := threshold_scale.pow 2
    norm_num [div_pow,Real.sq_sqrt] at h
    simpa using h
)

theorem Grid733.four_covers {P : Finset Point} {k : ℕ} (hp : P ⊆ board k) :
    ∃ L : Finset Line, L.card ≤ 6*k ∧ 4*P.card ≤ ∑ l ∈ L, lineCount P l := (
  by
    obtain ⟨A,ha,hA⟩ := row_family hp
    obtain ⟨B,hb,hB⟩ := column_family hp
    obtain ⟨C,hc,hC⟩ := plus_family hp
    obtain ⟨D,hd,hD⟩ := minus_family hp
    have hab : Disjoint A B := different ha hb (by norm_num)
    have hcd : Disjoint C D := different hc hd (by norm_num)
    have hu : Disjoint (A ∪ B) (C ∪ D) := by
      rw [Finset.disjoint_union_left,Finset.disjoint_union_right,Finset.disjoint_union_right]
      exact ⟨⟨different ha hc (by norm_num),different ha hd (by norm_num)⟩,
        ⟨different hb hc (by norm_num),different hb hd (by norm_num)⟩⟩
    refine ⟨(A ∪ B) ∪ (C ∪ D),?_,?_⟩
    · rw [Finset.card_union_of_disjoint hu,Finset.card_union_of_disjoint hab,
        Finset.card_union_of_disjoint hcd]
      omega
    · rw [Finset.sum_union hu,Finset.sum_union hab,Finset.sum_union hcd]
      have ha' := family_weight ha
      have hb' := family_weight hb
      have hc' := family_weight hc
      have hd' := family_weight hd
      omega
)

theorem Grid733.restricted_incidence {P E : Finset Point} {L : Finset Line} {t : ℕ}
    (he : E ⊆ P) (ht : E.card ≤ t^2)
    (hc : ∀ x ∈ P \ E, degreeTwo P x)
    (hl : ∀ l ∈ L, 3 ≤ lineCount P l) :
    ∑ l ∈ L, lineCount P l ≤ 2 * P.card + t * L.card := (
  by
    have hz : ∑ x ∈ E, excess L x = ∑ x ∈ P, excess L x := by
      apply Finset.sum_subset he
      intro x hx hn
      apply Nat.sub_eq_zero_of_le
      apply hc x (Finset.mem_sdiff.mpr ⟨hx,hn⟩)
      intro l h
      obtain ⟨hm,hi⟩ := Finset.mem_filter.mp h
      exact ⟨hl l hm,hi⟩
    rw [incidence_swap]
    calc
      _ ≤ ∑ x ∈ P, (2 + excess L x) := by
        apply Finset.sum_le_sum
        intro x _
        unfold excess
        omega
      _ = 2*P.card + ∑ x ∈ E, excess L x := by
        rw [Finset.sum_add_distrib,hz]
        simp [mul_comm]
      _ ≤ _ := Nat.add_le_add_left (first_moment L ht) _
)

theorem Grid733.grid_mass {P : Finset Point} {L : Finset Line} {k t : ℕ} (ht : 2 ≤ t)
    (hp : P ⊆ board k) (hl : ∀ l : Line, l ∈ L ↔ 2 ≤ lineCount P l) :
    4 * P.card ≤ mass (lineSizeSequence P L) t + t*(6*k) := (
  by
    obtain ⟨R,hR,hr⟩ := four_covers hp
    exact hr.trans ((test_family hl R ht).trans (Nat.add_le_add_left (Nat.mul_le_mul_left t hR) _))
)

theorem Grid733.mass_upper {X : List ℕ} {n e t : ℕ}
    (ht : 2 ≤ t) (he : e ≤ t^2) (hx : X ∈ rare n e) :
    mass X t ≤ 2*n := (
  by
    obtain ⟨P,E,rfl,heP,hec,hc,L,_,rfl⟩ := hx
    let A := L.filter (fun l => t < lineCount P l)
    have ha : ∀ l ∈ A, 3 ≤ lineCount P l := by
      intro l hl
      have hm : t < lineCount P l := (Finset.mem_filter.mp hl).2
      omega
    have h := restricted_incidence heP (hec.trans he) hc ha
    apply Nat.le_of_add_le_add_right (b:=t*A.card)
    exact (positive_terms P L t).trans_le h
)

theorem Grid733.obstruction {n k t : ℕ} (hn : n ≤ k^2) (ht : 2 ≤ t) (hs : 3*k*t < n) :
    ∃ X ∈ allLinesSequences n, 2*n < mass X t ∧ X ∉ rare n (t^2) := (
  by
    obtain ⟨P,hp,rfl⟩ := place hn
    have hf := (use_all_rich_lines P 2 (by decide)).1
    let L := hf.toFinset
    have hl : ∀ l : Line, l ∈ L ↔ 2 ≤ lineCount P l := fun _ => hf.mem_toFinset
    have hm := grid_mass ht hp hl
    have hx : 2 * P.card < mass (lineSizeSequence P L) t := by linarith
    exact ⟨_,⟨P,rfl,L,hl,rfl⟩,hx,fun hh => hx.not_ge (mass_upper ht le_rfl hh)⟩
)

theorem Grid733.missing {n e : ℕ} (hn : 49 ≤ n) (he : e ≤ threshold n ^ 2) :
    ∃ X ∈ allLinesSequences n, 2*n < mass X (threshold n) ∧ X ∉ rare n e := (
  by
    obtain ⟨ht,hs⟩ := threshold_bounds hn
    obtain ⟨X,hX,hM,_⟩ := obstruction (by rw [sq];exact (Nat.lt_succ_sqrt n).le) ht hs
    exact ⟨X,hX,hM,fun hh => hM.not_ge (mass_upper ht he hh)⟩
)

theorem Grid733.strict_count {n e : ℕ} (hn : 49 ≤ n) (he : e ≤ threshold n ^ 2) :
    countLists n e < f n := (
  by
    obtain ⟨X,hX,_,hm⟩ := missing hn he
    exact Set.ncard_lt_ncard ⟨(use_cover n e).2,fun h => hm (h hX)⟩ (use_finite_both n).1
)

theorem Grid733.force_many {n : ℕ} (hn : 49 ≤ n) :
    ∃ X ∈ allLinesSequences n, ∀ P : Finset Point, P.card = n → ∀ L : Finset Line,
      (∀ l : Line, l ∈ L ↔ 2 ≤ lineCount P l) → X = lineSizeSequence P L →
      threshold n ^ 2 < (P.filter (fun x => ¬degreeTwo P x)).card := (
  by
    obtain ⟨X,hX,_,hm⟩ := missing hn le_rfl
    refine ⟨X,hX,?_⟩
    intro P hp L hl hx
    by_contra! h
    apply hm
    rw [use_bad_set]
    exact ⟨P,hp,h,L,hl,hx⟩
)

theorem Grid733.strict_tenth {n : ℕ} (hn : 6400 ≤ n) : countLists n (n/10) < f n := (
  by
    exact strict_count (by omega) (tenth hn)
)

theorem Grid733.uniform_deficit {c : ℝ} (hc : c < 1/9) :
    ∀ᶠ n : ℕ in atTop, ∀ e : ℕ, (e : ℝ) ≤ c*n → countLists n e < f n := (
  by
    filter_upwards [ninth.eventually (lt_mem_nhds hc),eventually_ge_atTop 49] with n ht hn
    intro e he
    rw [lt_div_iff₀ (by positivity : (0:ℝ) < n)] at ht
    exact strict_count hn (by exact_mod_cast (he.trans ht.le))
)

theorem Grid733.strict_eventually {e : ℕ → ℕ}
    (he : Tendsto (fun n : ℕ => (e n : ℝ) / n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, countLists n (e n) < f n := (
  by
    filter_upwards [uniform_deficit (show (1:ℝ)/10 < 1/9 by norm_num),
      he.eventually (gt_mem_nhds (show (0:ℝ) < 1/10 by norm_num)),eventually_gt_atTop 0] with n hb h hn
    exact hb (e n) ((div_lt_iff₀ (by positivity)).mp h).le
)

theorem Grid733.no_cover {e : ℕ → ℕ}
    (he : Tendsto (fun n : ℕ => (e n : ℝ) / n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ¬allLinesSequences n ⊆ rare n (e n) := (
  by
    filter_upwards [strict_eventually he] with n hn
    intro hh
    exact hn.not_ge (Set.ncard_le_ncard hh (use_compare_counts n (e n)).1)
)

theorem Grid733.difference_zero {e : ℕ → ℕ}
    (he : Tendsto (fun n : ℕ => (e n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => rate n - max (2*Real.pi/Real.sqrt 3)
      (Real.log (missed n (e n)).ncard / Real.sqrt n)) atTop (𝓝 0) := (
  by
    let u := fun n : ℕ => Real.log (missed n (e n)).ncard / Real.sqrt n
    let K := 2*Real.pi/Real.sqrt 3
    have h1 : Tendsto (fun n => rate n - max (sparseRate e n) (u n)) atTop (𝓝 0) := by
      have ht := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      have hz : Tendsto (fun n : ℕ => Real.log 2 / Real.sqrt n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ht
      exact squeeze_zero' ((strict_eventually he).mono (fun _ h => (approx h).1))
        ((strict_eventually he).mono (fun _ h => (approx h).2)) hz
    have h2 : Tendsto (fun n => max (sparseRate e n) (u n) - max K (u n)) atTop (𝓝 0) := by
      have hh : Tendsto (fun n => |sparseRate e n - K|) atTop (𝓝 0) := by
        simpa only [K,sub_self,abs_zero] using ((use_sparse_limit he).sub_const K).abs
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [neg_zero] using hh.neg) hh
      · exact Eventually.of_forall fun n => (abs_le.mp (change_base _ _ _)).1
      · exact Eventually.of_forall fun n => (abs_le.mp (change_base _ _ _)).2
    simpa only [add_zero,sub_add_sub_cancel,u,K] using h1.add h2
)

theorem Grid733.limit_iff {e : ℕ → ℕ} {L : ℝ}
    (he : Tendsto (fun n : ℕ => (e n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto rate atTop (𝓝 L) ↔
    Tendsto (fun n : ℕ => max (2*Real.pi/Real.sqrt 3)
      (Real.log (missed n (e n)).ncard / Real.sqrt n)) atTop (𝓝 L) := (
  by
    constructor
    · intro h
      simpa only [sub_zero,sub_sub_cancel] using h.sub (difference_zero he)
    · intro h
      simpa only [zero_add,sub_add_cancel] using (difference_zero he).add h
)
