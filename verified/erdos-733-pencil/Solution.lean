import Reuse

open Filter Set EuclideanGeometry Erdos733 Erdos211 Miner733 Lower733 Profile733 Pencil733
open scoped Topology Classical

theorem Pencil733.subset_full (n : ℕ) : pencils n ⊆ allLinesSequences n := (
  by
    rintro X ⟨P, hP, _, h⟩
    exact ⟨P, hP, h⟩
)

theorem Pencil733.cost_bound {P : Finset Point} {o : Point} {M : Multiset ℕ}
    (ho : o ∈ P) (hc : centered P o) (hM : Realizes P M) : cost M ≤ P.card - 1 := (
  by
    obtain ⟨R, hR, rfl⟩ := hM
    let B : Line → Finset Point := fun j => (P.filter (fun x => x ∈ j.val)).erase o
    have hb (j : Line) (hj : j ∈ R) : (B j).card = Nat.pred (lineCount P j) := by
      exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ho, hc j ((hR j).mp hj)⟩)
    have hs : (R : Set Line).PairwiseDisjoint B := by
      intro i hi j hj hij
      apply Finset.disjoint_left.mpr
      intro x hxi hxj
      obtain ⟨hne, h₁⟩ := Finset.mem_erase.mp hxi
      have h₂ := (Finset.mem_erase.mp hxj).2
      apply hij
      exact Subtype.ext ((line_pair_eq i.property.2 (Finset.mem_filter.mp h₁).2
        (hc i ((hR i).mp hi)) hne).symm.trans (line_pair_eq j.property.2
        (Finset.mem_filter.mp h₂).2 (hc j ((hR j).mp hj)) hne))
    have hu : R.biUnion B ⊆ P.erase o := by
      intro x hx
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hj
      exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hm).1⟩
    have ha := Finset.card_le_card hu
    rw [Finset.card_biUnion hs, Finset.sum_congr rfl hb, Finset.card_erase_of_mem ho] at ha
    rw [cost, Multiset.map_map]
    exact ha
)

theorem Pencil733.encode_decompose {n : ℕ} (q : n.Partition) :
    q.parts = (encode q.parts).map Nat.pred +
      Multiset.replicate (n - cost (encode q.parts)) 1 := (
  by
    have h : q.parts = q.parts.filter (2 ≤ ·) + Multiset.replicate (q.parts.count 1) 1 := by
      rw [← Multiset.filter_eq']
      have e : q.parts.filter (fun j => j=1) = q.parts.filter (fun j => ¬ 2 ≤ j) :=
        Multiset.filter_congr fun j hj => by have := q.parts_pos hj; omega
      rw [e, Multiset.filter_add_not]
    have he : (encode q.parts).map Nat.pred = q.parts.filter (2 ≤ ·) := by
      rw [encode, Multiset.map_map]
      exact Multiset.map_id _
    have hs := congrArg Multiset.sum h
    rw [q.parts_sum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
    rw [cost, he, show n - (q.parts.filter (2 ≤ ·)).sum = q.parts.count 1 by omega]
    exact h
)

theorem Pencil733.decode {M : Multiset ℕ} {n : ℕ} (hM : ∀ j ∈ M, 3 ≤ j)
    (hn : cost M ≤ n) : ∃ q : n.Partition, encode q.parts = M := (
  by
    let R := M.map Nat.pred
    have hr : ∀ j ∈ R, 2 ≤ j := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hk
      have := hM j hj
      rw [Nat.pred_eq_sub_one]
      omega
    let S := R + Multiset.replicate (n - cost M) 1
    have he : S.sum = n := by
      rw [show S = _ from rfl, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
      exact Nat.add_sub_of_le hn
    have hp : ∀ j ∈ S, 0 < j := by
      intro j hj
      rcases Multiset.mem_add.mp hj with h|h
      · exact lt_of_lt_of_le (by decide) (hr j h)
      · rw [(Multiset.mem_replicate.mp h).2]
        decide
    refine ⟨⟨S, fun {j} h => hp j h, he⟩, ?_⟩
    change encode S = M
    have hf : S.filter (2 ≤ ·) = R := by
      rw [show S = _ from rfl, Multiset.filter_add, Multiset.filter_eq_self.mpr hr]
      simp [Multiset.mem_replicate]
    rw [encode, hf, show R = M.map Nat.pred from rfl, Multiset.map_map]
    refine (Multiset.map_congr (g := id) rfl ?_).trans (Multiset.map_id _)
    intro j hj
    change Nat.succ (Nat.pred j) = j
    exact Nat.succ_pred_eq_of_pos (by have := hM j hj; omega)
)

theorem Pencil733.improvement :
    Real.sqrt 2 * Real.log 4 < 2 ∧ 2 < Real.pi * Real.sqrt (2/3) := (
  by
    have hs : Real.sqrt 2 < 1.42 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have he : Real.log 4 < 1.39 := by
      rw [show (4 : ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_two_lt_d9]
    have hh : (0.8 : ℝ) < Real.sqrt (2/3) :=
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    constructor
    · nlinarith [mul_lt_mul_of_pos_left he (by positivity : 0 < Real.sqrt 2)]
    · nlinarith [Real.pi_gt_three]
)

theorem Pencil733.fresh_ray {P : Finset Point} {o : Point} (ho : o ∈ P) :
    ∃ l : Line, o ∈ l.val ∧ (l.val : Set Point).Infinite ∧ lineCount P l = 1 := (
  by
    obtain ⟨d, hd, h₀⟩ := use_fresh_line P
    obtain ⟨x, _, hx, ha⟩ := use_avoid P d hd
    have hox : o ≠ x := fun e => hx (e ▸ ho)
    let l : Line := ⟨line[ℝ, o, x], ⟨o, left_mem_affineSpan_pair ℝ _ _⟩, isLine_pair hox⟩
    have hl : o ∈ l.val := left_mem_affineSpan_pair ℝ _ _
    refine ⟨l, hl, ?_, ?_⟩
    · apply (Set.infinite_range_of_injective (AffineMap.lineMap_injective ℝ hox)).mono
      rintro _ ⟨r,rfl⟩
      exact AffineMap.lineMap_mem_affineSpan_pair r o x
    · have hp : 0 < lineCount P l := Finset.card_pos.mpr ⟨o, Finset.mem_filter.mpr ⟨ho, hl⟩⟩
      have hlt : ¬ 2 ≤ lineCount P l := by
        intro h
        have hn : l ≠ d := by rintro rfl; omega
        exact ha l hn h (right_mem_affineSpan_pair ℝ _ _)
      omega
)

theorem Pencil733.add_ray (P : Finset Point) (l : Line) (hl : (l.val : Set Point).Infinite)
    (k : ℕ) :
    ∃ Q : Finset Point, P ⊆ Q ∧ Q.card = P.card + k ∧
      lineCount Q l = lineCount P l + k ∧
      ∀ j : Line, j ≠ l → (3 ≤ lineCount Q j ↔ 3 ≤ lineCount P j) ∧
        (3 ≤ lineCount P j → lineCount Q j = lineCount P j) := (
  by
    induction k with
    | zero => exact ⟨P, Finset.Subset.refl _, rfl, rfl, fun _ _ => ⟨Iff.rfl, fun _ => rfl⟩⟩
    | succ k ih =>
      obtain ⟨Q, hs, hc, hq, hg⟩ := ih
      obtain ⟨x, hx, h, ha⟩ := use_avoid Q l hl
      refine ⟨insert x Q, hs.trans (Finset.subset_insert _ _), ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem h, hc, ← Nat.add_assoc]
      · rw [use_count_insert h, if_pos hx, hq, ← Nat.add_assoc]
      intro j hj
      obtain ⟨e, f⟩ := hg j hj
      rw [use_count_insert h]
      split
      · rename_i hm
        have hn : ¬ 2 ≤ lineCount Q j := fun h2 => ha j hj h2 hm
        omega
      · simpa only [add_zero] using And.intro e f
)

theorem Pencil733.core_bound {n : ℕ} {X : List ℕ} (hX : X ∈ pencils (n+1)) :
    cost (core X) ≤ n := (
  by
    obtain ⟨P, hP, ⟨o, ho, hc⟩, L, hL, rfl⟩ := hX
    have h : Realizes P (core (lineSizeSequence P L)) := by
      refine ⟨L.filter (fun j => 3 ≤ lineCount P j), fun j => ?_, ?_⟩
      · simp only [Finset.mem_filter, hL]
        omega
      · rw [core, lineSizeSequence_toMultiset, lineSizeMultiset,
          Multiset.filter_map, ← Finset.filter_val]
        rfl
    simpa only [hP, Nat.add_sub_cancel] using cost_bound ho hc h
)

theorem Pencil733.encode_inj (n : ℕ) :
    Function.Injective (fun q : n.Partition => encode q.parts) := (
  by
    intro a b h
    apply Nat.Partition.ext
    change encode a.parts = encode b.parts at h
    rw [encode_decompose a, encode_decompose b, h]
)

theorem Pencil733.new_spoke {P : Finset Point} {o : Point} {M : Multiset ℕ}
    (ho : o ∈ P) (hc : centered P o) (hM : Realizes P M) (k : ℕ) :
    ∃ Q : Finset Point, Q.card = P.card + k ∧ o ∈ Q ∧ centered Q o ∧
      Realizes Q (if 2 ≤ k then (k+1) ::ₘ M else M) := (
  by
    obtain ⟨R, hR, rfl⟩ := hM
    obtain ⟨l, hl, hi, h₁⟩ := fresh_ray ho
    obtain ⟨Q, hs, hQ, he, h⟩ := add_ray P l hi k
    rw [h₁, add_comm] at he
    have hn : l ∉ R := by simp [hR, h₁]
    have eq : R.val.map (lineCount Q) = R.val.map (lineCount P) := by
      apply Multiset.map_congr rfl
      intro j hj
      have hj' : j ∈ R := hj
      exact (h j (by rintro rfl; exact hn hj')).2 ((hR j).mp hj')
    refine ⟨Q, hQ, hs ho, ?_, ?_⟩
    · intro j hj
      by_cases hne : j = l
      · exact hne.symm ▸ hl
      exact hc j ((h j hne).1.mp hj)
    split
    · rename_i hk
      refine ⟨insert l R, fun j => ?_, ?_⟩
      · by_cases hj : j = l
        · subst j
          simp [he, hk]
        rw [Finset.mem_insert, or_iff_right hj, hR, (h j hj).1]
      · rw [Finset.insert_val_of_notMem hn, Multiset.map_cons, he, eq]
    · rename_i hk
      refine ⟨R, fun j => ?_, eq⟩
      by_cases hj : j = l
      · subst j
        simp [hn, he, hk]
      rw [hR, (h j hj).1]
)

theorem Pencil733.build (s : Multiset ℕ) (o : Point) :
    ∃ P : Finset Point, P.card = s.sum + 1 ∧ o ∈ P ∧ centered P o ∧ Realizes P (encode s) := (
  by
    induction s using Multiset.induction_on with
    | empty =>
      have h : ∀ j : Line, ¬ 3 ≤ lineCount {o} j := by
        intro j
        have := lineCount_le_card {o} j
        simp only [Finset.card_singleton] at this
        omega
      exact ⟨{o}, rfl, Finset.mem_singleton_self _,
        fun j hj => (h j hj).elim, ∅, fun j => by simp [h j], rfl⟩
    | @cons k s ih =>
      obtain ⟨P, hP, ho, hc, h⟩ := ih
      obtain ⟨Q, hQ, ho', hc', h'⟩ := new_spoke ho hc h k
      refine ⟨Q, by rw [Multiset.sum_cons]; omega, ho', hc', ?_⟩
      by_cases hk : 2 ≤ k <;> simpa [encode, hk] using h'
)

theorem Pencil733.encoded_realization {n : ℕ} (q : n.Partition) :
    ∃ X ∈ pencils (n+1), core X = encode q.parts := (
  by
    obtain ⟨P, hP, ho, hc, h⟩ := build q.parts (0 : Point)
    rw [q.parts_sum] at hP
    let hf : {l : Line | 2 ≤ lineCount P l}.Finite := (use_all_rich_lines P 2 le_rfl).1
    have e : ∀ j : Line, j ∈ hf.toFinset ↔ 2 ≤ lineCount P j := fun j => hf.mem_toFinset
    exact ⟨_, ⟨P, hP, ⟨0, ho, hc⟩, hf.toFinset, e, rfl⟩, use_recover h e⟩
)

theorem Pencil733.characterize {n : ℕ} {X : List ℕ} (hx : X ∈ allLinesSequences (n+1)) :
    X ∈ pencils (n+1) ↔ cost (core X) ≤ n := (
  by
    refine ⟨core_bound, fun h => ?_⟩
    obtain ⟨q, hq⟩ := decode (fun _ h => (Multiset.mem_filter.mp h).2) h
    obtain ⟨Y, hy, he⟩ := encoded_realization q
    have e := use_core_inj (n+1) (subset_full _ hy) hx (he.trans hq)
    exact e ▸ hy
)

theorem Pencil733.image_core (n : ℕ) :
    core '' pencils (n+1) = Set.range (fun q : n.Partition => encode q.parts) := (
  by
    ext M
    constructor
    · rintro ⟨X,hx,rfl⟩
      exact decode (fun _ h => (Multiset.mem_filter.mp h).2) (core_bound hx)
    · rintro ⟨q,rfl⟩
      exact encoded_realization q
)

theorem Pencil733.pencil_count (n : ℕ) :
    (pencils (n+1)).Finite ∧ (pencils (n+1)).ncard = Fintype.card n.Partition := (
  by
    refine ⟨(use_finite_both _).1.subset (subset_full _), ?_⟩
    have h : Set.InjOn core (pencils (n+1)) := (use_core_inj _).mono (subset_full _)
    rw [← h.ncard_image, image_core, Set.ncard_range_of_injective (encode_inj n),
      Nat.card_eq_fintype_card]
)

theorem Pencil733.full_lower (n : ℕ) :
    Fintype.card n.Partition ≤ f (n+1) := (
  by
    rw [← (pencil_count n).2]
    exact Set.ncard_le_ncard (subset_full _) (use_finite_both _).1
)

theorem Pencil733.pencil_limit :
    Tendsto (fun n : ℕ => Real.log (pencils n).ncard / Real.sqrt n) atTop
      (𝓝 (Real.pi * Real.sqrt (2 / 3))) := (
  by
    apply (tendsto_add_atTop_iff_nat 1).mp
    have ht : Tendsto (fun n : ℕ => Real.sqrt n / Real.sqrt (↑(n+1) : ℝ)) atTop (𝓝 1) := by
      have hu : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
        have he := tendsto_const_nhds (x := (1 : ℝ)) |>.add
          (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop
            (tendsto_natCast_atTop_atTop (R := ℝ)))
        rw [add_zero] at he
        apply he.congr'
        filter_upwards [eventually_gt_atTop 0] with n hn
        push_cast
        field_simp
      have h' := hu.sqrt.inv₀ (by norm_num)
      rw [Real.sqrt_one, inv_one] at h'
      apply h'.congr'
      filter_upwards with n
      rw [Real.sqrt_div (by positivity), inv_div]
    have h := use_part_log_limit.mul ht
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [(pencil_count n).2, PartitionGrowth.p]
    field_simp
)

theorem Pencil733.log_ratio_eq {n : ℕ} (hn : 0 < n) :
    Real.log ((f n : ℝ) / (pencils n).ncard) / Real.sqrt n =
      rate n - Real.log (pencils n).ncard / Real.sqrt n := (
  by
    have hf : 1 ≤ f n := use_one_le n
    have hp : 1 ≤ (pencils n).ncard := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [(pencil_count k).2]
      exact_mod_cast (show 1 ≤ (Fintype.card k.Partition : ℝ) from use_part_one_le k)
    rw [Real.log_div (by positivity) (by positivity), sub_div]
    rfl
)

theorem Pencil733.pencil_rate_le {n : ℕ} (hn : 0 < n) :
    Real.log (pencils n).ncard / Real.sqrt n ≤ rate n := (
  by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have h : 1 ≤ (Fintype.card k.Partition : ℝ) := use_part_one_le k
    rw [(pencil_count k).2]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact Real.log_le_log (by linarith) (by exact_mod_cast full_lower k)
)

theorem Pencil733.ratio_criterion (x : ℝ) :
    Tendsto rate atTop (𝓝 x) ↔
      Tendsto (fun n : ℕ => Real.log ((f n : ℝ) / (pencils n).ncard) / Real.sqrt n)
        atTop (𝓝 (x - Real.pi * Real.sqrt (2/3))) := (
  by
    constructor
    · intro h
      apply (h.sub pencil_limit).congr'
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact (log_ratio_eq hn).symm
    · intro h
      have ht := h.add pencil_limit
      rw [sub_add_cancel] at ht
      apply ht.congr'
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [log_ratio_eq hn, sub_add_cancel]
)

theorem Pencil733.liminf_bound :
    Real.pi * Real.sqrt (2/3) ≤ liminf rate atTop := (
  by
    obtain ⟨C, _, hb⟩ := use_bound
    have hu := isBoundedUnder_of_eventually_le (f := atTop)
      (u := rate) (Eventually.of_forall fun n => (hb n).2)
    rw [← pencil_limit.liminf_eq]
    exact liminf_le_liminf ((eventually_gt_atTop 0).mono fun _ hn => pencil_rate_le hn)
      pencil_limit.isBoundedUnder_ge hu.isCoboundedUnder_ge
)

theorem Pencil733.lower_exp {c : ℝ} (hc : c < Real.pi * Real.sqrt (2/3)) :
    ∀ᶠ n : ℕ in atTop, Real.exp (c * Real.sqrt n) < (f n : ℝ) := (
  by
    filter_upwards [eventually_gt_atTop 0, pencil_limit.eventually (lt_mem_nhds hc)] with n hn he
    have hp : 1 ≤ f n := use_one_le n
    apply (Real.lt_log_iff_exp_lt (by positivity)).mp
    exact (lt_div_iff₀ (by positivity : 0 < Real.sqrt n)).mp
      (he.trans_le (pencil_rate_le hn))
)

theorem Pencil733.equality_criterion :
    Tendsto rate atTop (𝓝 (Real.pi * Real.sqrt (2/3))) ↔
      Tendsto (fun n : ℕ => Real.log ((f n : ℝ) / (pencils n).ncard) / Real.sqrt n)
        atTop (𝓝 0) := (
  by
    simpa only [sub_self] using ratio_criterion (Real.pi * Real.sqrt (2/3))
)

theorem Pencil733.all_subsequences {x : ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (h : Tendsto (rate ∘ φ) atTop (𝓝 x)) :
    Real.pi * Real.sqrt (2/3) ≤ x := (
  by
    exact liminf_bound.trans ((use_limit_interval x).mp ⟨φ, hφ, h⟩).1
)
