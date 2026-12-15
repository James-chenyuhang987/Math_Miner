import Reuse

open Filter Set EuclideanGeometry Erdos733 Erdos211 Miner733 Lower733 Profile733
open scoped Topology Classical

theorem Profile733.line_pairs (P : Finset Point) (l : Line) :
    weight (lineCount P l) = ∑ a ∈ P.offDiag,
      if a.1 ∈ l.val ∧ a.2 ∈ l.val then (1 : ℕ) else 0 := (
  by
    let Q := P.filter fun p => p ∈ l.val
    have h : Q.offDiag = P.offDiag.filter (fun a => a.1 ∈ l.val ∧ a.2 ∈ l.val) := by
      ext a
      simp only [Q, Finset.mem_offDiag, Finset.mem_filter]
      tauto
    change weight Q.card = _
    rw [← Finset.card_filter, ← h, Finset.offDiag_card, weight, Nat.mul_sub, Nat.mul_one]
)

theorem Profile733.pair_line {P : Finset Point} {L : Finset Line}
    (hL : ∀ l : Line, l ∈ L ↔ 2 ≤ lineCount P l)
    (a : Point × Point) (ha : a ∈ P.offDiag) :
    (∑ l ∈ L, if a.1 ∈ l.val ∧ a.2 ∈ l.val then (1 : ℕ) else 0) = 1 := (
  by
    obtain ⟨ha, hb, h⟩ := Finset.mem_offDiag.mp ha
    let j : Line := ⟨line[ℝ, a.1, a.2], ⟨a.1, left_mem_affineSpan_pair ℝ _ _⟩, isLine_pair h⟩
    have hj : a.1 ∈ j.val ∧ a.2 ∈ j.val :=
      ⟨left_mem_affineSpan_pair ℝ _ _, right_mem_affineSpan_pair ℝ _ _⟩
    have hmem : j ∈ L := by
      apply (hL j).mpr
      exact Finset.one_lt_card.mpr ⟨a.1, Finset.mem_filter.mpr ⟨ha, hj.1⟩,
        a.2, Finset.mem_filter.mpr ⟨hb, hj.2⟩, h⟩
    have he (l : Line) : (a.1 ∈ l.val ∧ a.2 ∈ l.val) ↔ j = l :=
      ⟨fun hl => Subtype.ext (line_pair_eq l.property.2 hl.1 hl.2 h), fun e => e ▸ hj⟩
    simp_rw [he]
    exact Finset.sum_ite_eq_of_mem L j (fun _ => 1) hmem
)

theorem Profile733.bracket {s : ℕ → ℕ} (hs : StrictMono s)
    {N n : ℕ} (hn : s N ≤ n) : ∃ i ≥ N, s i ≤ n ∧ n < s (i+1) := (
  by
    obtain ⟨k, hk⟩ := (hs.tendsto_atTop.eventually (eventually_gt_atTop n)).exists
    have he : ∃ j, n < s j := ⟨k, hk⟩
    let j := Nat.find he
    have hj : n < s j := Nat.find_spec he
    have hN := hs.lt_iff_lt.mp (lt_of_le_of_lt hn hj)
    refine ⟨j-1, by omega, ?_, ?_⟩
    · by_contra! h
      have h' : j ≤ j-1 := Nat.find_min' he h
      omega
    · rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)]
)

theorem Profile733.crossings {u : ℕ → ℝ} {x : ℝ}
    (down : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, u i < u (i+1) + ε)
    (both : ∀ ε : ℝ, 0 < ε → (∃ᶠ i in atTop, x-ε < u i) ∧ (∃ᶠ i in atTop, u i < x+ε)) :
    MapClusterPt x atTop u := (
  by
    rw [mapClusterPt_iff_frequently]
    intro V hV
    obtain ⟨ε, he, hsub⟩ := Metric.mem_nhds_iff.mp hV
    by_contra! h
    change ∀ᶠ i in atTop, u i ∉ V at h
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h.and (down ε he))
    obtain ⟨k, hk, h₁⟩ := frequently_atTop.mp (both ε he).1 N
    have step (i : ℕ) (hi : N ≤ i) (h' : x-ε < u i) : x+ε ≤ u i := by
      by_contra! hc
      apply (hN i hi).1
      apply hsub
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hh : ∀ i ≥ k, x+ε ≤ u i := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact step k hk h₁
      | succ i hi ih =>
        have := (hN i (by omega)).2
        exact step (i+1) (by omega) (by linarith)
    obtain ⟨m, hm, h₂⟩ := frequently_atTop.mp (both ε he).2 k
    exact h₂.not_ge (hh m hm)
)

theorem Profile733.power_samples {k : ℕ} (hk : 0 < k) :
    StrictMono (fun n : ℕ => n^k) ∧
      Tendsto (fun n : ℕ => (((n+1)^k : ℕ) : ℝ) / ((n^k : ℕ) : ℝ)) atTop (𝓝 1) := (
  by
    refine ⟨fun _ _ h => Nat.pow_lt_pow_left h hk.ne', ?_⟩
    have h : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
      have h' : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / n) atTop (𝓝 (1+0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at h'
      apply h'.congr'
      filter_upwards [eventually_gt_atTop 0] with n hn
      push_cast
      field_simp
    simpa only [one_pow, div_pow, Nat.cast_pow] using h.pow k
)

theorem Profile733.split_core {n : ℕ} {X : List ℕ} (hX : X ∈ allLinesSequences n) :
    core X + Multiset.replicate ((X : Multiset ℕ).count 2) 2 = (X : Multiset ℕ) := (
  by
    rw [core, ← Multiset.filter_eq']
    have h : Multiset.filter (fun a => a = 2) (X : Multiset ℕ) =
        Multiset.filter (fun a => ¬ 3 ≤ a) (X : Multiset ℕ) := by
      apply Multiset.filter_congr
      intro a ha
      have := LineCompatible.mem_bounds (use_subset_all n hX) ha
      omega
    rw [h, Multiset.filter_add_not]
)

theorem Profile733.core_iff {n : ℕ} {M : Multiset ℕ} :
    M ∈ cores n ↔ ∃ P : Finset Point, P.card = n ∧ Realizes P M := (
  by
    constructor
    · rintro ⟨X, ⟨P, hP, L, hL, rfl⟩, rfl⟩
      let R := L.filter fun j => 3 ≤ lineCount P j
      refine ⟨P, hP, R, ?_, ?_⟩
      · intro j
        simp only [R, Finset.mem_filter, hL]
        omega
      · rw [core, lineSizeSequence_toMultiset, lineSizeMultiset,
          Multiset.filter_map, ← Finset.filter_val]
        rfl
    · rintro ⟨P, hP, hp⟩
      let hf : {l : Line | 2 ≤ lineCount P l}.Finite := (use_all_rich_lines P 2 le_rfl).1
      have e : ∀ j : Line, j ∈ hf.toFinset ↔ 2 ≤ lineCount P j := fun j => hf.mem_toFinset
      exact ⟨_, ⟨P, hP, hf.toFinset, e, rfl⟩, use_recover hp e⟩
)

theorem Profile733.pair_total {n : ℕ} {X : List ℕ} (hX : X ∈ allLinesSequences n) :
    total (X : Multiset ℕ) = weight n := (
  by
    obtain ⟨P, rfl, L, hL, rfl⟩ := hX
    have he : total (lineSizeSequence P L : Multiset ℕ) =
        ∑ l ∈ L, weight (lineCount P l) := by
      rw [total, lineSizeSequence_toMultiset, lineSizeMultiset, Multiset.map_map]
      rfl
    rw [he]
    simp_rw [line_pairs P]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun a ha => pair_line hL a ha)]
    simp [Finset.offDiag_card, weight, Nat.mul_sub]
)

theorem Profile733.core_step {n : ℕ} {M : Multiset ℕ} (hM : M ∈ cores n) (k : ℕ) :
    (if 3 ≤ k then k ::ₘ M else M) ∈ cores (n+k) := (
  by
    obtain ⟨P, rfl, hp⟩ := core_iff.mp hM
    exact core_iff.mpr (use_extend hp k)
)

theorem Profile733.reconstruct {n : ℕ} {X : List ℕ} (hX : X ∈ allLinesSequences n) :
    (X : Multiset ℕ) =
      core X + Multiset.replicate ((weight n - total (core X)) / 2) 2 := (
  by
    have ht := pair_total hX
    rw [← split_core hX, total, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
      Multiset.sum_replicate, smul_eq_mul, show weight 2 = 2 from rfl, ← total] at ht
    rw [show (weight n - total (core X)) / 2 = (X : Multiset ℕ).count 2 by omega]
    exact (split_core hX).symm
)

theorem Profile733.nested : Monotone cores := (
  by
    apply monotone_nat_of_le_succ
    intro n M hm
    exact core_step hm 1
)

theorem Profile733.core_inj (n : ℕ) : Set.InjOn core (allLinesSequences n) := (
  by
    intro X hX Y hY e
    apply List.Perm.eq_of_pairwise' (LineCompatible.sorted (use_subset_all n hX))
      (LineCompatible.sorted (use_subset_all n hY))
    apply Multiset.coe_eq_coe.mp
    rw [reconstruct hX, reconstruct hY, e]
)

theorem Profile733.pad {n m : ℕ} (h : n ≤ m) {X : List ℕ} (hX : X ∈ allLinesSequences n) :
    ∃ Y ∈ allLinesSequences m, (Y : Multiset ℕ) =
      (X : Multiset ℕ) + Multiset.replicate ((weight m - weight n) / 2) 2 := (
  by
    obtain ⟨Y, hY, e⟩ := nested h (show core X ∈ cores n from ⟨X, hX, rfl⟩)
    have h₁ := pair_total hX
    have h₂ := pair_total hY
    rw [← split_core hX, total, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
      Multiset.sum_replicate, smul_eq_mul, show weight 2 = 2 from rfl] at h₁
    rw [← split_core hY, total, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
      Multiset.sum_replicate, smul_eq_mul, show weight 2 = 2 from rfl, e] at h₂
    have hw : weight n ≤ weight m := Nat.mul_le_mul h (Nat.sub_le_sub_right h _)
    have hc : (Y : Multiset ℕ).count 2 =
        (X : Multiset ℕ).count 2 + (weight m - weight n) / 2 := by omega
    refine ⟨Y, hY, ?_⟩
    rw [← split_core hY, ← split_core hX, e, hc, Multiset.replicate_add, add_assoc]
)

theorem Profile733.core_count (n : ℕ) : (cores n).Finite ∧ (cores n).ncard = f n := (
  by
    exact ⟨(use_finite_both n).1.image core, (core_inj n).ncard_image⟩
)

theorem Profile733.increasing : Monotone f := (
  by
    intro n m h
    rw [← (core_count n).2, ← (core_count m).2]
    exact Set.ncard_le_ncard (nested h) (core_count m).1
)

theorem Profile733.strict {n m : ℕ} (h : n < m) (hm : 3 ≤ m) : f n < f m := (
  by
    rw [← (core_count n).2, ← (core_count m).2]
    refine Set.ncard_lt_ncard ⟨nested h.le, fun hs => ?_⟩ (core_count m).1
    have he : ({m} : Multiset ℕ) ∈ cores m := by
      obtain ⟨X, hx, he⟩ := use_full_profile (M := {m}) (n := m) (by simpa using hm) (by simp)
      exact ⟨X, hx, he⟩
    obtain ⟨X, hx, e⟩ := hs he
    have h' : m ∈ core X := by rw [e]; simp
    exact h.not_ge (LineCompatible.mem_bounds (use_subset_all n hx) (Multiset.mem_filter.mp h').1).2
)

theorem Profile733.log_mono : Monotone (fun n : ℕ => Real.log (f n)) := (
  by
    intro n m h
    have h₁ : 1 ≤ f n := use_one_le n
    exact Real.log_le_log (by positivity) (by exact_mod_cast increasing h)
)

theorem Profile733.bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 ≤ rate n ∧ rate n ≤ C := (
  by
    obtain ⟨C, hC, hu⟩ := use_erdos_733
    refine ⟨C, hC, fun n => ?_⟩
    have hf := use_one_le n
    refine ⟨div_nonneg (Real.log_nonneg (by exact_mod_cast hf)) (Real.sqrt_nonneg _), ?_⟩
    rcases n.eq_zero_or_pos with rfl|hn
    · simpa [rate] using hC.le
    rw [rate, div_le_iff₀ (by positivity), Real.log_le_iff_le_exp (by positivity)]
    exact le_trans (by exact_mod_cast (use_finite_both n).2.2) (hu n).2
)

theorem Profile733.small (n : ℕ) : f n = 1 ↔ n ≤ 2 := (
  by
    constructor
    · intro h
      by_contra! hn
      have hh : 1 ≤ f 2 := use_one_le 2
      have hs := strict hn hn
      omega
    · intro hn
      have sub : cores n ⊆ {0} := by
        rintro _ ⟨X, hX, rfl⟩
        apply Set.mem_singleton_iff.mpr
        apply Multiset.eq_zero_of_forall_notMem
        intro k hk
        have ⟨h, h'⟩ := Multiset.mem_filter.mp hk
        have hb := (LineCompatible.mem_bounds (use_subset_all n hX) h).2
        omega
      refine le_antisymm ?_ (use_one_le n)
      change f n ≤ 1
      rw [← (core_count n).2]
      simpa using Set.ncard_le_ncard sub
)

theorem Profile733.distance_down {a n m b : ℕ} (ha : 0 < a) (han : a ≤ n)
    (hnm : n ≤ m) (hmb : m ≤ b) :
    rate n ≤ rate m * Real.sqrt ((b : ℝ) / a) := (
  by
    have hn := lt_of_lt_of_le ha han
    have hm := lt_of_lt_of_le hn hnm
    have hmn := log_mono hnm
    have hl : 0 ≤ Real.log (allLinesSequences m).ncard :=
      Real.log_nonneg (by exact_mod_cast use_one_le m)
    have hm' : 0 < Real.sqrt m := by positivity
    have ha' : 0 < Real.sqrt a := by positivity
    rw [Real.sqrt_div (by positivity)]
    calc
      rate n ≤ Real.log (allLinesSequences m).ncard / Real.sqrt n :=
        div_le_div_of_nonneg_right hmn (Real.sqrt_nonneg _)
      _ ≤ Real.log (allLinesSequences m).ncard / Real.sqrt a :=
        div_le_div_of_nonneg_left hl ha' (Real.sqrt_le_sqrt (by exact_mod_cast han))
      _ = rate m * (Real.sqrt m / Real.sqrt a) := by
        rw [rate]
        field_simp
      _ ≤ rate m * (Real.sqrt b / Real.sqrt a) := by
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (Real.sqrt_le_sqrt (by exact_mod_cast hmb)) ha'.le) (div_nonneg hl hm'.le)
)

theorem Profile733.drop_bound {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (hg : Tendsto (fun i => (s (i+1) : ℝ) / s i) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ n m : ℕ, s i ≤ n → n ≤ m → m ≤ s (i+1) →
      rate n < rate m + ε := (
  by
    obtain ⟨C,hC,hb⟩ := bound
    have he : Tendsto (fun i => Real.sqrt ((s (i+1) : ℝ) / s i)) atTop (𝓝 1) := by
      simpa using hg.sqrt
    filter_upwards [hs.eventually (eventually_gt_atTop 0),
      he.eventually (gt_mem_nhds (show 1 < 1 + ε / C by exact lt_add_of_pos_right _ (by positivity)))]
        with i hi h n m hn hnm hm
    have h' := distance_down hi hn hnm hm
    have h₀ := mul_le_mul_of_nonneg_right (hb m).2 (div_nonneg hε.le hC.le)
    rw [mul_div_cancel₀ _ hC.ne'] at h₀
    by_cases hp : rate m = 0
    · rw [hp, zero_mul] at h'
      linarith
    have h'' := mul_lt_mul_of_pos_left h (lt_of_le_of_ne (hb m).1 (Ne.symm hp))
    linarith
)

theorem Profile733.transfer_limit {s : ℕ → ℕ} (hs : StrictMono s)
    (hg : Tendsto (fun i => (s (i+1) : ℝ) / s i) atTop (𝓝 1)) (c : ℝ) :
    Tendsto rate atTop (𝓝 c) ↔ Tendsto (rate ∘ s) atTop (𝓝 c) := (
  by
    refine ⟨fun h => h.comp hs.tendsto_atTop, fun h => Metric.tendsto_nhds.mpr ?_⟩
    intro ε he
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((drop_bound hs.tendsto_atTop hg (half_pos he)).and
        (Metric.tendsto_nhds.mp h (ε/2) (half_pos he)))
    filter_upwards [eventually_ge_atTop (s N)] with n hn
    obtain ⟨i, hi, hl, hu⟩ := bracket hs hn
    obtain ⟨hd, h₁⟩ := hN i hi
    have h₂ := (hN (i+1) (by omega)).2
    have h₃ := hd (s i) n le_rfl hl hu.le
    have h₄ := hd n (s (i+1)) hl hu.le le_rfl
    simp only [Function.comp_apply, Real.dist_eq, abs_lt] at h₁ h₂ ⊢
    constructor <;> linarith
)

theorem Profile733.recurrent {s : ℕ → ℕ} (hs : StrictMono s)
    (hg : Tendsto (fun i => (s (i+1) : ℝ) / s i) atTop (𝓝 1))
    {x : ℝ} (hx : x ∈ Set.Icc (liminf rate atTop) (limsup rate atTop)) {ε : ℝ} (he : 0 < ε) :
    (∃ᶠ i : ℕ in atTop, x - ε < rate (s i)) ∧ (∃ᶠ i : ℕ in atTop, rate (s i) < x + ε) := (
  by
    obtain ⟨C, _, hC⟩ := bound
    have hu : IsBoundedUnder (· ≤ ·) atTop rate := isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun n => (hC n).2)
    have hl : IsBoundedUnder (· ≥ ·) atTop rate := isBoundedUnder_of_eventually_ge
      (Eventually.of_forall fun n => (hC n).1)
    have h₁ := frequently_lt_of_lt_limsup hl.isCoboundedUnder_le
      (show x - ε/2 < limsup rate atTop from lt_of_lt_of_le (by linarith) hx.2)
    have h₂ := frequently_lt_of_liminf_lt hu.isCoboundedUnder_ge
      (show liminf rate atTop < x + ε/2 from lt_of_le_of_lt hx.1 (by linarith))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (drop_bound hs.tendsto_atTop hg (half_pos he))
    constructor <;> rw [frequently_atTop] <;> intro K
    · obtain ⟨n, hn, h⟩ := frequently_atTop.mp h₁ (s (max K N))
      obtain ⟨i, hi, ha, hb⟩ := bracket hs hn
      have h' := hN i (by omega) n (s (i+1)) ha hb.le le_rfl
      exact ⟨i+1, by omega, by linarith⟩
    · obtain ⟨n, hn, h⟩ := frequently_atTop.mp h₂ (s (max K N))
      obtain ⟨i, hi, ha, hb⟩ := bracket hs hn
      have h' := hN i (by omega) (s i) n le_rfl ha hb.le
      exact ⟨i, by omega, by linarith⟩
)

theorem Profile733.power_limit {k : ℕ} (hk : 0 < k) (c : ℝ) :
    Tendsto rate atTop (𝓝 c) ↔ Tendsto (fun i : ℕ => rate (i^k)) atTop (𝓝 c) := (
  by
    exact transfer_limit (power_samples hk).1 (power_samples hk).2 c
)

theorem Profile733.sample_interval {s : ℕ → ℕ} (hs : StrictMono s)
    (hg : Tendsto (fun i => (s (i+1) : ℝ) / s i) atTop (𝓝 1)) (x : ℝ) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun i => rate (s (φ i))) atTop (𝓝 x)) ↔
      x ∈ Set.Icc (liminf rate atTop) (limsup rate atTop) := (
  by
    constructor
    · rintro ⟨φ, hφ, h⟩
      obtain ⟨C, _, hC⟩ := bound
      have hx : MapClusterPt x atTop rate :=
        MapClusterPt.of_comp (hs.comp hφ).tendsto_atTop h.mapClusterPt
      exact ⟨hx.liminf_le (isBoundedUnder_of_eventually_ge
        (Eventually.of_forall fun i => (hC i).1)), hx.le_limsup
        (isBoundedUnder_of_eventually_le (Eventually.of_forall fun i => (hC i).2))⟩
    · intro hx
      have hc : MapClusterPt x atTop (rate ∘ s) := by
        apply crossings _ (fun _ he => recurrent hs hg hx he)
        intro ε he
        filter_upwards [drop_bound hs.tendsto_atTop hg he] with i hi
        exact hi _ _ le_rfl (hs.monotone (Nat.le_succ i)) le_rfl
      exact hc.tendsto_subseq
)

theorem Profile733.power_interval {k : ℕ} (hk : 0 < k) (x : ℝ) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun i => rate ((φ i)^k)) atTop (𝓝 x)) ↔
      x ∈ Set.Icc (liminf rate atTop) (limsup rate atTop) := (
  by
    exact sample_interval (power_samples hk).1 (power_samples hk).2 x
)

theorem Profile733.closed_interval :
    ∃ a b : ℝ, Real.sqrt 2 * Real.log 4 ≤ a ∧ a ≤ b ∧
      ∀ s : ℕ → ℕ, StrictMono s → Tendsto (fun i => (s (i+1) : ℝ) / s i) atTop (𝓝 1) →
        ∀ x : ℝ, (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun i => rate (s (φ i))) atTop (𝓝 x)) ↔
          x ∈ Set.Icc a b := (
  by
    obtain ⟨_, _, h, h', _⟩ := use_envelope
    exact ⟨_, _, h, h', fun _ hs hg x => sample_interval hs hg x⟩
)

theorem Profile733.limit_interval (x : ℝ) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (rate ∘ φ) atTop (𝓝 x)) ↔
      x ∈ Set.Icc (liminf rate atTop) (limsup rate atTop) := (
  by
    simpa only [pow_one, Function.comp_def] using power_interval (k := 1) (by decide) x
)
