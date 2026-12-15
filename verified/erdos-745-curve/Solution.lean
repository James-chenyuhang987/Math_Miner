import Reuse

open Filter MeasureTheory Set Erdos745 Fixed745 Rank745 Sequence745 Weak745 Link745 Curve745
open scoped Topology Classical ENNReal

theorem Curve745.round_exact {n m : ℕ} (hn : 0 < n) :
    count n (layerParam n m) = m := (
  by
    rw [count,layerParam,div_mul_cancel₀ _ (criticalScale_pos hn).ne',
      show ((n:ℝ)+(2*(m:ℝ)-n))/2=(m:ℝ) by ring,Nat.floor_natCast]
)

theorem Curve745.continuous_of_moving {Y : Type*} [PseudoMetricSpace Y]
    (F : ℕ → ℝ → Y) (g : ℝ → Y)
    (h : ∀ (s : ℕ → ℕ), Tendsto s atTop atTop → ∀ (x : ℕ → ℝ) (t : ℝ),
      Tendsto x atTop (𝓝 t) → Tendsto (fun i ↦ F (s i) (x i)) atTop (𝓝 (g t))) :
    Continuous g := (
  by
    rw [continuous_iff_seqContinuous]
    intro x t hx
    let e := fun n : ℕ ↦ 1 / ((n:ℝ)+1)
    have he : Tendsto e atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hl (i : ℕ) : ∃ n : ℕ, i ≤ n ∧ dist (F n (x i)) (g (x i)) ≤ e i := by
      have hp : 0 < e i := by unfold e; positivity
      have ht := h id tendsto_id (fun _ ↦ x i) _ tendsto_const_nhds
      exact ((eventually_ge_atTop i).and
        ((Metric.tendsto_nhds.mp ht _ hp).mono fun _ hn ↦ hn.le)).exists
    choose s hs hdist using hl
    have hs' := tendsto_atTop_mono hs tendsto_id
    apply (h s hs' x t hx).congr_dist
    exact squeeze_zero (fun _ ↦ dist_nonneg) hdist he
)

theorem Curve745.uniform_of_moving {Y : Type*} [PseudoMetricSpace Y]
    (F : ℕ → ℝ → Y) (g : ℝ → Y) (hg : Continuous g)
    (h : ∀ (s : ℕ → ℕ), Tendsto s atTop atTop → ∀ (x : ℕ → ℝ) (t : ℝ),
      Tendsto x atTop (𝓝 t) → Tendsto (fun i ↦ F (s i) (x i)) atTop (𝓝 (g t))) :
    ∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn F g atTop K := (
  by
    rw [← tendstoLocallyUniformly_iff_forall_isCompact,tendstoLocallyUniformly_iff_forall_tendsto]
    intro t
    apply tendsto_iff_seq_tendsto.mpr
    intro z hz
    have hm := h _ hz.fst _ _ hz.snd
    exact (((hg.tendsto t).comp hz.snd).prodMk_nhds hm).mono_right (nhds_le_uniformity _)
)

theorem Curve745.inside_independent (n : ℕ) (t : ℝ) :
    admissible |t| n (1+t/rootScale n) := (
  by
    change |1+t/rootScale n - 1| ≤ |t|/rootScale n
    rw [add_sub_cancel_left,abs_div,abs_of_nonneg (show 0 ≤ rootScale n by unfold rootScale; positivity)]
)

theorem Curve745.index_param {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ} (hn : 0 < n) (t : ℝ) :
    atParam p n t (independent p n t) := (
  by
    exact Or.inl ⟨1+t/rootScale n,by rw [edgeParam,add_sub_cancel_left,div_mul_cancel₀ _ (use_rs_pos hn).ne'],rfl⟩
)

theorem Curve745.window_close {n : ℕ} (hn : 0 < n) {A x : ℝ} (hx : |x| ≤ A) {l : ℝ}
    (he : x = edgeParam n l) : admissible A n l := (
  by
    rw [he,edgeParam,abs_mul,abs_of_pos (use_rs_pos hn)] at hx
    exact (le_div_iff₀ (use_rs_pos hn)).mpr hx
)

theorem Curve745.window_count {n m : ℕ} (hn : 0 < n) {A x : ℝ} (hx : |x| ≤ A)
    (he : x = layerParam n m) : band A n m := (
  by
    rw [he,layerParam,abs_div,abs_of_pos (criticalScale_pos hn),div_le_iff₀ (criticalScale_pos hn)] at hx
    unfold band
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2,abs_nonneg (2*(m:ℝ)-n)]
)

theorem Curve745.coords_inj {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    Function.Injective (coords (p := p)) := (
  by
    haveI := use_separable hp
    have he : MeasurableEmbedding (fun x : Seq p ↦ fun i ↦ x i) :=
      use_sequence_map.measurableEmbedding fun _ _ h ↦ Subtype.ext h
    exact fun _ _ h ↦ ProbabilityMeasure.toMeasure_injective (he.map_injective h)
)

theorem Curve745.scale_product (n : ℕ) : rootScale n * criticalScale n = n := (
  by
    rw [← use_rs_sq,← use_rs_cube]; ring
)

theorem Curve745.level_gap {n m k : ℕ} (hn : 6 ≤ n) (hm : m ≤ n) (hk : k ≤ n)
    (J : Finset ℕ) (f : (J → ℝ) → ℝ) {L : NNReal} (hf : LipschitzWith L f) :
    |level J f n m - level J f n k| ≤ 10*(L:ℝ)*|layerParam n m - layerParam n k| := (
  by
    have hs := criticalScale_pos (n := n) (by omega)
    have he : layerParam n m - layerParam n k = 2*((m:ℝ)-k)/criticalScale n := by
      rw [layerParam,layerParam,← sub_div]
      ring
    rw [level,level,use_fixed_integral,use_fixed_integral,he,abs_div,abs_mul,abs_of_pos hs,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (use_layer_change hn hm hk J f hf).trans (by apply le_of_eq; ring)
)

theorem Curve745.extension_unique {ν : ℚ → Law 2} {t : ℝ} {a b : Law 2}
    (ha : extendsGrid ν t a) (hb : extendsGrid ν t b) : a = b := (
  by
    apply use_match_by_tests
    rintro J f hbd ⟨L,hf⟩
    obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast (𝕜 := ℝ) t)
    have he := ((tendsto_const_nhds (x := t)).sub ht).abs.const_mul (20 * (L:ℝ))
    rw [sub_self,abs_zero,mul_zero] at he
    have hz : |test J f a - test J f b| ≤ 0 := by
      apply ge_of_tendsto he
      refine Eventually.of_forall fun i ↦ ?_
      obtain ⟨q,hq⟩ := hx i
      have hu : (q:ℝ) = x i := hq
      rw [← hu]
      have h := abs_sub_le (test J f a) (test J f (ν q)) (test J f b)
      rw [abs_sub_comm (test J f (ν q))] at h
      nlinarith [ha q J f hbd hf,hb q J f hbd hf]
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hz)
)

theorem Curve745.rational_subsequence (s : ℕ → ℕ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ ν : ℚ → Law 2, grid (s ∘ ψ) ν := (
  by
    let C := fun q : ℚ ↦ closure {μ : Law 2 | (μ : Measure (Seq 2)) ∈ family 2 |(q:ℝ)|}
    let Y := fun i : ℕ ↦ fun q : ℚ ↦ independent 2 (s i) (q:ℝ)
    haveI := use_separable (p := 2) (by norm_num)
    have hc : IsCompact (univ.pi C) :=
      isCompact_univ_pi fun q ↦ use_law_compact (by norm_num) _ (abs_nonneg (q:ℝ))
    have h (i : ℕ) : Y i ∈ univ.pi C := by
      intro q _
      exact subset_closure (show (Y i q : Measure (Seq 2)) ∈ family 2 |(q:ℝ)| from
        ⟨s i,_,inside_independent (s i) q,rfl⟩)
    obtain ⟨ν,_,ψ,hψ,ht⟩ := hc.tendsto_subseq h
    exact ⟨ψ,hψ,ν,tendsto_pi_nhds.mp ht⟩
)

theorem Curve745.grid_iff_prefix (φ : ℕ → ℕ) :
    (∃ ν : ℚ → Law 2, grid φ ν) ↔ rationalPrefixes φ := (
  by
    constructor
    · rintro ⟨ν,hν⟩ q k
      exact ⟨_,use_prefix_limit (hν q) k⟩
    intro h
    have he (q : ℚ) : ∃ ρ, Tendsto (fun i ↦ independent 2 (φ i) (q:ℝ)) atTop (𝓝 ρ) := by
      have hw : ∀ᶠ i in atTop, eligible 2 |(q:ℝ)| (φ i) (independent 2 (φ i) (q:ℝ)) :=
        Eventually.of_forall fun _ ↦ Or.inl ⟨_,inside_independent _ _,rfl⟩
      exact (use_exists_limit (by norm_num) _ (abs_nonneg _) φ _ hw (h q)).exists
    choose ν hν using he
    exact ⟨ν,hν⟩
)

theorem Curve745.eligible_at {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ} (hn : 0 < n)
    {A x : ℝ} (hx : |x| ≤ A) {μ : Law p} (h : atParam p n x μ) : eligible p A n μ := (
  by
    rcases h with ⟨l,hl,hμ⟩|⟨m,hc,hm,hμ⟩
    · exact Or.inl ⟨l,window_close hn hx hl,hμ⟩
    exact Or.inr ⟨m,hc,window_count hn hx hm,hμ⟩
)

theorem Curve745.round_interval {n : ℕ} {x : ℝ} (hx : |x| ≤ rootScale n) :
    (count n x:ℝ) ≤ ((n:ℝ)+x*criticalScale n)/2 ∧
      ((n:ℝ)+x*criticalScale n)/2 < (count n x:ℝ)+1 ∧ count n x ≤ n := (
  by
    have hs := criticalScale_nonneg n
    have hy := mul_le_mul_of_nonneg_right (abs_le.mp hx).1 hs
    have hz := mul_le_mul_of_nonneg_right (abs_le.mp hx).2 hs
    rw [neg_mul,scale_product] at hy
    rw [scale_product] at hz
    have hc : 0 ≤ ((n:ℝ)+x*criticalScale n)/2 := by linarith
    have hm : (count n x:ℝ) ≤ ((n:ℝ)+x*criticalScale n)/2 := Nat.floor_le hc
    exact ⟨hm,Nat.lt_floor_add_one _,by exact_mod_cast (show (count n x:ℝ) ≤ n by linarith)⟩
)

theorem Curve745.round_valid {n : ℕ} (hn : 6 ≤ n) {x : ℝ} (hx : |x| ≤ rootScale n) :
    count n x ≤ n ∧ count n x ≤ n.choose 2 := (
  by
    have hm := (round_interval hx).2.2
    have ht := (use_remaining_edges hn hm).1
    rw [Erdos746.card_edge,Erdos746.edgeCount] at ht
    exact ⟨hm,ht.le⟩
)

theorem Curve745.round_error {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : |x| ≤ rootScale n) :
    |layerParam n (count n x) - x| ≤ 2 / criticalScale n := (
  by
    obtain ⟨ha,hb,_⟩ := round_interval hx
    have hs := criticalScale_pos hn
    rw [layerParam,div_sub' hs.ne',abs_div,abs_of_pos hs,div_le_div_iff_of_pos_right hs,abs_le]
    constructor <;> nlinarith
)

theorem Curve745.round_mean {n : ℕ} (hn : 2 ≤ n) {x l : ℝ}
    (hx : |x| ≤ rootScale n) (hl : x = edgeParam n l) :
    |avg l n - count n x| ≤ 2 := (
  by
    have h0 := use_rs_pos (n := n) (by omega)
    have hs : x * criticalScale n = (l-1) * (n:ℝ) := by
      rw [hl,edgeParam,mul_assoc,scale_product]
    have hv := hx
    rw [hl,edgeParam,abs_mul,abs_of_pos h0] at hv
    have hb : |l-1| ≤ 1 := le_of_mul_le_mul_right (by simpa using hv) h0
    obtain ⟨ha,hc,_⟩ := round_interval hx
    rw [hs] at ha hc
    have h1 : 0 ≤ l := by linarith [(abs_le.mp hb).1]
    have h2 : l ≤ 2 := by linarith [(abs_le.mp hb).2]
    rw [use_near_avg hn h1 h2,abs_le]
    constructor <;> nlinarith
)

theorem Curve745.moving_window {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    {x : ℕ → ℝ} {t : ℝ} (hx : Tendsto x atTop (𝓝 t)) :
    ∀ᶠ i in atTop, |x i| ≤ |t|+1 ∧ |x i| ≤ rootScale (s i) := (
  by
    filter_upwards [hx.abs.eventually (gt_mem_nhds (show |t| < |t|+1 by linarith)),
      (use_rs_tendsto.comp hs).eventually_ge_atTop (|t|+1)] with i hi hr
    exact ⟨le_of_lt hi,(le_of_lt hi).trans hr⟩
)

theorem Curve745.test_round {n : ℕ} (hn : 6 ≤ n) {x : ℝ} (hx : |x| ≤ rootScale n)
    (hxs : 2*|x| ≤ rootScale n) {μ : Law 2} (h : atParam 2 n x μ)
    (J : Finset ℕ) (f : (J → ℝ) → ℝ) {L : NNReal} (hf : LipschitzWith L f)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ t, |f t| ≤ M) :
    |test J f μ - level J f n (count n x)| ≤
      (Real.sqrt n + 2) * ((20 * (L:ℝ) + 8 * M) / criticalScale n) := (
  by
    have hn' : 0 < n := by omega
    rcases h with ⟨l,hl,hμ⟩|⟨m,_,hm,hμ⟩
    · have h0 := use_rs_pos hn'
      have hv := hx
      rw [hl,edgeParam,abs_mul,abs_of_pos h0] at hv
      have ht : |l-1| ≤ 1 := le_of_mul_le_mul_right (by simpa using hv) h0
      have h1 : 0 ≤ l := by linarith [(abs_le.mp ht).1]
      have h2 : l ≤ 2 := by linarith [(abs_le.mp ht).2]
      have hc : 4 * count n x ≤ 3 * n := by
        have hm := mul_le_mul_of_nonneg_right hxs (criticalScale_nonneg n)
        rw [scale_product] at hm
        have he := mul_le_mul_of_nonneg_right (le_abs_self x) (criticalScale_nonneg n)
        have hr : (4:ℝ) * count n x ≤ 3 * n := by nlinarith [(round_interval hx).1]
        exact_mod_cast hr
      rw [test,hμ]
      refine (use_integral_bound hn h1 h2 hc J f hf hM hb).trans ?_
      have hs := criticalScale_nonneg n
      exact mul_le_mul_of_nonneg_right (add_le_add_right (round_mean (by omega) hx hl) _) (by positivity)
    rw [test,hμ,hm,round_exact hn',level,sub_self,abs_zero]
    have hs := criticalScale_nonneg n
    positivity
)

theorem Curve745.round_limit {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    {x : ℕ → ℝ} {t : ℝ} (hx : Tendsto x atTop (𝓝 t)) :
    Tendsto (fun i ↦ layerParam (s i) (count (s i) (x i))) atTop (𝓝 t) := (
  by
    have he : Tendsto (fun i ↦ layerParam (s i) (count (s i) (x i)) - x i) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        ((tendsto_const_nhds (x := (2:ℝ))).div_atTop (criticalScale_tendsto.comp hs))
      filter_upwards [moving_window hs hx,hs.eventually_ge_atTop 1] with i hi hn
      rw [Real.norm_eq_abs]
      exact round_error hn hi.2
    have h := he.add hx
    rw [zero_add] at h
    exact h.congr' (Eventually.of_forall fun i ↦ sub_add_cancel _ _)
)

theorem Curve745.test_error {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    {x : ℕ → ℝ} {t : ℝ} (hx : Tendsto x atTop (𝓝 t)) {μ : ℕ → Law 2}
    (h : ∀ᶠ i in atTop, atParam 2 (s i) (x i) (μ i))
    (J : Finset ℕ) (f : (J → ℝ) → ℝ) (hb : ∃ C : ℝ, ∀ u v, dist (f u) (f v) ≤ C)
    {L : NNReal} (hf : LipschitzWith L f) :
    Tendsto (fun i ↦ test J f (μ i) - level J f (s i) (count (s i) (x i))) atTop (𝓝 0) := (
  by
    obtain ⟨C,hC⟩ := hb
    let M := C + |f 0|
    have hM : 0 ≤ M := add_nonneg (dist_nonneg.trans (hC 0 0)) (abs_nonneg _)
    have hb' (y : J → ℝ) : |f y| ≤ M := by
      have hh := hC y 0
      rw [Real.dist_eq] at hh
      dsimp [M]
      linarith [abs_sub_abs_le_abs_sub (f y) (f 0)]
    have he := ((use_root_error.comp hs).add
      ((tendsto_const_nhds (x := (2:ℝ))).div_atTop (criticalScale_tendsto.comp hs))).mul_const
        (20 * (L:ℝ) + 8 * M)
    rw [zero_add,zero_mul] at he
    refine squeeze_zero_norm' ?_ he
    filter_upwards [moving_window hs hx,hs.eventually_ge_atTop 6,h,
      (use_rs_tendsto.comp hs).eventually_ge_atTop (2*(|t|+1))] with i hi hi' hh hr
    rw [Real.norm_eq_abs]
    have hc : 2 * |x i| ≤ rootScale (s i) := (mul_le_mul_of_nonneg_left hi.1 (by norm_num : (0:ℝ) ≤ 2)).trans hr
    exact (test_round hi' hi.2 hc hh J f hf hM hb').trans (by simp only [Function.comp_apply]; apply le_of_eq; ring)
)

theorem Curve745.extract {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 3/2 < p.toReal)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    {x : ℕ → ℝ} {t : ℝ} (hx : Tendsto x atTop (𝓝 t)) {μ : ℕ → Law p}
    (h : ∀ᶠ i in atTop, atParam p (s i) (x i) (μ i)) :
    ∃ ρ : Law p, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (μ ∘ ψ) atTop (𝓝 ρ) := (
  by
    apply use_subsequence hp (|t|+1) (by positivity) s μ
    filter_upwards [moving_window hs hx,hs.eventually_ge_atTop 1,h] with i hi hn hh
    exact eligible_at hn hi.1 hh
)

theorem Curve745.line_independent {p : ℝ≥0∞} [Fact (1 ≤ p)] {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {ρ : ℝ → Law p} (hρ : line p φ ρ)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) {x : ℕ → ℝ} {t : ℝ} (hx : Tendsto x atTop (𝓝 t)) :
    Tendsto (fun i ↦ independent p (φ (s i)) (x i)) atTop (𝓝 (ρ t)) := (
  by
    exact hρ s hs x t hx _ (((hφ.comp hs).eventually_ge_atTop 1).mono fun _ hn ↦ index_param hn _)
)

theorem Curve745.line_specified {p : ℝ≥0∞} [Fact (1 ≤ p)] {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {ρ : ℝ → Law p} (hρ : line p φ ρ)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) {x : ℕ → ℝ} {t : ℝ} (hx : Tendsto x atTop (𝓝 t)) :
    Tendsto (fun i ↦ specified p (φ (s i)) (x i)) atTop (𝓝 (ρ t)) := (
  by
    have hn := hφ.comp hs
    apply hρ s hs _ t (round_limit hn hx)
    filter_upwards [moving_window hn hx,hn.eventually_ge_atTop 6] with i hi hn'
    have hc := (round_valid hn' hi.2).2
    simp only [Function.comp_apply] at hc
    exact Or.inr ⟨_,hc,rfl,by simp only [specified,dif_pos hc]; rfl⟩
)

theorem Curve745.mirror {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ} (hn : 0 < n)
    {x A : ℝ} (hx : |x| ≤ A) {μ : Law p} (h : atParam p n x μ) :
    ∃ ν : Law 2, atParam 2 n x ν ∧ paired 2 p A n ν μ := (
  by
    rcases h with ⟨l,hl,hμ⟩|⟨m,hc,hm,hμ⟩
    · exact ⟨⟨pathLaw 2 l n,use_law_prob _ _ _⟩,Or.inl ⟨l,hl,rfl⟩,
        Or.inl ⟨l,window_close hn hx hl,rfl,hμ⟩⟩
    exact ⟨⟨fixedLaw 2 n m,use_layer_prob 2 hc⟩,Or.inr ⟨m,hc,hm,rfl⟩,
      Or.inr ⟨m,hc,window_count hn hx hm,rfl,hμ⟩⟩
)

theorem Curve745.level_limit {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    {x : ℕ → ℝ} {t : ℝ} (hx : Tendsto x atTop (𝓝 t)) {μ : ℕ → Law 2}
    (h : ∀ᶠ i in atTop, atParam 2 (s i) (x i) (μ i))
    {ρ : Law 2} (hρ : Tendsto μ atTop (𝓝 ρ))
    (J : Finset ℕ) (f : (J → ℝ) → ℝ) (hb : ∃ C : ℝ, ∀ u v, dist (f u) (f v) ≤ C)
    {L : NNReal} (hf : LipschitzWith L f) :
    Tendsto (fun i ↦ level J f (s i) (count (s i) (x i))) atTop (𝓝 (test J f ρ)) := (
  by
    have ht := (use_test_limit hρ J f hb ⟨L,hf⟩).sub (test_error hs hx h J f hb hf)
    rw [sub_zero] at ht
    exact ht.congr' (Eventually.of_forall fun _ ↦ sub_sub_cancel _ _)
)

theorem Curve745.line_continuous {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {ρ : ℝ → Law p} (hρ : line p φ ρ) :
    Continuous ρ := (
  by
    haveI := use_separable hp
    let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := Seq p)
    rw [e.isInducing.continuous_iff]
    refine continuous_of_moving (fun n t ↦ e (independent p (φ n) t)) (e ∘ ρ) ?_
    intro s hs x t hx
    exact (e.continuous.tendsto _).comp (line_independent hφ hρ hs hx)
)

theorem Curve745.lift_limit {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {ρ : ℝ → Law 2} (hρ : line 2 φ ρ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 3/2 < p.toReal)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    {x : ℕ → ℝ} {t : ℝ} (hx : Tendsto x atTop (𝓝 t)) {μ : ℕ → Law p}
    (h : ∀ᶠ i in atTop, atParam p (φ (s i)) (x i) (μ i)) :
    ∃ a : Law p, Tendsto μ atTop (𝓝 a) ∧ coords (ρ t) = coords a := (
  by
    let P := fun i ν ↦ atParam 2 (φ (s i)) (x i) ν ∧ paired 2 p (|t|+1) (φ (s i)) ν (μ i)
    let ν := fun i ↦ if hv : ∃ a, P i a then Classical.choose hv else independent 2 0 0
    have he : ∀ᶠ i in atTop, P i (ν i) := by
      filter_upwards [moving_window (hφ.comp hs) hx,(hφ.comp hs).eventually_ge_atTop 1,h] with i hi hn hh
      have ha : ∃ a, P i a := mirror hn hi.1 hh
      simp only [ν,dif_pos ha]
      exact Classical.choose_spec ha
    have ht := hρ s hs _ _ hx _ (he.mono fun _ hn ↦ hn.1)
    exact use_transfer hp (by positivity) (s := φ ∘ s) (he.mono fun _ hn ↦ hn.2) ht
)

theorem Curve745.limit_lipschitz {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    {x y : ℕ → ℝ} {t u : ℝ} (hx : Tendsto x atTop (𝓝 t)) (hy : Tendsto y atTop (𝓝 u))
    {μ ν : ℕ → Law 2} (hμ : ∀ᶠ i in atTop, atParam 2 (s i) (x i) (μ i))
    (hν : ∀ᶠ i in atTop, atParam 2 (s i) (y i) (ν i))
    {a b : Law 2} (ha : Tendsto μ atTop (𝓝 a)) (hb : Tendsto ν atTop (𝓝 b))
    (J : Finset ℕ) (f : (J → ℝ) → ℝ) (hbd : ∃ C : ℝ, ∀ z w, dist (f z) (f w) ≤ C)
    {L : NNReal} (hf : LipschitzWith L f) :
    |test J f a - test J f b| ≤ 10*(L:ℝ)*|t-u| := (
  by
    have h1 := level_limit hs hx hμ ha J f hbd hf
    have h2 := level_limit hs hy hν hb J f hbd hf
    have he := ((round_limit hs hx).sub (round_limit hs hy)).abs.const_mul (10*(L:ℝ))
    refine le_of_tendsto_of_tendsto (h1.sub h2).abs he ?_
    filter_upwards [moving_window hs hx,moving_window hs hy,hs.eventually_ge_atTop 6] with i h1 h2 hn
    exact level_gap hn (round_interval h1.2).2.2 (round_interval h2.2).2.2 J f hf
)

theorem Curve745.compact_both_models {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {ρ : ℝ → Law p} (hρ : line p φ ρ)
    (K : Set ℝ) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ K,
      levyProkhorovDist (ρ t : Measure (Seq p)) (pathLaw p (1+t/rootScale (φ n)) (φ n)) < ε ∧
      levyProkhorovDist (ρ t : Measure (Seq p)) (fixedLaw p (φ n) (count (φ n) t)) < ε := (
  by
    haveI := use_separable hp
    let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := Seq p)
    have hc := e.continuous.comp (line_continuous hp hφ hρ)
    have h1 := uniform_of_moving (fun n t ↦ e (independent p (φ n) t)) (e ∘ ρ) hc
      (fun _ hs _ _ hx ↦ (e.continuous.tendsto _).comp (line_independent hφ hρ hs hx)) K hK
    have h2 := uniform_of_moving (fun n t ↦ e (specified p (φ n) t)) (e ∘ ρ) hc
      (fun _ hs _ _ hx ↦ (e.continuous.tendsto _).comp (line_specified hφ hρ hs hx)) K hK
    obtain ⟨B,hB⟩ := (hK.image continuous_abs).bddAbove
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h1 ε hε,Metric.tendstoUniformlyOn_iff.mp h2 ε hε,
      (use_rs_tendsto.comp hφ).eventually_ge_atTop B,hφ.eventually_ge_atTop 6] with n hn hm hr hn'
    intro t ht
    have hu : |t| ≤ rootScale (φ n) := (hB (Set.mem_image_of_mem _ ht)).trans hr
    have hv := (round_valid hn' hu).2
    have hl := hm t ht
    simp only [specified,dif_pos hv] at hl
    exact ⟨hn t ht,hl⟩
)

theorem Curve745.line_transfer {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {ρ : ℝ → Law 2} (hρ : line 2 φ ρ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 3/2 < p.toReal) :
    ∃ a : ℝ → Law p, line p φ a ∧ ∀ t, coords (ρ t) = coords (a t) := (
  by
    have hex (t : ℝ) : ∃ a : Law p, coords (ρ t) = coords a := by
      have hi : ∀ᶠ i in atTop, atParam p (φ (id i)) t (independent p (φ i) t) :=
        (hφ.eventually_ge_atTop 1).mono fun _ hn ↦ index_param hn t
      obtain ⟨a,_,he⟩ := lift_limit hφ hρ hp tendsto_id tendsto_const_nhds hi
      exact ⟨a,he⟩
    choose a ha using hex
    refine ⟨a,?_,ha⟩
    intro s hs x t hx μ hμ
    obtain ⟨b,hb,he⟩ := lift_limit hφ hρ hp hs hx hμ
    have hf : p ≠ ⊤ := by intro h; rw [h,ENNReal.toReal_top] at hp; linarith
    have heq : b = a t := coords_inj hf (he.symm.trans (ha t))
    exact heq ▸ hb
)

theorem Curve745.tends_extends {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {ν : ℚ → Law 2} (hν : grid φ ν) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    {x : ℕ → ℝ} {t : ℝ} (hx : Tendsto x atTop (𝓝 t))
    {μ : ℕ → Law 2} (h : ∀ᶠ i in atTop, atParam 2 (φ (s i)) (x i) (μ i))
    {ρ : Law 2} (hρ : Tendsto μ atTop (𝓝 ρ)) : extendsGrid ν t ρ := (
  by
    intro q J f hb L hf
    have hs' := hφ.comp hs
    have hq : ∀ᶠ i in atTop, atParam 2 ((φ ∘ s) i) (q:ℝ) (independent 2 (φ (s i)) (q:ℝ)) :=
      (hs'.eventually_ge_atTop 1).mono fun _ hi ↦ index_param hi _
    exact limit_lipschitz hs' hx tendsto_const_nhds h hq hρ ((hν q).comp hs) J f hb hf
)

theorem Curve745.line_lipschitz {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {ρ : ℝ → Law 2} (hρ : line 2 φ ρ) (t u : ℝ)
    (J : Finset ℕ) (f : (J → ℝ) → ℝ) (hbd : ∃ C : ℝ, ∀ z w, dist (f z) (f w) ≤ C)
    {L : NNReal} (hf : LipschitzWith L f) :
    |test J f (ρ t) - test J f (ρ u)| ≤ 10 * (L:ℝ) * |t-u| := (
  by
    have hm (x : ℝ) : ∀ᶠ i in atTop, atParam 2 (φ i) x (independent 2 (φ i) x) :=
      (hφ.eventually_ge_atTop 1).mono fun _ hn ↦ index_param hn x
    exact limit_lipschitz hφ tendsto_const_nhds tendsto_const_nhds (hm t) (hm u)
      (hρ id tendsto_id _ _ tendsto_const_nhds _ (hm t))
      (hρ id tendsto_id _ _ tendsto_const_nhds _ (hm u)) J f hbd hf
)

theorem Curve745.upgrade {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {ν : ℝ → Law 2} (hν : line 2 φ ν) : allLines φ := (
  by
    refine ⟨ν,hν,?_⟩
    intro p inst hp
    obtain ⟨ρ,hρ,he⟩ := line_transfer hφ hν hp
    have hf : p ≠ ⊤ := by intro h; rw [h,ENNReal.toReal_top] at hp; linarith
    exact ⟨ρ,hρ,line_continuous hf hφ hρ,he,compact_both_models hf hφ hρ⟩
)

theorem Curve745.extension_exists {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {ν : ℚ → Law 2} (hν : grid φ ν) (t : ℝ) : ∃! ρ : Law 2, extendsGrid ν t ρ := (
  by
    have he : ∀ᶠ i in atTop, atParam 2 (φ i) t (independent 2 (φ i) t) :=
      (hφ.eventually_ge_atTop 1).mono fun _ hi ↦ index_param hi _
    obtain ⟨ρ,ψ,hψ,hρ⟩ := extract (by norm_num) hφ tendsto_const_nhds he
    have h' := tends_extends hφ hν hψ.tendsto_atTop tendsto_const_nhds (hψ.tendsto_atTop.eventually he) hρ
    exact ⟨ρ,h',fun _ h ↦ extension_unique h h'⟩
)

theorem Curve745.extend_grid {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {ν : ℚ → Law 2} (hν : grid φ ν) :
    ∃ ρ : ℝ → Law 2, line 2 φ ρ := (
  by
    choose ρ hρ using fun t ↦ (extension_exists hφ hν t).exists
    refine ⟨ρ,?_⟩
    intro s hs x t hx μ hμ
    refine tendsto_of_subseq_tendsto ?_
    intro ψ hψ
    obtain ⟨a,ξ,hξ,ha⟩ := extract (by norm_num) (hφ.comp (hs.comp hψ))
      (hx.comp hψ) (μ := μ ∘ ψ) (hψ.eventually hμ)
    have ht : extendsGrid ν t a := tends_extends hφ hν (hs.comp (hψ.comp hξ.tendsto_atTop))
      (hx.comp (hψ.comp hξ.tendsto_atTop)) (hξ.tendsto_atTop.eventually (hψ.eventually hμ)) ha
    have he : a = ρ t := extension_unique ht (hρ t)
    exact ⟨ξ,he ▸ ha⟩
)

theorem Curve745.extract_lines {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ allLines (s ∘ ψ) := (
  by
    obtain ⟨ψ,hψ,ν,hν⟩ := rational_subsequence s
    have hφ := hs.comp hψ.tendsto_atTop
    obtain ⟨ρ,hρ⟩ := extend_grid hφ hν
    exact ⟨ψ,hψ,upgrade hφ hρ⟩
)

theorem Curve745.criterion {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    allLines φ ↔ rationalPrefixes φ := (
  by
    rw [← grid_iff_prefix]
    constructor
    · rintro ⟨ν,hν,_⟩
      exact ⟨fun q ↦ ν q,fun q ↦ line_independent hφ hν tendsto_id tendsto_const_nhds⟩
    rintro ⟨ν,hν⟩
    obtain ⟨ρ,hρ⟩ := extend_grid hφ hν
    exact upgrade hφ hρ
)

theorem Curve745.universal_lines : ∃ φ : ℕ → ℕ, StrictMono φ ∧ allLines φ := (
  by
    exact extract_lines tendsto_id
)

theorem Curve745.compact_test {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 3/2 < p.toReal)
    {K : Set ℝ} (hK : IsCompact K) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    {x y : ℕ → ℝ} (hx : ∀ i, x i ∈ K) (hy : Tendsto (fun i ↦ dist (x i) (y i)) atTop (𝓝 0))
    {μ ν : ℕ → Law p} (hμ : ∀ᶠ i in atTop, atParam p (s i) (x i) (μ i))
    (hν : ∀ᶠ i in atTop, atParam p (s i) (y i) (ν i)) :
    Tendsto (fun i ↦ levyProkhorovDist (μ i : Measure (Seq p)) (ν i : Measure (Seq p)))
      atTop (𝓝 0) := (
  by
    have hf : p ≠ ⊤ := by intro he; rw [he,ENNReal.toReal_top] at hp; linarith
    haveI := use_separable hf
    let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := Seq p)
    refine tendsto_of_subseq_tendsto ?_
    intro φ hφ
    obtain ⟨t,_,ψ,hψ,ht⟩ := hK.tendsto_subseq (x := x ∘ φ) (fun i ↦ hx _)
    have ht' : Tendsto (y ∘ φ ∘ ψ) atTop (𝓝 t) := ht.congr_dist (hy.comp (hφ.comp hψ.tendsto_atTop))
    have hs' := hs.comp (hφ.comp hψ.tendsto_atTop)
    obtain ⟨ξ,hξ,_,_,hall⟩ := extract_lines hs'
    obtain ⟨ρ,hρ,_⟩ := hall p hp
    have hr := hφ.comp (hψ.tendsto_atTop.comp hξ.tendsto_atTop)
    have h1 := hρ id tendsto_id _ t (ht.comp hξ.tendsto_atTop) (μ ∘ φ ∘ ψ ∘ ξ) (hr.eventually hμ)
    have h2 := hρ id tendsto_id _ t (ht'.comp hξ.tendsto_atTop) (ν ∘ φ ∘ ψ ∘ ξ) (hr.eventually hν)
    have hd := ((e.continuous.tendsto _).comp h1).dist ((e.continuous.tendsto _).comp h2)
    rw [dist_self] at hd
    exact ⟨ψ ∘ ξ,hd⟩
)

theorem Curve745.full_criterion : allLines id ↔ rationalPrefixes id := (
  by
    exact criterion tendsto_id
)

theorem Curve745.asymptotic_equicontinuity {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 3/2 < p.toReal)
    (K : Set ℝ) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ K, ∀ y : ℝ, dist x y < δ →
      ∀ μ ν : Law p, atParam p n x μ → atParam p n y ν →
      levyProkhorovDist (μ : Measure (Seq p)) (ν : Measure (Seq p)) < ε := (
  by
    by_contra! h
    have hf (i : ℕ) := h (1 / ((i:ℝ) + 1)) Nat.one_div_pos_of_nat i
    choose s hs x hx y hy μ ν hμ hν he using hf
    have hd := compact_test hp hK (tendsto_atTop_mono hs tendsto_id) hx
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ (hy i).le) tendsto_one_div_add_atTop_nhds_zero_nat)
      (Eventually.of_forall hμ) (Eventually.of_forall hν)
    obtain ⟨i,hi⟩ := (hd.eventually (gt_mem_nhds hε)).exists
    exact (he i).not_gt hi
)
