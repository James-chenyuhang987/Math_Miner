import Reuse

open Filter Set PartitionGrowth
open scoped Topology Classical BigOperators

theorem PartitionGrowth.p_zero : p 0 = 1 := (
  by
    unfold p
    simp [Fintype.card_unique]
)

theorem PartitionGrowth.one_le (n : ℕ) : 1 ≤ p n := (
  by
    letI : Nonempty n.Partition := ⟨Nat.Partition.indiscrete n⟩
    have h : 1 ≤ Fintype.card n.Partition := Fintype.card_pos
    unfold p
    exact_mod_cast h
)

theorem PartitionGrowth.add_up {n : ℕ} (s : Multiset ℕ) (h : ∀ j ∈ s, j ≤ n) :
    (∑ j ∈ Finset.range (n+1), j * s.count j) = s.sum := (
  by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      have ha : a ∈ Finset.range (n+1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (h _ (Multiset.mem_cons_self _ _)))
      simp only [Multiset.count_cons, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
        ih (fun j hj => h j (Multiset.mem_cons_of_mem hj)), Multiset.sum_cons]
      simp [ha, add_comm]
)

theorem PartitionGrowth.count_cost {n j k : ℕ} (q : n.Partition)
    (hk : k ≤ q.parts.count j) :
    Multiset.replicate k j ≤ q.parts ∧
      (q.parts - Multiset.replicate k j).sum + k*j = n := (
  by
    have h : Multiset.replicate k j ≤ q.parts := by
      rw [Multiset.le_iff_count]
      intro i
      rw [Multiset.count_replicate]
      split
      · subst i
        exact hk
      · exact Nat.zero_le _
    refine ⟨h, ?_⟩
    have e := congrArg Multiset.sum (Multiset.sub_add_cancel h)
    simpa only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, q.parts_sum] using e
)

theorem PartitionGrowth.beta_pos : 0 < beta := (
  by
    unfold beta
    positivity
)

theorem PartitionGrowth.beta_sq : beta^2 = Real.pi^2 / 6 := (
  by
    rw [beta, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
)

theorem PartitionGrowth.geometric {x : ℝ} (h : 0 < x) :
    HasSum (summand x) (geom x) := (
  by
    have he : ‖Real.exp (-x)‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
      linarith
    apply (hasSum_coe_mul_geometric_of_norm_lt_one he).congr_fun
    intro n
    rw [summand, ← Real.exp_nat_mul]
    ring_nf
)

theorem PartitionGrowth.geom_upper {x : ℝ} (h : 0 < x) :
    geom x ≤ 1 / x^2 := (
  by
    have h₁ : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h₂ : x ≤ Real.exp (x/2) - Real.exp (-(x/2)) := by
      have ht := Real.self_le_sinh_iff.mpr (by positivity : 0 ≤ x/2)
      rw [Real.sinh_eq] at ht
      linarith
    have h₃ : x * Real.exp (-(x/2)) ≤ 1 - Real.exp (-x) := by
      have e := mul_le_mul_of_nonneg_right h₂ (Real.exp_pos (-(x/2))).le
      rw [sub_mul, ← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        show -(x/2) + -(x/2) = -x by ring] at e
      exact e
    have h₄ := pow_le_pow_left₀ (by positivity) h₃ 2
    rw [mul_pow, ← Real.exp_nat_mul, show (↑(2 : ℕ) : ℝ)* -(x/2) = -x by push_cast; ring] at h₄
    rw [geom, div_le_div_iff₀ (by exact pow_pos (sub_pos.mpr h₁) _) (by positivity)]
    simpa only [one_mul, mul_comm] using h₄
)

theorem PartitionGrowth.geom_lower {x : ℝ} (h : 0 < x) :
    Real.exp (-x) / x^2 ≤ geom x := (
  by
    have h₁ : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h₂ : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (pow_pos (sub_pos.mpr h₁) _)
      (pow_le_pow_left₀ (sub_pos.mpr h₁).le h₂ _)
)

theorem PartitionGrowth.term_nonneg (c : ℝ) (n k j : ℕ) : 0 ≤ term c n k j := (
  by
    unfold term
    split <;> positivity
)

theorem PartitionGrowth.term_hasSum (c : ℝ) (n k : ℕ) (hk : 0 < k) :
    HasSum (term c n k) (row c n k) := (
  by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    have hn := Nat.mul_le_mul_right j (show 1 ≤ k from hk)
    rw [Finset.mem_range] at hj
    exact if_neg (by omega)
)

theorem PartitionGrowth.sqrt_gap {r y z : ℝ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : z ≤ (1-r^2)*y) :
    (1+r) * Real.sqrt y * (Real.sqrt y - Real.sqrt (y-z)) ≤ z := (
  by
    have h : z ≤ y := by nlinarith [mul_nonneg (sq_nonneg r) hy]
    have he₁ := Real.sq_sqrt hy
    have he₂ := Real.sq_sqrt (sub_nonneg.mpr h)
    have hge : r * Real.sqrt y ≤ Real.sqrt (y-z) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, he₁, he₂]
      linarith
    have hle : Real.sqrt (y-z) ≤ Real.sqrt y := Real.sqrt_le_sqrt (by linarith)
    calc
      _ ≤ (Real.sqrt y + Real.sqrt (y-z)) * (Real.sqrt y - Real.sqrt (y-z)) :=
        mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hle)
      _ = z := by nlinarith
)

theorem PartitionGrowth.tail_term {b δ : ℝ} (hb : 0 < b) {n k j : ℕ} (hn : 0 < n)
    (hs : δ * n ≤ (k : ℝ)*j) :
    summand (b*k / Real.sqrt n) j ≤
      Real.exp (-(b*δ/2) * Real.sqrt n) * summand (b*k / Real.sqrt n / 2) j := (
  by
    rw [summand, summand, mul_left_comm, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp]
    have e : b*δ * Real.sqrt n ≤ b*k / Real.sqrt n * j := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc,
        ← sq, Real.sq_sqrt (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hs hb.le]
    linarith
)

theorem PartitionGrowth.limit_rows {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (hr' : r < 1)
    (S : Finset ℕ) :
    Tendsto (fun n : ℕ => ∑ k ∈ S,
      (Real.exp (-(b*k / Real.sqrt n)) -
        4 * Real.exp (-(b*(1-r^2)/2) * Real.sqrt n)) * (1 / (k : ℝ)^2) / b^2)
      atTop (𝓝 (∑ k ∈ S, (1 / (k : ℝ)^2) / b^2)) := (
  by
    have ht : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hd : 0 < b*(1-r^2)/2 := by
      have : 0 < 1-r^2 := by nlinarith
      positivity
    have hl : Tendsto (fun n : ℕ => Real.exp (-(b*(1-r^2)/2) * Real.sqrt n)) atTop (𝓝 0) := by
      simp only [neg_mul]
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (ht.const_mul_atTop hd))
    apply tendsto_finsetSum
    intro k _
    have he : Tendsto (fun n : ℕ => Real.exp (-(b*k / Real.sqrt n))) atTop (𝓝 1) := by
      have he' : Tendsto (fun n : ℕ => b*k / Real.sqrt n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ht
      simpa using he'.neg.rexp
    simpa only [mul_zero, sub_zero, one_mul] using (((he.sub (hl.const_mul 4)).mul_const (1 / (k : ℝ)^2)).div_const (b^2))
)

theorem PartitionGrowth.parts_bound {n j : ℕ} (q : n.Partition) :
    q.parts.count j ≤ n := (
  by
    by_cases h : j = 0
    · subst j
      have he : 0 ∉ q.parts := fun hm => (Nat.lt_irrefl 0) (q.parts_pos hm)
      simp [he]
    have hh := (count_cost (j := j) q le_rfl).2
    have ha := Nat.mul_le_mul_left (q.parts.count j) (show 1 ≤ j from Nat.pos_of_ne_zero h)
    omega
)

theorem PartitionGrowth.deletion {n k j : ℕ} (hj : 0 < j) (h : k*j ≤ n) :
    Fintype.card {q : n.Partition // k ≤ q.parts.count j} =
      Fintype.card (n-k*j).Partition := (
  by
    let R := Multiset.replicate k j
    let drop (q : {q : n.Partition // k ≤ q.parts.count j}) : (n-k*j).Partition :=
      ⟨q.val.parts - R,
        fun hs => q.val.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hs),
        by
          have e := (count_cost q.val q.property).2
          unfold R
          omega⟩
    let addBack (q : (n-k*j).Partition) : {q : n.Partition // k ≤ q.parts.count j} :=
      ⟨⟨q.parts + R, by
          intro i hi
          rcases Multiset.mem_add.mp hi with hq | hr
          · exact q.parts_pos hq
          · exact (Multiset.mem_replicate.mp hr).2.symm ▸ hj,
        by rw [Multiset.sum_add, q.parts_sum, Multiset.sum_replicate, smul_eq_mul,
          Nat.sub_add_cancel h]⟩,
        by simp [R]⟩
    refine Fintype.card_congr ⟨drop, addBack, ?_, ?_⟩
    · intro q
      exact Subtype.ext (Nat.Partition.ext (Multiset.sub_add_cancel (count_cost q.val q.property).1))
    · intro q
      apply Nat.Partition.ext
      change q.parts + R - R = q.parts
      simp
)

theorem PartitionGrowth.constant_eq : 2 * beta = Real.pi * Real.sqrt (2 / 3) := (
  by
    have h : (2 * beta)^2 = (Real.pi * Real.sqrt (2/3))^2 := by
      rw [mul_pow, beta_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      ring
    have := beta_pos
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp h
)

theorem PartitionGrowth.weighted_mono (c : ℝ) (n : ℕ) (f g : ℕ → ℝ)
    (h : ∀ m < n, f m ≤ g m) :
    (∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range (n+1), term c n k j * f (n-k*j)) ≤
      ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range (n+1), term c n k j * g (n-k*j) := (
  by
    apply Finset.sum_le_sum
    intro k hk
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j = 0
    · simp [hj, term]
    by_cases hkj : k*j ≤ n
    · have hp : 0 < k := (Finset.mem_Icc.mp hk).1
      have ht : 0 < k*j := by positivity
      exact mul_le_mul_of_nonneg_left (h _ (by omega)) (term_nonneg _ _ _ _)
    · simp [term, hkj]
)

theorem PartitionGrowth.small_term {c b r : ℝ} (hb : 0 < b)
    (hc : c ≤ b*(1+r)) {n k j : ℕ} (hn : 0 < n)
    (hs : (k : ℝ)*j ≤ (1-r^2)*n) :
    summand (b*k / Real.sqrt n) j ≤ term c n k j := (
  by
    have hn' : 0 < (n : ℝ) := by positivity
    have hk : (k : ℝ)*j ≤ n := by nlinarith [mul_nonneg (sq_nonneg r) hn'.le]
    have h : k*j ≤ n := by exact_mod_cast hk
    rw [summand, term, if_pos h, Nat.cast_sub h, Nat.cast_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp, div_mul_eq_mul_div, ← neg_div, div_le_iff₀ (by positivity)]
    have hg := sqrt_gap hn'.le (show 0 ≤ (k : ℝ) * j by positivity) hs
    have hd : Real.sqrt ((n : ℝ)-k*j) ≤ Real.sqrt n := by
      exact Real.sqrt_le_sqrt (sub_le_self _ (by positivity))
    have hu := mul_le_mul_of_nonneg_right hc
      (mul_nonneg (Real.sqrt_nonneg n) (sub_nonneg.mpr hd))
    linarith [mul_le_mul_of_nonneg_left hg hb.le]
)

theorem PartitionGrowth.slice {n k j : ℕ} (hj : 0 < j) :
    ∑ q : n.Partition, (if k ≤ q.parts.count j then (1 : ℕ) else 0) =
      if k*j ≤ n then Fintype.card (n-k*j).Partition else 0 := (
  by
    by_cases h : k*j ≤ n
    · rw [if_pos h, ← Finset.card_filter, ← Fintype.card_subtype, deletion hj h]
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro q _
      rw [if_neg]
      intro hk
      have := (count_cost q hk).2
      omega
)

theorem PartitionGrowth.layers {n j : ℕ} (q : n.Partition) :
    ∑ k ∈ Finset.Icc 1 n, (if k ≤ q.parts.count j then (1 : ℕ) else 0) =
      q.parts.count j := (
  by
    have h : (Finset.Icc 1 n).filter (fun k => k ≤ q.parts.count j) =
        Finset.Icc 1 (q.parts.count j) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have := parts_bound (j := j) q
      omega
    rw [← Finset.card_filter, h, Nat.card_Icc]
    omega
)

theorem PartitionGrowth.basel : HasSum (fun i : ℕ => 1 / (i : ℝ)^2) (beta^2) := (
  by
    rw [beta_sq]
    exact hasSum_zeta_two
)

theorem PartitionGrowth.term_upper {n : ℕ} (hn : 0 < n) (k j : ℕ) :
    term (2 * beta) n k j ≤ summand (beta*k / Real.sqrt n) j := (
  by
    rw [term, summand]
    split
    · rename_i h
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have e : (k : ℝ) * j ≤ 2 * Real.sqrt n * (Real.sqrt n - Real.sqrt (↑(n-k*j) : ℝ)) := by
        have e₁ := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n)
        have e₂ := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ↑(n-k*j))
        rw [Nat.cast_sub h, Nat.cast_mul] at e₂ ⊢
        nlinarith [sq_nonneg (Real.sqrt n - Real.sqrt ((n : ℝ) - k*j))]
      have hb := mul_le_mul_of_nonneg_left e beta_pos.le
      rw [div_mul_eq_mul_div, ← neg_div, le_div_iff₀ (by positivity)]
      linarith
    · positivity
)

theorem PartitionGrowth.discounted_row {c b r : ℝ} (hb : 0 < b) (hc : c ≤ b*(1+r))
    {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    geom (b*k / Real.sqrt n) ≤ row c n k +
      Real.exp (-(b*(1-r^2)/2) * Real.sqrt n) * geom (b*k / Real.sqrt n / 2) := (
  by
    refine hasSum_le (fun j => ?_) (geometric (by positivity))
      ((term_hasSum c n k hk).add ((geometric (by positivity)).mul_left _))
    rcases le_total ((k : ℝ)*j) ((1-r^2)*n) with h | h
    · exact le_add_of_le_of_nonneg (small_term hb hc hn h)
        (by unfold summand; positivity)
    · exact le_add_of_nonneg_of_le (term_nonneg _ _ _ _) (tail_term hb hn h)
)

theorem PartitionGrowth.frequency (n j : ℕ) :
    ∑ q : n.Partition, j * q.parts.count j =
      ∑ k ∈ Finset.Icc 1 n, if k*j ≤ n then j * Fintype.card (n-k*j).Partition else 0 := (
  by
    rcases j.eq_zero_or_pos with rfl|hj
    · simp
    rw [← Finset.mul_sum, Finset.sum_congr rfl (fun q _ => (layers (j := j) q).symm),
      Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [slice hj]
    split <;> simp
)

theorem PartitionGrowth.cutoff {b : ℝ} (hb : 0 < b) (hb' : b < beta) :
    ∃ S : Finset ℕ, (∀ k ∈ S, 0 < k) ∧
      1 < ∑ k ∈ S, (1 / (k : ℝ)^2) / b^2 := (
  by
    have e : b^2 < beta^2 := by nlinarith
    obtain ⟨m, hm⟩ := (basel.tendsto_sum_nat.eventually (lt_mem_nhds e)).exists
    refine ⟨(Finset.range m).erase 0, fun k hk =>
      Nat.pos_of_ne_zero (Finset.mem_erase.mp hk).1, ?_⟩
    rw [← Finset.sum_div, lt_div_iff₀ (by positivity), one_mul]
    have h : (∑ k ∈ (Finset.range m).erase 0, (1 : ℝ) / (k : ℝ)^2) =
        ∑ k ∈ Finset.range m, (1 : ℝ) / (k : ℝ)^2 := by
      apply Finset.sum_subset (Finset.erase_subset _ _)
      intro k hk h'
      by_cases e' : k = 0
      · simp [e']
      exact (h' (Finset.mem_erase.mpr ⟨e', hk⟩)).elim
    rw [h]
    exact hm
)

theorem PartitionGrowth.row_upper {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    row (2 * beta) n k ≤ ((n : ℝ) / beta^2) * (1 / (k : ℝ)^2) := (
  by
    have hb := beta_pos
    have ht : 0 < beta*k / Real.sqrt n := by positivity
    have h := hasSum_le (term_upper hn k) (term_hasSum _ _ _ hk) (geometric ht)
    refine le_trans (h.trans (geom_upper ht)) (le_of_eq ?_)
    rw [div_pow, Real.sq_sqrt (by positivity), mul_pow]
    field_simp
)

theorem PartitionGrowth.row_lower {c b r : ℝ} (hb : 0 < b) (hc : c ≤ b*(1+r))
    {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    (Real.exp (-(b*k / Real.sqrt n)) -
      4 * Real.exp (-(b*(1-r^2)/2) * Real.sqrt n)) * (1 / (k : ℝ)^2) / b^2 ≤
        row c n k / n := (
  by
    let x := b*k / Real.sqrt n
    have hx : 0 < x := by unfold x; positivity
    let E := Real.exp (-(b*(1-r^2)/2) * Real.sqrt n)
    have h₁ : Real.exp (-x) / x^2 ≤ row c n k + E * (1/(x/2)^2) := by
      exact (geom_lower hx).trans ((discounted_row hb hc hn hk).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (geom_upper (by positivity))
          (Real.exp_pos _).le)))
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr h₁)
      (by positivity : 0 ≤ (n : ℝ)))
    change (Real.exp (-x) - 4*E) * (1 / (k : ℝ)^2) / b^2 = _
    rw [div_pow x, show x^2 = b^2*(k : ℝ)^2 / n by
      unfold x; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]]
    field_simp
    ring
)

theorem PartitionGrowth.nat_recurrence (n : ℕ) :
    n * Fintype.card n.Partition = ∑ k ∈ Finset.Icc 1 n,
      ∑ j ∈ Finset.range (n+1), if k*j ≤ n then j * Fintype.card (n-k*j).Partition else 0 := (
  by
    rw [Finset.sum_comm]
    simp_rw [← frequency]
    rw [Finset.sum_comm]
    have e (q : n.Partition) : ∑ j ∈ Finset.range (n+1), j * q.parts.count j = n :=
      (add_up q.parts (fun _ hj => Nat.Partition.le_of_mem_parts hj)).trans q.parts_sum
    simp_rw [e]
    simp [mul_comm]
)

theorem PartitionGrowth.mass_upper {n : ℕ} (hn : 0 < n) :
    mass (2 * beta) n ≤ n := (
  by
    have hb := beta_pos
    have h := Finset.sum_le_sum (s := Finset.Icc 1 n) fun k hk =>
      row_upper hn (show 0 < k from (Finset.mem_Icc.mp hk).1)
    rw [← Finset.mul_sum] at h
    have he := sum_le_hasSum (Finset.Icc 1 n) (fun _ _ => by positivity) basel
    have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ (n : ℝ) / beta^2 by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at hh
    exact h.trans hh
)

theorem PartitionGrowth.mass_strict {n : ℕ} (hn : 0 < n) :
    mass (2 * beta) n < n := (
  by
    have hb := beta_pos
    let f := fun k : ℕ => 1 / (k : ℝ)^2
    have he : ∑ k ∈ Finset.Icc 1 n, f k < beta^2 := by
      have hh := sum_le_hasSum (insert (n+1) (Finset.Icc 1 n)) (fun _ _ => by positivity) basel
      rw [Finset.sum_insert (by simp)] at hh
      exact lt_of_lt_of_le (lt_add_of_pos_left _ (by positivity)) hh
    have ht := Finset.sum_le_sum (s := Finset.Icc 1 n) fun k hk =>
      row_upper hn (show 0 < k from (Finset.mem_Icc.mp hk).1)
    rw [← Finset.mul_sum] at ht
    have hu := mul_lt_mul_of_pos_left he (show 0 < (n : ℝ) / beta^2 by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at hu
    exact lt_of_le_of_lt ht hu
)

theorem PartitionGrowth.mass_lower {c : ℝ} (h : 0 < c) (h' : c < 2*beta) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) < mass c n := (
  by
    obtain ⟨b, hb₀, hb₁⟩ := exists_between (show c/2 < beta by linarith)
    have hb : 0 < b := by linarith
    let r := c/(2*b)
    have hr : 0 < r := by unfold r; positivity
    have hr' : r < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hc : c ≤ b*(1+r) := by
      have he : b*r = c/2 := by unfold r; field_simp
      linarith
    obtain ⟨S, hS, he⟩ := cutoff hb hb₁
    have hsub : ∀ᶠ n : ℕ in atTop, ∀ k ∈ S, k ≤ n :=
      (eventually_all_finset S).mpr (fun k _ => eventually_ge_atTop k)
    filter_upwards [(limit_rows hb hr hr' S).eventually (lt_mem_nhds he),
      hsub, eventually_gt_atTop 0] with n hl hs hn
    have hv : (∑ k ∈ S, row c n k) ≤ mass c n := by
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk => Finset.mem_Icc.mpr ⟨hS k hk, hs k hk⟩) ?_
      exact fun _ _ _ => Finset.sum_nonneg fun _ _ => term_nonneg _ _ _ _
    have ht := Finset.sum_le_sum fun k hk => row_lower (n := n) hb hc hn (hS k hk)
    conv_rhs at ht => rw [← Finset.sum_div]
    exact lt_of_lt_of_le ((one_lt_div (by positivity : 0 < (n : ℝ))).mp (hl.trans_le ht)) hv
)

theorem PartitionGrowth.recurrence (n : ℕ) :
    n * p n = ∑ k ∈ Finset.Icc 1 n,
      ∑ j ∈ Finset.range (n+1), if k*j ≤ n then (j : ℝ) * p (n-k*j) else 0 := (
  by
    unfold p
    exact_mod_cast nat_recurrence n
)

theorem PartitionGrowth.normalize (n : ℕ) (c : ℝ) :
    n * (p n / Real.exp (c * Real.sqrt n)) = ∑ k ∈ Finset.Icc 1 n,
      ∑ j ∈ Finset.range (n+1), term c n k j *
        (p (n-k*j) / Real.exp (c * Real.sqrt (↑(n-k*j) : ℝ))) := (
  by
    rw [← mul_div_assoc, recurrence, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [term]
    split
    · rw [mul_sub, Real.exp_sub]
      field_simp
    · simp
)

theorem PartitionGrowth.subsolution {n : ℕ} {c A : ℝ}
    (h : ∀ m : ℕ, m < n → A ≤ p m / Real.exp (c * Real.sqrt m)) :
    mass c n * A ≤ n * (p n / Real.exp (c * Real.sqrt n)) := (
  by
    rw [normalize]
    simp only [mass, row, Finset.sum_mul]
    exact weighted_mono c n (fun _ => A) (fun m => p m / Real.exp (c * Real.sqrt m)) h
)

theorem PartitionGrowth.p_upper (n : ℕ) :
    p n ≤ Real.exp (2 * beta * Real.sqrt n) := (
  by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n.eq_zero_or_pos with rfl|hn
      · simp [p_zero]
      apply (div_le_one (Real.exp_pos _)).mp
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (n : ℝ))
      rw [normalize, mul_one]
      apply le_trans _ (mass_upper hn)
      simpa only [mul_one, mass, row] using weighted_mono (2 * beta) n
        (fun m => p m / Real.exp (2 * beta * Real.sqrt m)) (fun _ => 1)
        (fun m hm => (div_le_one (Real.exp_pos _)).mpr (ih m hm))
)

theorem PartitionGrowth.p_lower {c : ℝ} (hc : 0 < c) (hc' : c < 2*beta) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, A * Real.exp (c * Real.sqrt n) ≤ p n := (
  by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (mass_lower hc hc')
    let A := 1 / Real.exp (c * Real.sqrt N)
    have hA : 0 < A := by unfold A; positivity
    refine ⟨A, hA, fun n => ?_⟩
    rw [← le_div_iff₀ (Real.exp_pos _)]
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases le_or_gt n N with h|h
      · refine le_trans (div_le_div_of_nonneg_left zero_le_one (Real.exp_pos (c * Real.sqrt n))
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (by exact_mod_cast h)) hc.le))) ?_
        exact div_le_div_of_nonneg_right (one_le n) (Real.exp_pos _).le
      · have hn : 0 < n := by omega
        exact le_of_mul_le_mul_left
          ((mul_le_mul_of_nonneg_right (hN n h.le).le hA.le).trans
            (subsolution (c := c) ih)) (by positivity : 0 < (n : ℝ))
)

theorem PartitionGrowth.log_upper (n : ℕ) :
    Real.log (p n) ≤ Real.pi * Real.sqrt (2/3) * Real.sqrt n := (
  by
    rw [← constant_eq]
    exact (Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (one_le n))).mpr (p_upper n)
)

theorem PartitionGrowth.strict_upper {n : ℕ} (hn : 0 < n) :
    p n < Real.exp (Real.pi * Real.sqrt (2/3) * Real.sqrt n) := (
  by
    rw [← constant_eq, ← div_lt_one (Real.exp_pos _)]
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (n : ℝ))
    rw [normalize, mul_one]
    apply lt_of_le_of_lt _ (mass_strict hn)
    simpa only [mul_one, mass, row] using weighted_mono (2 * beta) n
      (fun m => p m / Real.exp (2 * beta * Real.sqrt m)) (fun _ => 1)
      (fun m _ => (div_le_one (Real.exp_pos _)).mpr (p_upper m))
)

theorem PartitionGrowth.exponential_lower {c : ℝ} (hc : c < Real.pi * Real.sqrt (2 / 3)) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, A * Real.exp (c * Real.sqrt n) ≤ p n := (
  by
    by_cases h : 0 < c
    · rw [← constant_eq] at hc
      exact p_lower h hc
    refine ⟨1, zero_lt_one, fun n => ?_⟩
    rw [one_mul]
    exact le_trans (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h)
      (Real.sqrt_nonneg _))) (one_le n)
)

theorem PartitionGrowth.eventually_log {c : ℝ} (hc : c < Real.pi * Real.sqrt (2 / 3)) :
    ∀ᶠ n : ℕ in atTop, c < Real.log (p n) / Real.sqrt n := (
  by
    obtain ⟨b,hcb,hb⟩ := exists_between hc
    obtain ⟨A,hA,h⟩ := exponential_lower hb
    have h₀ : Tendsto (fun n : ℕ => Real.log A / Real.sqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_gt_atTop 0, h₀.eventually
      (lt_mem_nhds (show c-b < 0 by linarith))] with n hn he
    have hi := Real.log_le_log (by positivity) (h n)
    rw [Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp] at hi
    have hs : 0 < Real.sqrt n := by positivity
    rw [lt_div_iff₀ hs] at he ⊢
    linarith
)

theorem PartitionGrowth.strict_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ,
      1 / A * Real.exp ((Real.pi * Real.sqrt (2 / 3) - ε) * Real.sqrt n) < p n := (
  by
    obtain ⟨B,hB,h⟩ := exponential_lower (sub_lt_self (Real.pi * Real.sqrt (2 / 3)) hε)
    refine ⟨2/B, by positivity, fun n => ?_⟩
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (show 1/(2/B) < B by
      field_simp; linarith) (Real.exp_pos _)) (h n)
)

theorem PartitionGrowth.log_limit :
    Tendsto (fun n : ℕ => Real.log (p n) / Real.sqrt n) atTop
      (𝓝 (Real.pi * Real.sqrt (2 / 3))) := (
  by
    apply tendsto_order.2
    refine ⟨fun _ h => eventually_log h, fun b hb => ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact lt_of_le_of_lt ((div_le_iff₀ (by positivity : 0 < Real.sqrt n)).mpr (log_upper n)) hb
)

theorem PartitionGrowth.log_asymptotic :
    Tendsto (fun n : ℕ => Real.log (p n) / (Real.pi * Real.sqrt (2/3) * Real.sqrt n))
      atTop (𝓝 1) := (
  by
    have h := log_limit.div_const (Real.pi * Real.sqrt (2/3))
    rw [div_self (by positivity)] at h
    apply h.congr'
    filter_upwards with n
    ring
)
