import Reuse

open Filter Set EuclideanGeometry Erdos733 Erdos211 Miner733 Lower733
open scoped Topology Classical

theorem Lower733.row_line (t : ℝ) : IsLine (row t) := (
  by
    apply Erdos211.isLine_pair
    intro h
    have e := congrArg (fun p : Point => p 0) h
    norm_num at e
)

theorem Lower733.row_height {t : ℝ} {p : Point} (hp : p ∈ row t) :
    p 1 = t := (
  by
    obtain ⟨c, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
    rw [AffineMap.lineMap_apply_module]
    simp
    ring
)

theorem Lower733.row_infinite (t : ℝ) : (row t : Set Point).Infinite := (
  by
    let f : ℝ → Point := fun x => !₂[x, t]
    have hinj : Function.Injective f := by
      intro x y h
      simpa [f] using congrArg (fun p : Point => p 0) h
    apply (Set.infinite_range_of_injective hinj).mono
    rintro _ ⟨x, rfl⟩
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨x, ?_⟩
    rw [AffineMap.lineMap_apply_module]
    ext i
    fin_cases i <;> simp [f]
    ring
)

theorem Lower733.meet_finite {l j : Line} (h : j ≠ l) :
    ((l.val : Set Point) ∩ (j.val : Set Point)).Finite := (
  by
    apply Set.Subsingleton.finite
    intro a ha b hb
    by_contra hab
    apply h
    apply Subtype.ext
    exact (Erdos211.line_pair_eq j.property.2 ha.2 hb.2 hab).symm.trans
      (Erdos211.line_pair_eq l.property.2 ha.1 hb.1 hab)
)

theorem Lower733.count_insert {P : Finset Point} {x : Point} (hx : x ∉ P) (l : Line) :
    lineCount (insert x P) l = lineCount P l + if x ∈ l.val then 1 else 0 := (
  by
    unfold lineCount
    rw [Finset.filter_insert]
    split
    · exact Finset.card_insert_of_notMem fun h => hx (Finset.mem_filter.mp h).1
    · simp
)

theorem Lower733.subset_all (n : ℕ) : allLinesSequences n ⊆ compatibleSequences n := (
  by
    rintro X ⟨P, h, L, hL, rfl⟩
    exact ⟨P, h, L, fun j hj => (hL j).mp hj, rfl⟩
)

theorem Lower733.recover {P : Finset Point} {M : Multiset ℕ} (h : Realizes P M)
    {L : Finset Line} (hL : ∀ l : Line, l ∈ L ↔ 2 ≤ lineCount P l) :
    Multiset.filter (3 ≤ ·) (lineSizeSequence P L : Multiset ℕ) = M := (
  by
    obtain ⟨R, hR, rfl⟩ := h
    rw [lineSizeSequence_toMultiset, lineSizeMultiset, Multiset.filter_map, ← Finset.filter_val]
    suffices e : L.filter ((3 ≤ ·) ∘ lineCount P) = R by rw [e]
    ext j
    simp only [Finset.mem_filter, hL, hR, Function.comp_apply]
    omega
)

theorem Lower733.split_parts {n : ℕ} (p : n.Partition) :
    p.parts.filter (3 ≤ ·) + Multiset.replicate (p.parts.count 2) 2 +
      Multiset.replicate (p.parts.count 1) 1 = p.parts := (
  by
    ext k
    rw [← Multiset.filter_eq', ← Multiset.filter_eq']
    simp only [Multiset.count_add, Multiset.count_filter]
    by_cases h : k ∈ p.parts
    · have := p.parts_pos h
      split_ifs <;> omega
    · simp [Multiset.count_eq_zero_of_notMem h]
)

theorem Lower733.radius {n : ℕ} (hn : 25 ≤ n) :
    ∃ r : ℕ, 4 ≤ r ∧ r * (r + 6) ≤ 2 * n ∧ 2 * r ≤ n ∧
      Real.sqrt 2 * Real.sqrt n < r + 4 := (
  by
    let r := Nat.sqrt (2 * n) - 3
    have h : 7 ≤ Nat.sqrt (2 * n) := Nat.le_sqrt.mpr (by omega)
    have hr : 4 ≤ r := by unfold r; omega
    have e : Nat.sqrt (2 * n) = r + 3 := by unfold r; omega
    have hs := Nat.sqrt_le (2 * n)
    rw [e] at hs
    refine ⟨r, hr, by nlinarith, by nlinarith, ?_⟩
    have hp := Nat.lt_succ_sqrt (2 * n)
    rw [e, Nat.succ_eq_add_one, add_assoc, show (3 + 1 : ℕ) = 4 by rfl] at hp
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_lt' (by positivity), sq]
    exact_mod_cast hp
)

theorem Lower733.log_error :
    Tendsto (fun n : ℕ => (4 * Real.log 4 + Real.log n) / Real.sqrt n) atTop (𝓝 0) := (
  by
    have h : Tendsto (fun n : ℕ => Real.log n / Real.sqrt n) atTop (𝓝 0) := by
      simp only [Real.sqrt_eq_rpow]
      exact (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop
    have h' : Tendsto (fun n : ℕ => 4 * Real.log 4 / Real.sqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [add_div, add_zero] using h'.add h
)

theorem Lower733.fresh_line (P : Finset Point) :
    ∃ l : Line, (l.val : Set Point).Infinite ∧ lineCount P l = 0 := (
  by
    obtain ⟨t, ht⟩ := (P.image fun p => p 1).finite_toSet.exists_notMem
    let l : Line := ⟨row t, (row_infinite t).nonempty, row_line t⟩
    refine ⟨l, row_infinite t, Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)⟩
    intro p hp hl
    exact ht (Finset.mem_image.mpr ⟨p, hp, row_height hl⟩)
)

theorem Lower733.avoid (P : Finset Point) (l : Line) (hl : (l.val : Set Point).Infinite) :
    ∃ x : Point, x ∈ l.val ∧ x ∉ P ∧ ∀ j : Line, j ≠ l → 2 ≤ lineCount P j → x ∉ j.val := (
  by
    let S := {j : Line | 2 ≤ lineCount P j ∧ j ≠ l}
    have hs : S.Finite := (use_all_rich_lines P 2 le_rfl).1.subset fun _ h => h.1
    let B := ⋃ j ∈ S, ((l.val : Set Point) ∩ (j.val : Set Point))
    have hb : B.Finite := hs.biUnion fun _ hj => meet_finite hj.2
    obtain ⟨x, hx, h⟩ := hl.exists_notMem_finite (P.finite_toSet.union hb)
    refine ⟨x, hx, fun hp => h (Or.inl hp), fun j hj h2 hmem => h (Or.inr ?_)⟩
    exact Set.mem_biUnion ⟨h2, hj⟩ ⟨hx, hmem⟩
)

theorem Lower733.finite_both (n : ℕ) :
    (allLinesSequences n).Finite ∧ (compatibleSequences n).Finite ∧
      (allLinesSequences n).ncard ≤ (compatibleSequences n).ncard := (
  by
    obtain ⟨_, _, hu⟩ := use_erdos_733
    exact ⟨(hu n).1.subset (subset_all n), (hu n).1, Set.ncard_le_ncard (subset_all n) (hu n).1⟩
)

theorem Lower733.sum_parts {n : ℕ} (p : n.Partition) :
    (p.parts.filter (3 ≤ ·)).sum + p.parts.count 2 * 2 + p.parts.count 1 = n := (
  by
    have h := congrArg Multiset.sum (split_parts p)
    simpa only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, p.parts_sum] using h
)

theorem Lower733.grow (P : Finset Point) (l : Line) (hl : (l.val : Set Point).Infinite)
    (k : ℕ) :
    ∃ Q : Finset Point, Q.card = P.card + k ∧ lineCount Q l = lineCount P l + k ∧
      ∀ j : Line, j ≠ l → (3 ≤ lineCount Q j ↔ 3 ≤ lineCount P j) ∧
        (3 ≤ lineCount P j → lineCount Q j = lineCount P j) := (
  by
    induction k with
    | zero => exact ⟨P, rfl, rfl, fun _ _ => ⟨Iff.rfl, fun _ => rfl⟩⟩
    | succ k ih =>
      obtain ⟨Q, hc, hq, hg⟩ := ih
      obtain ⟨x, hx, h, ha⟩ := avoid Q l hl
      refine ⟨insert x Q, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem h, hc, ← Nat.add_assoc]
      · rw [count_insert h, if_pos hx, hq, ← Nat.add_assoc]
      intro j hj
      obtain ⟨e, f⟩ := hg j hj
      rw [count_insert h]
      split
      · rename_i hm
        have hn : ¬ 2 ≤ lineCount Q j := fun h2 => ha j hj h2 hm
        omega
      · simpa only [add_zero] using And.intro e f
)

theorem Lower733.extend {P : Finset Point} {M : Multiset ℕ} (hp : Realizes P M) (k : ℕ) :
    ∃ Q : Finset Point, Q.card = P.card + k ∧
      Realizes Q (if 3 ≤ k then k ::ₘ M else M) := (
  by
    obtain ⟨R, hR, rfl⟩ := hp
    obtain ⟨l, hl, h₀⟩ := fresh_line P
    obtain ⟨Q, c, hQ, h⟩ := grow P l hl k
    rw [h₀, zero_add] at hQ
    have hn : l ∉ R := by simp [hR, h₀]
    have he : R.val.map (lineCount Q) = R.val.map (lineCount P) := by
      apply Multiset.map_congr rfl
      intro j hj
      have hj' : j ∈ R := hj
      exact (h j (by rintro rfl; exact hn hj')).2 ((hR j).mp hj')
    refine ⟨Q, c, ?_⟩
    split
    · rename_i hk
      refine ⟨insert l R, ?_, ?_⟩
      · intro j
        by_cases hj : j = l
        · subst j
          simp [hQ, hk]
        · rw [Finset.mem_insert, or_iff_right hj, hR, (h j hj).1]
      · rw [Finset.insert_val_of_notMem hn, Multiset.map_cons, hQ, he]
    · rename_i hk
      refine ⟨R, ?_, he⟩
      intro j
      by_cases hj : j = l
      · subst j
        simp [hn, hQ, hk]
      · rw [hR, (h j hj).1]
)

theorem Lower733.empty_profile (n : ℕ) :
    ∃ P : Finset Point, P.card = n ∧ Realizes P 0 := (
  by
    induction n with
    | zero =>
      exact ⟨∅, rfl, ∅, fun j => by simp [lineCount], rfl⟩
    | succ n ih =>
      obtain ⟨P, hP, h⟩ := ih
      obtain ⟨Q, hQ, h'⟩ := extend h 1
      exact ⟨Q, by omega, h'⟩
)

theorem Lower733.realize (M : Multiset ℕ) (n : ℕ) (hM : ∀ k ∈ M, 3 ≤ k) (hs : M.sum ≤ n) :
    ∃ P : Finset Point, P.card = n ∧ Realizes P M := (
  by
    induction M using Multiset.induction_on generalizing n with
    | empty => exact empty_profile n
    | @cons k M ih =>
      rw [Multiset.sum_cons] at hs
      have hk : 3 ≤ k := hM k (Multiset.mem_cons_self _ _)
      obtain ⟨P, hP, h⟩ := ih (n-k)
        (fun j hj => hM j (Multiset.mem_cons_of_mem hj)) (by omega)
      obtain ⟨Q, hQ, h'⟩ := extend h k
      rw [if_pos hk] at h'
      exact ⟨Q, by omega, h'⟩
)

theorem Lower733.full_profile {M : Multiset ℕ} {n : ℕ} (hM : ∀ k ∈ M, 3 ≤ k) (hs : M.sum ≤ n) :
    ∃ X ∈ allLinesSequences n, Multiset.filter (3 ≤ ·) (X : Multiset ℕ) = M := (
  by
    obtain ⟨P, hP, h⟩ := realize M n hM hs
    let hf : {l : Line | 2 ≤ lineCount P l}.Finite := (use_all_rich_lines P 2 le_rfl).1
    have e : ∀ j : Line, j ∈ hf.toFinset ↔ 2 ≤ lineCount P j := fun j => hf.mem_toFinset
    exact ⟨_, ⟨P, hP, hf.toFinset, e, rfl⟩, recover h e⟩
)

theorem Lower733.count_codes {A B : Type} [Fintype A] [Fintype B] {n : ℕ}
    (key : A → B) (code : A → Multiset ℕ)
    (lo : ∀ a k, k ∈ code a → 3 ≤ k) (hi : ∀ a, (code a).sum ≤ n)
    (dec : ∀ a b, key a = key b → code a = code b → a = b) :
    Fintype.card A ≤ Fintype.card B * (allLinesSequences n).ncard := (
  by
    choose X hx e using fun a => full_profile (lo a) (hi a)
    letI := (finite_both n).1.fintype
    let f : A → B × (allLinesSequences n) := fun a => (key a, ⟨X a, hx a⟩)
    have h : Function.Injective f := by
      intro a b hab
      apply dec a b (congrArg Prod.fst hab)
      have ht : X a = X b := congrArg (fun w => w.2.val) hab
      rw [← e, ← e b, ht]
    simpa only [Fintype.card_prod, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] using Fintype.card_le_of_injective f h
)

theorem Lower733.one_le (n : ℕ) : 1 ≤ (allLinesSequences n).ncard := (
  by
    obtain ⟨X, hx, _⟩ := full_profile (M := 0) (by simp) (n := n) (by simp)
    exact Set.ncard_pos (finite_both n).1 |>.mpr ⟨X, hx⟩
)

theorem Lower733.two_codes {A : Type} [Fintype A] {n : ℕ}
    (u v : A → Multiset ℕ) (hu : Function.Injective u) (hv : Function.Injective v)
    (lu : ∀ a k, k ∈ u a → 3 ≤ k) (lv : ∀ a k, k ∈ v a → 3 ≤ k)
    (hs : ∀ a, (u a).sum + (v a).sum ≤ 2 * n) :
    Fintype.card A ≤ 2 * (allLinesSequences n).ncard := (
  by
    let key : A → Bool := fun a => decide ((u a).sum ≤ n)
    let code : A → Multiset ℕ := fun a => if key a then u a else v a
    rw [← Fintype.card_bool]
    apply count_codes key code
    · intro a
      unfold code
      split
      · exact lu a
      · exact lv a
    · intro a
      have := hs a
      simp only [code, key, decide_eq_true_eq]
      split <;> omega
    · intro a b e h
      simp only [code, e] at h
      split at h
      · exact hu h
      · exact hv h
)

theorem Lower733.partition_bound (n : ℕ) :
    Fintype.card n.Partition ≤ (n / 2 + 1) * (allLinesSequences n).ncard := (
  by
    let key : n.Partition → Fin (n / 2 + 1) :=
      fun p => ⟨p.parts.count 2, by have := sum_parts p; omega⟩
    let code : n.Partition → Multiset ℕ := fun p => p.parts.filter (3 ≤ ·)
    change Fintype.card n.Partition ≤ (n / 2 + 1) * _
    conv_rhs => lhs; rw [← Fintype.card_fin (n / 2 + 1)]
    apply count_codes key code
    · exact fun _ _ hk => (Multiset.mem_filter.mp hk).2
    · intro p
      have := sum_parts p
      unfold code
      omega
    · intro p q hk hc
      have he : p.parts.count 2 = q.parts.count 2 := congrArg Fin.val hk
      have hf : p.parts.count 1 = q.parts.count 1 := by
        have hp := sum_parts p
        have hq := sum_parts q
        unfold code at hc
        rw [he, hc] at hp
        omega
      apply Nat.Partition.ext
      exact (split_parts p).symm.trans
        ((show code p + Multiset.replicate (p.parts.count 2) 2 + Multiset.replicate (p.parts.count 1) 1 =
            code q + Multiset.replicate (q.parts.count 2) 2 + Multiset.replicate (q.parts.count 1) 1
            from by rw [hc, he, hf]).trans (split_parts q))
)

theorem Lower733.rectangle (n r s : ℕ) (hs : r * (s + 6) ≤ 2 * n) :
    (s + r).choose r ≤ 2 * (allLinesSequences n).ncard := (
  by
    let A := Sym (Fin (s + 1)) r
    let f := fun i : Fin (s + 1) => i.val + 3
    let g := fun i : Fin (s + 1) => i.rev.val + 3
    have hf : Function.Injective f := by intro i j h; unfold f at h; omega
    have hg : Function.Injective g := by
      intro i j h
      simp only [g, Fin.val_rev] at h
      omega
    have hcard : Fintype.card A = (s + r).choose r := by
      unfold A
      rw [Sym.card_sym_eq_choose, Fintype.card_fin, show s + 1 + r - 1 = s + r by omega]
    rw [← hcard]
    apply two_codes (fun a : A => a.val.map f) (fun a : A => a.val.map g)
    · exact fun _ _ h => Subtype.ext (Multiset.map_injective hf h)
    · exact fun _ _ h => Subtype.ext (Multiset.map_injective hg h)
    · intro a k h
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp h
      simp [f]
    · intro a k h
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp h
      simp [g]
    · intro a
      have e : (fun i => f i + g i) = fun _ => s + 6 := by
        ext i
        simp only [f, g, Fin.val_rev]
        omega
      rw [← Multiset.sum_map_add, e, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul]
      exact a.property.symm ▸ hs
)

theorem Lower733.square (n r : ℕ) (hs : r * (r + 6) ≤ 2 * n) :
    r.centralBinom ≤ 2 * (allLinesSequences n).ncard := (
  by
    simpa only [Nat.centralBinom, two_mul] using rectangle n r r hs
)

theorem Lower733.four_pow (n r : ℕ) (hr : 4 ≤ r) (hs : r * (r + 6) ≤ 2 * n) :
    4 ^ r < 2 * r * (allLinesSequences n).ncard := (
  by
    apply lt_of_lt_of_le (Nat.four_pow_lt_mul_centralBinom r hr)
    have h := Nat.mul_le_mul_left r (square n r hs)
    rwa [← Nat.mul_assoc, mul_comm r 2] at h
)

theorem Lower733.log_bound {n : ℕ} (hn : 25 ≤ n) :
    Real.sqrt 2 * Real.log 4 * Real.sqrt n - (4 * Real.log 4 + Real.log n) <
      Real.log (allLinesSequences n).ncard := (
  by
    obtain ⟨r, hr, h₁, h₂, h₃⟩ := radius hn
    have hh : (4 : ℝ) ^ r < (n : ℝ) * (allLinesSequences n).ncard := by
      exact_mod_cast lt_of_lt_of_le (four_pow n r hr h₁) (Nat.mul_le_mul_right _ h₂)
    have h := Real.log_lt_log (by positivity) hh
    have hf := one_le n
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)] at h
    linarith [mul_lt_mul_of_pos_right h₃ (Real.log_pos (show (1 : ℝ) < 4 by norm_num))]
)

theorem Lower733.rate_lower {c : ℝ} (hc : c < Real.sqrt 2 * Real.log 4) :
    ∀ᶠ n in atTop, c < rate n := (
  by
    filter_upwards [eventually_ge_atTop 25, log_error.eventually
      (gt_mem_nhds (sub_pos.mpr hc))] with n hn he
    have h : 0 < Real.sqrt n := by positivity
    change (4 * Real.log 4 + Real.log n) / Real.sqrt n < Real.sqrt 2 * Real.log 4 - c at he
    rw [div_lt_iff₀ h] at he
    rw [rate, lt_div_iff₀ h]
    linarith [log_bound hn]
)

theorem Lower733.exp_lower {c : ℝ} (hc : c < Real.sqrt 2 * Real.log 4) :
    ∀ᶠ n : ℕ in atTop, Real.exp (c * Real.sqrt n) < ((allLinesSequences n).ncard : ℝ) := (
  by
    filter_upwards [rate_lower hc, eventually_gt_atTop 0] with n hn hp
    have := one_le n
    exact (Real.lt_log_iff_exp_lt (by positivity)).mp ((lt_div_iff₀ (by positivity : 0 < Real.sqrt n)).mp hn)
)

theorem Lower733.envelope :
    ∃ C : ℝ, 0 < C ∧ Real.sqrt 2 * Real.log 4 ≤ liminf rate atTop ∧
      liminf rate atTop ≤ limsup rate atTop ∧ limsup rate atTop ≤ C := (
  by
    obtain ⟨C, hC, hu⟩ := use_erdos_733
    have h : ∀ᶠ n in atTop, rate n ≤ C := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hp := one_le n
      rw [rate, div_le_iff₀ (by positivity), Real.log_le_iff_le_exp (by positivity)]
      exact le_trans (by exact_mod_cast (finite_both n).2.2) (hu n).2
    have hp : 0 < Real.sqrt 2 * Real.log 4 :=
      mul_pos (by positivity) (Real.log_pos (by norm_num))
    have hb := isBoundedUnder_of_eventually_le h
    have ha := isBoundedUnder_of_eventually_ge ((rate_lower hp).mono fun _ h' => h'.le)
    refine ⟨C, hC, ?_, liminf_le_limsup hb ha, limsup_le_of_le ha.isCoboundedUnder_le h⟩
    apply le_of_forall_lt_imp_le_of_dense
    intro c hc
    exact le_liminf_of_le hb.isCoboundedUnder_ge ((rate_lower hc).mono fun _ h' => h'.le)
)

theorem Lower733.two_sided :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, c < Real.sqrt 2 * Real.log 4 →
      ∀ᶠ n : ℕ in atTop,
        (allLinesSequences n).Finite ∧ (compatibleSequences n).Finite ∧
        Real.exp (c * Real.sqrt n) < ((allLinesSequences n).ncard : ℝ) ∧
        (allLinesSequences n).ncard ≤ (compatibleSequences n).ncard ∧
        ((compatibleSequences n).ncard : ℝ) < Real.exp (C * Real.sqrt n) := (
  by
    obtain ⟨C, hC, hu⟩ := use_erdos_733
    refine ⟨C+1, by positivity, fun c hc => ?_⟩
    filter_upwards [exp_lower hc, eventually_gt_atTop 0] with n he hn
    obtain ⟨hf, hg, hsub⟩ := finite_both n
    exact ⟨hf, hg, he, hsub, lt_of_le_of_lt (hu n).2 (Real.exp_lt_exp.mpr
      (mul_lt_mul_of_pos_right (by linarith) (by positivity)))⟩
)

theorem Lower733.original_estimate :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, (allLinesSequences n).Finite ∧
      Real.exp (c * Real.sqrt n) < ((allLinesSequences n).ncard : ℝ) ∧
      ((allLinesSequences n).ncard : ℝ) < Real.exp (C * Real.sqrt n) := (
  by
    obtain ⟨C, hC, h⟩ := two_sided
    have hp : 0 < Real.sqrt 2 * Real.log 4 :=
      mul_pos (by positivity) (Real.log_pos (by norm_num))
    refine ⟨_, C, half_pos hp, hC, ?_⟩
    filter_upwards [h _ (half_lt_self hp)] with n hn
    obtain ⟨hf, _, hl, hs, hu⟩ := hn
    exact ⟨hf, hl, lt_of_le_of_lt (by exact_mod_cast hs) hu⟩
)
