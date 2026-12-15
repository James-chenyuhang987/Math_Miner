import Reuse

open Finset Filter Real ErdosProblems.P732 Sharp732 PartitionGrowth
open scoped Classical Topology BigOperators

theorem Sharp732.degrees {α ι : Type} [Fintype α] [DecidableEq α]
    (J : Finset ι) (A : ι → Finset α) :
    (∑ x : α, (through J A x).card) = ∑ i ∈ J, (A i).card := (
  by
    simp only [through, card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [← card_filter]; simp
)

theorem Sharp732.moment {α ι : Type} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (J : Finset ι) (A : ι → Finset α) (h : ∀ i j, i ≠ j → (A i ∩ A j).card ≤ 1) :
    (∑ x : α, (through J A x).card ^ 2) ≤ (∑ i ∈ J, (A i).card) + J.card ^ 2 := (
  by
    have diag (x : α) : (through J A x).card ^ 2 =
        ∑ i ∈ J, ∑ j ∈ J, if x ∈ A i ∩ A j then 1 else 0 := by
      simp only [sq, through, card_filter, sum_mul, mul_sum, mem_inter]
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      split_ifs <;> simp_all only [mul_one, mul_zero] <;> tauto
    simp_rw [diag]
    rw [sum_comm]
    calc
      _ ≤ ∑ i ∈ J, ((A i).card + J.card) := by
        apply sum_le_sum
        intro i hi
        rw [sum_comm]
        calc
          _ ≤ ∑ j ∈ J, ((if j = i then (A i).card else 0) + 1) := by
            apply sum_le_sum
            intro j hj
            rw [← card_filter, show univ.filter (fun x => x ∈ A i ∩ A j) = A i ∩ A j by ext; simp]
            by_cases hij : i = j
            · subst j; simp
            · simpa [Ne.symm hij] using h i j hij
          _ = _ := by simp [sum_add_distrib, hi]
      _ = _ := by simp [sum_add_distrib, sq]
)

theorem Sharp732.remove_quadratic {n s k S : ℕ} (h : n ≤ s^2)
    (hu : S^2 ≤ n*(S+k^2)) : S ≤ k*s+n := (
  by
    have H : n*k^2 ≤ (k*s)^2 := by
      rw [mul_pow, mul_comm]
      exact Nat.mul_le_mul_left _ h
    by_contra! hc
    have hpos : 0 < S := by omega
    have ht := Nat.mul_lt_mul_of_pos_right hc hpos
    have hz := Nat.mul_le_mul_left (k*s) (show k*s ≤ S by omega)
    nlinarith only [ht, H, hu, hz]
)

theorem Sharp732.weight {n : ℕ} {xs : List ℕ} (hx : BlockCompatibleSequence n xs)
    (f : ℕ → ℕ) : (∑ k ∈ range (n+1), xs.count k * f k) = ∑ i, f (xs.get i) := (
  by
    have bound (k : ℕ) (hk : k ∈ xs) : k ∈ range (n+1) := by
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hk
      exact mem_range.mpr (Nat.lt_succ_of_le (hi ▸ (hx.1.2 i).2))
    have aux (ys : List ℕ) (h : ∀ k ∈ ys, k ∈ range (n+1)) :
        (∑ k ∈ range (n+1), ys.count k * f k) = (ys.map f).sum := by
      induction ys with
      | nil => simp
      | cons a ys ih =>
        have ha := h a (by simp)
        simp only [List.count_cons, beq_iff_eq, add_mul, sum_add_distrib, List.map_cons,
          List.sum_cons, ih (fun k hk => h k (by simp [hk]))]
        simp [ite_mul, ha, add_comm]
    rw [aux xs bound, ← List.sum_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
)

theorem Sharp732.base_positive (s k : ℕ) : 0 < base s k := (
  by
    unfold base
    split <;> exact Nat.succ_pos _
)

theorem Sharp732.symbol_inj (s j k : ℕ) (h : symbol s j = symbol s k) : j = k := (
  by
    unfold symbol at h
    split_ifs at h <;> omega
)

theorem Sharp732.symbol_min (s : ℕ) {k : ℕ} (hk : 2 ≤ k) : 2 ≤ symbol s k := (
  by
    unfold symbol
    split <;> omega
)

theorem Sharp732.quotient_cost {n s : ℕ} (hn : n ≤ s^2) (m k : ℕ) :
    m / base s k * symbol s k * n ≤ 2*(m*k^2 + m*(k-s)*n) := (
  by
    by_cases h : k ≤ s
    · simp only [symbol, if_pos h, Nat.sub_eq_zero_of_le h, mul_zero, zero_mul, add_zero]
      by_cases hk : k = 0
      · simp [hk]
      have hb : n ≤ base s k * k := by
        rw [base, if_pos h, add_mul, one_mul]
        exact hn.trans (Nat.lt_div_mul_add (a := s^2) (b := k) (Nat.pos_of_ne_zero hk) |>.le)
      calc
        _ ≤ m / base s k * (2*k) * (base s k * k) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le ..)) hb
        _ = 2*(m / base s k * base s k * k^2) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _))
    · simp only [symbol, if_neg h, base, Nat.div_one]
      nlinarith
)

theorem Sharp732.packet_weight (n s : ℕ) (xs : List ℕ) :
    (packet n s xs).sum = ∑ k ∈ range (n+1), xs.count k / base s k * symbol s k := (
  by
    change Multiset.sumAddMonoidHom (∑ k ∈ range (n+1),
      Multiset.replicate (xs.count k / base s k) (symbol s k)) = _
    rw [map_sum]
    apply sum_congr rfl
    intro k _
    exact (Multiset.sum_replicate _ _).trans (Nat.nsmul_eq_mul ..)
)

theorem Sharp732.pad {M : ℕ} (w : Multiset ℕ) (h : w.sum ≤ M) :
    ∃ p : M.Partition, ∀ k : ℕ, 2 ≤ k → p.parts.count k = w.count k := (
  by
    let A := w + Multiset.replicate (M - w.sum) 1
    have e : A.sum = M := by simp [A, Multiset.sum_replicate, Nat.add_sub_of_le h]
    refine ⟨Nat.Partition.ofSums M A e, fun k hk => ?_⟩
    have hn : k ≠ 0 := by omega
    have hn' : k ≠ 1 := by omega
    simp [Nat.Partition.ofSums, A, Multiset.count_replicate, hn,
      Ne.symm hn']
)

theorem Sharp732.radix_count (s : ℕ) :
    Fintype.card (∀ i : Fin s, Fin (base s (i.val+1))) * s.factorial ≤ (2*s^2)^s := (
  by
    simp only [Fintype.card_pi, Fintype.card_fin]
    rw [← prod_range_add_one_eq_factorial, ← Fin.prod_univ_eq_prod_range, ← prod_mul_distrib]
    calc
      _ ≤ ∏ _ : Fin s, 2*s^2 := by
        apply prod_le_prod (fun _ _ => Nat.zero_le _)
        intro i _
        have h : i.val+1 ≤ s := i.isLt
        rw [base, if_pos h, add_mul, one_mul]
        have h2 := Nat.div_mul_le_self (s^2) (i.val+1)
        nlinarith [Nat.le_self_pow (show 2 ≠ 0 by decide) s]
      _ = _ := by simp
)

theorem Sharp732.root_infty :
    Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop := (
  by
    exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
)

theorem Sharp732.swallow {r : ℝ} (hr : 0 < r) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, B < r*log n := (
  by
    exact ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hr).eventually
      (eventually_gt_atTop B)
)

theorem Sharp732.round_bound {x s : ℝ} (hx : 1 ≤ x) (hs : 1 ≤ s) (hr : s ≤ x+1) :
    s*log (2*s) + s ≤ x*(log x + 2*log 4 + 3) := (
  by
    have xp : 0 < x := by linarith
    have h1 : 2*s ≤ 4*x := by linarith
    have h2 : 0 ≤ log (2*s) := Real.log_nonneg (by linarith)
    calc
      _ ≤ (x+1)*log (4*x) + (x+1) := add_le_add
        (mul_le_mul hr (log_le_log (by linarith) h1) h2 (by linarith)) hr
      _ ≤ _ := by
        rw [Real.log_mul (by norm_num) xp.ne']
        nlinarith [log_le_sub_one_of_pos xp, mul_nonneg (sub_nonneg.mpr hx)
          (Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num))]
)

theorem Sharp732.scale_prime {u : ℝ} (hu : 0 < u) :
    Tendsto (fun x : ℝ => Chebyshev.theta (u*x) / x) atTop (𝓝 u) := (
  by
    have h : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1) := by
      exact (Asymptotics.isEquivalent_iff_tendsto_one
        (show ∀ᶠ x : ℝ in atTop, id x ≠ 0 from (eventually_gt_atTop 0).mono
          (fun _ hx => ne_of_gt hx))).mp theta
    have H := (h.comp (tendsto_id.const_mul_atTop hu)).mul_const u
    rw [one_mul] at H
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [Function.comp_apply, id_eq]
    field_simp
)

theorem Sharp732.from_prime {n q : ℕ} (hq : q.Prime) (hs : q^2+q+1 ≤ n) :
    (q:ℝ)^(q-2) ≤ countLists n := (
  by
    have hpp : PrimePower q := ⟨q, 1, hq, by decide, (pow_one _).symm⟩
    have h := (projective q hpp).trans
      (extend hs (by have := hq.two_le; omega))
    unfold countLists
    exact (power q hq.two_le).trans (by exact_mod_cast h)
)

theorem Sharp732.square_mass {n : ℕ} {xs : List ℕ} (hx : BlockCompatibleSequence n xs) :
    (∑ i : Fin xs.length, xs.get i ^ 2) ≤ 2*n^2 := (
  by
    obtain ⟨_, α, inst, dec, ha, D, ht⟩ := hx
    let B := through univ D.block
    have hh (x y : α) (hxy : x ≠ y) : (B x ∩ B y).card ≤ 1 := by
      obtain ⟨i, _, hu⟩ := D.pair_unique hxy
      apply card_le_one.mpr
      intro j hj k hk
      simp only [B, through, mem_inter, mem_filter, mem_univ, true_and] at hj hk
      exact (hu j hj).trans (hu k hk).symm
    have eq (i : Fin xs.length) : through univ B i = D.block i := by
      ext x
      simp [B, through]
    have H := Sharp732.moment univ B hh
    rw [← Sharp732.degrees univ B, card_univ, ha] at H
    simp_rw [eq, ht] at H
    have hlow : 2 * (∑ i, xs.get i) ≤ ∑ i, (xs.get i)^2 := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => by rw [sq]; exact Nat.mul_le_mul_right _ (ht i ▸ D.block_card_ge_two i)
    omega
)

theorem Sharp732.excess_mass {n s : ℕ} {xs : List ℕ}
    (hx : BlockCompatibleSequence n xs) (hs : n ≤ s^2) : excess s xs ≤ n := (
  by
    obtain ⟨_, α, inst, dec, ha, D, ht⟩ := hx
    let J := univ.filter (fun i => s < xs.get i)
    have eq : excess s xs + J.card*s = ∑ i ∈ J, (D.block i).card := by
      have hx : excess s xs = ∑ i ∈ J, (xs.get i - s) := by
        refine (sum_subset (subset_univ J) ?_).symm
        intro i _ hi
        simp only [J, mem_filter, mem_univ, true_and, not_lt] at hi
        exact Nat.sub_eq_zero_of_le hi
      rw [hx, ← Nat.nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
      exact sum_congr rfl fun i hi => by rw [ht, Nat.sub_add_cancel (le_of_lt (mem_filter.mp hi).2)]
    apply Nat.le_of_add_le_add_right (b := J.card*s)
    rw [eq, add_comm n]
    apply Sharp732.remove_quadratic hs
    have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset α) (fun _ => 1)
      (fun x => (through J D.block x).card)
    simp only [one_mul, one_pow, sum_const, card_univ, smul_eq_mul, mul_one, ha, Sharp732.degrees] at cs
    exact cs.trans (Nat.mul_le_mul_left n
      (Sharp732.moment J D.block (meet D)))
)

theorem Sharp732.packet_count {n s k : ℕ} (xs : List ℕ) (hk : k ≤ n) :
    (packet n s xs).count (symbol s k) = xs.count k / base s k := (
  by
    change (Multiset.countAddMonoidHom (symbol s k)) (∑ j ∈ range (n+1),
      Multiset.replicate (xs.count j / base s j) (symbol s j)) = _
    rw [map_sum, sum_eq_single k]
    · exact Multiset.count_replicate_self ..
    · intro j _ hj
      exact Multiset.count_eq_zero.mpr (fun h =>
        hj (Sharp732.symbol_inj s j k (Multiset.eq_of_mem_replicate h).symm))
    · exact fun h => (h (mem_range.mpr (Nat.lt_succ_of_le hk))).elim
)

theorem Sharp732.radix_exp {s : ℕ} (hs : 0 < s) :
    (Fintype.card (∀ i : Fin s, Fin (base s (i.val+1))) : ℝ) ≤
      (2*(s:ℝ))^s * exp s := (
  by
    calc
      _ ≤ (2*(s:ℝ)^2)^s / (s.factorial:ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Sharp732.radix_count s
      _ = (2*(s:ℝ))^s * ((s:ℝ)^s / (s.factorial:ℝ)) := by
        rw [← mul_div_assoc, ← mul_pow]
        ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (by positivity) _) (by positivity)
)

theorem Sharp732.short_interval {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ x : ℝ in atTop, ∃ q : ℕ, q.Prime ∧ a*x < q ∧ (q:ℝ) ≤ b*x := (
  by
    have hb := ha.trans hab
    filter_upwards [eventually_gt_atTop 0, (Sharp732.scale_prime ha).eventually_lt
      (Sharp732.scale_prime hb) hab] with x hx h
    by_contra! hno
    have he : (Icc 0 ⌊a*x⌋₊).filter Nat.Prime = (Icc 0 ⌊b*x⌋₊).filter Nat.Prime := by
      ext q
      simp only [mem_filter, mem_Icc, Nat.zero_le, true_and, Nat.le_floor_iff (mul_pos ha hx).le,
        Nat.le_floor_iff (mul_pos hb hx).le]
      constructor
      · exact fun h => ⟨h.1.trans (mul_le_mul_of_nonneg_right hab.le hx.le), h.2⟩
      · exact fun h => ⟨le_of_not_gt (fun ht => (hno q h.2 ht).not_ge h.1), h.2⟩
    simp only [Chebyshev.theta_eq_sum_Icc, he, lt_self_iff_false] at h
)

theorem Sharp732.budget {n s : ℕ} {xs : List ℕ} (hx : BlockCompatibleSequence n xs)
    (hn : 0 < n) (hs : n ≤ s^2) : (packet n s xs).sum ≤ 6*n := (
  by
    apply Nat.le_of_mul_le_mul_right _ hn
    rw [Sharp732.packet_weight, sum_mul]
    calc
      _ ≤ ∑ k ∈ range (n+1), 2*(xs.count k * k^2 + xs.count k *
          (k-s)*n) := sum_le_sum fun k _ => Sharp732.quotient_cost hs _ _
      _ = 2*((∑ i, xs.get i ^ 2) + excess s xs * n) := by
        rw [← mul_sum, sum_add_distrib, ← sum_mul, Sharp732.weight hx (fun k => k^2),
          Sharp732.weight hx (fun k => k-s)]
        rfl
      _ ≤ 2*(2*n^2 + n*n) := Nat.mul_le_mul_left _ (Nat.add_le_add (Sharp732.square_mass hx)
          (Nat.mul_le_mul_right n (Sharp732.excess_mass hx hs)))
      _ = _ := by ring
)

theorem Sharp732.plane_scale {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∀ᶠ n : ℕ in atTop, ∃ q : ℕ, q.Prime ∧ q^2+q+1 ≤ n ∧ a*√(n:ℝ)+2 ≤ q := (
  by
    obtain ⟨b, hab, hb⟩ := exists_between ha'
    obtain ⟨c, hbc, hc⟩ := exists_between hb
    have hi := Sharp732.root_infty.eventually (Sharp732.short_interval (ha.trans hab) hbc)
    have aux {u : ℝ} (h : 0 < u) : ∀ᶠ n : ℕ in atTop, 2 < u*√(n:ℝ) :=
      (Sharp732.root_infty.const_mul_atTop h).eventually (eventually_gt_atTop 2)
    filter_upwards [hi, aux (sub_pos.mpr hab), aux (sub_pos.mpr hc)] with n hi hl hr
    obtain ⟨q, hq, hlo, hhi⟩ := hi
    refine ⟨q, hq, ?_, by linarith⟩
    have t : (q:ℝ)+1 ≤ √(n:ℝ) := by linarith
    have ub : (q:ℝ)^2+q+1 ≤ n := by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
    exact_mod_cast ub
)

theorem Sharp732.encoded {n s : ℕ} (hn : 0 < n) (hs : n ≤ s^2) :
    Set.ncard {xs : List ℕ | BlockCompatibleSequence n xs} ≤
      Fintype.card (∀ i : Fin s, Fin (base s (i.val+1))) * Fintype.card (6*n).Partition := (
  by
    let M := 6*n
    let R := ∀ i : Fin s, Fin (base s (i.val+1))
    let digit (x : Family n) : R := fun i =>
      ⟨x.val.count (i.val+1) % base s (i.val+1), Nat.mod_lt _ (Sharp732.base_positive _ _)⟩
    have box (x : Family n) := Sharp732.pad (packet n s x.val) (Sharp732.budget x.2 hn hs)
    choose p hp using box
    let f (x : Family n) : R × M.Partition := (digit x, p x)
    have sorted (x : Family n) : x.val.SortedGE := by
      apply List.sortedGE_iff_getElem_ge_getElem_of_le.mpr
      intro i j hi hj hji
      exact x.2.1.1 ⟨j, hj⟩ ⟨i, hi⟩ hji
    have bounds (x : Family n) (k : ℕ) (h : k ∈ x.val) : 2 ≤ k ∧ k ≤ n := by
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp h
      exact x.2.1.2 i
    have inj : Function.Injective f := by
      intro x y he
      have hr : digit x = digit y := congrArg Prod.fst he
      have hm : p x = p y := congrArg Prod.snd he
      apply Subtype.ext
      refine List.Perm.eq_of_sortedGE (sorted x) (sorted y) (List.perm_iff_count.mpr ?_)
      intro k
      by_cases hk : 2 ≤ k ∧ k ≤ n
      · have eq : x.val.count k / base s k = y.val.count k / base s k := by
          rw [← Sharp732.packet_count x.val hk.2, ← Sharp732.packet_count y.val hk.2,
            ← hp x _ (Sharp732.symbol_min s hk.1), ← hp y _ (Sharp732.symbol_min s hk.1), hm]
        have modsame : x.val.count k % base s k = y.val.count k % base s k := by
          by_cases hks : k ≤ s
          · let i : Fin s := ⟨k-1, by omega⟩
            have hk' : i.val+1 = k := by dsimp [i]; omega
            simpa only [digit, hk'] using congrArg Fin.val (congrFun hr i)
          · simp [base, hks, Nat.mod_one]
        exact (Nat.mod_add_div (x.val.count k) (base s k)).symm.trans
          (by rw [modsame, eq, Nat.mod_add_div])
      · have hx : k ∉ x.val := fun h => hk (bounds x k h)
        have hy : k ∉ y.val := fun h => hk (bounds y k h)
        rw [List.count_eq_zero_of_not_mem hx, List.count_eq_zero_of_not_mem hy]
    have hc := Nat.card_le_card_of_injective f inj
    change Nat.card {xs : List ℕ | BlockCompatibleSequence n xs} ≤ _ at hc
    rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_prod] at hc
    exact hc
)

theorem Sharp732.linear_lower {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∀ᶠ n : ℕ in atTop, exp (√(n:ℝ) * (a/2 * log n + a*log a)) ≤ countLists n := (
  by
    filter_upwards [Sharp732.plane_scale ha ha', eventually_gt_atTop 0] with n he hn
    obtain ⟨q, hq, hs, hq'⟩ := he
    have hpos : 0 < (q:ℝ) := by exact_mod_cast hq.pos
    have hlog : 0 ≤ log (q:ℝ) := log_nonneg (by exact_mod_cast hq.pos)
    have hlo : a*√(n:ℝ) ≤ ((q-2:ℕ):ℝ) := by
      rw [Nat.cast_sub hq.two_le, Nat.cast_ofNat]
      linarith
    refine le_trans ?_ (Sharp732.from_prime hq hs)
    rw [← exp_log hpos, ← exp_nat_mul, exp_le_exp]
    calc
      _ = a*√(n:ℝ) * log (a*√(n:ℝ)) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity)]
        ring
      _ ≤ a*√(n:ℝ) * log (q:ℝ) :=
        mul_le_mul_of_nonneg_left (log_le_log (by positivity) (by linarith)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hlo hlog
)

theorem Sharp732.explicit {n s : ℕ} (hn : 0 < n) (hs : n ≤ s^2) :
    countLists n ≤ exp ((s:ℝ)*log (2*s) + s + π * √(2/3) * √(6*(n:ℝ))) := (
  by
    have sp : 0 < s := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hs; omega
    have ep := partitions (n := 6*n) (by positivity)
    unfold PartitionGrowth.p at ep
    push_cast at ep
    rw [exp_add, exp_add, exp_nat_mul, exp_log (by positivity)]
    refine le_trans (b := (Fintype.card (∀ i : Fin s, Fin (base s (i.val+1))) : ℝ) *
        (Fintype.card (6*n).Partition : ℝ)) ?_ ?_
    · unfold countLists
      exact_mod_cast Sharp732.encoded hn hs
    · exact mul_le_mul (Sharp732.radix_exp sp) ep.le (by positivity) (by positivity)
)

theorem Sharp732.below {c : ℝ} (hc : c < 1/2) :
    ∀ᶠ n : ℕ in atTop, exp (c*√(n:ℝ)*log n) < countLists n := (
  by
    obtain ⟨a, ha, h'⟩ := exists_between (show max 0 (2*c) < (1:ℝ) by
      rw [max_lt_iff]; constructor <;> linarith)
    obtain ⟨hp, hc'⟩ := max_lt_iff.mp ha
    filter_upwards [Sharp732.linear_lower hp h',
      Sharp732.swallow (show 0 < a/2-c by linarith) (-(a*log a)),
      eventually_gt_atTop 0] with n hu hd hn
    apply lt_of_lt_of_le _ hu
    rw [exp_lt_exp, mul_comm c, mul_assoc]
    apply mul_lt_mul_of_pos_left _ (by positivity)
    linarith
)

theorem Sharp732.linear_upper {n : ℕ} (hn : 0 < n) :
    countLists n ≤ exp (√(n:ℝ) * (log n / 2 + 2*log 4 + 3 + 2*π)) := (
  by
    let s := ⌈√(n:ℝ)⌉₊
    have hx : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
    have hs : √(n:ℝ) ≤ (s:ℝ) := Nat.le_ceil _
    have hb : (n:ℝ) ≤ (s:ℝ)^2 := by
      simpa only [Real.sq_sqrt (Nat.cast_nonneg n)] using (pow_le_pow_left₀ (by positivity) hs 2)
    have hh := Sharp732.round_bound hx (hx.trans hs) (Nat.ceil_lt_add_one (by positivity)).le
    rw [Real.log_sqrt (by positivity)] at hh
    refine (Sharp732.explicit hn (show n ≤ s^2 by exact_mod_cast hb)).trans (exp_le_exp.mpr ?_)
    have he : π * √(2/3) * √(6*(n:ℝ)) = √(n:ℝ)*(2*π) := by
      rw [Real.sqrt_mul (show (0:ℝ) ≤ 6 by norm_num), ← mul_assoc,
        mul_assoc π, ← Real.sqrt_mul (by norm_num)]
      norm_num
      ring
    rw [he, mul_add (√(n:ℝ)) _ (2*π)]
    exact add_le_add hh le_rfl
)

theorem Sharp732.above {c : ℝ} (hc : 1/2 < c) :
    ∀ᶠ n : ℕ in atTop, countLists n < exp (c*√(n:ℝ)*log n) := (
  by
    filter_upwards [Sharp732.swallow (sub_pos.mpr hc) (2*log 4 + 3 + 2*π),
      eventually_gt_atTop 0] with n hd hn
    apply lt_of_le_of_lt (Sharp732.linear_upper hn)
    rw [exp_lt_exp, mul_comm c, mul_assoc]
    apply mul_lt_mul_of_pos_left _ (by positivity)
    linarith
)

theorem Sharp732.exact_constant :
    Tendsto normalized atTop (𝓝 (1/2)) := (
  by
    have hpos : ∀ᶠ n : ℕ in atTop, 0 < √(n:ℝ) * log n := by
      filter_upwards [eventually_gt_atTop 1] with n hn
      exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.log_pos (by exact_mod_cast hn))
    apply tendsto_order.2
    constructor
    · intro a ha
      filter_upwards [Sharp732.below ha, hpos] with n hl hp
      rw [normalized, lt_div_iff₀ hp, ← mul_assoc]
      exact (lt_log_iff_exp_lt ((exp_pos _).trans hl)).mpr hl
    · intro b hb
      filter_upwards [Sharp732.above hb, Sharp732.below (show (0:ℝ) < 1/2 by norm_num),
        hpos] with n hu hl hp
      rw [normalized, div_lt_iff₀ hp, ← mul_assoc]
      exact (log_lt_iff_lt_exp ((exp_pos _).trans hl)).mpr hu
)
