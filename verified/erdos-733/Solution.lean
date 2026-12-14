import Reuse

open Erdos733 EuclideanGeometry Miner733

theorem Miner733.encodeCappedDyadicMultiset_injective {b : ℕ} {cap : Fin b → ℕ} :
    Function.Injective (encodeCappedDyadicMultiset (b := b) (cap := cap)) := (
  by
    intro M N hcode
    apply Subtype.ext
    have hbuckets : ∀ i : Fin b, dyadicBucket i M.1 = dyadicBucket i N.1 := by
      intro i
      have hi := congrFun hcode i
      have hval : paddedDyadicBucket i M.1 (cap i) =
          paddedDyadicBucket i N.1 (cap i) := by
        exact congrArg Sym.toMultiset hi
      have hrelabel : relabelDyadicBucket i M.1 = relabelDyadicBucket i N.1 := by
        rw [← filter_paddedDyadicBucket i M.1 (cap i),
          ← filter_paddedDyadicBucket i N.1 (cap i), hval]
      have hdecoded := congrArg (Multiset.map (decodeDyadicLabel i)) hrelabel
      simpa only [map_decode_relabelDyadicBucket] using hdecoded
    ext x
    by_cases hx : ∃ i : Fin b, InDyadicBucket i x
    · obtain ⟨i, hi⟩ := hx
      have hcount := congrArg (Multiset.count x) (hbuckets i)
      simpa only [dyadicBucket, Multiset.count_filter_of_pos hi] using hcount
    · have hxM : x ∉ M.1 := by
        intro hxM
        exact hx (M.2.1 x hxM)
      have hxN : x ∉ N.1 := by
        intro hxN
        exact hx (N.2.1 x hxN)
      simp [Multiset.count_eq_zero_of_notMem, hxM, hxN]
)

theorem Miner733.choose_dyadicAnalyticCap_le_exp (A n i : ℕ) :
    (((dyadicScale i + dyadicAnalyticCap A n i).choose
      (dyadicAnalyticCap A n i) : ℕ) : ℝ) ≤
      Real.exp (dyadicAnalyticExponent A n i) := (
  by
    let q := dyadicScale i
    let c := dyadicAnalyticCap A n i
    have hq : 0 < q := dyadicScale_pos i
    by_cases hc : c = 0
    · simp [dyadicAnalyticExponent, c, hc]
    · have hcpos : 0 < c := Nat.pos_of_ne_zero hc
      by_cases hlo : q ^ 2 ≤ n
      · change (((q + c).choose c : ℕ) : ℝ) ≤
          Real.exp (dyadicAnalyticExponent A n i)
        rw [← Nat.choose_symm_add]
        simpa [dyadicAnalyticExponent, q, c, hc, hlo] using
          (choose_cast_le_exp_rpow (q + c) q hq (Nat.le_add_right q c)
            (by norm_num : (0 : ℝ) < 1 / 8))
      · simpa [dyadicAnalyticExponent, q, c, hc, hlo] using
          (choose_cast_le_exp_rpow (q + c) c hcpos (Nat.le_add_left c q)
            (by norm_num : (0 : ℝ) < 1 / 4))
)

theorem Miner733.dyadicAnalyticExponent_le_low (A n i : ℕ)
    (hlo : dyadicScale i ^ 2 ≤ n) :
    dyadicAnalyticExponent A n i ≤
      8 * (Real.exp 1 * ((A : ℝ) + 1)) ^ (1 / 8 : ℝ) *
        (n : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (dyadicScale i) := (
  by
    let q := dyadicScale i
    let c := dyadicAnalyticCap A n i
    have hq : 0 < q := dyadicScale_pos i
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have hloR : (q : ℝ) ^ 2 ≤ n := by exact_mod_cast hlo
    by_cases hc : c = 0
    · rw [show dyadicAnalyticExponent A n i = 0 by
        simp [dyadicAnalyticExponent, c, hc]]
      positivity
    · have hcR : (c : ℝ) ≤ (A : ℝ) * (n : ℝ) ^ 2 / q ^ 3 := by
        rw [show c = A * n ^ 2 / q ^ 3 by
          dsimp [c, q]
          exact dyadicAnalyticCap_of_sq_le hlo]
        calc
          ((A * n ^ 2 / q ^ 3 : ℕ) : ℝ) ≤
              ((A * n ^ 2 : ℕ) : ℝ) / (q ^ 3 : ℕ) := Nat.cast_div_le
          _ = (A : ℝ) * (n : ℝ) ^ 2 / q ^ 3 := by norm_num
      have hcMul : (c : ℝ) * q ^ 3 ≤ A * (n : ℝ) ^ 2 := by
        calc
          (c : ℝ) * q ^ 3 ≤
              ((A : ℝ) * n ^ 2 / q ^ 3) * q ^ 3 :=
            mul_le_mul_of_nonneg_right hcR (by positivity)
          _ = A * n ^ 2 := by field_simp
      have hq4 : (q : ℝ) ^ 4 ≤ (n : ℝ) ^ 2 := by nlinarith
      have hsum : ((q : ℝ) + c) * q ^ 3 ≤
          ((A : ℝ) + 1) * n ^ 2 := by nlinarith
      have hratio : (((q + c : ℕ) : ℝ) / q) ≤
          ((A : ℝ) + 1) * n ^ 2 / q ^ 4 := by
        rw [div_le_div_iff₀ hqR (pow_pos hqR 4)]
        have := mul_le_mul_of_nonneg_right hsum hqR.le
        norm_num at this ⊢
        nlinarith
      have hbase : Real.exp 1 * (((q + c : ℕ) : ℝ) / q) ≤
          Real.exp 1 * (((A : ℝ) + 1) * n ^ 2 / q ^ 4) :=
        mul_le_mul_of_nonneg_left hratio (Real.exp_pos 1).le
      have hrpow := Real.rpow_le_rpow (by positivity) hbase
        (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [show dyadicAnalyticExponent A n i =
          (q : ℝ) *
            ((Real.exp 1 * (((q + c : ℕ) : ℝ) / q)) ^ (1 / 8 : ℝ) /
              (1 / 8 : ℝ)) by
        simp only [dyadicAnalyticExponent, q, c, hc, if_false, hlo, if_true]
        field_simp]
      calc
        (q : ℝ) *
            ((Real.exp 1 * (((q + c : ℕ) : ℝ) / q)) ^ (1 / 8 : ℝ) /
              (1 / 8 : ℝ)) ≤
            q * ((Real.exp 1 * (((A : ℝ) + 1) * n ^ 2 / q ^ 4)) ^
              (1 / 8 : ℝ) / (1 / 8 : ℝ)) := by gcongr
        _ = 8 * (Real.exp 1 * ((A : ℝ) + 1)) ^ (1 / 8 : ℝ) *
            (n : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt q := by
          rw [show Real.exp 1 * (((A : ℝ) + 1) * n ^ 2 / q ^ 4) =
              (Real.exp 1 * ((A : ℝ) + 1)) * n ^ 2 / q ^ 4 by ring,
            rpow_one_eighth_mul_sq_div_fourth (by positivity) (Nat.cast_nonneg n) hqR]
          have hsqrt : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hqR).ne'
          have hsquare := Real.sq_sqrt hqR.le
          have hqdiv : (q : ℝ) / Real.sqrt q = Real.sqrt q := by
            rw [div_eq_iff hsqrt]
            nlinarith
          field_simp [hsqrt]
          rw [← hsquare]
          rw [Real.sqrt_sq (Real.sqrt_nonneg q)]
          ring
)

theorem Miner733.dyadicAnalyticExponent_le_high (A n i : ℕ) (hA : 1 ≤ A)
    (hhi : n < dyadicScale i ^ 2) :
    dyadicAnalyticExponent A n i ≤
      4 * (A : ℝ) * (3 * Real.exp 1) ^ (1 / 4 : ℝ) *
        (n : ℝ) ^ (3 / 4 : ℝ) / Real.sqrt (dyadicScale i) := (
  by
    let q := dyadicScale i
    let c := dyadicAnalyticCap A n i
    have hq : 0 < q := dyadicScale_pos i
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    by_cases hc : c = 0
    · rw [show dyadicAnalyticExponent A n i = 0 by
        simp [dyadicAnalyticExponent, c, hc]]
      positivity
    · have hcpos : 0 < c := Nat.pos_of_ne_zero hc
      have hcEq : c = A * n / q := by
        dsimp [c, q]
        exact dyadicAnalyticCap_of_lt_sq hhi
      have hqle : q ≤ A * n := by
        by_contra hnot
        have hlt : A * n < q := Nat.lt_of_not_ge hnot
        have hz : A * n / q = 0 := Nat.div_eq_of_lt hlt
        omega
      have hn : 0 < n := by
        by_contra hn0
        have : n = 0 := Nat.eq_zero_of_not_pos hn0
        subst n
        have hczero : c = 0 := by simpa using hcEq
        exact hc hczero
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      have hcR : (c : ℝ) ≤ (A : ℝ) * n / q := by
        rw [hcEq]
        calc
          ((A * n / q : ℕ) : ℝ) ≤ ((A * n : ℕ) : ℝ) / q := Nat.cast_div_le
          _ = (A : ℝ) * n / q := by norm_num
      have hfloor : A * n < (c + 1) * q := by
        rw [← Nat.div_lt_iff_lt_mul hq]
        rw [← hcEq]
        omega
      have hfloorR : (A : ℝ) * n < 2 * c * q := by
        exact_mod_cast (hfloor.trans_le (by
          have hc1 : c + 1 ≤ 2 * c := by omega
          exact Nat.mul_le_mul_right q hc1))
      have hratio : (((q + c : ℕ) : ℝ) / c) ≤
          3 * (q : ℝ) ^ 2 / n := by
        rw [div_le_div_iff₀ (by exact_mod_cast hcpos) hnR]
        have hAreal : (1 : ℝ) ≤ A := by exact_mod_cast hA
        have hhiR : (n : ℝ) ≤ q ^ 2 := by exact_mod_cast hhi.le
        have hqc : (q : ℝ) * n ≤ 2 * c * q ^ 2 := by
          have hAn : (n : ℝ) ≤ A * n := by nlinarith
          have := hAn.trans hfloorR.le
          nlinarith
        norm_num at hqc ⊢
        nlinarith
      have hbase : Real.exp 1 * (((q + c : ℕ) : ℝ) / c) ≤
          Real.exp 1 * (3 * (q : ℝ) ^ 2 / n) :=
        mul_le_mul_of_nonneg_left hratio (Real.exp_pos 1).le
      have hrpow := Real.rpow_le_rpow (by positivity) hbase
        (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [show dyadicAnalyticExponent A n i =
          (c : ℝ) *
            ((Real.exp 1 * (((q + c : ℕ) : ℝ) / c)) ^ (1 / 4 : ℝ) /
              (1 / 4 : ℝ)) by
        simp only [dyadicAnalyticExponent, q, c, hc, if_false,
          Nat.not_le_of_lt hhi, if_false]
        field_simp]
      calc
        (c : ℝ) *
            ((Real.exp 1 * (((q + c : ℕ) : ℝ) / c)) ^ (1 / 4 : ℝ) /
              (1 / 4 : ℝ)) ≤
            c * ((Real.exp 1 * (3 * (q : ℝ) ^ 2 / n)) ^ (1 / 4 : ℝ) /
              (1 / 4 : ℝ)) := by gcongr
        _ ≤ ((A : ℝ) * n / q) *
            ((Real.exp 1 * (3 * (q : ℝ) ^ 2 / n)) ^ (1 / 4 : ℝ) /
              (1 / 4 : ℝ)) := by gcongr
        _ = 4 * (A : ℝ) * (3 * Real.exp 1) ^ (1 / 4 : ℝ) *
            (n : ℝ) ^ (3 / 4 : ℝ) / Real.sqrt q := by
          rw [show Real.exp 1 * (3 * (q : ℝ) ^ 2 / n) =
              (3 * Real.exp 1) * q ^ 2 / n by ring,
            rpow_one_fourth_mul_sq_div (by positivity) hqR.le hnR]
          have hsqrt : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hqR).ne'
          have hsquare := Real.sq_sqrt hqR.le
          have hn14 : (n : ℝ) ^ (1 / 4 : ℝ) ≠ 0 :=
            (Real.rpow_pos_of_pos hnR _).ne'
          have hnpow : (n : ℝ) ^ (3 / 4 : ℝ) *
              n ^ (1 / 4 : ℝ) = n := by
            rw [← Real.rpow_add hnR]
            norm_num
          field_simp [hsqrt, hn14]
          rw [← hsquare]
          rw [Real.sqrt_sq (Real.sqrt_nonneg q)]
          nlinarith
)

theorem Miner733.sum_low_sqrt_dyadicScale (n b : ℕ) :
    ∑ i ∈ Finset.range b,
        (if dyadicScale i ^ 2 ≤ n then Real.sqrt (dyadicScale i : ℝ) else 0) ≤
      4 * Real.sqrt (Real.sqrt n) := (
  by
    induction b with
    | zero => positivity
    | succ b ih =>
        rw [Finset.sum_range_succ]
        by_cases hb : dyadicScale b ^ 2 ≤ n
        · rw [if_pos hb]
          have hpoint :
              ∑ i ∈ Finset.range b,
                  (if dyadicScale i ^ 2 ≤ n then
                    Real.sqrt (dyadicScale i : ℝ) else 0) ≤
                ∑ i ∈ Finset.range b, Real.sqrt (dyadicScale i : ℝ) := by
            apply Finset.sum_le_sum
            intro i hi
            split_ifs <;> simp
          have hfull := sum_sqrt_dyadicScale_range (b + 1)
          rw [if_neg (Nat.succ_ne_zero b), Nat.succ_sub_one] at hfull
          rw [Finset.sum_range_succ] at hfull
          have hq_sqrt : (dyadicScale b : ℝ) ≤ Real.sqrt n := by
            apply Real.le_sqrt_of_sq_le
            exact_mod_cast hb
          have hsqrt : Real.sqrt (dyadicScale b : ℝ) ≤
              Real.sqrt (Real.sqrt n) := Real.sqrt_le_sqrt hq_sqrt
          calc
            ∑ i ∈ Finset.range b,
                  (if dyadicScale i ^ 2 ≤ n then
                    Real.sqrt (dyadicScale i : ℝ) else 0) +
                  Real.sqrt (dyadicScale b : ℝ)
                ≤ ∑ i ∈ Finset.range b, Real.sqrt (dyadicScale i : ℝ) +
                  Real.sqrt (dyadicScale b : ℝ) := by gcongr
            _ ≤ 4 * Real.sqrt (dyadicScale b : ℝ) := hfull
            _ ≤ 4 * Real.sqrt (Real.sqrt n) := by gcongr
        · rw [if_neg hb]
          simpa using ih
)

theorem Miner733.sum_high_inv_sqrt_dyadicScale (n a b : ℕ) (hn : 0 < n) :
    ∑ j ∈ Finset.range b,
        (if n < dyadicScale (a + j) ^ 2 then
          (Real.sqrt (dyadicScale (a + j) : ℝ))⁻¹ else 0) ≤
      4 * (Real.sqrt (Real.sqrt n))⁻¹ := (
  by
    induction b generalizing a with
    | zero => positivity
    | succ b ih =>
        by_cases ha : n < dyadicScale a ^ 2
        · have hpoint :
              ∑ j ∈ Finset.range (b + 1),
                  (if n < dyadicScale (a + j) ^ 2 then
                    (Real.sqrt (dyadicScale (a + j) : ℝ))⁻¹ else 0) ≤
                ∑ j ∈ Finset.range (b + 1),
                  (Real.sqrt (dyadicScale (a + j) : ℝ))⁻¹ := by
            apply Finset.sum_le_sum
            intro j hj
            split_ifs <;> simp
          have htail := sum_inv_sqrt_dyadicScale_tail a (b + 1)
          have hnR : (0 : ℝ) < n := by exact_mod_cast hn
          have hqR : (0 : ℝ) < dyadicScale a := by
            exact_mod_cast dyadicScale_pos a
          have hsqrt_lt : Real.sqrt (n : ℝ) < dyadicScale a := by
            rw [Real.sqrt_lt (by positivity) (by positivity)]
            exact_mod_cast ha
          have hsqrt_sqrt : Real.sqrt (Real.sqrt n) ≤
              Real.sqrt (dyadicScale a : ℝ) :=
            Real.sqrt_le_sqrt hsqrt_lt.le
          have hleft : 0 < Real.sqrt (Real.sqrt n) := by positivity
          have hright : 0 < Real.sqrt (dyadicScale a : ℝ) := by positivity
          have hinv : (Real.sqrt (dyadicScale a : ℝ))⁻¹ ≤
              (Real.sqrt (Real.sqrt n))⁻¹ :=
            (inv_le_inv₀ hright hleft).2 hsqrt_sqrt
          exact hpoint.trans (htail.trans (by gcongr))
        · rw [Finset.sum_range_succ']
          simp only [if_neg ha, add_zero]
          have htail := ih (a + 1)
          simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using htail
)

theorem Miner733.rich_dichotomy (Q : Finset Point) (L : Finset (AffineSubspace ℝ Point))
    (k : ℕ) (hk : 2 ≤ k)
    (hl : ∀ l ∈ L, IsLine l ∧ k ≤ ((Q : Set Point) ∩ (l : Set Point)).ncard) :
    k ^ 3 * L.card ≤ 2304 * Q.card ^ 2 ∨ k * L.card ≤ 24 * Q.card := (
  by
    classical
    by_cases hm : L.card = 0
    · simp [hm]
    obtain ⟨l,hlL⟩ := Finset.card_pos.mp (by omega : 0 < L.card)
    have kn : k ≤ Q.card := (hl l hlL).2.trans (by
      simpa only [Set.ncard_coe_finset] using
        (Set.ncard_le_ncard (Set.inter_subset_left : (Q : Set Point) ∩ (l : Set Point) ⊆ Q)
          Q.finite_toSet))
    by_cases hv : 4 ≤ Q.card
    · obtain ⟨E,edge,curve,C,drawn,inj,meet,four,he,hc⟩ :=
        OMA.Segments1069.drawing Q L k hk hl
      have hkm : k * L.card ≤ 2 * E.card := by
        have h := Nat.mul_le_mul_right L.card (show k ≤ 2 * (k - 1) by omega)
        nlinarith only [he,h]
      by_cases dense : 12 * Q.card ≤ E.card
      · have two (i) (hi : i ∈ E) : (edge i).card = 2 := by
          obtain ⟨x,y,hne,hed,_⟩ := drawn i hi
          simp [hed,hne]
        have cross := OMA.Crossing.cubic_crossing_bound E C edge
          (fun ij => edge ij.1 ∪ edge ij.2) two four
          (by simpa only [Fintype.card_coe] using hv) (by simpa only [Fintype.card_coe] using dense)
          (OMA.R_Erdos1069_erdos_1069_R1.induced_edges straight_bound E edge curve C drawn inj meet)
        simp only [Fintype.card_coe] at cross
        have hbound := cross.trans (Nat.mul_le_mul_left _ hc)
        have hpow := Nat.pow_le_pow_left hkm 3
        left
        apply Nat.le_of_mul_le_mul_left (c := L.card^2) _ (by positivity)
        nlinarith only [hpow,hbound]
      · right
        omega
    · left
      have ks : k ^ 3 ≤ 2304 := (Nat.pow_le_pow_left (show k ≤ 3 by omega) 3).trans (by decide)
      have hsub : L ⊆ Erdos211.determinedLines Q := fun l h =>
        Erdos211.determinedLines_eq.mpr ⟨(hl l h).1,hk.trans (hl l h).2⟩
      apply Nat.mul_le_mul ks
      calc
        L.card ≤ (Erdos211.determinedLines Q).card := Finset.card_le_card hsub
        _ ≤ Q.offDiag.card := Finset.card_image_le
        _ ≤ Q.card^2 := by rw [Finset.offDiag_card, pow_two]; omega
)

theorem Miner733.natCard_dyadicCodeCoordinate (i c : ℕ) :
    Nat.card (Sym (Fin (dyadicScale i + 1)) c) =
      (dyadicScale i + c).choose c := (
  by
    rw [Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_fin]
    congr 1
    omega
)

theorem Miner733.cast_prod_dyadicAnalyticCap_le_exp_sum (A b n : ℕ) :
    ((∏ i : Fin b,
      (dyadicScale i + dyadicAnalyticCap A n i).choose
        (dyadicAnalyticCap A n i) : ℕ) : ℝ) ≤
      Real.exp (∑ i : Fin b, dyadicAnalyticExponent A n i) := (
  by
    exact cast_prod_choose_le_exp_sum
      (fun i : Fin b ↦ dyadicAnalyticCap A n i)
      (fun i : Fin b ↦ dyadicAnalyticExponent A n i)
      (fun i ↦ choose_dyadicAnalyticCap_le_exp A n i)
)

theorem Miner733.line_count_eq (P : Finset Point) (l : Line) :
    lineCount P l = ((P : Set Point) ∩ (l.1 : Set Point)).ncard := (
  by
    classical
    unfold lineCount
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp
)

theorem Miner733.natCard_cappedDyadicMultisets_le (b : ℕ) (cap : Fin b → ℕ) :
    Nat.card (CappedDyadicMultisets b cap) ≤
      ∏ i : Fin b, (dyadicScale i + cap i).choose (cap i) := (
  by
    calc
      Nat.card (CappedDyadicMultisets b cap) ≤
          Nat.card ((i : Fin b) → Sym (Fin (dyadicScale i + 1)) (cap i)) :=
        Nat.card_le_card_of_injective
          (encodeCappedDyadicMultiset (b := b) (cap := cap))
          encodeCappedDyadicMultiset_injective
      _ = ∏ i : Fin b, Nat.card (Sym (Fin (dyadicScale i + 1)) (cap i)) := by
        rw [Nat.card_pi]
      _ = ∏ i : Fin b, (dyadicScale i + cap i).choose (cap i) := by
        apply Finset.prod_congr rfl
        intro i _
        exact natCard_dyadicCodeCoordinate i (cap i)
)

theorem Miner733.sum_dyadicAnalyticExponent_le (A b n : ℕ) (hA : 1 ≤ A) :
    ∑ i : Fin b, dyadicAnalyticExponent A n i ≤
      dyadicAnalyticConstant A * Real.sqrt n := (
  by
    obtain rfl | hn := n.eq_zero_or_pos
    · simp [dyadicAnalyticExponent, dyadicAnalyticCap]
    rw [Fin.sum_univ_eq_sum_range]
    let Klo : ℝ := 8 * (Real.exp 1 * ((A : ℝ) + 1)) ^ (1 / 8 : ℝ)
    let Khi : ℝ := 4 * (A : ℝ) * (3 * Real.exp 1) ^ (1 / 4 : ℝ)
    have hpoint : ∀ i ∈ Finset.range b,
        dyadicAnalyticExponent A n i ≤
          (if dyadicScale i ^ 2 ≤ n then
            Klo * (n : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (dyadicScale i)
          else
            Khi * (n : ℝ) ^ (3 / 4 : ℝ) *
              (Real.sqrt (dyadicScale i))⁻¹) := by
      intro i hi
      by_cases hlo : dyadicScale i ^ 2 ≤ n
      · rw [if_pos hlo]
        simpa [Klo, mul_assoc] using dyadicAnalyticExponent_le_low A n i hlo
      · rw [if_neg hlo]
        have hhi : n < dyadicScale i ^ 2 := Nat.lt_of_not_ge hlo
        simpa [Khi, div_eq_mul_inv, mul_assoc] using
          dyadicAnalyticExponent_le_high A n i hA hhi
    calc
      ∑ i ∈ Finset.range b, dyadicAnalyticExponent A n i ≤
          ∑ i ∈ Finset.range b,
            (if dyadicScale i ^ 2 ≤ n then
              Klo * (n : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (dyadicScale i)
            else
              Khi * (n : ℝ) ^ (3 / 4 : ℝ) *
                (Real.sqrt (dyadicScale i))⁻¹) :=
        Finset.sum_le_sum hpoint
      _ = Klo * (n : ℝ) ^ (1 / 4 : ℝ) *
            ∑ i ∈ Finset.range b,
              (if dyadicScale i ^ 2 ≤ n then Real.sqrt (dyadicScale i) else 0) +
          Khi * (n : ℝ) ^ (3 / 4 : ℝ) *
            ∑ i ∈ Finset.range b,
              (if n < dyadicScale i ^ 2 then
                (Real.sqrt (dyadicScale i))⁻¹ else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        by_cases hlo : dyadicScale i ^ 2 ≤ n
        · simp [hlo, Nat.not_lt_of_ge hlo]
        · have hhi : n < dyadicScale i ^ 2 := Nat.lt_of_not_ge hlo
          simp [hlo, hhi]
      _ ≤ Klo * (n : ℝ) ^ (1 / 4 : ℝ) *
            (4 * Real.sqrt (Real.sqrt n)) +
          Khi * (n : ℝ) ^ (3 / 4 : ℝ) *
            (4 * (Real.sqrt (Real.sqrt n))⁻¹) := by
        gcongr
        · exact sum_low_sqrt_dyadicScale n b
        · simpa only [Nat.zero_add] using
            (sum_high_inv_sqrt_dyadicScale n 0 b hn)
      _ = dyadicAnalyticConstant A * Real.sqrt n := by
        rw [sqrt_sqrt_natCast_eq_rpow_quarter]
        calc
          Klo * (n : ℝ) ^ (1 / 4 : ℝ) *
                (4 * (n : ℝ) ^ (1 / 4 : ℝ)) +
              Khi * (n : ℝ) ^ (3 / 4 : ℝ) *
                (4 * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) =
              4 * Klo *
                  ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) +
                4 * Khi *
                  ((n : ℝ) ^ (3 / 4 : ℝ) *
                    ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) := by ring
          _ = 4 * Klo * Real.sqrt n + 4 * Khi * Real.sqrt n := by
            rw [rpow_quarter_mul_self,
              rpow_three_quarters_mul_inv_quarter hn]
          _ = dyadicAnalyticConstant A * Real.sqrt n := by
            dsimp [Klo, Khi, dyadicAnalyticConstant]
            ring
)

theorem Miner733.rich_lines (P : Finset Point) (L : Finset Line) (k : ℕ)
    (hk : 2 ≤ k) (hl : ∀ l ∈ L, k ≤ lineCount P l) :
    (k ^ 2 ≤ P.card → k ^ 3 * L.card ≤ 2304 * P.card ^ 2) ∧
    (P.card ≤ k ^ 2 → k * L.card ≤ 2304 * P.card) := (
  by
    classical
    let f : Line → AffineSubspace ℝ Point := Subtype.val
    have hf : Function.Injective f := Subtype.val_injective
    have h := rich_dichotomy P (L.image f) k hk (by
      intro l h
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
      exact ⟨r.2.2, (hl r hr).trans_eq (line_count_eq P r)⟩)
    rw [Finset.card_image_of_injective L hf] at h
    rcases h with h | h
    · refine ⟨fun _ => h, fun hs => ?_⟩
      apply Nat.le_of_mul_le_mul_left (c := k ^ 2) _ (by positivity)
      calc
        k ^ 2 * (k * L.card) = k ^ 3 * L.card := by ring
        _ ≤ 2304 * P.card ^ 2 := h
        _ ≤ 2304 * (k ^ 2 * P.card) := by rw [sq P.card]; gcongr
        _ = _ := by ring
    · refine ⟨fun hs => ?_, fun _ => h.trans (by omega)⟩
      calc
        k ^ 3 * L.card = k ^ 2 * (k * L.card) := by ring
        _ ≤ P.card * (24 * P.card) := Nat.mul_le_mul hs h
        _ ≤ 2304 * P.card ^ 2 := by nlinarith [sq_nonneg P.card]
)

theorem Miner733.profile_support {n : ℕ} {X : List ℕ} (h : LineCompatible n X) :
    SupportedInDyadicBuckets n.log2 (X : Multiset ℕ) := (
  by
    intro x hx
    obtain ⟨h2, hn⟩ := h.mem_bounds (Multiset.mem_coe.mp hx)
    have hx0 : x ≠ 0 := by omega
    have hlog : 1 ≤ Nat.log2 x := (Nat.le_log2 hx0).2 (by simpa using h2)
    have hle : Nat.log2 x ≤ Nat.log2 n :=
      (Nat.le_log2 (by omega)).2 ((Nat.log2_self_le hx0).trans hn)
    refine ⟨⟨x.log2 - 1, by omega⟩, ?_, ?_⟩
    · change 2 ^ (x.log2 - 1 + 1) ≤ x
      rw [Nat.sub_add_cancel hlog]
      exact Nat.log2_self_le hx0
    · change x < 2 * 2 ^ (x.log2 - 1 + 1)
      rw [Nat.sub_add_cancel hlog, mul_comm, ← pow_succ]
      exact Nat.lt_log2_self
)

theorem Miner733.bucket_product (A b n : ℕ) (hA : 1 ≤ A) :
    ((∏ i : Fin b, (dyadicScale i + dyadicAnalyticCap A n i).choose
        (dyadicAnalyticCap A n i) : ℕ) : ℝ) ≤
      Real.exp (dyadicAnalyticConstant A * Real.sqrt n) := (
  by
    exact (cast_prod_dyadicAnalyticCap_le_exp_sum A b n).trans
      (Real.exp_le_exp.mpr (sum_dyadicAnalyticExponent_le A b n hA))
)

theorem Miner733.all_rich_lines (P : Finset Point) (k : ℕ) (hk : 2 ≤ k) :
    let R := {l : Line | k ≤ lineCount P l}
    R.Finite ∧ (k ^ 2 ≤ P.card → k ^ 3 * R.ncard ≤ 2304 * P.card ^ 2) ∧
      (P.card ≤ k ^ 2 → k * R.ncard ≤ 2304 * P.card) := (
  by
    classical
    intro R
    have hf : R.Finite := by
      apply Set.Finite.of_finite_image (f := fun l : Line => l.1) _ Subtype.val_injective.injOn
      apply (Erdos211.determinedLines P).finite_toSet.subset
      rintro _ ⟨l, hl, rfl⟩
      exact Erdos211.determinedLines_eq.mpr
        ⟨l.2.2, hk.trans ((show k ≤ lineCount P l from hl).trans_eq (line_count_eq P l))⟩
    refine ⟨hf, ?_⟩
    rw [Set.ncard_eq_toFinset_card R hf]
    exact rich_lines P hf.toFinset k hk (fun l hl => hf.mem_toFinset.mp hl)
)

theorem Miner733.bucket_card (P : Finset Point) (L : Finset Line) (i : ℕ) :
    (dyadicBucket i (lineSizeSequence P L : Multiset ℕ)).card =
      (L.filter fun l => InDyadicBucket i (lineCount P l)).card := (
  by
    rw [lineSizeSequence_toMultiset, dyadicBucket, lineSizeMultiset, Multiset.filter_map,
      Multiset.card_map]
    rfl
)

theorem Miner733.profile_count (n : ℕ) (cap : Fin n.log2 → ℕ)
    (hc : ∀ X : List ℕ, LineCompatible n X → ∀ i : Fin n.log2,
      (dyadicBucket i (X : Multiset ℕ)).card ≤ cap i) :
    (compatibleSequences n).Finite ∧ (compatibleSequences n).ncard ≤
      ∏ i : Fin n.log2, (dyadicScale i + cap i).choose (cap i) := (
  by
    let f : ↥(compatibleSequences n) → CappedDyadicMultisets n.log2 cap :=
      fun X => ⟨X.1, profile_support X.2, hc X.1 X.2⟩
    have hf : Function.Injective f := by
      intro X Y h
      have he : (X.1 : Multiset ℕ) = (Y.1 : Multiset ℕ) := congrArg Subtype.val h
      apply Subtype.ext
      exact (Multiset.coe_eq_coe.mp he).eq_of_pairwise'
        (LineCompatible.sorted X.2) (LineCompatible.sorted Y.2)
    letI : Finite (CappedDyadicMultisets n.log2 cap) :=
      Finite.of_injective encodeCappedDyadicMultiset encodeCappedDyadicMultiset_injective
    letI : Finite ↥(compatibleSequences n) := Finite.of_injective f hf
    refine ⟨Set.toFinite _, ?_⟩
    rw [← Nat.card_coe_set_eq]
    exact (Nat.card_le_card_of_injective f hf).trans
      (natCard_cappedDyadicMultisets_le n.log2 cap)
)

theorem Miner733.bucket_cap (n : ℕ) (X : List ℕ) (hX : LineCompatible n X) (i : ℕ) :
    (dyadicBucket i (X : Multiset ℕ)).card ≤ dyadicAnalyticCap 2304 n i := (
  by
    obtain ⟨P, rfl, L, _, rfl⟩ := hX
    rw [bucket_card]
    let q := dyadicScale i
    have hq : 2 ≤ q := by
      unfold q dyadicScale
      rw [pow_succ]
      have : 0 < 2 ^ i := by positivity
      omega
    let B := L.filter fun l => InDyadicBucket i (lineCount P l)
    have h := rich_lines P B q hq (fun l hl => (Finset.mem_filter.mp hl).2.1)
    by_cases hs : q ^ 2 ≤ P.card
    · rw [dyadicAnalyticCap_of_sq_le hs, Nat.le_div_iff_mul_le (by positivity), mul_comm]
      exact h.1 hs
    · rw [dyadicAnalyticCap_of_lt_sq (lt_of_not_ge hs), Nat.le_div_iff_mul_le (by omega), mul_comm]
      exact h.2 (le_of_not_ge hs)
)

theorem Miner733.explicit_count (n : ℕ) :
    (compatibleSequences n).Finite ∧
      ((compatibleSequences n).ncard : ℝ) ≤ Real.exp (dyadicAnalyticConstant 2304 * Real.sqrt n) := (
  by
    let cap : Fin n.log2 → ℕ := fun i => dyadicAnalyticCap 2304 n i
    obtain ⟨hf, hc⟩ := profile_count n cap (fun X h i => bucket_cap n X h i)
    refine ⟨hf, ?_⟩
    apply le_trans _ (bucket_product 2304 n.log2 n (by decide))
    exact_mod_cast hc
)

theorem Miner733.erdos_733 :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (compatibleSequences n).Finite ∧
        ((compatibleSequences n).ncard : ℝ) ≤ Real.exp (C * Real.sqrt n) := (
  by
    exact ⟨dyadicAnalyticConstant 2304, dyadicAnalyticConstant_pos _, explicit_count⟩
)

theorem Miner733.line_profile_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (compatibleSequences n).Finite ∧
        ((compatibleSequences n).ncard : ℝ) < (2 : ℝ) ^ (C * Real.sqrt n) := (
  by
    obtain ⟨D, hD, h⟩ := erdos_733
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨(D + 1) / Real.log 2, by positivity, ?_⟩
    intro n hn
    refine ⟨(h n).1, (h n).2.trans_lt ?_⟩
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.exp_lt_exp,
      ← mul_assoc, mul_div_cancel₀ _ hlog.ne']
    exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
)
