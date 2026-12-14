import Reuse

open Erdos448 Filter Set OMA.HT448 Miner448
open scoped Topology Classical

theorem Miner448.occupied_iff (n k : ℕ) :
    k ∈ n.divisors.image (Nat.log 2) ↔
      ∃ d ∈ n.divisors, (2:ℝ)^k ≤ d ∧ (d:ℝ) < 2^(k+1) := (
  by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨d,hd,h⟩
      have hpos := Nat.pos_of_mem_divisors hd
      refine ⟨d,hd,?_⟩
      exact_mod_cast (Nat.log_eq_iff (.inr ⟨by decide, hpos.ne'⟩)).mp h
    · rintro ⟨d,hd,hl,hu⟩
      refine ⟨d,hd,Nat.log_eq_of_pow_le_of_lt_pow ?_ ?_⟩
      · exact_mod_cast hl
      · exact_mod_cast hu
)

theorem Miner448.powerful_split (n : ℕ) : 0 < n →
    ∃ d m : ℕ, 0 < d ∧ n = d * m ∧ d.Coprime m ∧ Squarefree m ∧ Powerful d := (
  by
    induction n using Nat.recOnPosPrimePosCoprime with
    | prime_pow p k hp hk =>
      intro _
      by_cases hk1 : k = 1
      · subst hk1
        refine ⟨1, p, one_pos, by simp, Nat.coprime_one_left p, hp.squarefree, ?_⟩
        intro q hq hqd
        have := Nat.le_of_dvd one_pos hqd
        have := hq.two_le
        omega
      · refine ⟨p ^ k, 1, pow_pos hp.pos k, by simp, Nat.coprime_one_right _, squarefree_one, ?_⟩
        intro q hq hqd
        have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqd)
        subst hqp
        exact pow_dvd_pow q (by omega)
    | zero => intro h; exact absurd h (lt_irrefl 0)
    | one =>
      intro _
      refine ⟨1, 1, one_pos, by simp, Nat.coprime_one_left 1, squarefree_one, ?_⟩
      intro q hq hqd
      have := Nat.le_of_dvd one_pos hqd
      have := hq.two_le
      omega
    | coprime a b ha hb hab iha ihb =>
      intro _
      obtain ⟨d₁, m₁, hd₁, rfl, hc₁, hs₁, hp₁⟩ := iha (by omega)
      obtain ⟨d₂, m₂, hd₂, rfl, hc₂, hs₂, hp₂⟩ := ihb (by omega)
      have h12 : Nat.Coprime d₁ m₂ :=
        (hab.coprime_dvd_right (dvd_mul_left m₂ d₂)).coprime_dvd_left (dvd_mul_right d₁ m₁)
      have h21 : Nat.Coprime d₂ m₁ :=
        (hab.symm.coprime_dvd_right (dvd_mul_left m₁ d₁)).coprime_dvd_left (dvd_mul_right d₂ m₂)
      have hmm : Nat.Coprime m₁ m₂ :=
        (hab.coprime_dvd_right (dvd_mul_left m₂ d₂)).coprime_dvd_left (dvd_mul_left m₁ d₁)
      refine ⟨d₁ * d₂, m₁ * m₂, Nat.mul_pos hd₁ hd₂, by ring, ?_, ?_, ?_⟩
      · exact Nat.Coprime.mul_left (Nat.Coprime.mul_right hc₁ h12) (Nat.Coprime.mul_right h21 hc₂)
      · exact (Nat.squarefree_mul hmm).mpr ⟨hs₁, hs₂⟩
      · intro q hq hqd
        rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
        · exact Dvd.dvd.mul_right (hp₁ q hq h) d₂
        · exact Dvd.dvd.mul_left (hp₂ q hq h) d₁
)

theorem Miner448.powerful_mass (D : ℕ) :
    (∑ n ∈ powerfulCut D, (n.divisors.card : ℝ)/n) ≤
       Real.exp (8 * ∑' k : ℕ, ((k:ℝ)^2)⁻¹) := (
  by
    classical
    let S := powerfulCut D
    let P := Nat.primesLE D
    let code (n : ℕ) (p : ℕ) (_ : p ∈ P) := n.factorization p
    let W (f : ∀ p ∈ P, ℕ) := ∏ p ∈ P.attach, localMass p.1 (f p.1 p.2)
    have info {n : ℕ} (hn : n ∈ S) : 1 ≤ n ∧ n ≤ D ∧ Powerful n := by
      simpa [S, powerfulCut, and_assoc] using hn
    have support {n : ℕ} (hn : n ∈ S) : n.primeFactors ⊆ P := fun p hp =>
      Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans (info hn).2.1,
        Nat.prime_of_mem_primeFactors hp⟩
    have outside {n p : ℕ} (h : p ∉ n.primeFactors) : n.factorization p = 0 := by
      exact Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using h)
    have valid {n : ℕ} (hn : n ∈ S) : code n ∈ P.pi (fun _ => Finset.range (D+2)) := by
      apply Finset.mem_pi.mpr
      intro p hp
      apply Finset.mem_range.mpr
      change n.factorization p < D+2
      exact lt_trans (Nat.factorization_lt p (by have := (info hn).1; omega))
        (by have := (info hn).2.1; omega)
    have inject : Set.InjOn code S := by
      intro a ha b hb e
      apply Nat.factorization_inj (show a ≠ 0 by have := (info ha).1; omega)
        (show b ≠ 0 by have := (info hb).1; omega)
      ext p
      by_cases hp : p ∈ P
      · exact congrArg (fun f : ∀ i ∈ P, ℕ => f p hp) e
      · rw [outside (fun h => hp (support ha h)), outside (fun h => hp (support hb h))]
    have mass {n : ℕ} (hn : n ∈ S) : W (code n) = (n.divisors.card:ℝ)/n := by
      have hn0 : n ≠ 0 := by have := (info hn).1; omega
      simp only [W, code]
      rw [Finset.prod_attach P (fun p => localMass p (n.factorization p))]
      rw [← Finset.prod_subset (f := fun p => localMass p (n.factorization p)) (support hn) (fun p _ h => by simp [outside h, localMass])]
      calc
        _ = ∏ p ∈ n.primeFactors, (((n.factorization p:ℕ):ℝ)+1)/(p:ℝ)^(n.factorization p) := by
          apply Finset.prod_congr rfl
          intro p hp
          have hpr := Nat.prime_of_mem_primeFactors hp
          have h2 := (hpr.pow_dvd_iff_le_factorization hn0).mp
            ((info hn).2.2 p hpr (Nat.dvd_of_mem_primeFactors hp))
          simp [localMass, show n.factorization p ≠ 1 by omega]
        _ = _ := by
          rw [Finset.prod_div_distrib, Nat.card_divisors hn0, Nat.cast_prod]
          simp only [Nat.cast_add, Nat.cast_one]
          congr 1
          have hprod := Nat.prod_factorization_pow_eq_self hn0
          rw [Finsupp.prod, Nat.support_factorization] at hprod
          exact_mod_cast hprod
    calc
      _ = ∑ f ∈ S.image code, W f := by
        rw [Finset.sum_image inject]
        exact Finset.sum_congr rfl (fun n hn => (mass hn).symm)
      _ ≤ ∑ f ∈ P.pi (fun _ => Finset.range (D+2)), W f :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr (fun _ => valid))
          (fun _ _ _ => Finset.prod_nonneg (fun _ _ => localMass_nonneg ..))
      _ = ∏ p ∈ P, ∑ k ∈ Finset.range (D+2), localMass p k := (Finset.prod_sum ..).symm
      _ ≤ ∏ p ∈ P, (1 + 8 / (p:ℝ)^2) := Finset.prod_le_prod
        (fun _ _ => Finset.sum_nonneg (fun _ _ => localMass_nonneg ..))
        (fun p hp => localMass_sum p D (Nat.mem_primesLE.mp hp).2.two_le)
      _ ≤ Real.exp (∑ p ∈ P, 8 / (p:ℝ)^2) :=
        Real.prod_one_add_le_exp_sum _ (fun p => by positivity)
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
        gcongr
        apply Summable.sum_le_tsum _ (fun _ _ => by positivity)
        simpa only [Real.rpow_two] using
          (Real.summable_nat_rpow_inv.mpr (by norm_num : 1 < (2:ℝ)))
)

theorem Miner448.energy_bound (n : ℕ) : n.divisors.card ^ 2 ≤ tauPlus n * energy n := (
  by
    simpa only [one_mul, one_pow, Finset.sum_const, smul_eq_mul, mul_one,
      ← Finset.card_eq_sum_card_image, tauPlus, energy] using Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ) (n.divisors.image (Nat.log 2))
      (fun _ => 1) (fun k => (n.divisors.filter (fun d => Nat.log 2 d = k)).card)
)

theorem Miner448.finite_markov {α : Type*} [DecidableEq α] (U B : Finset α)
    (sub : B ⊆ U) (E : ℕ → α → ℝ) (A : ℕ → Finset α) (J M : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (hn : ∀ j x, 0 ≤ E j x)
    (hb : ∀ x ∈ B, 1 ≤ t * (1 + ∑ j ∈ Finset.range M, E j x)) :
    (B.card:ℝ) ≤ (∑ j ∈ Finset.Ico J M, ((A j).card:ℝ)) +
      t * (U.card + (∑ j ∈ Finset.range (min J M), ∑ x ∈ U, E j x) +
        ∑ j ∈ Finset.Ico J M, ∑ x ∈ U \ A j, E j x) := (
  by
    classical
    let I := Finset.Ico J M
    let V := B \ I.biUnion A
    have cover : B ⊆ I.biUnion A ∪ V := by
      intro x hx
      by_cases h : x ∈ I.biUnion A
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,h⟩)
    have hc : B.card ≤ (∑ j ∈ I, (A j).card) + V.card :=
      (Finset.card_le_card cover).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_biUnion_le _))
    have hV : V ⊆ U := fun x hx => sub (Finset.mem_sdiff.mp hx).1
    have hI : Finset.Ico (min J M) M = I := by
      by_cases h : J ≤ M
      · simp [I,min_eq_left h]
      · simp [I,min_eq_right (le_of_not_ge h),Finset.Ico_eq_empty_of_le (le_of_not_ge h)]
    have hv : (V.card:ℝ) ≤ t * (U.card + (∑ j ∈ Finset.range (min J M), ∑ x ∈ U, E j x) +
        ∑ j ∈ I, ∑ x ∈ U \ A j, E j x) := by
      calc
        _ = ∑ _ ∈ V, (1:ℝ) := by simp
        _ ≤ ∑ x ∈ V, t * (1 + ∑ j ∈ Finset.range M, E j x) :=
          Finset.sum_le_sum (fun x hx => hb x (Finset.mem_sdiff.mp hx).1)
        _ = t * (V.card + (∑ j ∈ Finset.range (min J M), ∑ x ∈ V, E j x) +
            ∑ j ∈ I, ∑ x ∈ V, E j x) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm (s := V),
            ← Finset.sum_range_add_sum_Ico _ (min_le_right J M), hI]
          simp [add_assoc]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ ht
          refine add_le_add (add_le_add (by exact_mod_cast Finset.card_le_card hV) ?_) ?_
          · exact Finset.sum_le_sum (fun j _ => Finset.sum_le_sum_of_subset_of_nonneg hV (fun x _ _ => hn j x))
          · apply Finset.sum_le_sum
            intro j hj
            apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => hn j x)
            intro x hx
            exact Finset.mem_sdiff.mpr ⟨hV hx, fun h =>
              (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨j,hj,h⟩)⟩
    exact (show (B.card:ℝ) ≤ (∑ j ∈ I, ((A j).card:ℝ)) + V.card by exact_mod_cast hc).trans
      (add_le_add_right hv _)
)

theorem Miner448.prefix_mono {A B : Set ℕ} (h : A ⊆ B) (N : ℕ) :
    A.partialDensity univ N ≤ B.partialDensity univ N := (
  by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left (Set.Iio N)
      (Set.inter_subset_inter_left Set.univ h))
)

theorem Miner448.cover_prefix {A E : Set ℕ} {M : ℕ} (cover : ∀ n ≥ M, n ∉ E → n ∈ A)
    (N : ℕ) (hN : 0 < N) :
    1 ≤ A.partialDensity univ N + E.partialDensity univ N + (M:ℝ)/N := (
  by
    have sub : Iio N ⊆ (A ∩ Iio N) ∪ (E ∩ Iio N) ∪ Iio M := by
      intro n hn
      by_cases h : n < M
      · exact Or.inr h
      by_cases he : n ∈ E
      · exact Or.inl (Or.inr ⟨he,hn⟩)
      exact Or.inl (Or.inl ⟨cover n (le_of_not_gt h) he,hn⟩)
    have le := (Set.ncard_le_ncard sub).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _))
    simp only [Set.ncard_Iio_nat] at le
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat, ← add_div]
    rw [le_div_iff₀ (by exact_mod_cast hN : (0:ℝ) < N), one_mul]
    exact_mod_cast le
)

theorem Miner448.reducedSum_scales {n M : ℕ} (hs : Squarefree n) (hM : (n:ℝ) ≤ scaleEdge M) :
    reducedSum n ≤ 1 + ∑ j ∈ Finset.range M, scaleContribution (scaleEdge j) (scaleEnd j) n := (
  by
    classical
    let R := reducedPairs n
    let f (j : ℕ) (z : ℕ × ℕ) := if scaleEdge j < largestFactor z ∧ largestFactor z ≤ scaleEnd j
      then pairMass z else 0
    have hpos (j z) : 0 ≤ f j z := by dsimp [f,pairMass]; split <;> positivity
    have main (z : ℕ × ℕ) (hz : z ∈ R) : pairMass z ≤ (if z = (1,1) then 1 else 0) +
        ∑ j ∈ Finset.range M, f j z := by
      by_cases ht : largestFactor z ≤ 2
      · obtain rfl := small_largest hs hz ht
        simp [pairMass,Finset.sum_nonneg (fun j _ => hpos j (1,1))]
      · have hp := largest_mem (show 0 < largestFactor z by omega)
        have hpn := (Nat.dvd_of_mem_primeFactors hp).trans (Finset.mem_filter.mp hz).2.2.1
        have h := Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) hpn
        obtain ⟨j,hj,hl,hu⟩ := interval_cover (show 3 ≤ largestFactor z by omega)
          ((show (largestFactor z:ℝ) ≤ n by exact_mod_cast h).trans hM)
        have hsingle := Finset.single_le_sum (fun j _ => hpos j z) hj
        rw [show f j z = pairMass z from if_pos ⟨hl,hu⟩] at hsingle
        exact hsingle.trans (le_add_of_nonneg_left (by split <;> norm_num))
    have hdiag : (∑ z ∈ R, (if z = (1,1) then (1:ℝ) else 0)) ≤ 1 := by
      simp only [Finset.sum_ite_eq']
      split <;> norm_num
    apply (Finset.sum_le_sum main).trans
    rw [Finset.sum_add_distrib, Finset.sum_comm (s := R)]
    refine add_le_add hdiag (Finset.sum_le_sum fun j _ => ?_)
    simpa only [f, Finset.sum_filter] using ref_scale_pair_bound (Y := scaleEnd j) hs (edge_gt_one j)
)

theorem Miner448.exceptional_scale_decay (X j : ℕ) :
    ((exceptionalSet X j).card:ℝ) ≤
      X * (Real.exp ((1/4)*Mertens.mertens2NatConst) * Real.exp (delta*Real.log 2)) *
        Real.exp (-(delta*Real.log 2))^j := (
  by
    have h := ref_exceptional_count X (scaleStart j) (scale_floor_ge_two j)
      (z := (5/4:ℝ)) (by norm_num) (5/4)
    apply h.trans
    have he : (5/4:ℝ)-1-(5/4)*Real.log (5/4) = -delta := by dsimp [delta]; ring
    rw [he,show (5/4:ℝ)-1=1/4 by norm_num,Real.exp_add]
    have := scale_decay j (d := delta) decay_exponents.1.le
    calc
      _ ≤ X * (Real.exp ((1/4)*Mertens.mertens2NatConst) *
        (Real.exp (delta*Real.log 2) * Real.exp (-(delta*Real.log 2))^j)) := by gcongr
      _ = _ := by ring
)

theorem Miner448.small_scale_decay (X j : ℕ) :
    (∑ i ∈ Finset.range X, smallScale X (scaleStart j) (scaleEdge j) (scaleEnd j) (5/4) (i+1)) ≤
      X * smallConst * Real.exp (-(eta*Real.log 2))^j := (
  by
    let Y := scaleStart j
    let Z := scaleEnd j
    let q := (3/4:ℝ)
    let b := (5/4:ℝ)
    let L := Real.log (Real.log Y)
    let H := (2-q)*Mertens.mertens2NatConst
    let R := 2+2*Real.log 4*Real.exp H
    let G := Real.log (scaleEdge j)
    have hG : 0 < G := Real.log_pos (edge_gt_one j)
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hY := scale_floor_ge_two j
    have hZ : 2 ≤ Z := scale_floor_ge_two (j+1)
    have hlogZ : 0 < Real.log Z := Real.log_pos (by exact_mod_cast (show 1 < Z by omega))
    have hYZ : Y ≤ Z := Nat.floor_le_floor (Real.exp_le_exp.mpr (by
      rw [pow_succ]; have h := pow_pos (by norm_num : (0:ℝ) < 2) j; linarith))
    apply (ref_small_scale_sum X Y Z (scaleEdge j) b q (edge_gt_one j) hY
      (Nat.floor_le (Real.exp_nonneg _)) (by norm_num [q]) (by norm_num [q])).trans
    have prodB := cutoff_product hY hYZ (q := q) (by norm_num [q]) (by norm_num [q])
    have hp' : (∏ l ∈ Nat.primesLE Z, (1 + (if l ≤ Y then q else 1)/l)) ≤
        (2 * G) * Real.exp (-(1-q)*L) * Real.exp H := by
      have he : Real.exp (Real.log (Real.log Z) - (1-q)*Real.log (Real.log Y) + H) =
          Real.log Z * Real.exp (-(1-q)*L) * Real.exp H := by
        rw [sub_eq_add_neg,Real.exp_add,Real.exp_add,Real.exp_log hlogZ,neg_mul]
      apply prodB.trans
      rw [he]
      gcongr
      exact (scale_logs j).1
    have hcoeff : 0 ≤ residualCoeff Y b q := by dsimp [residualCoeff]; positivity
    have hident : (Real.exp (-(b*L*Real.log q)) * Real.exp (-(1-q)*L)) *
        Real.exp (-(1-q)*L) = Real.exp (-eta*L) := by
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      dsimp [eta,q,b]
      ring
    calc
      _ ≤ (((X:ℝ) * residualCoeff Y b q) * (4*Real.log 4/G)) *
          ((2*G) * Real.exp (-(1-q)*L) * Real.exp H) :=
        mul_le_mul_of_nonneg_left hp' (by positivity)
      _ = (X * (8*Real.log 4*R*Real.exp H)) * Real.exp (-eta*L) := by
        rw [← hident]
        change (((X:ℝ) * ((Real.exp (-(b*L*Real.log q)) * R) * Real.exp (-(1-q)*L))) * _) * _ = _
        field_simp
        ring
      _ ≤ (X * (8*Real.log 4*R*Real.exp H)) * (Real.exp (eta*Real.log 2) * Real.exp (-(eta*Real.log 2))^j) :=
        mul_le_mul_of_nonneg_left (scale_decay j (by have h := decay_exponents.2; change 0 ≤ (1/2:ℝ)+5/4*Real.log (3/4); linarith)) (by positivity)
      _ = _ := by dsimp [smallConst,R,H,q]; ring
)

theorem Miner448.bin_limit (n : Stage4.PosNat) (k : ℕ) (h : Stage4.OccupiesBin n 2 k) :
    k < Nat.ceil (Real.log n.1 / Real.log 2) + 1 := (
  by
    obtain ⟨d,hd,hpow,_⟩ := h
    have hle : d ≤ n.1 := Nat.le_of_dvd n.2 (Nat.mem_divisors.mp hd).1
    have hlog := Real.log_le_log (by positivity : (0:ℝ) < 2^k)
      (hpow.trans (show (d:ℝ) ≤ n.1 by exact_mod_cast hle))
    rw [Real.log_pow] at hlog
    apply Nat.lt_succ_of_le
    have hk : (k:ℝ) ≤ Real.log n.1 / Real.log 2 :=
      (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr hlog
    exact_mod_cast hk.trans (Nat.le_ceil _)
)

theorem Miner448.bad_subset (t : ℝ) : bad t ⊆
    {n | ∃ d m : ℕ, 0 < d ∧ Powerful d ∧ n = d * m ∧ m ∈ squareBad (t * d.divisors.card)} := (
  by
    intro n hn
    change (tauPlus n : ℝ) < t * n.divisors.card at hn
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp [tauPlus] at hn
    obtain ⟨d,m,hd,rfl,hdm,hm,hdf⟩ := powerful_split n (Nat.pos_of_ne_zero hn0)
    refine ⟨d,m,hd,hdf,rfl,hm,?_⟩
    have hdiv : m.divisors ⊆ (d*m).divisors := by
      intro a ha
      exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp ha).1.trans (dvd_mul_left _ _),hn0⟩
    have hτ : tauPlus m ≤ tauPlus (d*m) := Finset.card_le_card (Finset.image_subset_image hdiv)
    rw [hdm.card_divisors_mul, Nat.cast_mul, ← mul_assoc] at hn
    exact lt_of_le_of_lt (by exact_mod_cast hτ) hn
)

theorem Miner448.energy_eq_collisionPairs (n : ℕ) : energy n = (collisionPairs n).card := (
  by
    classical
    let B (k : ℕ) := n.divisors.filter (fun d => Nat.log 2 d = k)
    have hf {z : ℕ × ℕ} (hz : z ∈ collisionPairs n) :
        Nat.log 2 z.1 ∈ n.divisors.image (Nat.log 2) :=
      Finset.mem_image_of_mem _ (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
    rw [Finset.card_eq_sum_card_fiberwise (f := fun z : ℕ × ℕ => Nat.log 2 z.1) (fun _ => hf)]
    apply Finset.sum_congr rfl
    intro k _
    have e : (collisionPairs n).filter (fun z => Nat.log 2 z.1 = k) = B k ×ˢ B k := by
      ext z
      simp only [collisionPairs, B, Finset.mem_filter, Finset.mem_product]
      grind
    rw [e, Finset.card_product, sq]
)

theorem Miner448.density_nonneg (A : Set ℕ) : 0 ≤ A.upperDensity := (
  by
    apply Filter.le_limsup_of_le
    · exact isBoundedUnder_of_eventually_le (a := (1:ℝ))
        (Filter.Eventually.of_forall (fun _ => Set.partialDensity_le_one _ _ _))
    · intro b hb
      obtain ⟨n,hn⟩ := hb.exists
      exact le_trans (by unfold Set.partialDensity; positivity) hn
)

theorem Miner448.actual_mean (X j : ℕ) :
    (∑ i ∈ Finset.range X, actualScale j (i+1)) ≤ X * meanConst := (
  by
    apply le_trans _ (ref_scale_mean_uniform X _ (edge_gt_one j) (scale_floor_ge_two (j+1)) (scale_logs j).1)
    exact Finset.sum_le_sum (fun i _ => by unfold actualScale; split <;> first | rfl | exact contribution_nonneg ..)
)

theorem Miner448.bins_eq (n : Stage4.PosNat) :
    Stage4.occupiedBins n 2 = n.1.divisors.image (Nat.log 2) := (
  by
    ext k
    rw [Stage4.occupiedBins, if_pos (by norm_num : (1:ℝ) < 2), Finset.mem_filter,
      Finset.mem_range, occupied_iff]
    exact ⟨And.right, fun h => ⟨bin_limit n k h, h⟩⟩
)

theorem Miner448.finite_transfer {C t : ℝ} (hC : 0 ≤ C) (ht : 0 < t) (ht' : t ≤ 1/2)
    (hs : ∀ (u : ℝ), 0 < u → u ≤ 1/2 → ∀ X : ℕ,
      ((initialSegment (squareBad u) X).card:ℝ) ≤ X * (C * (u * Real.log (2/u)))) (X : ℕ) :
    ((initialSegment (bad t) X).card:ℝ) ≤ X *
      ((Real.exp (8 * ∑' k : ℕ, ((k:ℝ)^2)⁻¹) * max C 4) * (t * Real.log (2/t))) := (
  by
    classical
    let M := max C 4
    let L := Real.log (2/t)
    have hL : 1/2 ≤ L := by
      have := Real.log_le_log (by norm_num : (0:ℝ) < 2)
        (show 2 ≤ 2/t by rw [le_div_iff₀ ht]; linarith)
      dsimp [L]
      linarith [Real.log_two_gt_d9]
    have hL0 : 0 ≤ L := by linarith
    have hM : 4 ≤ M := le_max_right ..
    have hM0 : 0 ≤ M := by linarith
    let F (d : ℕ) := initialSegment (squareBad (t * d.divisors.card)) (X/d)
    have sub : initialSegment (bad t) X ⊆
        (powerfulCut X).biUnion (fun d => (F d).image (d * ·)) := by
      intro n hn
      obtain ⟨⟨hn1, hnX⟩, hbad⟩ := (show (1 ≤ n ∧ n ≤ X) ∧ n ∈ bad t by
        simpa [initialSegment] using hn)
      obtain ⟨d,m,hd,hp,rfl,hm⟩ := bad_subset t hbad
      have hm1 : m ≠ 0 := by rintro rfl; simp at hn1
      apply Finset.mem_biUnion.mpr
      refine ⟨d, ?_, Finset.mem_image.mpr ⟨m, ?_, rfl⟩⟩
      · have hdX := (Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero hm1)).trans hnX
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd,hdX⟩,hp⟩
      · have hmX : m ≤ X/d := (Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm] using hnX)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm1,hmX⟩,hm⟩
    have count := (Finset.card_le_card sub).trans
      ((Finset.card_biUnion_le).trans (Finset.sum_le_sum (fun _ _ => Finset.card_image_le)))
    have per (d : ℕ) (hd : d ∈ powerfulCut X) : ((F d).card:ℝ) ≤
        ((X:ℝ) * (M * (t * L))) * ((d.divisors.card:ℝ)/d) := by
      have hd0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      let T : ℝ := d.divisors.card
      have hT : 1 ≤ T := by
        dsimp [T]
        exact_mod_cast (show 1 ≤ d.divisors.card from Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega : d ≠ 0)⟩)
      have hT0 : 0 ≤ T := by linarith
      have htu : 0 < t*T := by positivity
      have scale : ((F d).card:ℝ) ≤ ((X/d:ℕ):ℝ) * (M * ((t*T)*L)) := by
        by_cases h : t*T ≤ 1/2
        · apply (hs _ htu h _).trans
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          have hlog : Real.log (2/(t*T)) ≤ L :=
            Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) ht (by nlinarith))
          calc
            _ ≤ C * ((t*T)*L) := by gcongr
            _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
        · apply le_trans (b := ((X/d:ℕ):ℝ)) (by exact_mod_cast initialSegment_card_le _ _)
          have hML : 2 ≤ M * L := by nlinarith [mul_nonneg (sub_nonneg.mpr hM) hL0]
          have h1 : 1 ≤ M * ((t*T)*L) := by
            nlinarith [mul_nonneg (sub_nonneg.mpr hML) htu.le]
          simpa using mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (X/d))
      apply scale.trans
      calc
        _ ≤ (X/d:ℝ) * (M * ((t*T)*L)) :=
          mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)
        _ = _ := by dsimp [T]; ring
    calc
      _ ≤ ∑ d ∈ powerfulCut X, ((F d).card:ℝ) := by exact_mod_cast count
      _ ≤ _ := Finset.sum_le_sum per
      _ = ((X:ℝ) * (M * (t * L))) * ∑ d ∈ powerfulCut X, ((d.divisors.card:ℝ)/d) := by
        rw [Finset.mul_sum]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (powerful_mass X) (by positivity)).trans_eq (by ring)
)

theorem Miner448.energy_le_lifts (n : ℕ) :
    energy n ≤ ∑ z ∈ reducedPairs n, (n/(z.1*z.2)).divisors.card := (
  by
    classical
    let lifts (z : ℕ × ℕ) := (n/(z.1*z.2)).divisors.image (fun g => (z.1*g,z.2*g))
    have sub : collisionPairs n ⊆ (reducedPairs n).biUnion lifts := by
      rintro ⟨x,y⟩ hz
      obtain ⟨hxy,e⟩ := Finset.mem_filter.mp hz
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
      have hx' := (Nat.mem_divisors.mp hx).1
      have hy' := (Nat.mem_divisors.mp hy).1
      have hn := (Nat.mem_divisors.mp hx).2
      have hx0 := (Nat.pos_of_mem_divisors hx).ne'
      have hy0 := (Nat.pos_of_mem_divisors hy).ne'
      let g := x.gcd y
      let a := x/g
      let b := y/g
      have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hx0)
      have hgx : g ∣ x := Nat.gcd_dvd_left .. 
      have hgy : g ∣ y := Nat.gcd_dvd_right ..
      have hgn := hgx.trans hx'
      have hax : a*g = x := Nat.div_mul_cancel hgx
      have hby : b*g = y := Nat.div_mul_cancel hgy
      have hc : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
      have ha : a ∣ n/g := (Nat.dvd_div_iff_mul_dvd hgn).mpr (by simpa [Nat.mul_comm, hax, Nat.mul_comm g a] using hx')
      have hb : b ∣ n/g := (Nat.dvd_div_iff_mul_dvd hgn).mpr (by simpa [Nat.mul_comm, hby, Nat.mul_comm g b] using hy')
      have hd : g*(a*b) ∣ n := (Nat.dvd_div_iff_mul_dvd hgn).mp (hc.mul_dvd_of_dvd_of_dvd ha hb)
      have hab : a*b ∣ n := (dvd_mul_left ..).trans hd
      have hgne : n/(a*b) ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hab)
        (Nat.pos_of_dvd_of_pos hab (Nat.pos_of_ne_zero hn))).ne'
      have hclose (x y a b : ℕ) (hy0 : y ≠ 0) (e : Nat.log 2 x = Nat.log 2 y)
          (hax : a*g = x) (hby : b*g = y) : a < 2*b := by
        apply (Nat.mul_lt_mul_right hg).mp
        simpa [hax, Nat.mul_assoc, hby] using lt_twice_of_log_eq hy0 e
      refine Finset.mem_biUnion.mpr ⟨(a,b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right ..).trans hab,hn⟩,
         Nat.mem_divisors.mpr ⟨(dvd_mul_left ..).trans hab,hn⟩⟩,
        hc,hab,hclose _ _ _ _ hy0 e hax hby,hclose _ _ _ _ hx0 e.symm hby hax⟩, ?_⟩
      apply Finset.mem_image.mpr
      exact ⟨g,Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hab).mpr (by simpa [Nat.mul_comm] using hd),hgne⟩,
        Prod.ext hax hby⟩
    rw [energy_eq_collisionPairs]
    exact (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum (fun _ _ => Finset.card_image_le)))
)

theorem Miner448.ordinary_mean (X j : ℕ) (hX : 0 < X) :
    (∑ i ∈ Finset.range X \ exceptionalSet X j, actualScale j (i+1)) ≤
      X * smallConst * Real.exp (-(eta*Real.log 2))^j +
      X * Real.exp (-(Real.log X / (2*2^j))) * rankinConst := (
  by
    let y := scaleEdge j
    let Y := scaleEnd j
    let Y₀ := scaleStart j
    let S (i : ℕ) := smallScale X Y₀ y Y (5/4) (i+1)
    let T (i : ℕ) := largeScale X y Y (i+1)
    have hST (i : ℕ) : 0 ≤ S i + T i := by
      dsimp [S,T,smallScale,largeScale]
      apply add_nonneg <;> exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
        Finset.sum_nonneg (fun _ _ => by split <;> positivity)))
    have hin (i : ℕ) (hi : i ∈ Finset.range X \ exceptionalSet X j) :
        actualScale j (i+1) ≤ S i + T i := by
      by_cases hs : Squarefree (i+1)
      · obtain ⟨hiX,hno⟩ := Finset.mem_sdiff.mp hi
        have ho : (omegaLE Y₀ (i+1):ℝ) ≤ (5/4:ℝ)*Real.log (Real.log Y₀) :=
          le_of_not_gt (fun he => hno (Finset.mem_filter.mpr ⟨hiX,he⟩))
        simp only [actualScale,if_pos hs,scaleContribution,S,T,smallScale,largeScale,← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro D _
        apply Finset.sum_le_sum
        intro A _
        apply Finset.sum_le_sum
        intro p _
        simp only [hs, ho, and_self, and_true]
        by_cases h : (p*supportValue D)^2 ≤ X <;> simp [h,not_lt.mpr,lt_of_not_ge]
      · simpa only [actualScale,if_neg hs] using hST i
    have hsum := (Finset.sum_le_sum hin).trans (Finset.sum_le_sum_of_subset_of_nonneg
      Finset.sdiff_subset (fun i _ _ => hST i))
    rw [Finset.sum_add_distrib] at hsum
    apply hsum.trans
    apply add_le_add (small_scale_decay X j)
    let h : ℝ := (2^j)⁻¹
    have hp : 0 < (2:ℝ)^j := by positivity
    have ht : h * Real.log Y ≤ 2 := by
      have hlog := (scale_logs j).1
      rw [scale_log] at hlog
      dsimp [h]
      rw [inv_mul_eq_div,div_le_iff₀ hp]
      exact hlog
    have hbig := ref_large_scale_mean hX (scale_floor_ge_two (j+1)) (edge_gt_one j)
      (show 0 ≤ h by dsimp [h]; positivity) ht (scale_logs j).1
    have eq : Real.log X / (2*2^j) = h*Real.log X/2 := by dsimp [h]; ring
    rw [eq]
    exact hbig
)

theorem Miner448.energy_div_le_reducedSum {n : ℕ} (hn : Squarefree n) :
    (energy n:ℝ)/n.divisors.card ≤ reducedSum n := (
  by
    have hpos (v : ℕ) (hv : v ≠ 0) : 0 < (v.divisors.card:ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hv⟩
    apply (div_le_iff₀ (hpos n hn.ne_zero)).mpr
    rw [reducedSum, Finset.sum_mul]
    apply le_trans (b := ∑ z ∈ reducedPairs n, ((n/(z.1*z.2)).divisors.card:ℝ)) (by exact_mod_cast energy_le_lifts n)
    apply Finset.sum_le_sum
    intro z hz
    let s := z.1*z.2
    have hd : s ∣ n := (Finset.mem_filter.mp hz).2.2.1
    have hsn : s*(n/s) = n := Nat.mul_div_cancel' hd
    have hc : s.Coprime (n/s) := Nat.coprime_of_squarefree_mul (by rwa [hsn])
    have hτ : (n.divisors.card:ℝ) = s.divisors.card * ((n/s).divisors.card:ℝ) := by
      exact_mod_cast (congrArg (fun v : ℕ => v.divisors.card) hsn.symm).trans hc.card_divisors_mul
    change ((n/s).divisors.card:ℝ) ≤ 1/(s.divisors.card:ℝ)*n.divisors.card
    rw [hτ, ← mul_assoc, one_div_mul_cancel (hpos s ((Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn.ne_zero)).ne')).ne', one_mul]
)

theorem Miner448.bad_energy {n : ℕ} {t : ℝ} (hb : n ∈ squareBad t) {M : ℕ}
    (hM : (n:ℝ) ≤ scaleEdge M) :
    1 ≤ t * (1 + ∑ j ∈ Finset.range M, actualScale j n) := (
  by
    obtain ⟨hs,ht⟩ := hb
    change (Erdos448.tauPlus n:ℝ) < t*n.divisors.card at ht
    have hT : 0 < (n.divisors.card:ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hs.ne_zero⟩
    have hcol : (n.divisors.card:ℝ)^2 ≤ Erdos448.tauPlus n * (energy n:ℝ) := by
      exact_mod_cast energy_bound n
    have he := (energy_div_le_reducedSum hs).trans (reducedSum_scales hs hM)
    simp only [actualScale, if_pos hs]
    have ht0 : 0 < t := by
      by_contra! h
      linarith [mul_nonpos_of_nonpos_of_nonneg h hT.le,Nat.cast_nonneg (α := ℝ) (Erdos448.tauPlus n)]
    apply le_trans _ (mul_le_mul_of_nonneg_left he ht0.le)
    rw [← mul_div_assoc,le_div_iff₀ hT,one_mul]
    apply (mul_le_mul_iff_left₀ hT).mp
    have h := mul_le_mul_of_nonneg_right ht.le (Nat.cast_nonneg (α := ℝ) (energy n))
    nlinarith only [hcol,h]
)

theorem Miner448.squareBad_count_eq (t : ℝ) (X : ℕ) :
    (initialSegment (squareBad t) X).card =
      ((Finset.range X).filter (fun i => i+1 ∈ squareBad t)).card := (
  by
    classical
    let S := (Finset.range X).filter (fun i => i+1 ∈ squareBad t)
    have e : initialSegment (squareBad t) X = S.image (·+1) := by
      ext n
      simp only [initialSegment,Finset.mem_filter,Finset.mem_Icc,Finset.mem_image,S,Finset.mem_range]
      constructor
      · rintro ⟨⟨hn,hX⟩,h⟩
        refine ⟨n-1,⟨by omega,?_⟩,by omega⟩
        simpa [Nat.sub_add_cancel hn] using h
      · rintro ⟨i,⟨hi,h⟩,rfl⟩
        exact ⟨⟨by omega,by omega⟩,h⟩
    rw [e,Finset.card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)]
)

theorem Miner448.squarefree_finite : ∃ C ≥ (0:ℝ), ∀ t : ℝ, 0 < t → t ≤ 1/2 →
    ∀ X : ℕ, ((initialSegment (squareBad t) X).card:ℝ) ≤ X * (C * (t * Real.log (2/t))) := (
  by
    classical
    let d := delta * Real.log 2
    let a := Real.exp (-d)
    let b := Real.exp (-(eta * Real.log 2))
    let r := Real.exp (-(1/2:ℝ))
    have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
    have hd : 0 < d := mul_pos decay_exponents.1 h2
    have heta : 0 < eta := by change 0 < (1/2:ℝ)+5/4*Real.log (3/4); linarith [decay_exponents.2]
    have ha : a < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd)
    have hb : b < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos heta h2))
    have hr : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have ha0 : 0 ≤ a := Real.exp_nonneg _
    have hb0 : 0 ≤ b := Real.exp_nonneg _
    have h4 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
    have hu : 0 ≤ meanConst := by dsimp [meanConst]; positivity
    have hv : 0 ≤ smallConst := by dsimp [smallConst]; positivity
    have hw : 0 ≤ rankinConst := by dsimp [rankinConst]; positivity
    have hx : 0 ≤ excConst := by dsimp [excConst]; positivity
    have ha' : 0 < 1-a := sub_pos.mpr ha
    have hb' : 0 < 1-b := sub_pos.mpr hb
    have hr' : 0 < 1-r := sub_pos.mpr hr
    let F := excConst * (1-a)⁻¹ + 1 + meanConst + smallConst * (1-b)⁻¹ + rankinConst * (1-r)⁻¹
    have hF : 0 ≤ F := by dsimp [F]; positivity
    refine ⟨2*F+meanConst/d,by positivity,?_⟩
    intro t ht ht1 X
    rw [squareBad_count_eq]
    by_cases hX : X = 0
    · subst X; simp
    have hX0 : 0 < X := Nat.pos_of_ne_zero hX
    obtain ⟨M,hM,hactive⟩ := ref_active_scales X
    obtain ⟨J,hJ,hJ'⟩ := ref_choose_cutoff ht ht1 hd
    let I := Finset.Ico J M
    let E (j i : ℕ) := actualScale j (i+1)
    let B := (Finset.range X).filter (fun i => i+1 ∈ squareBad t)
    have point (i : ℕ) (hi : i ∈ B) : 1 ≤ t * (1 + ∑ j ∈ Finset.range M, E j i) :=
      bad_energy (Finset.mem_filter.mp hi).2 ((show ((i+1:ℕ):ℝ) ≤ X by exact_mod_cast
        (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)).trans hM)
    have hmark := finite_markov (Finset.range X) B (Finset.filter_subset ..) E
      (exceptionalSet X) J M ht.le (fun j i => actual_nonneg j (i+1)) point
    have hexc : (∑ j ∈ I, ((exceptionalSet X j).card:ℝ)) ≤
        X * excConst * (t * (1-a)⁻¹) := by
      apply (Finset.sum_le_sum (fun j (_ : j ∈ I) => exceptional_scale_decay X j)).trans
      change (∑ j ∈ I, ((X:ℝ)*excConst)*a^j) ≤ _
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (finite_geom_tail ha0 ha J M).trans (mul_le_mul_of_nonneg_right hJ (by positivity))
    have hearly : (∑ j ∈ Finset.range (min J M), ∑ i ∈ Finset.range X, E j i) ≤ J*(X*meanConst) := by
      apply (Finset.sum_le_sum (fun j (_ : j ∈ Finset.range (min J M)) => actual_mean X j)).trans
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left J M) (by positivity)
    let err (j : ℕ) := Real.exp (-(Real.log X / (2*2^j)))
    have herr : (∑ j ∈ I, err j) ≤ (1-r)⁻¹ := by
      apply (Finset.sum_le_sum_of_subset_of_nonneg (show I ⊆ Finset.range M from fun j hj =>
        Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) (fun j _ _ => Real.exp_nonneg _)).trans
      cases M with
      | zero => simpa using (inv_nonneg.mpr hr'.le)
      | succ m => exact ref_finite_rankin_sum (hactive m rfl)
    have hlate : (∑ j ∈ I, ∑ i ∈ Finset.range X \ exceptionalSet X j, E j i) ≤
        X*smallConst*(1-b)⁻¹ + (X*rankinConst)*(1-r)⁻¹ := by
      apply (Finset.sum_le_sum (fun j (_ : j ∈ I) => ordinary_mean X j hX0)).trans
      change (∑ j ∈ I, (X*smallConst*b^j + X*err j*rankinConst)) ≤ _
      simp_rw [mul_right_comm (X:ℝ) (err _) rankinConst]
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) (mul_le_mul_of_nonneg_left herr (by positivity))
      exact (Finset.sum_le_sum_of_subset_of_nonneg (show I ⊆ Finset.range M from
        fun _ h => Finset.mem_range.mpr (Finset.mem_Ico.mp h).2) (fun j _ _ => pow_nonneg hb0 j)).trans (finite_geom hb0 hb M)
    rw [Finset.card_range] at hmark
    apply hmark.trans
    apply (add_le_add hexc (mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right hearly (X:ℝ)) hlate) ht.le)).trans
    have hlog := Real.log_div (by norm_num : (2:ℝ) ≠ 0) ht.ne'
    have hL : 1/2 ≤ Real.log (2/t) := by
      have h := Real.log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ 2/t by rw [le_div_iff₀ ht]; linarith)
      linarith [Real.log_two_gt_d9]
    have hL' : Real.log (1/t) ≤ Real.log (2/t) := by rw [one_div,Real.log_inv,hlog]; linarith
    calc
      _ ≤ X*t*(F + meanConst/d*Real.log (1/t)) := by
        apply le_trans (b := X*excConst*(t*(1-a)⁻¹) + t*
          (X+(Real.log (1/t)/d+1)*(X*meanConst)+(X*smallConst*(1-b)⁻¹+(X*rankinConst)*(1-r)⁻¹))) _ ?_
        · gcongr
        · apply le_of_eq
          dsimp [F]
          ring
      _ ≤ X*t*((2*F+meanConst/d)*Real.log (2/t)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith only [mul_le_mul_of_nonneg_left hL hF, mul_le_mul_of_nonneg_left hL' (div_nonneg hu hd.le)]
      _ = _ := by ring
)

theorem Miner448.finite_bound : ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 < t → t ≤ 1/2 →
    ∀ X : ℕ, ((initialSegment (bad t) X).card : ℝ) ≤ X * (K * (t * Real.log (2/t))) := (
  by
    obtain ⟨C,hC,hs⟩ := squarefree_finite
    refine ⟨Real.exp (8 * ∑' k : ℕ, ((k:ℝ)^2)⁻¹) * max C 4, by positivity, ?_⟩
    exact fun t ht ht' X => finite_transfer hC ht ht' hs X
)

theorem Miner448.bad_pos {n : ℕ} {t : ℝ} (hn : n ∈ bad t) : 0 < n := (
  by
    by_contra! he
    simp [bad, tauPlus, Nat.eq_zero_of_le_zero he] at hn
)

theorem Miner448.strict_prefix (t : ℝ) (N : ℕ) :
    (bad t).partialDensity univ N = ((initialSegment (bad t) (N-1)).card : ℝ) / N := (
  by
    have e : ((bad t ∩ Set.univ) ∩ Set.Iio N) = (initialSegment (bad t) (N-1) : Set ℕ) := by
      ext n
      simp only [Set.inter_univ, Set.mem_inter_iff, Set.mem_Iio, Finset.mem_coe,
        initialSegment, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hn,hlt⟩
        exact ⟨⟨bad_pos hn, by omega⟩,hn⟩
      · rintro ⟨⟨hpos,h⟩,hn⟩
        exact ⟨hn,by omega⟩
    simp only [Set.partialDensity, e, Set.ncard_coe_finset, Set.univ_inter, Set.ncard_Iio_nat]
)

theorem Miner448.strict_uniform : ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 < t → t ≤ 1/2 →
    ∀ N : ℕ, (bad t).partialDensity univ N ≤ K * (t * Real.log (2/t)) := (
  by
    obtain ⟨K,hK,h⟩ := finite_bound
    refine ⟨K,hK,?_⟩
    intro t ht ht' N
    have hlog : 0 ≤ Real.log (2/t) := Real.log_nonneg (by rw [le_div_iff₀ ht]; linarith)
    rw [strict_prefix]
    rcases Nat.eq_zero_or_pos N with rfl|hN
    · simp only [Nat.cast_zero, div_zero]
      positivity
    apply (div_le_iff₀ (by exact_mod_cast hN : (0:ℝ) < N)).mpr
    apply (h t ht ht' (N-1)).trans
    rw [mul_comm (K * _)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1) (by positivity)
)

theorem Miner448.hall_tenenbaum :
    (fun ε : ℝ => ({n : ℕ | (tauPlus n : ℝ) < ε * (n.divisors.card : ℝ)}).upperDensity)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ => ε * Real.log (2 / ε)) := (
  by
    obtain ⟨K,_,hb⟩ := strict_uniform
    apply Asymptotics.IsBigO.of_bound K
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with t ht ht'
    change 0 < t at ht
    change t < 1/2 at ht'
    have hlog : 0 ≤ Real.log (2/t) := Real.log_nonneg (by rw [le_div_iff₀ ht]; linarith)
    change ‖(bad t).upperDensity‖ ≤ K * ‖t * Real.log (2/t)‖
    rw [Real.norm_eq_abs, abs_of_nonneg (density_nonneg _), Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply Filter.limsup_le_of_le
    · exact isCoboundedUnder_le_of_le atTop (x := (0:ℝ)) (fun _ => by unfold Set.partialDensity; positivity)
    exact Eventually.of_forall (hb t ht ht'.le)
)

theorem Miner448.small_power (K a h : ℝ) (hK : 0 < K) (ha : 0 < a) (hh : 0 < h) :
    K * (2*a * Real.log (2/(2*a))) ≤ (2*K/h) * a ^ (1-h) := (
  by
    rw [show 2/(2*a) = 1/a by ring]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.log_le_rpow_div (show 0 ≤ 1/a by positivity) hh) (by positivity : 0 ≤ 2*a)) hK.le).trans
    rw [Real.div_rpow (by norm_num) ha.le, Real.one_rpow, Real.rpow_sub ha, Real.rpow_one]
    exact le_of_eq (by ring)
)

theorem Miner448.event_eq (t : ℝ) : Stage4.strictEvent t = bad t := (
  by
    ext n
    by_cases hn : 0 < n
    · simp only [Stage4.strictEvent, mem_setOf_eq, dif_pos hn, Stage4.tauPlus, bins_eq,
        Stage4.tau, Stage4.divisorSet, bad, tauPlus]
    · simp [Stage4.strictEvent, show n = 0 by omega, bad, tauPlus]
)

theorem Miner448.low_uniform (h : ℝ) (hh : 0 < h) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      ∀ N : ℕ, (low a).partialDensity univ N ≤ C * a ^ (1-h) := (
  by
    obtain ⟨K,hK,hb⟩ := strict_uniform
    refine ⟨max (2*K/h) 4, by positivity, ?_⟩
    intro a ha ha1 N
    rcases ha.eq_or_lt with he|ha
    · subst a
      have empty : low 0 = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro n ⟨hn,he⟩
        have hp : 0 < (tauPlus n : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr
            ⟨_,Finset.mem_image_of_mem _ (Nat.one_mem_divisors.mpr hn.ne')⟩
        rw [zero_mul] at he
        exact hp.not_ge he
      rw [empty]
      simp only [Set.partialDensity, Set.empty_inter, Set.ncard_empty, Nat.cast_zero, zero_div]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (by norm_num) _)
    by_cases hs : a ≤ 1/4
    · have sub : low a ⊆ bad (2*a) := by
        rintro n ⟨hn,hlo⟩
        have hd : 0 < (n.divisors.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hn.ne'⟩
        exact lt_of_le_of_lt hlo (mul_lt_mul_of_pos_right (by linarith : a < 2*a) hd)
      exact (prefix_mono sub N).trans ((hb (2*a) (by positivity) (by linarith) N).trans
        ((small_power K a h hK ha hh).trans (mul_le_mul_of_nonneg_right
          (le_max_left _ _) (by positivity))))
    have hap : a ≤ a ^ (1-h) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge ha ha1 (show 1-h ≤ 1 by linarith)
    refine (Set.partialDensity_le_one _ _ _).trans ?_
    calc
      (1:ℝ) ≤ 4 * a := by linarith
      _ ≤ _ := mul_le_mul (le_max_right _ _) hap ha.le (by positivity)
)

theorem Miner448.density_eq (t : ℝ) :
    Stage4.prefixDensity (Stage4.strictEvent t) =
      fun N : ℕ => (bad t).partialDensity univ N := (
  by
    funext N
    rw [event_eq, strict_prefix]
    have e : (Finset.range N).filter (fun n => 0 < n ∧ n ∈ bad t) =
        initialSegment (bad t) (N-1) := by
      ext n
      simp only [initialSegment, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      grind
    unfold Stage4.prefixDensity Stage4.prefixCount
    rw [e]
)

theorem Miner448.theorem_one (h : ℝ) (hh : 0 < h) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      (low a).upperDensity ≤ C * a ^ (1-h) := (
  by
    obtain ⟨C,hC,hb⟩ := low_uniform h hh
    refine ⟨C,hC,?_⟩
    intro a ha ha1
    apply Filter.limsup_le_of_le
    · exact isCoboundedUnder_le_of_le atTop (x := (0:ℝ)) (fun _ => by unfold Set.partialDensity; positivity)
    exact Eventually.of_forall (hb a ha ha1)
)

theorem Miner448.fixed_gap : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
    ∀ N : ℕ, (bad t).partialDensity univ N ≤ 1/2 := (
  by
    obtain ⟨C,hC,hb⟩ := low_uniform (1/2) (by norm_num)
    let r := 1 / (2*(C+1))
    have hr : 0 < r := by unfold r; positivity
    have hr1 : r ≤ 1 := by unfold r; rw [div_le_iff₀ (by positivity)]; linarith
    have hs : r^2 ≤ 1 := by nlinarith
    refine ⟨r^2, by positivity, hs, ?_⟩
    intro N
    have sub : bad (r^2) ⊆ low (r^2) := fun n hn => ⟨bad_pos hn, le_of_lt hn⟩
    apply (prefix_mono sub N).trans
    apply (hb _ (by positivity) hs N).trans
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq hr.le]
    unfold r
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
)

theorem Miner448.erdos_448 :
    ¬ ∀ ε : ℝ, 0 < ε →
      {n : ℕ | (tauPlus n : ℝ) < ε * (n.divisors.card : ℝ)}.HasDensity 1 := (
  by
    intro h
    obtain ⟨t,ht,_,gap⟩ := fixed_gap
    have : (1:ℝ) ≤ 1/2 := le_of_tendsto (h t ht) (Eventually.of_forall gap)
    norm_num at this
)

theorem Miner448.no_zero_density_exception :
    ¬ ∃ E : Set ℕ, E.HasDensity 0 ∧
      Tendsto (fun n : ℕ => (tauPlus n : ℝ) / n.divisors.card)
        (atTop ⊓ 𝓟 Eᶜ) (𝓝 0) := (
  by
    rintro ⟨E,hE,ht⟩
    obtain ⟨t,htpos,_,gap⟩ := fixed_gap
    obtain ⟨M,hm⟩ := eventually_atTop.mp
      (eventually_inf_principal.mp (ht.eventually_lt_const htpos))
    have cover : ∀ n ≥ M+1, n ∉ E → n ∈ bad t := by
      intro n hn hne
      have hd : 0 < (n.divisors.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr (by omega : n ≠ 0)⟩
      exact (div_lt_iff₀ hd).mp (hm n (by omega) hne)
    have tail : Tendsto (fun N : ℕ => ((M+1:ℕ):ℝ) / N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    unfold Set.HasDensity at hE
    obtain ⟨N,hN,hlt⟩ := ((eventually_gt_atTop (0:ℕ)).and
      ((hE.add tail).eventually_lt_const (by norm_num : (0:ℝ)+0 < 1/2))).exists
    have hc := cover_prefix cover N hN
    linarith only [hc,gap N,hlt]
)

theorem Miner448.negative_answer : Stage4.NegativeAnswer := (
  by
    intro h
    apply erdos_448
    intro ε hε
    have hden := h ε hε
    unfold Stage4.HasNaturalDensity at hden
    rw [density_eq] at hden
    exact hden
)
