/-
Adapted for Math Miner, Lean 4.30.0. Apache-2.0, see LICENSE.upstream.
Finite estimates from Ali Uyar / open-math-agents (29d2466aae6d).
Module boundaries and visibility changed. Factorization and split tactics ported.
-/
import Miner448.Means

namespace OMA.HT448

noncomputable def localMass (p k : ℕ) : ℝ :=
  if k = 1 then 0 else ((k : ℝ) + 1) / (p : ℝ)^k

theorem localMass_nonneg (p k : ℕ) : 0 ≤ localMass p k := by
  unfold localMass
  split <;> positivity

theorem localMass_sum (p D : ℕ) (hp : 2 ≤ p) :
    ∑ k ∈ Finset.range (D+2), localMass p k ≤ 1 + 8 / (p:ℝ)^2 := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hpos : (0:ℝ) < p := by linarith
  let F (k : ℕ) := (2*(k:ℝ)+4)/(p:ℝ)^k
  have step (k : ℕ) (hk : 2 ≤ k) : localMass p k + F (k+1) ≤ F k := by
    simp only [localMass, if_neg (show k ≠ 1 by omega), F, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ (k:ℝ)+3 by positivity) (sub_nonneg.mpr h)]
  have aux (d : ℕ) : (∑ k ∈ Finset.range (d+2), localMass p k) + F (d+2) ≤ 1 + F 2 := by
    induction d with
    | zero => simp [Finset.sum_range_succ, localMass]
    | succ d ih =>
      rw [show d+1+2 = (d+2)+1 by omega, Finset.sum_range_succ, add_assoc]
      exact (add_le_add_right (step _ (by omega)) _).trans ih
  have hF : 0 ≤ F (D+2) := by dsimp [F]; positivity
  have := aux D
  norm_num [F] at this hF ⊢
  linarith

noncomputable def powerfulCut (D : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 D).filter Powerful

theorem lt_twice_of_log_eq {x y : ℕ} (hy : y ≠ 0) (e : Nat.log 2 x = Nat.log 2 y) :
    x < 2*y := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
  rw [e, pow_succ] at h
  linarith [Nat.pow_log_le_self 2 hy]

theorem squareWeight_mul {a : ℕ → ℝ} {s r : ℕ} (h : Squarefree (s*r)) :
    squareWeight a (s*r) = squareWeight a s * squareWeight a r := by
  classical
  have hc := Nat.coprime_of_squarefree_mul h
  obtain ⟨hs,hr⟩ := (Nat.squarefree_mul hc).mp h
  rw [squareWeight, if_pos h, Nat.primeFactors_mul hs.ne_zero hr.ne_zero,
    Finset.prod_union hc.disjoint_primeFactors, squareWeight, if_pos hs, squareWeight, if_pos hr]

/-- An integer residual cutoff above the distinguished prime is already above Y. -/
theorem residual_range {X s p Y : ℕ} (hs : 0 < s) (h : s*s ≤ X)
    (hp : p ∣ s) (hy : Y ≤ p) : Y ≤ X/s :=
  (hy.trans (Nat.le_of_dvd hs hp)).trans ((Nat.le_div_iff_mul_le hs).mpr h)

theorem residual_weighted_count {R Y : ℕ} (hY : 2 ≤ Y) (hR : Y ≤ R)
    {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    (∑ n ∈ Finset.Icc 1 R, squareWeight (fun p => if p ≤ Y then q else 1) n) ≤
      (2 + 2 * Real.log 4 * Real.exp ((2-q)*Mertens.mertens2NatConst)) *
        R * Real.exp (-(1-q)*Real.log (Real.log Y)) := by
  let v := (1-q)*Real.log (Real.log Y)
  have hR2 : (2:ℝ) ≤ R := by exact_mod_cast hY.trans hR
  have hY2 : (2:ℝ) ≤ Y := by exact_mod_cast hY
  have hRpos : 0 < (R:ℝ) := by linarith
  have hlogR := Real.log_pos (show (1:ℝ) < R by linarith)
  have hlogY := Real.log_pos (show (1:ℝ) < Y by linarith)
  have hroot : 1 ≤ Real.sqrt R := (Real.one_le_sqrt).mpr (by linarith)
  have hLY : Real.log Y ≤ 2 * Real.sqrt R := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hRpos)
    rw [Real.log_sqrt hRpos.le] at h
    linarith [Real.log_le_log (by linarith : 0 < (Y:ℝ)) (by exact_mod_cast hR : (Y:ℝ) ≤ R)]
  have hv : Real.exp v ≤ 2 * Real.sqrt R := by
    by_cases h : 0 ≤ Real.log (Real.log Y)
    · apply le_trans _ hLY
      rw [← Real.exp_log hlogY]
      exact Real.exp_le_exp.mpr (show v ≤ Real.log (Real.log Y) by dsimp [v]; nlinarith)
    · have hn : v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_not_ge h)
      linarith [Real.exp_le_one_iff.mpr hn]
  have hsqrt : Real.sqrt R ≤ 2 * R * Real.exp (-v) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg R), Real.sq_sqrt hRpos.le]
  have he := cutoff_product hY hR hq hq1
  have he' : (∏ p ∈ Nat.primesLE R, (1+(if p ≤ Y then q else 1)/p)) ≤
      Real.log R * Real.exp (-v) * Real.exp ((2-q)*Mertens.mertens2NatConst) := by
    simpa only [v, sub_eq_add_neg, Real.exp_add, Real.exp_log hlogR] using he
  have hw := weighted_count (hY.trans hR) (fun p => if p ≤ Y then q else 1)
    (fun p => by dsimp; split <;> linarith) (fun p => by dsimp; split <;> linarith)
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  apply hw.trans
  change _ ≤ _ * R * Real.exp (-(1-q)*Real.log (Real.log Y))
  rw [neg_mul]
  calc
    _ ≤ 2 * R * Real.exp (-v) + (2 / Real.log R) * (Real.log 4 * R *
        (Real.log R * Real.exp (-v) * Real.exp ((2-q)*Mertens.mertens2NatConst))) := by gcongr
    _ = _ := by dsimp [v]; field_simp

end OMA.HT448
namespace OMA.HT448

def supportValue (D : Finset ℕ) := ∏ p ∈ D, p

noncomputable def eligible (y : ℝ) (Y : ℕ) (D A : Finset ℕ) : Finset ℕ :=
  (Nat.primesLE Y).filter fun p => y < p ∧ p * supportValue A < 2 * supportValue (D \ A)
    ∧ supportValue (D \ A) < 2 * (p * supportValue A)

theorem supportValue_pos {D P : Finset ℕ} (h : D ⊆ P) (hp : ∀ p ∈ P, Nat.Prime p) :
    0 < supportValue D := Finset.prod_pos (fun p hi => (hp p (h hi)).pos)

theorem eligible_mass {y : ℝ} (hy : 1 < y) {Y : ℕ} {D A : Finset ℕ}
    (hD : D ⊆ Nat.primesLE Y) (hA : A ⊆ D) :
    ∑ p ∈ eligible y Y D A, (1:ℝ)/p ≤ 4 * Real.log 4 / Real.log y := by
  let a : ℝ := supportValue A
  let b : ℝ := supportValue (D \ A)
  have ha : 0 < a := by
    dsimp [a]
    exact_mod_cast supportValue_pos (hA.trans hD) (fun _ h => (Nat.mem_primesLE.mp h).2)
  apply short_prime_mass _ hy (le_max_left y (b/(2*a)))
  intro p hp
  obtain ⟨hpr,h1,h2,h3⟩ := Finset.mem_filter.mp hp
  have hl : b < 2*((p:ℝ)*a) := by dsimp [b,a]; exact_mod_cast h3
  have hu : (p:ℝ)*a < 2*b := by dsimp [b,a]; exact_mod_cast h2
  have lo : b/(2*a) ≤ p := by rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨(Nat.mem_primesLE.mp hpr).2,max_le h1.le lo,?_⟩
  calc
    (p:ℝ) ≤ 4*(b/(2*a)) := by
      field_simp
      linarith
    _ ≤ _ := by gcongr; exact le_max_right ..

/-- The support of the reduced pair is a set of primes, one of which is distinguished.
Every subset A of the other primes specifies one orientation. -/
noncomputable def scaleContribution (y : ℝ) (Y n : ℕ) : ℝ :=
  ∑ D ∈ (Nat.primesLE Y).powerset, ∑ A ∈ D.powerset, ∑ p ∈ eligible y Y D A,
    if p * supportValue D ∣ n then (1/2:ℝ)^D.card else 0

theorem scale_sum_bound (X Y : ℕ) {y : ℝ} (hy : 1 < y) :
    (∑ i ∈ Finset.range X, scaleContribution y Y (i+1)) ≤
      X * (4 * Real.log 4 / Real.log y) *
        ∏ p ∈ Nat.primesLE Y, (1 + (1:ℝ)/p) := by
  classical
  let c := 4 * Real.log 4 / Real.log y
  let P := Nat.primesLE Y
  unfold scaleContribution
  rw [Finset.sum_comm, ← sum_orientations P (fun p => (1:ℝ)/p), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro D hD
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro A hA
  rw [Finset.sum_comm]
  let w := (1/2:ℝ)^D.card
  let u : ℝ := supportValue D
  have hu : 0 ≤ u := Nat.cast_nonneg _
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have term (p : ℕ) : (∑ i ∈ Finset.range X,
      if p * supportValue D ∣ i+1 then w else 0) ≤ ((X:ℝ)*w/u)*(1/p) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_multiples]
    calc
      _ ≤ ((X:ℝ)/(p * supportValue D : ℕ))*w :=
        mul_le_mul_of_nonneg_right Nat.cast_div_le hw
      _ = _ := by dsimp [u]; push_cast; ring
  have prodrec : (∏ p ∈ D, (1:ℝ)/p) = 1/u := by
    simp [u, supportValue]
  calc
    _ ≤ ∑ p ∈ eligible y Y D A, ((X:ℝ)*w/u)*(1/p) := Finset.sum_le_sum (fun p _ => term p)
    _ = ((X:ℝ)*w/u) * ∑ p ∈ eligible y Y D A, (1:ℝ)/p := (Finset.mul_sum ..).symm
    _ ≤ ((X:ℝ)*w/u)*c := mul_le_mul_of_nonneg_left
      (eligible_mass hy (Finset.mem_powerset.mp hD) (Finset.mem_powerset.mp hA)) (by positivity)
    _ = _ := by rw [prodrec]; dsimp [w,c]; ring

theorem scale_mean_uniform (X Y : ℕ) {y : ℝ} (hy : 1 < y) (hY : 2 ≤ Y)
    (hlog : Real.log Y ≤ 2*Real.log y) :
    (∑ i ∈ Finset.range X, scaleContribution y Y (i+1)) ≤
      X * (8 * Real.log 4 * Real.exp (Mertens.mertens2NatConst + 6 * Real.exp 2)) := by
  apply (scale_sum_bound X Y hy).trans
  have hp := rankin_product hY (show 0 ≤ (0:ℝ) by rfl) (by simp)
  simp only [Real.rpow_zero] at hp
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hy' := Real.log_pos hy
  calc
    _ ≤ X * (4 * Real.log 4 / Real.log y) *
        (Real.exp (Mertens.mertens2NatConst + 6 * Real.exp 2) * (2 * Real.log y)) := by
        gcongr
        exact hp.trans (mul_le_mul_of_nonneg_left hlog (Real.exp_nonneg _))
    _ = _ := by field_simp; ring

end OMA.HT448
namespace OMA.HT448

def largestFactor (z : ℕ × ℕ) := (z.1*z.2).primeFactors.sup id

theorem largest_mem {z : ℕ × ℕ} (h : 0 < largestFactor z) :
    largestFactor z ∈ (z.1*z.2).primeFactors := by
  have hne : (z.1*z.2).primeFactors.Nonempty := by
    by_contra! he
    simp only [largestFactor, he, Finset.sup_empty, Nat.bot_eq_zero, lt_self_iff_false] at h
  simpa only [Set.image_id, Finset.mem_coe, largestFactor] using
    (Finset.sup_mem_of_nonempty (f := id) hne)

theorem squarefree_tau {s : ℕ} (hs : Squarefree s) :
    s.divisors.card = 2^s.primeFactors.card := by
  rw [Nat.card_divisors hs.ne_zero, ← Finset.prod_const]
  exact Finset.prod_congr rfl (fun p hp => by
    rw [Nat.factorization_eq_one_of_squarefree hs (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)])

abbrev Label := Sigma (fun _ : Finset ℕ => Sigma (fun _ : Finset ℕ => ℕ))

def label (z : ℕ × ℕ) : Label :=
  ⟨(z.1*z.2).primeFactors.erase (largestFactor z),z.1.primeFactors.erase (largestFactor z),largestFactor z⟩

def decode (e : Label) : ℕ × ℕ :=
  (e.2.2 * supportValue e.2.1, supportValue (e.1 \ e.2.1))

theorem label_properties {n : ℕ} (hs : Squarefree n) {z : ℕ × ℕ}
    (hz : z ∈ reducedPairs n) (hpos : 0 < largestFactor z) (hleft : largestFactor z ∣ z.1) :
    decode (label z) = z ∧ largestFactor z * supportValue (label z).1 = z.1*z.2 ∧
      (z.1*z.2).divisors.card = 2^((label z).1.card+1) := by
  have hs' := hs.squarefree_of_dvd (Finset.mem_filter.mp hz).2.2.1
  have hc := (Finset.mem_filter.mp hz).2.1
  obtain ⟨ha,hb⟩ := (Nat.squarefree_mul hc).mp hs'
  let p := largestFactor z
  have hp : p ∈ (z.1*z.2).primeFactors := largest_mem hpos
  have hpa : p ∈ z.1.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp,hleft,ha.ne_zero⟩
  have hdiff : (label z).1 \ (label z).2.1 = z.2.primeFactors := by
    change ((z.1*z.2).primeFactors.erase p) \ (z.1.primeFactors.erase p) = _
    rw [Nat.primeFactors_mul ha.ne_zero hb.ne_zero]
    have hdis := Finset.disjoint_left.mp hc.disjoint_primeFactors
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_union]
    grind
  have prodErase {v : ℕ} (hv : Squarefree v) (hpv : p ∈ v.primeFactors) :
      p * supportValue (v.primeFactors.erase p) = v :=
    (Finset.mul_prod_erase _ (fun i : ℕ => i) hpv).trans (Nat.prod_primeFactors_of_squarefree hv)
  refine ⟨Prod.ext (prodErase ha hpa) ?_,prodErase hs' hp,?_⟩
  · change supportValue ((label z).1 \ (label z).2.1) = _
    rw [hdiff]
    exact Nat.prod_primeFactors_of_squarefree hb
  · rw [squarefree_tau hs']
    congr 1
    exact (Finset.card_erase_add_one hp).symm

noncomputable def orientedPairs (n Y : ℕ) (y : ℝ) :=
  (reducedPairs n).filter fun z => y < largestFactor z ∧ largestFactor z ≤ Y ∧ largestFactor z ∣ z.1

theorem oriented_bound {n Y : ℕ} {y : ℝ} (hy : 1 < y) (hs : Squarefree n) :
    (∑ z ∈ orientedPairs n Y y, (2:ℝ)/(z.1*z.2).divisors.card) ≤ scaleContribution y Y n := by
  classical
  let S := orientedPairs n Y y
  let T : Finset Label := (Nat.primesLE Y).powerset.sigma fun D =>
    D.powerset.sigma fun A => eligible y Y D A
  let w (e : Label) : ℝ := if e.2.2 * supportValue e.1 ∣ n then (1/2:ℝ)^e.1.card else 0
  have data {z : ℕ × ℕ} (hz : z ∈ S) := (Finset.mem_filter.mp hz)
  have pos {z : ℕ × ℕ} (hz : z ∈ S) : 0 < largestFactor z := by
    have h := (data hz).2.1
    exact_mod_cast (show (0:ℝ) < largestFactor z by linarith)
  have key {z : ℕ × ℕ} (hz : z ∈ S) := label_properties hs (data hz).1 (pos hz) (data hz).2.2.2
  have sub : S.image label ⊆ T := by
    intro e he
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp he
    have h := data hz
    have hr := (Finset.mem_filter.mp h.1).2
    have hp := largest_mem (pos hz)
    have hdec := (key hz).1
    have h1 := congrArg Prod.fst hdec
    have h2 := congrArg Prod.snd hdec
    change (label z).2.2 * supportValue (label z).2.1 = z.1 at h1
    change supportValue ((label z).1 \ (label z).2.1) = z.2 at h2
    apply Finset.mem_sigma.mpr
    constructor
    · apply Finset.mem_powerset.mpr
      intro p hmem
      have hi := Finset.mem_of_mem_erase hmem
      exact Nat.mem_primesLE.mpr ⟨(Finset.le_sup (f := id) hi).trans h.2.2.1,
        Nat.prime_of_mem_primeFactors hi⟩
    · apply Finset.mem_sigma.mpr
      constructor
      · apply Finset.mem_powerset.mpr
        intro p hmem
        obtain ⟨hne,ha⟩ := Finset.mem_erase.mp hmem
        exact Finset.mem_erase.mpr ⟨hne,Nat.primeFactors_mono (dvd_mul_right ..)
          (hs.squarefree_of_dvd hr.2.1).ne_zero ha⟩
      · apply Finset.mem_filter.mpr
        refine ⟨Nat.mem_primesLE.mpr ⟨h.2.2.1,Nat.prime_of_mem_primeFactors hp⟩,h.2.1,?_,?_⟩
        · simpa only [h1,h2] using hr.2.2.1
        · simpa only [h1,h2] using hr.2.2.2
  have inj : Set.InjOn label S := fun a ha b hb hab =>
    (key ha).1.symm.trans ((congrArg decode hab).trans (key hb).1)
  calc
    _ = ∑ e ∈ S.image label, w e := by
      rw [Finset.sum_image inj]
      apply Finset.sum_congr rfl
      intro z hz
      have h := key hz
      have hd : (label z).2.2 * supportValue (label z).1 ∣ n :=
        h.2.1 ▸ (Finset.mem_filter.mp (data hz).1).2.2.1
      dsimp only [w]
      rw [if_pos hd, h.2.2, pow_succ, Nat.cast_mul, Nat.cast_pow]
      norm_num only [Nat.cast_ofNat, div_pow, one_pow]
      field_simp
    _ ≤ ∑ e ∈ T, w e := Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by
      dsimp [w]; split <;> positivity)
    _ = _ := by simp [T, w, Finset.sum_sigma, scaleContribution]

end OMA.HT448
namespace OMA.HT448

noncomputable def scaleEdge (j : ℕ) : ℝ := Real.exp (2^j)
noncomputable def scaleEnd (j : ℕ) : ℕ := ⌊scaleEdge (j+1)⌋₊

theorem edge_gt_one (j : ℕ) : 1 < scaleEdge j := Real.one_lt_exp_iff.mpr (by positivity)

theorem interval_cover {p M : ℕ} (hp : 3 ≤ p) (hm : (p:ℝ) ≤ scaleEdge M) :
    ∃ j ∈ Finset.range M, scaleEdge j < p ∧ p ≤ scaleEnd j := by
  induction M with
  | zero =>
    have h : (3:ℝ) ≤ p := by exact_mod_cast hp
    simp only [scaleEdge, pow_zero] at hm
    linarith [Real.exp_one_lt_three]
  | succ M ih =>
    by_cases h : (p:ℝ) ≤ scaleEdge M
    · obtain ⟨j,hj,hl,hr⟩ := ih h
      exact ⟨j,Finset.range_mono (by omega) hj,hl,hr⟩
    · exact ⟨M,Finset.mem_range.mpr (by omega),lt_of_not_ge h,Nat.le_floor hm⟩

noncomputable def pairMass (z : ℕ × ℕ) := (1:ℝ)/((z.1*z.2).divisors.card:ℝ)

theorem swap_reduced {n : ℕ} {z : ℕ × ℕ} (hz : z ∈ reducedPairs n) :
    z.swap ∈ reducedPairs n := by
  obtain ⟨hab,hcop,hd,h1,h2⟩ := Finset.mem_filter.mp hz
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb,ha⟩,
    hcop.symm,by simpa [Nat.mul_comm] using hd,h2,h1⟩

theorem small_largest {n : ℕ} (hn : Squarefree n) {z : ℕ × ℕ}
    (hz : z ∈ reducedPairs n) (ht : largestFactor z ≤ 2) : z = (1,1) := by
  let s := z.1*z.2
  have hd := (Finset.mem_filter.mp hz).2
  have hs : Squarefree s := hn.squarefree_of_dvd hd.2.1
  have sub : s.primeFactors ⊆ {2} := by
    intro p hp
    have h : p ≤ 2 := (Finset.le_sup (f := id) hp).trans ht
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    simp [show p = 2 by omega]
  have hv : s ∣ 2 := by
    have := Finset.prod_dvd_prod_of_subset s.primeFactors {2} (fun i : ℕ => i) sub
    simpa [Nat.prod_primeFactors_of_squarefree hs] using this
  have hdv := Nat.le_of_dvd (by decide : 0 < 2) hv
  have hz1 : 0 < z.1 := Nat.pos_of_mem_divisors (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
  have hz2 : 0 < z.2 := Nat.pos_of_mem_divisors (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).2
  have ha : z.1 ≤ 2 := (Nat.le_mul_of_pos_right _ hz2).trans hdv
  have hb : z.2 ≤ 2 := (Nat.le_mul_of_pos_left _ hz1).trans hdv
  have h1 := hd.2.2.1
  have h2 := hd.2.2.2
  change z.1 * z.2 ≤ 2 at hdv
  apply Prod.ext <;> simp only <;> grind

theorem scale_pair_bound {n Y : ℕ} {y : ℝ} (hs : Squarefree n) (hy : 1 < y) :
    (∑ z ∈ (reducedPairs n).filter (fun z => y < largestFactor z ∧ largestFactor z ≤ Y),
      pairMass z) ≤ scaleContribution y Y n := by
  classical
  let T := orientedPairs n Y y
  let S := (reducedPairs n).filter (fun z => y < largestFactor z ∧ largestFactor z ≤ Y)
  have sub : S ⊆ T ∪ T.image Prod.swap := by
    intro z hz
    obtain ⟨hr,hl,hu⟩ := Finset.mem_filter.mp hz
    have hpos : 0 < largestFactor z := by exact_mod_cast (show (0:ℝ) < largestFactor z by linarith)
    have hm := largest_mem hpos
    have hp := Nat.prime_of_mem_primeFactors hm
    rcases hp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hm) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr,hl,hu,h⟩)
    · have he : largestFactor z.swap = largestFactor z := by simp [largestFactor,Nat.mul_comm]
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨z.swap,Finset.mem_filter.mpr
        ⟨swap_reduced hr,he ▸ hl, he ▸ hu, he ▸ h⟩,z.swap_swap⟩
  have hw (z : ℕ × ℕ) : 0 ≤ pairMass z := by dsimp [pairMass]; positivity
  calc
    _ ≤ ∑ z ∈ T ∪ T.image Prod.swap, pairMass z :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => hw z)
    _ ≤ (∑ z ∈ T, pairMass z) + ∑ z ∈ T.image Prod.swap, pairMass z := by
      have h := Finset.sum_union_inter (s₁ := T) (s₂ := T.image Prod.swap) (f := pairMass)
      linarith [Finset.sum_nonneg (s := T ∩ T.image Prod.swap) (fun z _ => hw z)]
    _ = ∑ z ∈ T, (2:ℝ)/(z.1*z.2).divisors.card := by
      rw [Finset.sum_image (fun _ _ _ _ e => Prod.swap_injective e), ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z _
      simp only [pairMass, Prod.fst_swap, Prod.snd_swap, Nat.mul_comm z.2 z.1]
      ring
    _ ≤ _ := oriented_bound hy hs

end OMA.HT448
namespace OMA.HT448

/-- Summing a local estimate over the largest prime, the two disjoint factors,
and the prime support gives a single Euler product. -/
theorem scale_assembly {Y : ℕ} {y C : ℝ} (hy : 1 < y) (hC : 0 ≤ C)
    (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p)
    (K : Finset ℕ → Finset ℕ → ℕ → ℝ)
    (hk : ∀ D ⊆ Nat.primesLE Y, ∀ A ⊆ D, ∀ p ∈ eligible y Y D A,
      K D A p ≤ (C * ((1/2:ℝ)^D.card * ∏ l ∈ D, a l / l)) * (1/p)) :
    (∑ D ∈ (Nat.primesLE Y).powerset, ∑ A ∈ D.powerset, ∑ p ∈ eligible y Y D A, K D A p) ≤
      (C * (4 * Real.log 4 / Real.log y)) * ∏ l ∈ Nat.primesLE Y, (1 + a l / l) := by
  rw [← sum_orientations, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro D hD
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro A hA
  have h := Finset.sum_le_sum (hk D (Finset.mem_powerset.mp hD) A (Finset.mem_powerset.mp hA))
  rw [← Finset.mul_sum] at h
  apply h.trans
  rw [mul_right_comm C]
  apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (eligible_mass hy (Finset.mem_powerset.mp hD) (Finset.mem_powerset.mp hA)) hC)
  exact mul_nonneg (by positivity) (Finset.prod_nonneg (fun p _ => div_nonneg (ha p) (Nat.cast_nonneg _)))

noncomputable def largeScale (X : ℕ) (y : ℝ) (Y n : ℕ) : ℝ :=
  ∑ D ∈ (Nat.primesLE Y).powerset, ∑ A ∈ D.powerset, ∑ p ∈ eligible y Y D A,
    if X < (p * supportValue D)^2 ∧ p * supportValue D ∣ n then (1/2:ℝ)^D.card else 0

theorem large_scale_mean {X Y : ℕ} {y h : ℝ} (hX : 0 < X) (hY : 2 ≤ Y) (hy : 1 < y)
    (hh : 0 ≤ h) (ht : h * Real.log Y ≤ 2) (hlog : Real.log Y ≤ 2 * Real.log y) :
    (∑ i ∈ Finset.range X, largeScale X y Y (i+1)) ≤
      X * Real.exp (-(h * Real.log X / 2)) *
        (8 * Real.exp 2 * Real.log 4 * Real.exp (Mertens.mertens2NatConst + 6 * Real.exp 2)) := by
  classical
  let B := Real.exp (-(h * Real.log X / 2))
  let C := (X:ℝ)*B*Real.exp 2
  let K (D : Finset ℕ) (_ : Finset ℕ) (p : ℕ) := ∑ i ∈ Finset.range X,
    if X < (p * supportValue D)^2 ∧ p * supportValue D ∣ i+1 then (1/2:ℝ)^D.card else 0
  have hk (D : Finset ℕ) (hD : D ⊆ Nat.primesLE Y) (A : Finset ℕ) (_hA : A ⊆ D)
      (p : ℕ) (hp : p ∈ eligible y Y D A) : K D A p ≤
      (C * ((1/2:ℝ)^D.card * ∏ l ∈ D, (l:ℝ)^h / l)) * (1/p) := by
    let u := supportValue D
    let s := p*u
    have hu0 : 0 < u := supportValue_pos hD (fun _ h => (Nat.mem_primesLE.mp h).2)
    have hpY := Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hpY.2.pos
    have hs0 : 0 < (s:ℝ) := by exact_mod_cast Nat.mul_pos hpY.2.pos hu0
    have hB := Real.exp_pos (-(h * Real.log X / 2))
    have hu : (∏ l ∈ D, (l:ℝ)^h / l) = (u:ℝ)^h/u := by
      rw [Finset.prod_div_distrib, Real.finsetProd_rpow _ (fun l : ℕ => (l:ℝ)) (fun _ _ => Nat.cast_nonneg _) h]
      simp only [u,supportValue,Nat.cast_prod]
    rw [hu]
    have htilt : (p:ℝ)^h ≤ Real.exp 2 := by
      rw [Real.rpow_def_of_pos hp0]
      apply Real.exp_le_exp.mpr
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (Real.log_le_log hp0 (by exact_mod_cast hpY.1)) hh).trans ht
    by_cases he : X < s^2
    · have hxs : (X:ℝ) ≤ (s:ℝ)^2 := by exact_mod_cast he.le
      have hxx := Real.log_le_log (by exact_mod_cast hX) hxs
      rw [Real.log_pow, Nat.cast_ofNat] at hxx
      have hfactor : 1 ≤ B * (s:ℝ)^h := by
        rw [Real.rpow_def_of_pos hs0]
        dsimp [B]
        rw [← Real.exp_add]
        apply Real.one_le_exp_iff.mpr
        nlinarith [mul_le_mul_of_nonneg_left hxx hh]
      have hfactor' : 1 ≤ B * Real.exp 2 * (u:ℝ)^h := by
        apply hfactor.trans
        dsimp [s]
        rw [Nat.cast_mul,Real.mul_rpow hp0.le (Nat.cast_nonneg _)]
        calc
          _ ≤ B * (Real.exp 2 * (u:ℝ)^h) := by gcongr
          _ = _ := by ring
      have hk' : K D A p = ((X/s:ℕ):ℝ) * (1/2:ℝ)^D.card := by
        dsimp only [K]
        change (∑ i ∈ Finset.range X, if X < s^2 ∧ s ∣ i+1 then _ else _) = _
        simp only [he,true_and, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_multiples]
      rw [hk']
      calc
        _ ≤ ((X:ℝ)/s) * (1/2:ℝ)^D.card := mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)
        _ ≤ (((X:ℝ)/s) * (1/2:ℝ)^D.card) * (B * Real.exp 2 * (u:ℝ)^h) := by
          simpa using mul_le_mul_of_nonneg_left hfactor' (show 0 ≤ ((X:ℝ)/s) * (1/2:ℝ)^D.card by positivity)
        _ = _ := by dsimp [s,C]; push_cast; ring
    · have ht0 : K D A p = 0 := by simp [K,show ¬X < (p*supportValue D)^2 from he]
      rw [ht0]
      dsimp [C,B]
      positivity
  have ha := scale_assembly hy (show 0 ≤ C by dsimp [C,B]; positivity) _ (fun p => Real.rpow_nonneg (Nat.cast_nonneg p) _) K hk
  have eq : (∑ i ∈ Finset.range X, largeScale X y Y (i+1)) =
      ∑ D ∈ (Nat.primesLE Y).powerset, ∑ A ∈ D.powerset, ∑ p ∈ eligible y Y D A, K D A p := by
    unfold largeScale K
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro D _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [eq]
  apply ha.trans
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hy0 := Real.log_pos hy
  have hc : 0 ≤ C := by dsimp [C,B]; positivity
  calc
    _ ≤ (C * (4 * Real.log 4 / Real.log y)) *
      (Real.exp (Mertens.mertens2NatConst + 6 * Real.exp 2) * (2 * Real.log y)) :=
      mul_le_mul_of_nonneg_left ((rankin_product hY hh ht).trans
        (mul_le_mul_of_nonneg_left hlog (Real.exp_nonneg _))) (by positivity)
    _ = _ := by dsimp [C,B]; field_simp; ring

end OMA.HT448
namespace OMA.HT448

noncomputable def scaleStart (j : ℕ) := ⌊scaleEdge j⌋₊
theorem scale_floor_ge_two (j : ℕ) : 2 ≤ scaleStart j := by
  apply Nat.le_floor
  have h : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  exact Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr h)

theorem scale_log (j : ℕ) : Real.log (scaleEdge j) = 2^j := Real.log_exp _

theorem scale_logs (j : ℕ) :
    Real.log (scaleEnd j) ≤ 2 * Real.log (scaleEdge j) ∧
    j * Real.log 2 - Real.log 2 ≤ Real.log (Real.log (scaleStart j)) := by
  let y := scaleEdge j
  let Y := scaleStart j
  have hy := edge_gt_one j
  have hY : (2:ℝ) ≤ Y := by exact_mod_cast scale_floor_ge_two j
  have hYl : 0 < Real.log Y := Real.log_pos (by linarith)
  constructor
  · have h2 : 2 ≤ scaleEnd j := scale_floor_ge_two (j+1)
    calc
      _ ≤ Real.log (scaleEdge (j+1)) := Real.log_le_log (by exact_mod_cast (show 0 < scaleEnd j by omega))
        (Nat.floor_le (Real.exp_nonneg _))
      _ = _ := by rw [scale_log,scale_log,pow_succ]; ring
  · have hbound : y ≤ (Y:ℝ)^2 := by
      have := Nat.lt_floor_add_one y
      change y < (Y:ℝ)+1 at this
      nlinarith
    have hl := Real.log_le_log (show 0 < y from (Real.exp_pos _)) hbound
    rw [Real.log_pow] at hl
    have h := Real.log_le_log (Real.log_pos hy) hl
    rw [Real.log_mul (by norm_num) hYl.ne',scale_log,Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    exact sub_le_iff_le_add.mpr (by simpa [add_comm] using h)

theorem scale_decay (j : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    Real.exp (-d * Real.log (Real.log (scaleStart j))) ≤
      Real.exp (d*Real.log 2) * Real.exp (-(d*Real.log 2))^j := by
  rw [← Real.exp_nat_mul,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left (scale_logs j).2 hd]

theorem active_scales (X : ℕ) :
    ∃ M : ℕ, (X:ℝ) ≤ scaleEdge M ∧ (∀ m, M = m+1 → (2:ℝ)^m ≤ Real.log X) := by
  have h : ∃ M : ℕ, (X:ℝ) ≤ scaleEdge M := by
    refine ⟨X,?_⟩
    have hX : X ≤ 2^X := by
      induction X with
      | zero => norm_num
      | succ k ih => rw [pow_succ]; have h := Nat.one_le_two_pow (n := k); omega
    have hR : (X:ℝ) ≤ 2^X := by exact_mod_cast hX
    exact hR.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  refine ⟨Nat.find h,Nat.find_spec h,?_⟩
  intro m hm
  have hn := Nat.find_min h (show m < Nat.find h by omega)
  apply (Real.le_log_iff_exp_le (by
    have := lt_of_not_ge hn
    exact (Real.exp_pos _).trans this)).mpr
  exact (lt_of_not_ge hn).le

noncomputable def delta : ℝ := (5/4)*Real.log (5/4) - 1/4
noncomputable def eta : ℝ := (1/2)+(5/4)*Real.log (3/4)

noncomputable def exceptionalSet (X j : ℕ) := (Finset.range X).filter fun i =>
  (5/4:ℝ)*Real.log (Real.log (scaleStart j)) < omegaLE (scaleStart j) (i+1)

end OMA.HT448
namespace OMA.HT448

theorem prime_weight {n Y : ℕ} (hn : Squarefree n) (q : ℝ) :
    squareWeight (fun p => if p ≤ Y then q else 1) n = q^(omegaLE Y n) := by
  classical
  have sets : n.primeFactors.filter (· ≤ Y) = (Nat.primesLE Y).filter (· ∣ n) := by
    ext p
    simp only [Finset.mem_filter,Nat.mem_primeFactors_of_ne_zero hn.ne_zero,Nat.mem_primesLE]
    tauto
  rw [squareWeight, if_pos hn, omegaLE, ← sets, ← Finset.prod_const, Finset.prod_filter]

theorem ordinary_multiplier {n Y : ℕ} {q b : ℝ} (hn : Squarefree n)
    (hq : 0 < q) (hq1 : q ≤ 1) (ho : (omegaLE Y n:ℝ) ≤ b*Real.log (Real.log Y)) :
    1 ≤ Real.exp (-(b*Real.log (Real.log Y)*Real.log q)) *
      squareWeight (fun p => if p ≤ Y then q else 1) n := by
  rw [prime_weight hn, ← Real.rpow_natCast, Real.rpow_def_of_pos hq, ← Real.exp_add]
  apply Real.one_le_exp_iff.mpr
  nlinarith [mul_le_mul_of_nonpos_right ho (Real.log_nonpos hq.le hq1)]

/-- Count ordinary squarefree multiples of one fixed small support. All prime weights
on the support are retained and the residual factor is counted at the integer cutoff. -/
theorem ordinary_multiples {X Y s : ℕ} {q b : ℝ} (hY : 2 ≤ Y) (hR : Y ≤ X/s)
    (_hs : 0 < s) (hq : 0 < q) (hq1 : q ≤ 1) :
    (((Finset.range X).filter (fun i => s ∣ i+1 ∧ Squarefree (i+1) ∧
      (omegaLE Y (i+1):ℝ) ≤ b * Real.log (Real.log Y))).card:ℝ) ≤
      ((Real.exp (-(b*Real.log (Real.log Y)*Real.log q)) *
       (2 + 2 * Real.log 4 * Real.exp ((2-q)*Mertens.mertens2NatConst))) *
        Real.exp (-(1-q)*Real.log (Real.log Y))) *
      ((X:ℝ)/s * squareWeight (fun p => if p ≤ Y then q else 1) s) := by
  classical
  let a (p : ℕ) := if p ≤ Y then q else 1
  let L := Real.exp (-(b*Real.log (Real.log Y)*Real.log q))
  let S := (Finset.range X).filter (fun i => s ∣ i+1 ∧ Squarefree (i+1) ∧
    (omegaLE Y (i+1):ℝ) ≤ b * Real.log (Real.log Y))
  let r (i : ℕ) := (i+1)/s
  have fac {i} (hi : i ∈ S) : s*r i = i+1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hi).2.1
  have nonneg (v : ℕ) : 0 ≤ squareWeight a v := by
    unfold squareWeight
    split
    · apply Finset.prod_nonneg
      intro p _
      dsimp [a]
      split <;> positivity
    · rfl
  have range : S.image r ⊆ Finset.Icc 1 (X/s) := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    apply Finset.mem_Icc.mpr
    constructor
    · by_contra! h
      have h0 : r i = 0 := by omega
      have := fac hi
      simp [h0] at this
    · exact Nat.div_le_div_right (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
  have inj : Set.InjOn r S := by
    intro i hi j hj e
    have h := (fac hi).symm.trans ((congrArg (s*·) e).trans (fac hj))
    omega
  have per {i} (hi : i ∈ S) : 1 ≤ (L*squareWeight a s)*squareWeight a (r i) := by
    obtain ⟨_,_,hf,ho⟩ := Finset.mem_filter.mp hi
    have h := ordinary_multiplier hf hq hq1 ho
    have hsf : Squarefree (s*r i) := (fac hi).symm ▸ hf
    change 1 ≤ L*squareWeight a (i+1) at h
    rw [← fac hi, squareWeight_mul hsf, ← mul_assoc] at h
    exact h
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hL : 0 ≤ L := Real.exp_nonneg _
  let C := 2 + 2 * Real.log 4 * Real.exp ((2-q)*Mertens.mertens2NatConst)
  let V := Real.exp (-(1-q)*Real.log (Real.log Y))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hV : 0 ≤ V := Real.exp_nonneg _
  calc
    (S.card:ℝ) = ∑ _ ∈ S, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ S, (L*squareWeight a s)*squareWeight a (r i) :=
      Finset.sum_le_sum (fun _ hi => per hi)
    _ = (L*squareWeight a s) * ∑ m ∈ S.image r, squareWeight a m := by
      rw [Finset.sum_image inj, Finset.mul_sum]
    _ ≤ (L*squareWeight a s) * (C * ((X/s:ℕ):ℝ) * V) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hL (nonneg _))
      exact (Finset.sum_le_sum_of_subset_of_nonneg range (fun m _ _ => nonneg m)).trans
        (residual_weighted_count hY hR hq.le hq1)
    _ ≤ (L*squareWeight a s) * (C * ((X:ℝ)/s) * V) := by
      gcongr
      · exact mul_nonneg hL (nonneg _)
      · exact Nat.cast_div_le
    _ = _ := by dsimp [C,L,V,a]; ring

end OMA.HT448
namespace OMA.HT448

noncomputable def residualCoeff (Y : ℕ) (b q : ℝ) :=
  (Real.exp (-(b*Real.log (Real.log Y)*Real.log q)) *
    (2+2*Real.log 4*Real.exp ((2-q)*Mertens.mertens2NatConst))) *
      Real.exp (-(1-q)*Real.log (Real.log Y))

noncomputable def smallScale (X Y₀ : ℕ) (y : ℝ) (Y : ℕ) (b : ℝ) (n : ℕ) : ℝ :=
  ∑ D ∈ (Nat.primesLE Y).powerset, ∑ A ∈ D.powerset, ∑ p ∈ eligible y Y D A,
    if (p*supportValue D)^2 ≤ X ∧ p*supportValue D ∣ n ∧ Squarefree n ∧
      (omegaLE Y₀ n:ℝ) ≤ b * Real.log (Real.log Y₀) then (1/2:ℝ)^D.card else 0

theorem small_scale_sum (X Y₀ Y : ℕ) (y b q : ℝ) (hy : 1 < y) (hY : 2 ≤ Y₀)
    (hlow : (Y₀:ℝ) ≤ y) (hq : 0 < q) (hq1 : q ≤ 1) :
    (∑ i ∈ Finset.range X, smallScale X Y₀ y Y b (i+1)) ≤
      ((X * residualCoeff Y₀ b q) * (4 * Real.log 4 / Real.log y)) *
        ∏ l ∈ Nat.primesLE Y, (1 + (if l ≤ Y₀ then q else 1) / l) := by
  classical
  let a (p : ℕ) := if p ≤ Y₀ then q else 1
  have ha (p : ℕ) : 0 ≤ a p := by dsimp [a]; split <;> linarith
  let C := residualCoeff Y₀ b q
  have hC : 0 ≤ C := by
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    dsimp [C,residualCoeff]
    positivity
  let K (D A : Finset ℕ) (p : ℕ) := ∑ i ∈ Finset.range X, if
    (p*supportValue D)^2 ≤ X ∧ p*supportValue D ∣ i+1 ∧ Squarefree (i+1) ∧
      (omegaLE Y₀ (i+1):ℝ) ≤ b * Real.log (Real.log Y₀) then (1/2:ℝ)^D.card else 0
  have hk (D : Finset ℕ) (hD : D ⊆ Nat.primesLE Y) (A : Finset ℕ) (_hA : A ⊆ D)
      (p : ℕ) (hp : p ∈ eligible y Y D A) :
      K D A p ≤ (X * C * ((1/2:ℝ)^D.card * ∏ l ∈ D, a l / l)) * (1/p) := by
    let u := supportValue D
    let s := p*u
    have hDP (l : ℕ) (hl : l ∈ D) : l.Prime := (Nat.mem_primesLE.mp (hD hl)).2
    have hu : 0 < u := Finset.prod_pos (fun l hl => (hDP l hl).pos)
    have hpr := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
    have hs : 0 < s := Nat.mul_pos hpr.pos hu
    have hpY : Y₀ < p := by exact_mod_cast hlow.trans_lt (Finset.mem_filter.mp hp).2.1
    have hprod : 0 ≤ ∏ l ∈ D, a l / l :=
      Finset.prod_nonneg (fun l _ => div_nonneg (ha l) (Nat.cast_nonneg _))
    by_cases hsize : s^2 ≤ X
    · have hR := residual_range hs (show s*s ≤ X by simpa [sq] using hsize)
          (dvd_mul_right p u) hpY.le
      have hmass := ordinary_multiples (X := X) (s := s) (b := b) hY hR hs hq hq1
      have hfit : squareWeight a s ≤ ∏ l ∈ D, a l := by
        by_cases hf : Squarefree s
        · have hc := Nat.coprime_of_squarefree_mul hf
          have hsf := (Nat.squarefree_mul hc).mp hf
          rw [show s = p*u by rfl, squareWeight_mul hf, squareWeight, if_pos hsf.1,
            squareWeight, if_pos hsf.2, hpr.primeFactors, Finset.prod_singleton,
            show u.primeFactors = D from Nat.primeFactors_prod hDP]
          simp [a, hpY.not_ge]
        · simpa only [squareWeight,if_neg hf] using Finset.prod_nonneg (s := D) (fun l _ => ha l)
      dsimp only [K]
      change (∑ i ∈ Finset.range X, if s^2 ≤ X ∧ _ then _ else _) ≤ _
      simp only [hsize,true_and,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right hmass (show 0 ≤ (1/2:ℝ)^D.card by positivity)).trans
      change (C * ((X:ℝ)/s * squareWeight a s)) * _ ≤ _
      calc
        _ ≤ (C*((X:ℝ)/s * (∏ l ∈ D, a l)))*(1/2:ℝ)^D.card := by gcongr
        _ = _ := by
          rw [Finset.prod_div_distrib]
          dsimp [s,u,supportValue]
          push_cast
          ring
    · have h0 : K D A p = 0 := by simp [K,show ¬(p*supportValue D)^2 ≤ X from hsize]
      rw [h0]
      positivity
  have eq : (∑ i ∈ Finset.range X, smallScale X Y₀ y Y b (i+1)) =
      ∑ D ∈ (Nat.primesLE Y).powerset, ∑ A ∈ D.powerset, ∑ p ∈ eligible y Y D A, K D A p := by
    unfold smallScale K
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro D _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [eq]
  exact scale_assembly hy (mul_nonneg (Nat.cast_nonneg X) hC) a ha K hk

end OMA.HT448
namespace OMA.HT448

/-- Choice of the first scale with exceptional proportion at most t. -/
theorem choose_cutoff {t d : ℝ} (ht : 0 < t) (ht1 : t ≤ 1/2) (hd : 0 < d) :
    ∃ J : ℕ, Real.exp (-d)^J ≤ t ∧ (J:ℝ) ≤ Real.log (1/t)/d + 1 := by
  let v := Real.log (1/t)/d
  refine ⟨⌈v⌉₊,?_,?_⟩
  · rw [← Real.exp_nat_mul, ← Real.exp_log ht]
    apply Real.exp_le_exp.mpr
    have h := (div_le_iff₀ hd).mp (Nat.le_ceil v)
    rw [one_div,Real.log_inv] at h
    linarith
  · apply (Nat.ceil_lt_add_one _).le
    exact div_nonneg (Real.log_nonneg (by rw [le_div_iff₀ ht]; linarith)) hd.le

theorem finite_geom {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ j ∈ Finset.range m, r^j ≤ (1-r)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hr hr1]
  exact (summable_geometric_of_lt_one hr hr1).sum_le_tsum _ (fun i _ => pow_nonneg hr i)

theorem finite_geom_tail {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (J M : ℕ) :
    ∑ j ∈ Finset.Ico J M, r^j ≤ r^J * (1-r)⁻¹ := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp_rw [pow_add, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (finite_geom hr hr1 _) (pow_nonneg hr _)

/-- All active Rankin remainders together cost a bounded constant.
The last index m satisfies 2^m ≤ log X. -/
theorem finite_rankin_sum {X : ℕ} {m : ℕ} (hm : (2:ℝ)^m ≤ Real.log X) :
    (∑ j ∈ Finset.range (m+1), Real.exp (-(Real.log X / (2 * 2^j)))) ≤
      (1 - Real.exp (-(1/2:ℝ)))⁻¹ := by
  let r := Real.exp (-(1/2:ℝ))
  calc
    _ ≤ ∑ j ∈ Finset.range (m+1), r^(m+1-1-j) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjm : j ≤ m := by simpa using Finset.mem_range.mp hj
      rw [Nat.add_sub_cancel, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have h : (m-j:ℕ) ≤ (2:ℕ)^(m-j) := by
        induction (m-j) with
        | zero => norm_num
        | succ k ih => rw [pow_succ]; have := Nat.one_le_two_pow (n := k); omega
      have h' : ((m-j:ℕ):ℝ) ≤ (2:ℝ)^(m-j) := by exact_mod_cast h
      have hh : ((m-j:ℕ):ℝ) * (2:ℝ)^j ≤ Real.log X := by
        calc
          _ ≤ (2:ℝ)^(m-j)*2^j := by gcongr
          _ = 2^m := by rw [← pow_add,Nat.sub_add_cancel hjm]
          _ ≤ _ := hm
      have : ((m-j:ℕ):ℝ)/2 ≤ Real.log X / (2*2^j) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
    _ = ∑ j ∈ Finset.range (m+1), r^j := Finset.sum_range_reflect _ _
    _ ≤ _ := finite_geom (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by norm_num)) _

end OMA.HT448
namespace OMA.HT448

noncomputable def meanConst :=
  8 * Real.log 4 * Real.exp (Mertens.mertens2NatConst + 6 * Real.exp 2)
noncomputable def rankinConst :=
  8 * Real.exp 2 * Real.log 4 * Real.exp (Mertens.mertens2NatConst + 6 * Real.exp 2)
noncomputable def smallConst :=
  8 * Real.log 4 * (2+2*Real.log 4*Real.exp ((2-(3/4:ℝ))*Mertens.mertens2NatConst)) *
    Real.exp ((2-(3/4:ℝ))*Mertens.mertens2NatConst) * Real.exp (eta*Real.log 2)
noncomputable def excConst :=
  Real.exp ((1/4)*Mertens.mertens2NatConst) * Real.exp (delta*Real.log 2)

noncomputable def actualScale (j n : ℕ) : ℝ :=
  if Squarefree n then scaleContribution (scaleEdge j) (scaleEnd j) n else 0

theorem contribution_nonneg (y : ℝ) (Y n : ℕ) : 0 ≤ scaleContribution y Y n := by
  unfold scaleContribution
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => by split <;> positivity)))

theorem actual_nonneg (j n : ℕ) : 0 ≤ actualScale j n := by
  unfold actualScale
  split
  · exact contribution_nonneg ..
  · rfl

end OMA.HT448
