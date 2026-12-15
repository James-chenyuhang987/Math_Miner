import Reuse

open Finset HC
open scoped Classical
open LineBox

theorem LineBox.ratio {s r t : ℕ} (hr : r ≤ s) (ht : t ≤ r) :
    (s-t).choose (r-t) * s^t ≤ s.choose r * r^t := (
  by
    induction t with
    | zero => simp
    | succ t ih =>
      have ht' : t ≤ r := by omega
      have ha := ih ht'
      let m := s - (t+1)
      let n := r - (t+1)
      have h1 : m+1 = s-t := by dsimp [m]; omega
      have h2 : n+1 = r-t := by dsimp [n]; omega
      have hc : (s-t) * m.choose n = (s-t).choose (r-t) * (r-t) := by
        simpa only [h1,h2] using Nat.add_one_mul_choose_eq m n
      have hb : (r-t) * s ≤ (s-t) * r := by
        have hb := Nat.mul_le_mul_left t hr
        have h3 : r-t+t = r := by omega
        have h4 : s-t+t = s := by omega
        nlinarith
      have hs : 0 < s-t := by omega
      apply Nat.le_of_mul_le_mul_left _ hs
      change (s-t) * (m.choose n * s^(t+1)) ≤ _
      calc
        _ = ((s-t) * m.choose n) * s^t * s := by ring
        _ = ((s-t).choose (r-t) * s^t) * ((r-t)*s) := by rw [hc]; ring
        _ ≤ (s.choose r * r^t) * ((s-t)*r) := Nat.mul_le_mul ha hb
        _ = _ := by ring
)

theorem LineBox.supersets {α : Type} [DecidableEq α] {B E : Finset α} {r : ℕ}
    (he : E ⊆ B) :
    ((powersetCard r B).filter fun X => E ⊆ X).card ≤
      (B.card - E.card).choose (r - E.card) := (
  by
    rw [← card_sdiff_of_subset he, ← card_powersetCard]
    apply card_le_card_of_injOn (fun X => X \ E)
    · intro X hx
      obtain ⟨hx,hE⟩ := mem_filter.mp hx
      obtain ⟨hb,hr⟩ := mem_powersetCard.mp hx
      exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hb Subset.rfl,
        by rw [card_sdiff_of_subset hE,hr]⟩
    · intro X hx Y hy e
      exact (sdiff_union_of_subset (mem_filter.mp hx).2).symm.trans
        ((congrArg (fun A => A ∪ E) e).trans (sdiff_union_of_subset (mem_filter.mp hy).2))
)

theorem LineBox.scale {s r t : ℕ} {h z p : ℝ} (hh : 0 < h) (hz : 1 ≤ z)
    (hs : h ≤ s) (ht : 1 ≤ t) (hu : t ≤ r) (e : p * h * z = r) :
    (r:ℝ)^t * s ≤ (s:ℝ)^t * (p^t * h * z^r) := (
  by
    have h1 : h^t * s ≤ (s:ℝ)^t * h := by
      obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      calc
        _ = h^a * (s:ℝ) * h := by rw [pow_succ]; ring
        _ ≤ (s:ℝ)^a * s * h := by gcongr
        _ = _ := by rw [pow_succ]
    have hp : 0 ≤ p := by
      have hz' : 0 < z := by linarith
      have hc : 0 ≤ p * h * z := e.symm ▸ Nat.cast_nonneg r
      exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left hc hz') hh
    calc
      _ = p^t * (h^t * s) * z^t := by rw [← e]; ring
      _ ≤ p^t * ((s:ℝ)^t * h) * z^r := by gcongr
      _ = _ := by ring
)

theorem LineBox.thin_free {α ι : Type} [DecidableEq α] {r : ℕ} {U I : Finset α}
    {J : Finset ι} {L : ι → Finset α} (h : thin r I J L) : free (edges r U J L) I := (
  by
    intro E he hei
    obtain ⟨he,j,hj,hel⟩ := mem_filter.mp he
    have b := card_le_card (subset_inter hei hel)
    rw [(mem_powersetCard.mp he).2] at b
    exact (h j hj).not_ge b
)

theorem LineBox.local_cover {α ι : Type} [DecidableEq α] {r : ℕ} {U C : Finset α}
    {J : Finset ι} {L : ι → Finset α} {G : Fam α} (hc : C ⊆ U)
    (hcov : ∀ E ∈ edges r U J L, E ⊆ C → ∃ B ∈ G, B ⊆ E)
    {j : ι} (hj : j ∈ J) {X : Finset α} (hx : X ∈ powersetCard r (C ∩ L j)) :
    ∃ B ∈ localEdges G (C ∩ L j), B ⊆ X := (
  by
    obtain ⟨hs,hr⟩ := mem_powersetCard.mp hx
    obtain ⟨hxc,hxj⟩ := subset_inter_iff.mp hs
    have e : X ∈ edges r U J L :=
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hxc.trans hc,hr⟩, j,hj,hxj⟩
    obtain ⟨B,hb,hbx⟩ := hcov X e hxc
    exact ⟨B,mem_filter.mpr ⟨hb,hbx.trans hs⟩,hbx⟩
)

theorem LineBox.tuning {q r N : ℕ} {z : ℝ} (hq : 0 < q) (hr : 1 ≤ r)
    (hz : 8 * (r:ℝ)^2 ≤ z) (hn : 8 * r * q < N) :
    ∃ h p : ℝ, (r:ℝ) ≤ h ∧ 8 * (q:ℝ) * h = N ∧
      0 < p ∧ p ≤ 1 / (8 * (r:ℝ)^2) ∧ p*h*z = r ∧
      8 * (r:ℝ)^2 * p * N = 64 * (r:ℝ)^3 * q / z := (
  by
    have hz' : 0 < z := lt_of_lt_of_le (by positivity) hz
    let h := (N:ℝ) / (8 * q)
    have v : (r:ℝ) ≤ h := by
      apply (le_div_iff₀ (by positivity : 0 < 8 * (q:ℝ))).mpr
      have b : 8 * (r:ℝ) * q < N := by exact_mod_cast hn
      linarith
    have hh : 0 < h := lt_of_lt_of_le (by positivity) v
    have hu : 8 * (q:ℝ) * h = N := by unfold h; field_simp
    refine ⟨h,(r:ℝ)/(h*z),v,hu,by positivity,?_,?_,?_⟩
    · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      rw [one_mul]
      gcongr
    · field_simp
    · rw [← hu]
      field_simp
      ring
)

theorem LineBox.charge_once {α ι : Type} [DecidableEq α] {J : Finset ι}
    {L : ι → Finset α} {G : Fam α} {p : ℝ} (hp : 0 ≤ p) (C : Finset α)
    (hl : linear J L) (hg : ∀ E ∈ G, 2 ≤ E.card) :
    (∑ j ∈ J, mass p (localEdges G (C ∩ L j))) ≤ mass p G := (
  by
    let F := fun j => localEdges G (C ∩ L j)
    have dis : Set.PairwiseDisjoint (↑J) F := by
      intro i hi j hj hij
      refine disjoint_left.mpr ?_
      intro E ei ej
      obtain ⟨eg,hei⟩ := mem_filter.mp ei
      have hej := (mem_filter.mp ej).2
      have es : E ⊆ L i ∩ L j :=
        subset_inter (hei.trans inter_subset_right) (hej.trans inter_subset_right)
      exact (show ¬ (2:ℕ) ≤ 1 by decide) ((hg E eg).trans ((card_le_card es).trans (hl i hi j hj hij)))
    have sub : J.biUnion F ⊆ G := by
      intro E he
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp he
      exact (mem_filter.mp hj).1
    have e : mass p (J.biUnion F) = ∑ j ∈ J, mass p (F j) := sum_biUnion dis
    exact e.symm.trans_le (monotonicity hp sub)
)

theorem LineBox.fraction {α : Type} [DecidableEq α] {B E : Finset α} {r : ℕ}
    (he : E ⊆ B) (ht : E.card ≤ r) (hr : r ≤ B.card) :
    (((powersetCard r B).filter fun X => E ⊆ X).card:ℝ) * (B.card:ℝ)^E.card ≤
      (B.card.choose r:ℝ) * (r:ℝ)^E.card := (
  by
    exact_mod_cast (Nat.mul_le_mul_right (B.card^E.card) (supersets (r:=r) he)).trans (ratio hr ht)
)

theorem LineBox.cost_edge {α : Type} [DecidableEq α] {B E : Finset α} {r : ℕ}
    {h z p : ℝ} (hh : 0 < h) (hz : 1 ≤ z) (hs : h ≤ B.card)
    (e : p * h * z = r) (hr : r ≤ B.card)
    (he : E ⊆ B) (ht : 1 ≤ E.card) (hu : E.card ≤ r) :
    (((powersetCard r B).filter fun X => E ⊆ X).card:ℝ) * B.card ≤
      B.card.choose r * (p^E.card * h * z^r) := (
  by
    have hs' : 0 < (B.card:ℝ) := hh.trans_le hs
    apply le_of_mul_le_mul_right _ (pow_pos hs' E.card)
    calc
      _ = ((((powersetCard r B).filter fun X => E ⊆ X).card:ℝ) * (B.card:ℝ)^E.card)
          * B.card := by ring
      _ ≤ ((B.card.choose r:ℝ) * (r:ℝ)^E.card) * B.card :=
          mul_le_mul_of_nonneg_right (fraction he hu hr) (by positivity)
      _ = (B.card.choose r:ℝ) * ((r:ℝ)^E.card * B.card) := by ring
      _ ≤ (B.card.choose r:ℝ) * ((B.card:ℝ)^E.card * (p^E.card * h * z^r)) :=
          mul_le_mul_of_nonneg_left (scale hh hz hs ht hu e) (by positivity)
      _ = _ := by ring
)

theorem LineBox.cost_line {α : Type} [DecidableEq α] {B : Finset α} {r : ℕ} {A : Fam α}
    {h z p : ℝ} (hh : 0 < h) (hz : 1 ≤ z) (hs : h ≤ B.card)
    (e : p * h * z = r) (hr : r ≤ B.card)
    (he : ∀ E ∈ A, E ⊆ B ∧ 1 ≤ E.card ∧ E.card ≤ r)
    (hcov : ∀ X ∈ powersetCard r B, ∃ E ∈ A, E ⊆ X) :
    (B.card:ℝ) ≤ mass p A * h * z^r := (
  by
    let G := fun E : Finset α => (powersetCard r B).filter fun X => E ⊆ X
    have c : powersetCard r B ⊆ A.biUnion G := by
      intro X hX
      obtain ⟨E,he,hE⟩ := hcov X hX
      exact mem_biUnion.mpr ⟨E,he,mem_filter.mpr ⟨hX,hE⟩⟩
    have h1 : B.card.choose r ≤ ∑ E ∈ A, (G E).card :=
      (card_powersetCard _ _).symm.trans_le ((card_le_card c).trans card_biUnion_le)
    have h2 : (B.card.choose r:ℝ) ≤ ∑ E ∈ A, ((G E).card:ℝ) := by exact_mod_cast h1
    have hb : 0 < (B.card.choose r:ℝ) := by exact_mod_cast Nat.choose_pos hr
    apply le_of_mul_le_mul_left _ hb
    calc
      _ ≤ (∑ E ∈ A, ((G E).card:ℝ)) * B.card := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ ∑ E ∈ A, (B.card.choose r:ℝ) * (p^E.card * h * z^r) := by
        rw [sum_mul]
        exact sum_le_sum fun E hE => cost_edge hh hz hs e hr (he E hE).1
          (he E hE).2.1 (he E hE).2.2
      _ = _ := by rw [← mul_sum, ← sum_mul,← sum_mul]; rfl
)

theorem LineBox.total_charge {α ι : Type} [DecidableEq α] {r : ℕ} {U C : Finset α}
    {J : Finset ι} {L : ι → Finset α} {h z p : ℝ}
    (hp : 0 < p) (hr : 1 ≤ r) (hh : (r:ℝ) ≤ h) (hz : 1 ≤ z) (e : p * h * z = r)
    (hl : linear J L) (hc : certified U r p (edges r U J L) C) :
    (∑ j ∈ J, ((C ∩ L j).card : ℝ)) ≤ J.card * h + (p * C.card) * h * z^r := (
  by
    obtain ⟨hc,G,hg,hw,hcov⟩ := hc
    have hh' : 0 < h := lt_of_lt_of_le (by positivity) hh
    let W := fun j => mass p (localEdges G (C ∩ L j))
    have localB : ∀ j ∈ J, ((C ∩ L j).card:ℝ) ≤ h + W j * h * z^r := by
      intro j hj
      by_cases ht : h ≤ (C ∩ L j).card
      · apply le_add_of_nonneg_of_le hh'.le
        have hr' : r ≤ (C ∩ L j).card := by exact_mod_cast hh.trans ht
        refine cost_line hh' hz ht e hr' ?_ (fun X hx => local_cover hc hcov hj hx)
        intro B hb
        obtain ⟨hb,hs⟩ := mem_filter.mp hb
        exact ⟨hs,le_trans (by decide : 1 ≤ 2) (hg B hb).2.1,(hg B hb).2.2⟩
      · have nn : 0 ≤ W j := nonnegative hp.le _
        exact (le_of_not_ge ht).trans (le_add_of_nonneg_right (by positivity))
    have wt : ∑ j ∈ J, W j ≤ p * C.card :=
      (charge_once hp.le C hl (fun E he => (hg E he).2.1)).trans hw
    refine (sum_le_sum localB).trans ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,← sum_mul]
    gcongr
)

theorem LineBox.halve {α ι : Type} [DecidableEq α] {q r : ℕ} {U C : Finset α}
    {J : Finset ι} {L : ι → Finset α} {h z p : ℝ}
    (hp : 0 < p) (hr : 1 ≤ r) (hh : (r:ℝ) ≤ h) (hz : 1 ≤ z) (e : p * h * z = r)
    (hq : 0 < q) (hzq : 2 * (r:ℝ) * z^r ≤ q)
    (hu : 8 * (q:ℝ) * h = U.card) (hj : J.card ≤ 2 * q^2)
    (hl : linear J L) (hd : dense q U J L)
    (hc : certified U r p (edges r U J L) C) : 2 * C.card ≤ U.card := (
  by
    have hs : (q:ℝ) * C.card ≤ ∑ j ∈ J, ((C ∩ L j).card:ℝ) := by
      exact_mod_cast hd C hc.1
    have h1 := hs.trans (total_charge hp hr hh hz e hl hc)
    have h2 : (J.card:ℝ) * h ≤ (q:ℝ) * U.card / 4 := by
      rw [← hu]
      have hh' := (Nat.cast_nonneg r (α:=ℝ)).trans hh
      have t : (J.card:ℝ) ≤ 2 * (q:ℝ)^2 := by exact_mod_cast hj
      linarith [mul_le_mul_of_nonneg_right t hh']
    have h3 : (p * C.card) * h * z^r ≤ q * (C.card:ℝ) / 2 := by
      have c : p*h ≤ r := (le_mul_of_one_le_right
        (mul_nonneg hp.le ((Nat.cast_nonneg r).trans hh)) hz).trans_eq e
      have z0 : 0 ≤ z := by linarith
      have h4 := mul_le_mul_of_nonneg_right c (show 0 ≤ z^r by positivity)
      have h5 : 2 * (p*h*z^r) ≤ q := by linarith
      linarith [mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg C.card (α:=ℝ))]
    have b : 2 * (C.card:ℝ) ≤ U.card := by
      apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hq : 0 < (q:ℝ))
      linarith
    exact_mod_cast b
)

theorem LineBox.one_step {α ι : Type} [DecidableEq α] {q r : ℕ} {U : Finset α}
    {J : Finset ι} {L : ι → Finset α} {z : ℝ}
    (hr : 1 ≤ r) (hz : 8 * (r:ℝ)^2 ≤ z) (hq : 0 < q) (hzq : 2 * (r:ℝ) * z^r ≤ q)
    (hu : 8 * r * q < U.card) (hj : J.card ≤ 2 * q^2)
    (hl : linear J L) (hd : dense q U J L) :
    ∃ A : Fam α, A.card ≤ (U.card + 1)^width q r z ∧
      (∀ C ∈ A, C ⊆ U ∧ 2 * C.card ≤ U.card) ∧
      ∀ I ⊆ U, thin r I J L → ∃ C ∈ A, I ⊆ C := (
  by
    obtain ⟨h,p,hh,hn,hp,hb,e,hc⟩ := tuning hq hr hz hu
    have hy : ∀ E ∈ edges r U J L, E ⊆ U ∧ E.card = r :=
      fun _ he => mem_powersetCard.mp (mem_filter.mp he).1
    obtain ⟨A,ha,hw,he⟩ := usable hr hp hb hy
    have hz' : 1 ≤ z := by
      have : (1:ℝ) ≤ r := by exact_mod_cast hr
      nlinarith
    refine ⟨A,by rw [hc] at ha; exact ha,?_,fun I hi hI => he I hi (thin_free hI)⟩
    exact fun C hC => ⟨(hw C hC).1,halve hp hr hh hz' e hq hzq hn hj hl hd (hw C hC)⟩
)

theorem LineBox.cascade {α ι : Type} [DecidableEq α] {q r t : ℕ} {U : Finset α}
    {J : Finset ι} {L : ι → Finset α} {z : ℝ}
    (hr : 1 ≤ r) (hz : 8 * (r:ℝ)^2 ≤ z) (hq : 0 < q) (hzq : 2 * (r:ℝ) * z^r ≤ q)
    (hu : U.card ≤ 8 * r * q * 2^t) (hj : J.card ≤ 2 * q^2)
    (hl : linear J L) (hd : dense q U J L) :
    ∃ A : Fam α, A.card ≤ (U.card + 1)^(width q r z * t) ∧
      (∀ C ∈ A, C ⊆ U ∧ C.card ≤ 8 * r * q) ∧
      ∀ I ⊆ U, thin r I J L → ∃ C ∈ A, I ⊆ C := (
  by
    induction t generalizing U with
    | zero =>
      simp only [pow_zero,mul_one] at hu
      exact ⟨{U},by simp,fun C hc => by simpa [mem_singleton.mp hc] using hu,
        fun I hi _ => ⟨U,mem_singleton_self _,hi⟩⟩
    | succ t ih =>
      by_cases hu' : U.card ≤ 8 * r * q
      · have h1 : 1 ≤ (U.card + 1)^(width q r z * (t+1)) := Nat.one_le_pow _ _ (by omega)
        exact ⟨{U},by simpa using h1,fun C hc => by simpa [mem_singleton.mp hc] using hu',
          fun I hi _ => ⟨U,mem_singleton_self _,hi⟩⟩
      obtain ⟨B,hb,hs,hc⟩ := one_step hr hz hq hzq (lt_of_not_ge hu') hj hl hd
      have hnext : ∀ C ∈ B, ∃ A : Fam α, A.card ≤ (C.card + 1)^(width q r z * t) ∧
          (∀ D ∈ A, D ⊆ C ∧ D.card ≤ 8 * r * q) ∧
          ∀ I ⊆ C, thin r I J L → ∃ D ∈ A, I ⊆ D := by
        intro C hC
        have e := (hs C hC).2
        rw [pow_succ,← mul_assoc] at hu
        exact ih (U:=C) (by omega) (fun X hx => hd X (hx.trans (hs C hC).1))
      choose! F hF hsize hsub using hnext
      refine ⟨B.biUnion F,?_,?_,?_⟩
      · refine card_biUnion_le.trans ?_
        calc
          _ ≤ ∑ _C ∈ B, (U.card+1)^(width q r z * t) := by
            refine sum_le_sum fun C hC => (hF C hC).trans ?_
            exact Nat.pow_le_pow_left (Nat.add_le_add_right (card_le_card (hs C hC).1) _) _
          _ = B.card * (U.card+1)^(width q r z * t) := by simp
          _ ≤ (U.card+1)^(width q r z) * (U.card+1)^(width q r z * t) := Nat.mul_le_mul_right _ hb
          _ = _ := by rw [← pow_add,mul_add,mul_one,add_comm (width q r z)]
      · intro D hD
        obtain ⟨C,hC,hCD⟩ := mem_biUnion.mp hD
        obtain ⟨hd,hs'⟩ := hsize C hC D hCD
        exact ⟨hd.trans (hs C hC).1,hs'⟩
      intro I hi hI
      obtain ⟨C,hC,hic⟩ := hc I hi hI
      obtain ⟨D,hD,hid⟩ := hsub C hC I hic hI
      exact ⟨D,mem_biUnion.mpr ⟨C,hC,hD⟩,hid⟩
)
