import Reuse

open Finset
open scoped Classical
open HC

theorem HC.mass_nn {α : Type} {p : ℝ} (hp : 0 ≤ p) (H : Fam α) : 0 ≤ mass p H := (
  by
    exact sum_nonneg fun E _ => pow_nonneg hp E.card
)

theorem HC.mass_mono {α : Type} {p : ℝ} (hp : 0 ≤ p) {H G : Fam α} (h : H ⊆ G) :
    mass p H ≤ mass p G := (
  by
    exact sum_le_sum_of_subset_of_nonneg h (fun E _ _ => pow_nonneg hp E.card)
)

theorem HC.const_pos {r : ℕ} (hr : 1 ≤ r) : 0 < a r := (
  by
    unfold a
    positivity
)

theorem HC.const_mul {r : ℕ} (hr : 1 ≤ r) : (r:ℝ) * a r = 1/4 := (
  by
    have h : (r:ℝ) ≠ 0 := by positivity
    unfold a
    field_simp
)

theorem HC.const_small {r : ℕ} (hr : 1 ≤ r) {p : ℝ} (hp : p ≤ 1 / (8 * (r:ℝ)^2)) :
    p ≤ a r ∧ a r ≤ 1 := (
  by
    have h : (1:ℝ) ≤ r := by exact_mod_cast hr
    unfold a
    constructor
    · exact hp.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
    exact (div_le_one (by positivity)).mpr (by linarith)
)

theorem HC.no_old {α : Type} {U : Finset α} {r u : ℕ} {H F : Fam α}
    (h : clean U r H) (hf : fresh H F u) {B : Finset α} (hb : B ∈ F) :
    free H B := (
  by
    obtain ⟨E,he,hbe⟩ := (hf.2.2 B hb).2
    intro D hd hdb
    have e := h.2 D hd E he (hdb.trans hbe.1)
    subst D
    exact hbe.2 hdb
)

theorem HC.move_refines {α : Type} [DecidableEq α] (H F : Fam α) :
    refines (move H F) H := (
  by
    intro E hE
    by_cases h : free F E
    · exact ⟨E,mem_union_left _ (mem_filter.mpr ⟨hE,h⟩),Subset.rfl⟩
    unfold free at h
    push Not at h
    obtain ⟨B,hb,hbe⟩ := h
    exact ⟨B,mem_union_right _ hb,hbe⟩
)

theorem HC.move_free {α : Type} [DecidableEq α] {H F : Fam α} {I : Finset α}
    (hH : free H I) (hF : free F I) : free (move H F) I := (
  by
    intro E hE
    rcases mem_union.mp hE with h|h
    · exact hH E (mem_filter.mp h).1
    exact hF E h
)

theorem HC.top_in_out {α : Type} [DecidableEq α] {U : Finset α} {r : ℕ} {H : Fam α}
    (h : clean U r H) {E : Finset α} (he : E ∈ topEdges H) :
    E ⊆ out U H ∧ 2 ≤ E.card ∧ E.card ≤ r := (
  by
    obtain ⟨he,h2⟩ := mem_filter.mp he
    refine ⟨?_, h2, (h.1 E he).2.2⟩
    intro x hx
    refine mem_filter.mpr ⟨(h.1 E he).1 hx,?_⟩
    intro hs
    have e := h.2 {x} hs E he (singleton_subset_iff.mpr hx)
    rw [← e,card_singleton] at h2
    omega
)

theorem HC.link_mass {α : Type} [DecidableEq α] (p : ℝ)
    (H : Fam α) (t : ℕ) (L : Finset α) :
    mass p (tailSet H t L) * p ^ L.card = mass p (layer H t L) := (
  by
    unfold mass tailSet
    rw [sum_image, sum_mul]
    · refine sum_congr rfl fun E he => ?_
      rw [← pow_add,card_sdiff_add_card_eq_card (mem_filter.mp he).2.2]
    · intro E he D hd e
      exact (sdiff_union_of_subset (mem_filter.mp he).2.2).symm.trans
        ((congrArg (fun A => A ∪ L) e).trans (sdiff_union_of_subset (mem_filter.mp hd).2.2))
)

theorem HC.link_sub {α : Type} [DecidableEq α] (H F : Fam α) (j : ℕ) (M : Finset α) :
    layer (move H F) j M ⊆ layer H j M ∪ layer F j M := (
  by
    intro E he
    obtain ⟨hE,he⟩ := mem_filter.mp he
    rcases mem_union.mp hE with eh|ef
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp eh).1,he⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ef,he⟩)
)

theorem HC.uniform_start {α : Type} [DecidableEq α] {U : Finset α} {r : ℕ}
    {H : Fam α} (hr : 1 ≤ r) (h : ∀ E ∈ H, E ⊆ U ∧ E.card = r) :
    clean U r H ∧ low r H = ∅ := (
  by
    constructor
    · constructor
      · intro E he
        exact ⟨(h E he).1,by rw [(h E he).2]; exact hr,(h E he).2.le⟩
      · intro E he B hb heb
        exact eq_of_subset_of_card_le heb (by rw [(h E he).2,(h B hb).2])
    · apply eq_empty_iff_forall_notMem.mpr
      intro E he
      obtain ⟨he,hlt⟩ := mem_filter.mp he
      exact (h E he).2.not_lt hlt
)

theorem HC.small_count {α : Type} [DecidableEq α] (U : Finset α) (k : ℕ) :
    (U.powerset.filter fun E => E.card ≤ k).card ≤ (U.card + 1)^k := (
  by
    induction k with
    | zero =>
      have hs : (U.powerset.filter fun E => E.card ≤ 0) ⊆ {∅} := by
        intro E he
        have e := (mem_filter.mp he).2
        simpa using e
      exact (card_le_card hs).trans (by simp)
    | succ k ih =>
      let T := U.powerset.filter fun E => E.card ≤ k
      let G := fun x : α => T.image (insert x)
      have hs : (U.powerset.filter fun E => E.card ≤ k + 1) ⊆ U.biUnion G ∪ T := by
        intro E he
        obtain ⟨he,hek⟩ := mem_filter.mp he
        by_cases ht : E.card ≤ k
        · exact mem_union_right _ (mem_filter.mpr ⟨he,ht⟩)
        obtain ⟨x,hx⟩ := card_pos.mp (show 0 < E.card by omega)
        refine mem_union_left _ (mem_biUnion.mpr ⟨x,mem_powerset.mp he hx,?_⟩)
        refine mem_image.mpr ⟨E.erase x,mem_filter.mpr
          ⟨mem_powerset.mpr ((erase_subset x E).trans (mem_powerset.mp he)),?_⟩,insert_erase hx⟩
        rw [card_erase_of_mem hx]
        omega
      refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
      calc
        _ ≤ (∑ _x ∈ U, T.card) + T.card :=
          Nat.add_le_add_right (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)) _
        _ = (U.card + 1) * T.card := by simp [add_mul]
        _ ≤ _ := by
          rw [pow_succ']
          exact Nat.mul_le_mul_left _ ih
)

theorem HC.mass_union {α : Type} [DecidableEq α] {p : ℝ} (hp : 0 ≤ p) (H G : Fam α) :
    mass p (H ∪ G) ≤ mass p H + mass p G := (
  by
    have e : mass p (H ∪ G) + mass p (H ∩ G) = mass p H + mass p G :=
      sum_union_inter
    linarith [mass_nn hp (H ∩ G)]
)

theorem HC.heavy_edge {α : Type} [DecidableEq α] {r t : ℕ} {p : ℝ}
    {H : Fam α} {L : Finset α} (hr : 1 ≤ r) (hp : 0 < p) (h : heavy r p H t L) :
    (layer H t L).Nonempty := (
  by
    by_contra! e
    have b := h.2.2.2
    rw [e] at b
    have c := const_pos hr
    simp only [mass,sum_empty] at b
    exact not_lt.mpr (by positivity) b
)

theorem HC.tail_layer {α : Type} [DecidableEq α] {p : ℝ} {H : Fam α}
    {r t : ℕ} {L : Finset α} (hr : 1 ≤ r) (hp : 0 < p) (h : best r p H t L)
    (M : Finset α) (hm : 0 < M.card) (hu : M.card < t - L.card) :
    mass p (layer (tailSet H t L) (t-L.card) M) ≤ a r * p ^ M.card := (
  by
    let T := layer (tailSet H t L) (t-L.card) M
    by_cases hn : T.Nonempty
    · obtain ⟨B,hb⟩ := hn
      obtain ⟨hb,_,hmb⟩ := mem_filter.mp hb
      obtain ⟨E,he,rfl⟩ := mem_image.mp hb
      have d : Disjoint L M := disjoint_left.mpr (fun x hxl hxm =>
        (mem_sdiff.mp (hmb hxm)).2 hxl)
      have ha := h.2.2 (L ∪ M) (by rw [card_union_of_disjoint d]; omega)
        (by rw [card_union_of_disjoint d]; omega)
      have sm : T ⊆ tailSet H t L := filter_subset _ _
      have hw : mass p T * p ^ L.card ≤ mass p (layer H t (L ∪ M)) := by
        let f := fun D : Finset α => D ∪ L
        have sub : T.image f ⊆ layer H t (L ∪ M) := by
          intro Y hy
          obtain ⟨D,hd,rfl⟩ := mem_image.mp hy
          obtain ⟨hd,_,hmd⟩ := mem_filter.mp hd
          obtain ⟨A,ha,rfl⟩ := mem_image.mp hd
          obtain ⟨hA,ht,hla⟩ := mem_filter.mp ha
          dsimp only [f]
          rw [sdiff_union_of_subset hla]
          exact mem_filter.mpr ⟨hA,ht,union_subset hla (hmd.trans sdiff_subset)⟩
        have dj : ∀ D ∈ T, Disjoint D L := by
          intro D hd
          obtain ⟨A,_,rfl⟩ := mem_image.mp (sm hd)
          exact disjoint_left.mpr fun _ hx => (mem_sdiff.mp hx).2
        refine le_trans (le_of_eq ?_) (mass_mono hp.le sub)
        unfold mass
        rw [sum_image,sum_mul]
        · refine sum_congr rfl fun D hd => ?_
          rw [← pow_add,← card_union_of_disjoint (dj D hd)]
        · intro A hA B hB e
          have da := disjoint_left.mp (dj A hA)
          have db := disjoint_left.mp (dj B hB)
          ext x
          have eq := (congrArg (fun D => x ∈ D) e)
          simp only [f,mem_union,eq_iff_iff] at eq
          grind
      apply le_of_mul_le_mul_right _ (pow_pos hp L.card)
      rw [card_union_of_disjoint d,pow_add] at ha
      exact (hw.trans ha).trans_eq (by ring)
    · have e := not_nonempty_iff_eq_empty.mp hn
      change mass p T ≤ _
      rw [e]
      have ha := const_pos hr
      simp only [mass,sum_empty]
      positivity
)

theorem HC.reject_layer {α : Type} [DecidableEq α] {p : ℝ} {r : ℕ}
    (hr : 1 ≤ r) (hp : 0 < p) (hb : p ≤ 1 / (8 * (r:ℝ)^2))
    (L M : Finset α) (_hm : 0 < M.card) (hu : M.card < L.card) :
    mass p (layer {L} L.card M) ≤ a r * p ^ M.card := (
  by
    obtain ⟨ha,h1⟩ := const_small hr hb
    refine (mass_mono hp.le (show layer {L} L.card M ⊆ {L} from filter_subset _ _)).trans ?_
    rw [mass,sum_singleton]
    calc
      _ ≤ p ^ (M.card + 1) := pow_le_pow_of_le_one hp.le (ha.trans h1) hu
      _ ≤ _ := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right ha (by positivity)
)

theorem HC.clean_next {α : Type} [DecidableEq α] {U : Finset α} {r u : ℕ} {H F : Fam α}
    (h : clean U r H) (hf : fresh H F u) : clean U r (move H F) := (
  by
    constructor
    · intro B hB
      rcases mem_union.mp hB with hb|hb
      · exact h.1 B (mem_filter.mp hb).1
      obtain ⟨hu,E,he,hbe⟩ := hf.2.2 B hb
      exact ⟨hbe.1.trans (h.1 E he).1, hu.symm ▸ hf.2.1,
        (card_le_card hbe.1).trans (h.1 E he).2.2⟩
    intro B hB D hD hd
    rcases mem_union.mp hB with hb|hb <;> rcases mem_union.mp hD with hD|hD
    · exact h.2 B (mem_filter.mp hb).1 D (mem_filter.mp hD).1 hd
    · exact (no_old h hf hD B (mem_filter.mp hb).1 hd).elim
    · exact ((mem_filter.mp hD).2 B hb hd).elim
    · exact eq_of_subset_of_card_le hd (by rw [(hf.2.2 B hb).1,(hf.2.2 D hD).1])
)

theorem HC.fewer {α : Type} [DecidableEq α] {U : Finset α} {r u : ℕ} {H F : Fam α}
    (h : clean U r H) (hf : fresh H F u) :
    (legal U (move H F)).card < (legal U H).card := (
  by
    apply card_lt_card
    constructor
    · intro I hi
      obtain ⟨hu,hi⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨hu,?_⟩
      intro E he hei
      obtain ⟨B,hb,hbe⟩ := move_refines H F E he
      exact hi B hb (hbe.trans hei)
    intro hsub
    obtain ⟨B,hb⟩ := hf.1
    obtain ⟨E,he,hbe⟩ := (hf.2.2 B hb).2
    have e : B ∈ legal U H := mem_filter.mpr
      ⟨mem_powerset.mpr (hbe.1.trans (h.1 E he).1), no_old h hf hb⟩
    exact (mem_filter.mp (hsub e)).2 B (mem_union_right _ hb) Subset.rfl
)

theorem HC.cert_before {α : Type} [DecidableEq α] {U C : Finset α} {r : ℕ} {p : ℝ}
    {H F : Fam α} (h : certified U r p (move H F) C) :
    certified U r p H C := (
  by
    obtain ⟨hc,G,hg,hw,hcov⟩ := h
    refine ⟨hc,G,hg,hw,?_⟩
    intro E he hec
    obtain ⟨B,hb,hbe⟩ := move_refines H F E he
    obtain ⟨D,hd,hdb⟩ := hcov B hb (hbe.trans hec)
    exact ⟨D,hd,hdb.trans hbe⟩
)

theorem HC.yes_free {α : Type} [DecidableEq α] {H : Fam α} {I L : Finset α}
    (t : ℕ) (hI : free H I) (hl : L ⊆ I) :
    free (move H (tailSet H t L)) I := (
  by
    apply move_free hI
    intro B hb hbi
    obtain ⟨E,he,rfl⟩ := mem_image.mp hb
    obtain ⟨he,_,hle⟩ := mem_filter.mp he
    exact hI E he (sdiff_union_of_subset hle ▸ union_subset hbi hl)
)

theorem HC.no_free {α : Type} [DecidableEq α] {H : Fam α} {I L : Finset α}
    (hI : free H I) (hl : ¬ L ⊆ I) : free (move H {L}) I := (
  by
    apply move_free hI
    intro B hb
    rwa [mem_singleton.mp hb]
)

theorem HC.out_cert {α : Type} [DecidableEq α] {U : Finset α} {r : ℕ} {p : ℝ}
    {H : Fam α} (h : clean U r H) (hw : mass p (topEdges H) ≤ p * (out U H).card) :
    certified U r p H (out U H) := (
  by
    refine ⟨filter_subset _ _, topEdges H, fun _ he => top_in_out h he, hw,?_⟩
    intro E he heo
    refine ⟨E,mem_filter.mpr ⟨he,?_⟩,Subset.rfl⟩
    have h1 := (h.1 E he).2.1
    by_contra! h2
    obtain ⟨x,rfl⟩ := card_eq_one.mp (show E.card = 1 by omega)
    exact (mem_filter.mp (heo (mem_singleton_self x))).2 he
)

theorem HC.yes_mass {α : Type} [DecidableEq α] {p : ℝ} {H : Fam α}
    {r t : ℕ} {L : Finset α} (hp : 0 < p) (h : heavy r p H t L) :
    a r < mass p (tailSet H t L) := (
  by
    apply lt_of_mul_lt_mul_right _ (pow_nonneg hp.le L.card)
    rw [link_mass]
    exact h.2.2.2
)

theorem HC.mass_cover {α β : Type} [DecidableEq α] {p : ℝ} (hp : 0 ≤ p)
    {H : Fam α} {I : Finset β} (G : β → Fam α)
    (h : ∀ E ∈ H, ∃ i ∈ I, E ∈ G i) :
    mass p H ≤ ∑ i ∈ I, mass p (G i) := (
  by
    calc
      _ ≤ mass p (I.biUnion G) :=
        mass_mono hp (fun E hE => mem_biUnion.mpr (h E hE))
      _ ≤ _ := by
        clear h
        induction I using Finset.induction_on with
        | empty => simp [mass]
        | @insert i I hi ih =>
          rw [biUnion_insert, sum_insert hi]
          exact (mass_union hp _ _).trans (add_le_add le_rfl ih)
)

theorem HC.final_mass {α : Type} [DecidableEq α] {U : Finset α} {r : ℕ} {p : ℝ}
    {H : Fam α} (hp : 0 ≤ p) (h : clean U r H)
    (hw : mass p (topEdges H) ≤ p * (out U H).card) :
    mass p (low r H) ≤ p * U.card := (
  by
    let S := (U \ out U H).image (fun x => ({x} : Finset α))
    have hs : low r H ⊆ topEdges H ∪ S := by
      intro E he
      have eh := (mem_filter.mp he).1
      by_cases e : 2 ≤ E.card
      · exact mem_union_left _ (mem_filter.mpr ⟨eh,e⟩)
      have h1 := (h.1 E eh).2.1
      obtain ⟨x,rfl⟩ := card_eq_one.mp (show E.card = 1 by omega)
      apply mem_union_right
      exact mem_image.mpr ⟨x,mem_sdiff.mpr
        ⟨(h.1 {x} eh).1 (mem_singleton_self _),fun hx => (mem_filter.mp hx).2 eh⟩,rfl⟩
    have e : mass p S = p * (U \ out U H).card := by
      unfold mass S
      rw [sum_image (by intro x _ y _ e; simpa using e)]
      simp [mul_comm]
    have hc := card_sdiff_add_card_eq_card (show out U H ⊆ U from filter_subset _ _)
    have hc' : ((U \ out U H).card:ℝ) + (out U H).card = U.card := by exact_mod_cast hc
    refine (mass_mono hp hs).trans ((mass_union hp _ _).trans ?_)
    rw [e, ← hc']
    linarith
)

theorem HC.light_move {α : Type} [DecidableEq α] {p : ℝ} {H F : Fam α}
    {r t u : ℕ} {L : Finset α} (hp : 0 < p) (hl : light r p H)
    (h : best r p H t L) (hf : fresh H F u) (hu : u < t)
    (hF : ∀ M : Finset α, 0 < M.card → M.card < u →
      mass p (layer F u M) ≤ a r * p ^ M.card) :
    light r p (move H F) := (
  by
    intro j hj M hm hMj
    have hle := (mass_mono hp.le (link_sub H F j M)).trans (mass_union hp.le _ _)
    by_cases e : j = u
    · subst j
      exact hle.trans (by linarith [h.2.1 u hu M hm hMj,hF M hm hMj])
    have emp : layer F j M = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro E he
      obtain ⟨hef,hej,_⟩ := mem_filter.mp he
      exact e (hej.symm.trans (hf.2.2 E hef).1)
    rw [emp,show mass p (∅ : Fam α) = 0 by simp [mass],add_zero] at hle
    exact hle.trans (hl j hj M hm hMj)
)

theorem HC.yes_fresh {α : Type} [DecidableEq α] {H : Fam α} {L : Finset α}
    {t r : ℕ} {p : ℝ} (hr : 1 ≤ r) (hp : 0 < p) (h : heavy r p H t L) :
    fresh H (tailSet H t L) (t - L.card) := (
  by
    have a1 := h.2.1
    have a2 := h.2.2.1
    refine ⟨(heavy_edge hr hp h).image _,by omega,?_⟩
    intro B hb
    obtain ⟨E,he,rfl⟩ := mem_image.mp hb
    obtain ⟨he,ht,hle⟩ := mem_filter.mp he
    have e : (E \ L).card = t - L.card := by rw [card_sdiff_of_subset hle,ht]
    refine ⟨e,E,he,sdiff_subset,?_⟩
    intro hbad
    have := card_le_card hbad
    omega
)

theorem HC.no_fresh {α : Type} [DecidableEq α] {H : Fam α} {L : Finset α}
    {t r : ℕ} {p : ℝ} (hr : 1 ≤ r) (hp : 0 < p) (h : heavy r p H t L) :
    fresh H {L} L.card := (
  by
    obtain ⟨E,he⟩ := heavy_edge hr hp h
    obtain ⟨he,ht,hle⟩ := mem_filter.mp he
    refine ⟨singleton_nonempty L,h.2.1,?_⟩
    intro B hb
    rw [mem_singleton.mp hb]
    exact ⟨rfl,E,he,hle,fun h' => not_le.mpr h.2.2.1 (ht ▸ card_le_card h')⟩
)

theorem HC.blocked_mass {α : Type} [DecidableEq α] {U : Finset α} {r : ℕ} {p : ℝ}
    {H : Fam α} (hr : 1 ≤ r) (hp : 0 < p) (h : clean U r H)
    (hd : ¬ ∃ t L, heavy r p H t L) :
    mass p (topEdges H) ≤ p * (out U H).card := (
  by
    have hh := const_pos hr
    let G := fun (x : α) (j : ℕ) => if 2 ≤ j then layer H j {x} else ∅
    have one : ∀ x, mass p ((Icc 1 r).biUnion (G x)) ≤ p := by
      intro x
      refine (mass_cover hp.le (G x) (fun _ he => mem_biUnion.mp he)).trans ?_
      calc
        _ ≤ ∑ _j ∈ Icc 1 r, a r * p := by
          apply sum_le_sum
          intro j hj
          by_cases e : 2 ≤ j
          · have b : mass p (layer H j {x}) ≤ a r * p ^ ({x} : Finset α).card :=
              le_of_not_gt fun hc => hd ⟨j,{x},(mem_Icc.mp hj).2,
                by simp,by simpa using (show 1 < j from e),hc⟩
            simpa [G,e] using b
          · rw [show G x j = ∅ by simp [G,e]]
            simpa [mass] using (mul_nonneg hh.le hp.le)
        _ ≤ p := by
          rw [sum_const,nsmul_eq_mul,Nat.card_Icc,show r+1-1 = r by omega,← mul_assoc,const_mul hr]
          linarith
    calc
      _ ≤ ∑ x ∈ out U H, mass p ((Icc 1 r).biUnion (G x)) := by
        apply mass_cover hp.le
        intro E he
        obtain ⟨e1,e2,e3⟩ := top_in_out h he
        obtain ⟨x,hx⟩ := card_pos.mp (show 0 < E.card by omega)
        refine ⟨x,e1 hx,mem_biUnion.mpr ⟨E.card,mem_Icc.mpr ⟨by omega,e3⟩,?_⟩⟩
        simp only [G,if_pos e2,layer,mem_filter]
        exact ⟨(mem_filter.mp he).1,trivial,singleton_subset_iff.mpr hx⟩
      _ ≤ ∑ _x ∈ out U H, p := sum_le_sum fun x _ => one x
      _ = _ := by simp [mul_comm]
)

theorem HC.upper_mass {α : Type} [DecidableEq α] {p : ℝ} {H : Fam α}
    {r : ℕ} (hr : 1 ≤ r) (hp : 0 < p) (hl : light r p H) {B : Finset α}
    (hb : 0 < B.card) (hf : free H B) :
    mass p ((low r H).filter fun E => B ⊆ E) ≤ p ^ B.card / 2 := (
  by
    let G := fun j : ℕ => if B.card < j then layer H j B else ∅
    have c := const_pos hr
    calc
      _ ≤ ∑ j ∈ range r, mass p (G j) := by
        apply mass_cover hp.le
        intro E he
        obtain ⟨hE,hbe⟩ := mem_filter.mp he
        obtain ⟨eh,er⟩ := mem_filter.mp hE
        have hlt : B.card < E.card := card_lt_card ⟨hbe,hf E eh⟩
        refine ⟨E.card,mem_range.mpr er,?_⟩
        rw [show G E.card = layer H E.card B by simp [G,hlt]]
        exact mem_filter.mpr ⟨eh,rfl,hbe⟩
      _ ≤ ∑ _j ∈ range r, 2 * a r * p ^ B.card := by
        refine sum_le_sum fun j hj => ?_
        dsimp only [G]
        split
        · exact hl j (mem_range.mp hj) B hb (by assumption)
        simp only [mass,sum_empty]
        positivity
      _ = _ := by
        rw [sum_const,card_range,nsmul_eq_mul]
        linear_combination 2 * p ^ B.card * const_mul hr
)

theorem HC.terminal {α : Type} [DecidableEq α] {U : Finset α} {r : ℕ} {p : ℝ}
    {H : Fam α} (hp : 0 ≤ p) (h : clean U r H)
    (hw : mass p (topEdges H) ≤ p * (out U H).card) :
    coding U r p H := (
  by
    refine ⟨fun _ => out U H,?_⟩
    intro I hi hf
    refine ⟨∅, empty_subset _, ?_, out U H, ?_, out_cert h hw, fun _ _ _ => rfl⟩
    · simp only [card_empty, Nat.cast_zero, zero_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (final_mass hp h hw) (by positivity)) (by norm_num)
    · intro x hx
      exact mem_filter.mpr ⟨hi hx,fun he => hf {x} he (singleton_subset_iff.mpr hx)⟩
)

theorem HC.yes_light {α : Type} [DecidableEq α] {p : ℝ} {H : Fam α}
    {r t : ℕ} {L : Finset α} (hr : 1 ≤ r) (hp : 0 < p)
    (hl : light r p H) (h : best r p H t L) :
    light r p (move H (tailSet H t L)) := (
  by
    have hu := h.1.2.1
    have hv := h.1.2.2.1
    exact light_move hp hl h (yes_fresh hr hp h.1) (by omega) (tail_layer hr hp h)
)

theorem HC.no_light {α : Type} [DecidableEq α] {p : ℝ} {H : Fam α}
    {r t : ℕ} {L : Finset α} (hr : 1 ≤ r) (hp : 0 < p)
    (hb : p ≤ 1 / (8 * (r:ℝ)^2)) (hl : light r p H) (h : best r p H t L) :
    light r p (move H {L}) := (
  by
    exact light_move hp hl h (no_fresh hr hp h.1) h.1.2.2.1 (reject_layer hr hp hb L)
)

theorem HC.choose_query {α : Type} [DecidableEq α] {U : Finset α} {r : ℕ} {p : ℝ}
    {H : Fam α} (hr : 1 ≤ r) (hp : 0 < p) (h : clean U r H)
    (hw : ¬ mass p (topEdges H) ≤ p * (out U H).card) :
    ∃ t L, best r p H t L := (
  by
    have existsQ : ∃ t L, heavy r p H t L :=
      by_contra fun hd => hw (blocked_mass hr hp h hd)
    let t := Nat.find existsQ
    have b : ∃ L, heavy r p H t L := Nat.find_spec existsQ
    have sub : ∀ L, heavy r p H t L → L ⊆ U := by
      intro L hL
      obtain ⟨E,he⟩ := heavy_edge hr hp hL
      obtain ⟨he,_,hle⟩ := mem_filter.mp he
      exact hle.trans (h.1 E he).1
    let T := U.powerset.filter fun L => heavy r p H t L
    have mem : ∀ L, heavy r p H t L → L ∈ T :=
      fun L hL => mem_filter.mpr ⟨mem_powerset.mpr (sub L hL),hL⟩
    obtain ⟨L,hl,hmax⟩ := T.exists_max_image card (b.imp mem)
    have e := (mem_filter.mp hl).2
    refine ⟨t,L,e,?_,?_⟩
    · intro j hj M hm hmj
      exact le_of_not_gt fun hx => Nat.find_min existsQ hj ⟨M,hj.le.trans e.1,hm,hmj,hx⟩
    · intro M hm hmj
      exact le_of_not_gt fun hx => not_le_of_gt hm (hmax M
        (mem M ⟨e.1,e.2.1.trans hm,hmj,hx⟩))
)

theorem HC.lost {α : Type} [DecidableEq α] {p : ℝ} {U : Finset α}
    {H F : Fam α} {r u : ℕ} (hr : 1 ≤ r) (hp : 0 < p) (h : clean U r H)
    (hl : light r p H) (hf : fresh H F u) :
    mass p ((low r H).filter fun E => ¬ free F E) ≤ mass p F / 2 := (
  by
    calc
      _ ≤ ∑ B ∈ F, mass p ((low r H).filter fun E => B ⊆ E) := by
        apply mass_cover hp.le
        intro E he
        obtain ⟨e,hn⟩ := mem_filter.mp he
        unfold free at hn
        push Not at hn
        obtain ⟨B,hb,hbe⟩ := hn
        exact ⟨B,hb,mem_filter.mpr ⟨e,hbe⟩⟩
      _ ≤ _ := by
        rw [mass,Finset.sum_div]
        exact sum_le_sum fun B hb =>
          upper_mass hr hp hl (by rw [(hf.2.2 B hb).1]; exact hf.2.1) (no_old h hf hb)
)

theorem HC.gain {α : Type} [DecidableEq α] {p : ℝ} {U : Finset α}
    {H F : Fam α} {r u : ℕ} (hr : 1 ≤ r) (hp : 0 < p) (h : clean U r H)
    (hl : light r p H) (hf : fresh H F u) (hu : u < r) :
    mass p (low r H) + mass p F / 2 ≤ mass p (low r (move H F)) := (
  by
    let K := (low r H).filter (free F)
    have d : Disjoint K F := by
      refine disjoint_left.mpr fun E he hef => ?_
      exact (mem_filter.mp he).2 E hef Subset.rfl
    have sub : K ∪ F ⊆ low r (move H F) := by
      intro E he
      rcases mem_union.mp he with e|e
      · obtain ⟨he,hf⟩ := mem_filter.mp e
        obtain ⟨hE,hc⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨mem_union_left _ (mem_filter.mpr ⟨hE,hf⟩),hc⟩
      · exact mem_filter.mpr ⟨mem_union_right _ e,by rw [(hf.2.2 E e).1]; exact hu⟩
    have hsum : mass p K + mass p ((low r H).filter fun E => ¬ free F E) = mass p (low r H) :=
      sum_filter_add_sum_filter_not _ _ _
    have e : mass p (K ∪ F) = mass p K + mass p F := sum_union d
    refine le_trans ?_ (mass_mono hp.le sub)
    linarith [lost hr hp h hl hf]
)

theorem HC.pay {α : Type} [DecidableEq α] {p : ℝ} {U : Finset α}
    {H : Fam α} {r t : ℕ} {L : Finset α} (hr : 1 ≤ r)
    (hp : 0 < p) (h : clean U r H) (hl : light r p H) (hq : heavy r p H t L) :
    (L.card:ℝ) + 8 * r^2 * mass p (low r H) ≤
      8 * r^2 * mass p (low r (move H (tailSet H t L))) := (
  by
    have hu : t - L.card < r := by
      obtain ⟨h1,h2,h3,_⟩ := hq
      omega
    have e := gain hr hp h hl (yes_fresh hr hp hq) hu
    have eg := (yes_mass hp hq).le
    have el : (L.card:ℝ) ≤ r := by exact_mod_cast hq.2.2.1.le.trans hq.1
    have et : 8 * (r:ℝ)^2 * (a r / 2) = r := by
      linear_combination (4 * (r:ℝ)) * const_mul hr
    have z := mul_le_mul_of_nonneg_left
      (le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right eg (by norm_num : (0:ℝ) ≤ 2))) e)
      (show 0 ≤ 8 * (r:ℝ)^2 by positivity)
    linarith
)

theorem HC.decode_step {α : Type} [DecidableEq α] {p : ℝ} {U : Finset α}
    {H : Fam α} {r t : ℕ} {L : Finset α} (hr : 1 ≤ r)
    (hp : 0 < p) (h : clean U r H) (hl : light r p H) (hq : heavy r p H t L)
    (hy : coding U r p (move H (tailSet H t L))) (hn : coding U r p (move H {L})) :
    coding U r p H := (
  by
    obtain ⟨y,hy⟩ := hy
    obtain ⟨n,hn⟩ := hn
    refine ⟨fun J => if L ⊆ J then y J else n J,?_⟩
    intro I hi hI
    by_cases e : L ⊆ I
    · obtain ⟨S,hs,hsize,C,hc,hcert,hdec⟩ := hy I hi (yes_free t hI e)
      refine ⟨S ∪ L,union_subset hs e,?_,C,hc,cert_before hcert,?_⟩
      · have hs' : ((S ∪ L).card:ℝ) ≤ (S.card:ℝ) + L.card := by
          exact_mod_cast card_union_le S L
        linarith [pay hr hp h hl hq]
      · intro J hJ hji
        obtain ⟨hsj,hlj⟩ := union_subset_iff.mp hJ
        exact (if_pos hlj).trans (hdec J hsj hji)
    · obtain ⟨S,hs,hsize,C,hc,hcert,hdec⟩ := hn I hi (no_free hI e)
      refine ⟨S,hs,?_,C,hc,cert_before hcert,?_⟩
      · have hw := gain hr hp h hl (no_fresh hr hp hq) (hq.2.2.1.trans_le hq.1)
        have hm : mass p (low r H) ≤ mass p (low r (move H {L})) := by
          linarith [mass_nn hp.le ({L} : Fam α)]
        exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (by positivity))) hsize
      · intro J hJ hji
        exact (if_neg (fun hlj => e (hlj.trans hji))).trans (hdec J hJ hji)
)

theorem HC.descend {α : Type} [DecidableEq α] {p : ℝ} {U : Finset α}
    {H : Fam α} {r : ℕ} (hr : 1 ≤ r) (hp : 0 < p) (hb : p ≤ 1 / (8 * (r:ℝ)^2))
    (h : clean U r H) (hl : light r p H) : coding U r p H := (
  by
    induction hn : (legal U H).card using Nat.strong_induction_on generalizing H with
    | h n ih =>
      by_cases hw : mass p (topEdges H) ≤ p * (out U H).card
      · exact terminal hp.le h hw
      obtain ⟨t,L,hq⟩ := choose_query hr hp h hw
      apply decode_step hr hp h hl hq.1
      · have hy := yes_fresh hr hp hq.1
        apply ih _ ((fewer h hy).trans_eq hn) (clean_next h hy) (yes_light hr hp hl hq)
        rfl
      · have hy := no_fresh hr hp hq.1
        apply ih _ ((fewer h hy).trans_eq hn) (clean_next h hy) (no_light hr hp hb hl hq)
        rfl
)

theorem HC.stable {α : Type} [DecidableEq α] {U : Finset α} {r : ℕ}
    {H : Fam α} {p : ℝ} (hr : 1 ≤ r) (hp : 0 < p) (hb : p ≤ 1 / (8 * (r:ℝ)^2))
    (h : ∀ E ∈ H, E ⊆ U ∧ E.card = r) :
    ∃ d : Finset α → Finset α, ∀ I ⊆ U, free H I →
      ∃ S ⊆ I, (S.card:ℝ) ≤ 8 * r^2 * p * U.card ∧
        ∃ C, I ⊆ C ∧ certified U r p H C ∧ ∀ J, S ⊆ J → J ⊆ I → d J = C := (
  by
    obtain ⟨hc,e⟩ := uniform_start hr h
    have hl : light r p H := by
      intro j hj M _ _
      have t : layer H j M = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro E he
        obtain ⟨he,he',_⟩ := mem_filter.mp he
        exact hj.ne (he'.symm.trans (h E he).2)
      rw [t]
      have := const_pos hr
      simp only [mass,sum_empty]
      positivity
    obtain ⟨d,hd⟩ := descend hr hp hb hc hl
    refine ⟨d,?_⟩
    intro I hi hf
    obtain ⟨S,hS,hb,hc⟩ := hd I hi hf
    exact ⟨S,hS,by simpa [e,mass] using hb,hc⟩
)

theorem HC.theorem_A {α : Type} [DecidableEq α] {U : Finset α} {r : ℕ}
    {H : Fam α} {p : ℝ} (hr : 1 ≤ r) (hp : 0 < p) (hb : p ≤ 1 / (8 * (r:ℝ)^2))
    (h : ∀ E ∈ H, E ⊆ U ∧ E.card = r) :
    ∃ (T : Fam α) (g f : Finset α → Finset α),
      (∀ I ⊆ U, free H I → g I ∈ T ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ T, S ⊆ U ∧ (S.card:ℝ) ≤ 8 * r^2 * p * U.card ∧ certified U r p H (f S) := (
  by
    obtain ⟨f,hf⟩ := stable hr hp hb h
    have chooseS : ∀ I : Finset α, ∃ S : Finset α, I ∈ legal U H → S ⊆ I ∧
        I ⊆ f S ∧ (S.card:ℝ) ≤ 8 * r^2 * p * U.card ∧ certified U r p H (f S) := by
      intro I
      by_cases hi : I ∈ legal U H
      · obtain ⟨hu,hI⟩ := mem_filter.mp hi
        obtain ⟨S,hs,hb,C,hc,hw,he⟩ := hf I (mem_powerset.mp hu) hI
        refine ⟨S,fun _ => ?_⟩
        rw [he S Subset.rfl hs]
        exact ⟨hs,hc,hb,hw⟩
      exact ⟨∅,fun h => (hi h).elim⟩
    choose g hg using chooseS
    refine ⟨(legal U H).image g,g,f,?_,?_⟩
    · intro I hi hI
      have he : I ∈ legal U H := mem_filter.mpr ⟨mem_powerset.mpr hi,hI⟩
      exact ⟨mem_image_of_mem g he,(hg I he).1,(hg I he).2.1⟩
    intro S hs
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hs
    exact ⟨(hg I hi).1.trans (mem_powerset.mp (mem_filter.mp hi).1),(hg I hi).2.2⟩
)

theorem HC.containers {α : Type} [DecidableEq α] {U : Finset α} {r : ℕ}
    {H : Fam α} {p : ℝ} (hr : 1 ≤ r) (hp : 0 < p) (hb : p ≤ 1 / (8 * (r:ℝ)^2))
    (h : ∀ E ∈ H, E ⊆ U ∧ E.card = r) :
    ∃ A : Fam α, A.card ≤ (U.card+1)^⌊8 * (r:ℝ)^2 * p * U.card⌋₊ ∧
      (∀ C ∈ A, certified U r p H C) ∧
      ∀ I ⊆ U, free H I → ∃ C ∈ A, I ⊆ C := (
  by
    obtain ⟨T,g,f,hg,ht⟩ := theorem_A hr hp hb h
    refine ⟨T.image f,?_,?_,?_⟩
    · apply le_trans card_image_le
      apply le_trans _ (small_count _ _)
      apply card_le_card
      intro S hs
      obtain ⟨hu,hb,_⟩ := ht S hs
      exact mem_filter.mpr ⟨mem_powerset.mpr hu,Nat.le_floor hb⟩
    · intro C hc
      obtain ⟨S,hs,rfl⟩ := mem_image.mp hc
      exact (ht S hs).2.2
    intro I hi hf
    obtain ⟨hm,_,hc⟩ := hg I hi hf
    exact ⟨f (g I),mem_image_of_mem f hm,hc⟩
)
