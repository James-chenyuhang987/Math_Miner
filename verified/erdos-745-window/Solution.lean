import Reuse

open Erdos745 Fixed745 Filter
open scoped Topology BigOperators Classical

theorem Fixed745.size_coordinates {n : ℕ} (G : SimpleGraph (Fin n)) :
    size G = (edgeCoordinates G).card := (
  by
    simpa only [size, graphOfEdges_edgeCoordinates] using
      Erdos746.ncard_edgeSet_graphOfEdges (edgeCoordinates G)
)

theorem Fixed745.mean_one {n : ℕ} (hn : 0 < n) : avg 1 n = ((n : ℝ) - 1) / 2 := (
  by
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [avg, coe_edgeProbability zero_le_one hn (by exact_mod_cast hn)]
    have ht : (n.choose 2 : ℝ) * 2 = n * ((n:ℝ) - 1) := by
      have h : n.choose 2 * 2 = n * (n - 1) := by
        simpa using Nat.choose_succ_right_eq n 1
      have hcast : (n.choose 2 : ℝ) * 2 = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h
      simpa only [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] using hcast
    field_simp
    linarith
)

theorem Fixed745.rs_pos {n : ℕ} (hn : 0 < n) : 0 < rootScale n := (
  by
    exact Real.sqrt_pos.mpr (criticalScale_pos hn)
)

theorem Fixed745.branch_scale (n : ℕ) {x z a : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (ha : 1 ≤ a) (hle : z ≤ a*x) :
    1 - (1-z)^n ≤ a * (1 - (1-x)^n) := (
  by
    have nonneg (k : ℕ) : 0 ≤ 1 - (1-x)^k :=
      sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hx') (sub_le_self 1 hx) (n := k))
    rcases le_total z x with h | h
    · have hp := pow_le_pow_left₀ (sub_nonneg.mpr hx') (sub_le_sub_left h 1) n
      exact (sub_le_sub_left hp 1).trans (le_mul_of_one_le_left (nonneg n) ha)
    induction n with
    | zero => simp
    | succ k ih =>
      have hh := mul_le_mul (sub_le_sub_left h 1) ih (by
        exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hz') (sub_le_self 1 hz))) (sub_nonneg.mpr hx')
      rw [pow_succ, pow_succ]
      linarith only [hh, hle]
)

theorem Fixed745.absence_change {n d : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1/2) :
    Real.exp (d * (x / n)) * (1 - (edgeProbability 1 n : ℝ)) ^ d ≤
      (1 - (edgeProbability (1-x) n : ℝ)) ^ d := (
  by
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0:ℝ) < n := by linarith
    have h0 : 0 ≤ 1 - (1-x) / n := sub_nonneg.mpr ((div_le_one hn0).mpr (by linarith))
    have h1 : 1 - (1-x) / n ≤ 1 := sub_le_self _ (div_nonneg (by linarith) hn0.le)
    rw [coe_edgeProbability zero_le_one (by omega) (by linarith),
      coe_edgeProbability (by linarith) (by omega) (by linarith), Real.exp_nat_mul, ← mul_pow]
    have hx0 := div_nonneg hx hn0.le
    apply pow_le_pow_left₀
    · exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr ((div_le_one hn0).mpr (by linarith)))
    rw [mul_comm, ← le_div_iff₀ (Real.exp_pos _), div_eq_mul_inv _ (Real.exp _), ← Real.exp_neg]
    have hlin := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(x / n))) h0
    have hc := mul_le_of_le_one_right hx0 h1
    have hid : 1 - 1 / (n:ℝ) = (1 - (1-x)/n) - x / n := by ring
    linarith only [hlin,hc,hid]
)

theorem Fixed745.half_mean {n : ℕ} {lam : ℝ} (X : SimpleGraph (Fin n) → ℝ)
    (h : expectation lam n (fun G ↦ X G * (X G - 1)) ≤ expectation lam n X ^ 2)
    (hp : 0 < expectation lam n X) :
    probability lam n (fun G ↦ X G ≤ expectation lam n X / 2) ≤ 4 / expectation lam n X := (
  by
    let μ := expectation lam n X
    have hv : variance lam n X ≤ μ := by
      have he : (fun G ↦ X G ^ 2) = (fun G ↦ X G * (X G - 1) + X G) := by funext G; ring
      rw [variance_eq_second_moment_sub, he, expectation_add]
      unfold μ
      linarith
    have hpos : 0 < μ := hp
    have ht := sq_pos_of_pos (half_pos hpos)
    refine le_trans (probability_mono ?_)
      ((probability_ge_le_expectation_div ht (fun G ↦ sq_nonneg (X G - μ))).trans
        ((div_le_div_of_nonneg_right hv ht.le).trans ?_))
    · intro G hG
      have hx : X G ≤ μ / 2 := hG
      nlinarith
    · change μ / (μ/2)^2 ≤ 4/μ
      exact le_of_eq (by field_simp; norm_num)
)

theorem Fixed745.root_mono {n : ℕ} {G H : SimpleGraph (Fin n)} (h : G ≤ H) (v : Fin n) :
    rootComponentOrder G v ≤ rootComponentOrder H v := (
  by
    refine Set.ncard_le_ncard ?_
    intro w hw
    exact SimpleGraph.ConnectedComponent.sound ((SimpleGraph.ConnectedComponent.exact hw).mono h)
)

theorem Fixed745.tree_volume {n k : ℕ} (G : SimpleGraph (Fin n)) :
    (k:ℝ) * treeComponentCount G (Finset.Icc k (2*k)) ≤ volume n k G := (
  by
    let S := (Finset.univ : Finset G.ConnectedComponent).filter (fun C ↦ k ≤ C.supp.ncard)
    let f := fun C : G.ConnectedComponent ↦ C.supp.toFinset
    have hd : (S : Set G.ConnectedComponent).PairwiseDisjoint f := by
      intro C _ D _ hne
      apply Finset.disjoint_left.mpr
      intro v hv hw
      exact hne (((C.mem_supp_iff v).mp (Set.mem_toFinset.mp hv)).symm.trans
        ((D.mem_supp_iff v).mp (Set.mem_toFinset.mp hw)))
    have hle : (S.biUnion f).card ≤ largeComponentVertexCount G k := by
      apply Finset.card_le_card
      intro v hv
      obtain ⟨C,hC,hvC⟩ := Finset.mem_biUnion.mp hv
      have he := (C.mem_supp_iff v).mp (Set.mem_toFinset.mp hvC)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [rootComponentOrder, he]
      exact (Finset.mem_filter.mp hC).2
    have hlow : k * S.card ≤ (S.biUnion f).card := by
      rw [Finset.card_biUnion hd]
      calc
        _ = ∑ _ ∈ S, k := by simp [mul_comm]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro C hC
          simpa only [f, ← Set.ncard_eq_toFinset_card'] using (Finset.mem_filter.mp hC).2
    have hcount := treeComponentCount_le_largeComponentCount G (Finset.Icc k (2*k))
      (fun j hj ↦ (Finset.mem_Icc.mp hj).1)
    unfold volume
    exact_mod_cast (Nat.mul_le_mul_left k hcount).trans (hlow.trans hle)
)

theorem Fixed745.two_from_volume {n k : ℕ} (G : SimpleGraph (Fin n)) (hk : 0 < k)
    {y : ℝ} (hy : 0 ≤ y) (hV : y < volume n k G)
    (hmax : ¬ big n ⌈y⌉₊ G) :
    k ≤ secondLargestComponentOrder G ∧ (secondLargestComponentOrder G : ℝ) ≤ y := (
  by
    let S := Finset.univ.filter fun v : Fin n ↦ k ≤ rootComponentOrder G v
    have hu (v : Fin n) : (rootComponentOrder G v : ℝ) < y := by
      by_contra! h
      exact hmax ⟨v, Nat.ceil_le.mpr h⟩
    have hc (C : G.ConnectedComponent) : (C.supp.ncard : ℝ) < y := by
      obtain ⟨v,hv⟩ := C.nonempty_supp
      simpa only [rootComponentOrder, (C.mem_supp_iff v).mp hv] using hu v
    constructor
    · have hv0 : (0:ℝ) < S.card := hy.trans_lt hV
      obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < S.card by exact_mod_cast hv0)
      let C := G.connectedComponentMk v
      have hns : ¬ S ⊆ C.supp.toFinset := by
        intro hs
        have hb := Finset.card_le_card hs
        rw [← Set.ncard_eq_toFinset_card'] at hb
        exact (hc C).not_ge (hV.le.trans (Nat.cast_le.mpr hb))
      obtain ⟨w,hw,hout⟩ := Finset.not_subset.mp hns
      refine (le_secondLargestComponentOrder_iff_exists G hk).mpr
        ⟨C, G.connectedComponentMk w, ?_, (Finset.mem_filter.mp hv).2, (Finset.mem_filter.mp hw).2⟩
      intro he
      exact hout (Set.mem_toFinset.mpr ((C.mem_supp_iff w).mpr he.symm))
    · by_cases h : 0 < secondLargestComponentOrder G
      · obtain ⟨C, D, _, hC, _⟩ := (le_secondLargestComponentOrder_iff_exists G h).mp le_rfl
        exact (Nat.cast_le.mpr hC).trans (hc C).le
      · simpa [Nat.eq_zero_of_not_pos h] using hy
)

theorem Fixed745.endpoint_surjective (n : ℕ) : Function.Surjective (pairMap n) := (
  by
    rintro ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      have hne : u ≠ v := SimpleGraph.mem_edgeFinset.mp he
      rcases lt_or_gt_of_ne hne with lt | gt
      · exact ⟨⟨(u,v), lt⟩, rfl⟩
      · exact ⟨⟨(v,u), gt⟩, Subtype.ext Sym2.eq_swap⟩
)

theorem Fixed745.linked_iff {n : ℕ} (A : PairGraph n) :
    (decode A).Adj = linked A := (
  by
    funext u v
    rw [← SimpleGraph.mem_edgeSet, decode, Erdos746.edgeSet_graphOfEdges]
    simp only [Finset.mem_coe, Finset.mem_map, linked]
    apply propext
    constructor
    · rintro ⟨e,⟨a,ha,rfl⟩,eq⟩
      exact ⟨a,ha,Sym2.eq_iff.mp eq⟩
    · rintro ⟨e,he,h⟩
      exact ⟨pairMap n e, ⟨e,he,rfl⟩, Sym2.eq_iff.mpr h⟩
)

theorem Fixed745.all_present (lam : ℝ) (n : ℕ) (S : Finset (Edge n)) :
    probability lam n (fun G ↦ S ⊆ edgeCoordinates G) = (edgeProbability lam n : ℝ) ^ S.card := (
  by
    simpa using ref_probability_edge_cylinder lam n S ∅ (Finset.disjoint_empty_right _)
)

theorem Fixed745.pair_weight {n k l : ℕ} (hn : 2 ≤ n) (hk : k ≤ n)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    0 < 1 - (edgeProbability lam n : ℝ) ∧
    ((n-k).choose l : ℝ) / (1 - (edgeProbability lam n : ℝ)) ^ (k*l) ≤ n.choose l := (
  by
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hab : 1 - (edgeProbability 1 n : ℝ) ≤ 1 - (edgeProbability lam n : ℝ) := by
      rw [coe_edgeProbability zero_le_one (by omega) hn',
        coe_edgeProbability h0 (by omega) (h1.trans hn')]
      exact sub_le_sub_left (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg n)) _
    exact ⟨(critical_absence_pos hn).trans_le hab,
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos (critical_absence_pos hn) _)
        (pow_le_pow_left₀ (critical_absence_pos hn).le hab _)).trans (ref_critical_choose_pair_div_le hn hk)⟩
)

theorem Fixed745.capacity {n : ℕ} (G : SimpleGraph (Fin n)) : size G ≤ n.choose 2 := (
  by
    rw [size_coordinates]
    exact (Finset.card_le_univ _).trans (Erdos746.card_edge n).le
)

theorem Fixed745.critical_variance_bound {n : ℕ} (hn : 0 < n) :
    avg 1 n * (1 - (edgeProbability 1 n : ℝ)) ≤ (n:ℝ) / 2 := (
  by
    have h1 : 0 ≤ avg 1 n := by unfold avg; exact mul_nonneg (Nat.cast_nonneg _) (edgeProbability 1 n).2.1
    exact (mul_le_of_le_one_right h1 (sub_le_self _ (edgeProbability 1 n).2.1)).trans
      (by rw [mean_one hn]; linarith)
)

theorem Fixed745.rs_sq (n : ℕ) : (rootScale n) ^ 2 = criticalScale n := (
  by
    exact Real.sq_sqrt (criticalScale_nonneg n)
)

theorem Fixed745.branch_step {n : ℕ} {lam : ℝ} {h : ℕ} (S : Finset (Fin n)) (r : Fin n)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hb : ∀ u ∈ S.erase r, probability lam n
      (fun G ↦ G.Adj r u ∧ VertexPathFrom G (S.erase r) u h) ≤ z) :
    probability lam n (fun G ↦ VertexPathFrom G S r (h+1)) ≤ 1 - (1-z)^n := (
  by
    let E := fun u (G : SimpleGraph (Fin n)) ↦ G.Adj r u ∧ VertexPathFrom G (S.erase r) u h
    have hcard : (S.erase r).card ≤ n := by simpa using Finset.card_le_univ (S.erase r)
    have lo := sub_nonneg.mpr hz'
    have hp : (1-z)^n ≤ probability lam n (fun G ↦ ¬ VertexPathFrom G S r (h+1)) := by
      refine (pow_le_pow_of_le_one lo (sub_le_self 1 hz) hcard).trans ?_
      rw [← Finset.prod_const]
      refine le_trans ?_ ((probability_lower_forall lam n (S.erase r) (fun u G ↦ ¬ E u G) ?_).trans ?_)
      · apply Finset.prod_le_prod (fun _ _ ↦ lo)
        intro u hu
        rw [probability_not]
        exact sub_le_sub_left (hb u hu) 1
      · intro u _ G H hGH hn hu
        exact hn ⟨hGH hu.1, vertexPathFrom_mono hGH hu.2⟩
      · apply probability_mono
        intro G hG path
        obtain ⟨_, u, hu, hadj, hrest⟩ := (vertexPathFrom_succ G S r).mp path
        exact hG u hu ⟨hadj, hrest⟩
    rw [probability_not] at hp
    linarith
)

theorem Fixed745.presence_change {n k : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1/2) :
    Real.exp (k * (-x - 2*x^2)) * (edgeProbability 1 n : ℝ) ^ (k-1) ≤
      (edgeProbability (1-x) n : ℝ) ^ (k-1) := (
  by
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    rw [coe_edgeProbability zero_le_one (by omega) (by linarith),
      coe_edgeProbability (by linarith) (by omega) (by linarith), Real.exp_nat_mul]
    have hpow : Real.exp (-x-2*x^2)^k ≤ (1-x)^(k-1) :=
      (pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_quadratic_le_one_sub hx hx1) k).trans
        (pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le _ _))
    exact (mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ (1/(n:ℝ))^(k-1))).trans
      (by rw [← mul_pow, mul_one_div])
)

theorem Fixed745.big_mono {n k : ℕ} ⦃G H : SimpleGraph (Fin n)⦄ (h : G ≤ H) :
    big n k G → big n k H := (
  by
    rintro ⟨v,hv⟩
    exact ⟨v,hv.trans (root_mono h v)⟩
)

theorem Fixed745.decode_size {n : ℕ} (A : PairGraph n) : size (decode A) = A.card := (
  by
    rw [decode, size, Erdos746.ncard_edgeSet_graphOfEdges, Finset.card_map]
)

theorem Fixed745.support_eq {n : ℕ} (A : PairGraph n) (v : Fin n) :
    supportOf A v = ((decode A).connectedComponentMk v).supp.toFinset := (
  by
    ext w
    simp only [supportOf, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
      SimpleGraph.ConnectedComponent.mem_supp_iff, ← linked_iff,
      ← SimpleGraph.reachable_iff_reflTransGen]
    exact ⟨fun h ↦ SimpleGraph.ConnectedComponent.sound h.symm,
      fun h ↦ (SimpleGraph.ConnectedComponent.exact h).symm⟩
)

theorem Fixed745.one_edge (lam : ℝ) (n : ℕ) (e : Edge n) :
    probability lam n (fun G ↦ e ∈ edgeCoordinates G) = (edgeProbability lam n : ℝ) := (
  by
    simpa only [Finset.singleton_subset_iff, Finset.card_singleton, pow_one] using all_present lam n {e}
)

theorem Fixed745.pair_row {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {S : Finset (Fin n)} (hS : S.Nonempty) (l : ℕ) :
    (∑ U ∈ Finset.univ.powersetCard l, if S ≠ U then
      probability lam n (fun G ↦ IsTreeComponentSet G S ∧ IsTreeComponentSet G U) else 0) ≤
      probability lam n (fun G ↦ IsTreeComponentSet G S) * treeMean lam n l := (
  by
    let p := probability lam n (fun G ↦ IsTreeComponentSet G S)
    let q := 1 - (edgeProbability lam n : ℝ)
    let D := (Finset.univ.powersetCard l).filter (Disjoint S)
    have hk : S.card ≤ n := by simpa using Finset.card_le_univ S
    obtain ⟨hq,hbound⟩ := pair_weight (l := l) hn hk h0 h1
    rw [sum_distinct_treePairs_eq_disjoint lam n S hS l]
    calc
      _ = ∑ _ ∈ D, p * treeSetMass lam n l / q^(S.card*l) := by
        apply Finset.sum_congr rfl
        intro U hU
        obtain ⟨hU',hdis⟩ := Finset.mem_filter.mp hU
        rw [probability_two_treeComponents_div lam n hdis hq.ne', probability_treeSetMass lam n U,
          (Finset.mem_powersetCard.mp hU').2]
      _ = (((n-S.card).choose l : ℝ) / q^(S.card*l)) * (p * treeSetMass lam n l) := by
        rw [Finset.sum_const, nsmul_eq_mul, show D.card = _ from card_powersetCard_disjoint S l]
        ring
      _ ≤ _ := by
        rw [treeMean_eq_choose_mul, mul_left_comm p (n.choose l : ℝ)]
        exact mul_le_mul_of_nonneg_right hbound
          (mul_nonneg (probability_nonneg _ _ _) (treeSetMass_nonneg _ _ _))
)

theorem Fixed745.card_fiber (n m : ℕ) (P : SimpleGraph (Fin n) → Prop) :
    ((graphs n m).filter P).card =
      (Finset.univ.filter fun A : Erdos746.FixedEdgeGraph n m ↦
        P (Erdos746.FixedEdgeGraph.graph A)).card := (
  by
    symm
    apply Finset.card_bij (fun A _ ↦ Erdos746.FixedEdgeGraph.graph A)
    · intro A h
      refine Finset.mem_filter.mpr ⟨?_, (Finset.mem_filter.mp h).2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Erdos746.FixedEdgeGraph.ncard_edgeSet_graph A⟩
    · intro A _ B _ he
      exact Erdos746.FixedEdgeGraph.graph_injective he
    · intro G h
      have hs : size G = m := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
      let A : Erdos746.FixedEdgeGraph n m := ⟨edgeCoordinates G, (size_coordinates G).symm.trans hs⟩
      have hg : Erdos746.FixedEdgeGraph.graph A = G := graphOfEdges_edgeCoordinates G
      refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hg⟩
      rw [hg]
      exact (Finset.mem_filter.mp h).2
)

theorem Fixed745.rs_cube (n : ℕ) : (rootScale n) ^ 3 = n := (
  by
    rw [pow_succ, rs_sq]
    exact criticalScale_mul_sqrt n
)

theorem Fixed745.mean_compare {n k : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1/2) :
    Real.exp (k * (-x - 2*x^2) +
      ((n.choose 2 - (n-k).choose 2 - (k-1) : ℕ) : ℝ) * (x / n)) * treeMean 1 n k ≤
      treeMean (1-x) n k := (
  by
    let d := n.choose 2 - (n-k).choose 2 - (k-1)
    have ha := absence_change (d := d) hn hx hx1
    have hp := presence_change (k := k) hn hx hx1
    have he := mul_le_mul hp ha
      (mul_nonneg (Real.exp_pos _).le (pow_nonneg (critical_absence_pos hn).le d))
      (pow_nonneg (edgeProbability (1-x) n).2.1 _)
    have hn' := mul_le_mul_of_nonneg_left he
      (show 0 ≤ (n.choose k : ℝ) * labelledTreeCount k by positivity)
    rw [Real.exp_add, treeMean, treeMean]
    dsimp [d] at hn'
    convert hn' using 1 <;> ring
)

theorem Fixed745.volume_mono {n k : ℕ} {G H : SimpleGraph (Fin n)} (h : G ≤ H) :
    volume n k G ≤ volume n k H := (
  by
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro r hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2.trans (root_mono h r)⟩
)

theorem Fixed745.decode_bijective (n : ℕ) : Function.Bijective (decode (n := n)) := (
  by
    constructor
    · intro A B h
      exact Finset.map_injective (pairMap n) (graphOfEdges_injective h)
    · intro G
      let e := Equiv.ofBijective (pairMap n) ⟨(pairMap n).injective, endpoint_surjective n⟩
      let A := (edgeCoordinates G).map e.symm.toEmbedding
      refine ⟨A, ?_⟩
      have he : A.map (pairMap n) = edgeCoordinates G := by
        change ((edgeCoordinates G).map e.symm.toEmbedding).map e.toEmbedding = _
        ext x
        simp
      rw [decode,he,graphOfEdges_edgeCoordinates]
)

theorem Fixed745.count_eq {n : ℕ} (A : PairGraph n) (k : ℕ) :
    atLeast A k = largeComponentCount (decode A) k := (
  by
    symm
    unfold atLeast largeComponentCount
    apply Finset.card_bij (fun C _ ↦ C.supp.toFinset)
    · intro C hc
      obtain ⟨v,hv⟩ := C.nonempty_supp
      have he := (C.mem_supp_iff v).mp hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨v, Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [support_eq, he]
      · rw [← Set.ncard_eq_toFinset_card']
        exact (Finset.mem_filter.mp hc).2
    · intro C _ D _ h
      exact component_support_toFinset_injective (decode A) h
    · intro T hT
      obtain ⟨hmem,hcard⟩ := Finset.mem_filter.mp hT
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hmem
      refine ⟨(decode A).connectedComponentMk v, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ?_⟩, (support_eq A v).symm⟩
      rw [support_eq, ← Set.ncard_eq_toFinset_card'] at hcard
      exact hcard
)

theorem Fixed745.two_edges (lam : ℝ) (n : ℕ) {e f : Edge n} (h : e ≠ f) :
    probability lam n (fun G ↦ e ∈ edgeCoordinates G ∧ f ∈ edgeCoordinates G) =
      (edgeProbability lam n : ℝ) ^ 2 := (
  by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.card_pair h] using
      all_present lam n {e, f}
)

theorem Fixed745.tree_factorial {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (I : Finset ℕ) (hI : ∀ j ∈ I, 0 < j) :
    expectation lam n (fun G ↦ (treeComponentCount G I : ℝ) * ((treeComponentCount G I : ℝ)-1)) ≤
      (∑ j ∈ I, treeMean lam n j)^2 := (
  by
    simp_rw [treeComponentCount_eq_window]
    rw [expectation_card_filter_factorial, sum_offDiag_eq]
    let μ := ∑ j ∈ I, treeMean lam n j
    let p := fun S : Finset (Fin n) ↦ probability lam n (fun G ↦ IsTreeComponentSet G S)
    have hsum : ∑ S ∈ vertexWindow n I, p S = μ := by
      rw [sum_vertexWindow]
      exact Finset.sum_congr rfl fun j _ ↦ sum_treeComponentSet_probabilities lam n j
    calc
      _ ≤ ∑ S ∈ vertexWindow n I, p S * μ := by
        apply Finset.sum_le_sum
        intro S hs
        have hp := Finset.card_pos.mp (hI _ (Finset.mem_filter.mp hs).2)
        unfold μ
        rw [sum_vertexWindow, Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦ pair_row hn h0 h1 hp j
      _ = _ := by rw [← Finset.sum_mul, hsum, pow_two]
)

theorem Fixed745.card_graphs (n m : ℕ) : (graphs n m).card = (n.choose 2).choose m := (
  by
    simpa only [Finset.filter_true, Finset.card_univ, Erdos746.card_fixedEdgeGraph_choose] using
      card_fiber n m (fun _ ↦ True)
)

theorem Fixed745.rs_tendsto : Tendsto rootScale atTop atTop := (
  by
    exact Real.tendsto_sqrt_atTop.comp criticalScale_tendsto
)

theorem Fixed745.rank_two {n : ℕ} (A : PairGraph n) :
    pairRank A 2 = secondLargestComponentOrder (decode A) := (
  by
    let G := decode A
    let k := secondLargestComponentOrder G
    rw [pairRank, if_neg (by decide : (2:ℕ) ≠ 0)]
    apply le_antisymm
    · apply Finset.sup_le
      intro j _
      rw [count_eq]
      split_ifs with h
      · by_cases hj : 0 < j
        · exact (le_secondLargestComponentOrder_iff_count G hj).mpr h
        · omega
      · exact Nat.zero_le _
    · by_cases hk : 0 < k
      · have h : 2 ≤ atLeast A k := by
          rw [count_eq]
          exact (le_secondLargestComponentOrder_iff_count G hk).mp le_rfl
        have hn := twice_secondLargestComponentOrder_le G
        rw [Fintype.card_fin] at hn
        have hmem : k ∈ Finset.range (n+1) := Finset.mem_range.mpr (by dsimp [k]; omega)
        have t := Finset.le_sup (f := fun j ↦ if 2 ≤ atLeast A j then j else 0) hmem
        simp only [if_pos h] at t
        exact t
      · change k ≤ _
        exact (Nat.eq_zero_of_not_pos hk).le.trans (Nat.zero_le _)
)

theorem Fixed745.edge_filter {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidablePred fun e ↦ e ∈ edgeCoordinates G] :
    (Finset.univ.filter fun e ↦ e ∈ edgeCoordinates G) = edgeCoordinates G := (
  by
    ext e
    simp
)

theorem Fixed745.uniform_fixed (n m : ℕ) (P : SimpleGraph (Fin n) → Prop) :
    uniform n m P = Erdos746.uniformProbability (fun A : Erdos746.FixedEdgeGraph n m ↦
      P (Erdos746.FixedEdgeGraph.graph A)) := (
  by
    rw [uniform, Erdos746.uniformProbability, card_fiber, card_graphs,
      Erdos746.card_fixedEdgeGraph_choose]
)

theorem Fixed745.path_shift {n : ℕ} (hn : 2 ≤ n) {lam : ℝ}
    (hl : 1 ≤ lam) (hu : lam ≤ n) (h : ℕ) (S : Finset (Fin n)) (r : Fin n) :
    probability lam n (fun G ↦ VertexPathFrom G S r h) ≤ lam^h * pathHeightBound n h := (
  by
    have hnR : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hp := zero_lt_one.trans_le hnR
    have hl0 := zero_lt_one.trans_le hl
    induction h generalizing S r with
    | zero => simpa [pathHeightBound] using probability_le_one lam n (fun G ↦ VertexPathFrom G S r 0)
    | succ h ih =>
      let x := pathHeightBound n h / n
      let z := min 1 (lam^(h+1) * x)
      obtain ⟨h0,h1⟩ := pathHeightBound_mem hn h
      have hx : 0 ≤ x := div_nonneg h0 hp.le
      have hx' : x ≤ 1 := (div_le_one hp).mpr (h1.trans hnR)
      have hz : 0 ≤ z := le_min zero_le_one (by positivity)
      have hz' : z ≤ 1 := min_le_left _ _
      rw [pathHeightBound]
      apply le_trans (branch_step S r hz hz' ?_) (branch_scale n hx hx' hz hz'
        (one_le_pow₀ hl) (min_le_right _ _))
      intro u hum
      refine le_min (probability_le_one _ _ _) ?_
      rw [probability_vertexPathFrom_branch _ _ _ _ _ _ (Finset.ne_of_mem_erase hum).symm,
        coe_edgeProbability hl0.le (by omega) hu]
      refine le_trans (mul_le_mul_of_nonneg_left (ih (S.erase r) u) (by positivity)) ?_
      unfold x
      rw [pow_succ]
      exact le_of_eq (by ring)
)

theorem Fixed745.pair_count (n m : ℕ) (P : ℕ → Prop) :
    ((pairLayer n m).filter fun G ↦ P (pairRank G 2)).card =
      ((graphs n m).filter fun G ↦ P (secondLargestComponentOrder G)).card := (
  by
    have hf (A : PairGraph n) : A ∈ pairLayer n m ↔ A.card = m := by
      simp [pairLayer,Finset.subset_univ]
    apply Finset.card_bij (fun A _ ↦ decode A)
    · intro A h
      obtain ⟨hA,hP⟩ := Finset.mem_filter.mp h
      rw [rank_two] at hP
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(decode_size A).trans ((hf A).mp hA)⟩,hP⟩
    · intro A _ B _ he
      exact (decode_bijective n).1 he
    · intro G hG
      obtain ⟨A,rfl⟩ := (decode_bijective n).2 G
      obtain ⟨ha,hp⟩ := Finset.mem_filter.mp hG
      refine ⟨A,Finset.mem_filter.mpr ⟨(hf A).mpr ?_,?_⟩,rfl⟩
      · exact (decode_size A).symm.trans (Finset.mem_filter.mp ha).2
      · rw [rank_two]
        exact hp
)

theorem Fixed745.atom (lam : ℝ) (n : ℕ) (G : SimpleGraph (Fin n)) :
    atomWeight lam n G = mass lam n (size G) := (
  by
    have h := atomWeight_graphOfEdges lam n (edgeCoordinates G)
    rw [graphOfEdges_edgeCoordinates, Erdos746.BernoulliFinset.weight, Finset.card_univ,
      Erdos746.card_edge] at h
    rw [size_coordinates]
    exact h
)

theorem Fixed745.mean (lam : ℝ) (n : ℕ) :
    expectation lam n (fun G ↦ (size G : ℝ)) = avg lam n := (
  by
    have h := expectation_card_filter lam n Finset.univ
      (fun e : Edge n ↦ fun G ↦ e ∈ edgeCoordinates G)
    simp only [edge_filter, one_edge, Finset.sum_const, Finset.card_univ,
      Erdos746.card_edge, nsmul_eq_mul] at h
    simpa only [size_coordinates] using h
)

theorem Fixed745.outside_eq (lam : ℝ) (n : ℕ) (w : ℝ) :
    (fun G : SimpleGraph (Fin n) ↦ size G ∉ window lam n w) =
      fun G ↦ w ≤ |(size G : ℝ) - avg lam n| := (
  by
    funext G
    simp only [window, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
      capacity, true_and, not_lt]
)

theorem Fixed745.u_nonneg (n m : ℕ) (P : SimpleGraph (Fin n) → Prop) : 0 ≤ uniform n m P := (
  by
    rw [uniform_fixed]
    exact Erdos746.uniformProbability_nonneg _
)

theorem Fixed745.u_increasing {n m k : ℕ} (P : SimpleGraph (Fin n) → Prop)
    (hp : ∀ ⦃G H⦄, G ≤ H → P G → P H) (hmk : m ≤ k) (hk : k ≤ n.choose 2) :
    uniform n m P ≤ uniform n k P := (
  by
    rw [uniform_fixed, uniform_fixed]
    exact ref_graphPropertyProbability_mono P hp hmk hk
)

theorem Fixed745.shift_power {n j : ℕ} (hn : 0 < n) {B : ℝ} (hB : 0 ≤ B)
    (hj : (j:ℝ) ≤ rootScale n) : shifted B n ^ j ≤ Real.exp B := (
  by
    have ht := rs_pos hn
    calc
      _ ≤ (Real.exp (B / rootScale n)) ^ j := by
        apply pow_le_pow_left₀
        · unfold shifted; positivity
        · unfold shifted; rw [add_comm]; exact Real.add_one_le_exp _
      _ ≤ _ := by
        rw [← Real.exp_nat_mul, Real.exp_le_exp, ← mul_div_assoc, div_le_iff₀ ht]
        rw [mul_comm B]
        exact mul_le_mul_of_nonneg_right hj hB
)

theorem Fixed745.pair_probability (n m : ℕ) (P : ℕ → Prop) :
    pairProb n m (fun G ↦ P (pairRank G 2)) =
      uniform n m (fun G ↦ P (secondLargestComponentOrder G)) := (
  by
    have hcard : (pairLayer n m).card = (graphs n m).card := by
      simpa only [Finset.filter_true] using pair_count n m (fun _ ↦ True)
    rw [pairProb, uniform, hcard, pair_count n m P]
)

theorem Fixed745.fiber_mass (lam : ℝ) (n m : ℕ) (P : SimpleGraph (Fin n) → Prop) :
    probability lam n (fun G ↦ size G = m ∧ P G) =
      ((graphs n m).filter P).card * mass lam n m := (
  by
    rw [probability_eq_sum, graphs, Finset.filter_filter]
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro G _
    by_cases h : size G = m ∧ P G
    · simp only [atom, h.1]
    · simp only [if_neg h]
)

theorem Fixed745.factorial (lam : ℝ) (n : ℕ) :
    expectation lam n (fun G ↦ (size G : ℝ) * ((size G : ℝ) - 1)) =
      ((n.choose 2 : ℝ) * (n.choose 2 : ℝ) - (n.choose 2 : ℝ)) *
      (edgeProbability lam n : ℝ) ^ 2 := (
  by
    have h := expectation_card_filter_factorial lam n Finset.univ
      (fun e : Edge n ↦ fun G ↦ e ∈ edgeCoordinates G)
    simp only [edge_filter, ← size_coordinates] at h
    rw [h]
    calc
      _ = ∑ _ ∈ (Finset.univ : Finset (Edge n)).offDiag, (edgeProbability lam n : ℝ) ^ 2 := by
        apply Finset.sum_congr rfl
        intro ef hef
        exact two_edges lam n (Finset.mem_offDiag.mp hef).2.2
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card, Finset.card_univ,
          Erdos746.card_edge, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
        rfl
)

theorem Fixed745.u_mono {n m : ℕ} {P Q : SimpleGraph (Fin n) → Prop} (h : ∀ G, P G → Q G) :
    uniform n m P ≤ uniform n m Q := (
  by
    rw [uniform_fixed, uniform_fixed]
    exact Erdos746.uniformProbability_mono (fun A ↦ h _)
)

theorem Fixed745.binomial (lam : ℝ) (n m : ℕ) :
    bin lam n m = ((n.choose 2).choose m : ℕ) * mass lam n m := (
  by
    simpa only [bin, and_true, Finset.filter_true, card_graphs] using
      fiber_mass lam n m (fun _ ↦ True)
)

theorem Fixed745.var_edges (lam : ℝ) (n : ℕ) :
    variance lam n (fun G ↦ (size G : ℝ)) = avg lam n * (1 - (edgeProbability lam n : ℝ)) := (
  by
    have he : (fun G : SimpleGraph (Fin n) ↦ (size G : ℝ) ^ 2) =
        fun G ↦ (size G : ℝ) * ((size G : ℝ) - 1) + (size G : ℝ) := by
      funext G
      ring
    rw [variance_eq_second_moment_sub, he, expectation_add, factorial, mean, avg]
    ring
)

theorem Fixed745.u_not {n m : ℕ} (hm : m ≤ n.choose 2) (P : SimpleGraph (Fin n) → Prop) :
    uniform n m (fun G ↦ ¬ P G) = 1 - uniform n m P := (
  by
    have h : ((graphs n m).card : ℝ) ≠ 0 := by
      rw [card_graphs]
      exact_mod_cast (Nat.choose_pos hm).ne'
    rw [eq_sub_iff_add_eq, add_comm, uniform, uniform, ← add_div, ← Nat.cast_add]
    rw [Finset.card_filter_add_card_filter_not, div_self h]
)

theorem Fixed745.split (lam : ℝ) (n m : ℕ) (P : SimpleGraph (Fin n) → Prop) :
    probability lam n (fun G ↦ size G = m ∧ P G) = bin lam n m * uniform n m P := (
  by
    have hbin : bin lam n m = (graphs n m).card * mass lam n m := by
      rw [card_graphs, binomial]
    rw [hbin, fiber_mass, uniform]
    by_cases h : (graphs n m).card = 0
    · have h0 := Nat.eq_zero_of_le_zero ((Finset.card_filter_le (graphs n m) P).trans h.le)
      simp only [h0, h, Nat.cast_zero, zero_mul]
    · have h0 : ((graphs n m).card : ℝ) ≠ 0 := by exact_mod_cast h
      field_simp
)

theorem Fixed745.chebyshev (lam : ℝ) (n : ℕ) {w : ℝ} (hw : 0 < w) :
    probability lam n (fun G ↦ w ≤ |(size G : ℝ) - avg lam n|) ≤
      avg lam n * (1 - (edgeProbability lam n : ℝ)) / w ^ 2 := (
  by
    rw [← var_edges, variance, mean]
    refine le_trans (probability_mono ?_) (probability_ge_le_expectation_div
      (sq_pos_of_pos hw) (fun G ↦ sq_nonneg ((size G : ℝ) - avg lam n)))
    intro G h
    simpa only [sq_abs] using pow_le_pow_left₀ hw.le h 2
)

theorem Fixed745.u_inter {n m : ℕ} (hm : m ≤ n.choose 2)
    (P Q : SimpleGraph (Fin n) → Prop) :
    uniform n m P + uniform n m Q - 1 ≤ uniform n m (fun G ↦ P G ∧ Q G) := (
  by
    let S := (graphs n m).filter P
    let T := (graphs n m).filter Q
    have hi : S ∩ T = (graphs n m).filter (fun G ↦ P G ∧ Q G) := by
      ext G
      simp [S,T]
      tauto
    have hc := Finset.card_union_add_card_inter S T
    have hsub : S ∪ T ⊆ graphs n m :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hle : S.card + T.card ≤ (graphs n m).card + (S ∩ T).card := by
      rw [← hc]
      exact Nat.add_le_add_right (Finset.card_le_card hsub) _
    have h : 0 < ((graphs n m).card : ℝ) := by
      rw [card_graphs]
      exact_mod_cast Nat.choose_pos hm
    rw [sub_le_iff_le_add, add_comm _ (1:ℝ), ← div_self h.ne', uniform, uniform, uniform,
      ← add_div, ← add_div, div_le_div_iff_of_pos_right h, ← Nat.cast_add, ← Nat.cast_add]
    rw [hi] at hle
    apply Nat.cast_le.mpr
    convert hle using 3
    ext G
    simp
)

theorem Fixed745.conditional (lam : ℝ) (n m : ℕ) (P : SimpleGraph (Fin n) → Prop)
    (h : 0 < bin lam n m) :
    probability lam n (fun G ↦ size G = m ∧ P G) / bin lam n m = uniform n m P := (
  by
    rw [split, mul_div_cancel_left₀ _ h.ne']
)

theorem Fixed745.mixture_on (lam : ℝ) (n : ℕ) (I : Finset ℕ)
    (P : SimpleGraph (Fin n) → Prop) :
    probability lam n (fun G ↦ size G ∈ I ∧ P G) =
      ∑ m ∈ I, bin lam n m * uniform n m P := (
  by
    rw [probability_sum_fibers]
    exact Finset.sum_congr rfl fun m _ ↦ split lam n m P
)

theorem Fixed745.near_avg {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (h0 : 0 ≤ lam) (h2 : lam ≤ 2) :
    avg lam n = ((n:ℝ) - 1) * lam / 2 := (
  by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < n := by linarith
    rw [avg, coe_edgeProbability h0 (by omega) (h2.trans hn'), Nat.cast_choose_two]
    field_simp
)

theorem Fixed745.mixture (lam : ℝ) (n : ℕ) (P : SimpleGraph (Fin n) → Prop) :
    probability lam n P = ∑ m ∈ Finset.range (n.choose 2 + 1), bin lam n m * uniform n m P := (
  by
    rw [← mixture_on]
    congr 1
    funext G
    simp only [Finset.mem_range, Nat.lt_succ_iff, capacity, true_and]
)

theorem Fixed745.total_on (lam : ℝ) (n : ℕ) (I : Finset ℕ) :
    probability lam n (fun G ↦ size G ∈ I) = ∑ m ∈ I, bin lam n m := (
  by
    simpa only [bin, and_true] using probability_sum_fibers lam n I size (fun _ ↦ True)
)

theorem Fixed745.near_concentration {n : ℕ} (hn : 2 ≤ n)
    {lam : ℝ} (h0 : 0 ≤ lam) (h2 : lam ≤ 2) :
    probability lam n (fun G ↦ criticalScale n ≤ |(size G : ℝ) - avg lam n|) ≤ 1 / rootScale n := (
  by
    have ht := rs_pos (show 0 < n by omega)
    have hs := criticalScale_pos (show 0 < n by omega)
    have h1 : 0 ≤ avg lam n := mul_nonneg (Nat.cast_nonneg _) (edgeProbability lam n).2.1
    have hle : avg lam n ≤ (n:ℝ) := by
      rw [near_avg hn h0 h2]
      have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    apply (chebyshev lam n hs).trans
    apply (div_le_div_of_nonneg_right
      ((mul_le_of_le_one_right h1 (sub_le_self _ (edgeProbability lam n).2.1)).trans hle)
      (sq_nonneg (criticalScale n))).trans
    rw [← rs_sq, ← rs_cube]
    exact le_of_eq (by field_simp)
)

theorem Fixed745.on_bound (lam : ℝ) (n : ℕ) (I : Finset ℕ)
    (P : SimpleGraph (Fin n) → Prop) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ m ∈ I, uniform n m P ≤ d) :
    probability lam n P ≤ d + probability lam n (fun G ↦ size G ∉ I) := (
  by
    let E := fun G : SimpleGraph (Fin n) ↦ size G ∈ I
    have h1 : probability lam n (fun G ↦ E G ∧ P G) ≤ d := by
      rw [mixture_on]
      calc
        _ ≤ ∑ m ∈ I, bin lam n m * d := Finset.sum_le_sum fun m hm ↦
          mul_le_mul_of_nonneg_left (h m hm) (probability_nonneg _ _ _)
        _ = probability lam n E * d := by rw [← Finset.sum_mul, ← total_on]
        _ ≤ d := mul_le_of_le_one_left hd (probability_le_one _ _ _)
    have h2 := probability_inter_ge lam n E P
    change probability lam n P ≤ d + probability lam n (fun G ↦ ¬ E G)
    rw [probability_not]
    linarith
)

theorem Fixed745.shifts {B : ℝ} {n : ℕ} (hB : 0 ≤ B) (hn : 0 < n)
    (ht : 2 * B ≤ rootScale n) :
    0 ≤ B / rootScale n ∧ B / rootScale n ≤ 1/2 ∧
    0 ≤ shifted (-B) n ∧ shifted (-B) n ≤ 1 ∧ 1 ≤ shifted B n ∧ shifted B n ≤ 2 := (
  by
    have hp := rs_pos hn
    have h1 := div_nonneg hB hp.le
    have h2 : B / rootScale n ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith)
    unfold shifted
    rw [neg_div]
    exact ⟨h1, h2, by linarith, by linarith, by linarith, by linarith⟩
)

theorem Fixed745.near_band {n m : ℕ} (hn : 2 ≤ n) {A lam : ℝ}
    (hl : 0 ≤ lam) (hu : lam ≤ 2) (hs : 1 ≤ criticalScale n)
    (hd : |lam - 1| ≤ A / rootScale n) (hm : m ∈ window lam n (criticalScale n)) :
    band (A+2) n m := (
  by
    have ha := (Finset.mem_filter.mp hm).2
    rw [near_avg hn hl hu] at ha
    obtain ⟨al,ar⟩ := abs_lt.mp ha
    have h1 := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n)
    have he : (n:ℝ) * (A / rootScale n) = A * criticalScale n := by
      have ht := rs_pos (show 0 < n by omega)
      rw [← rs_cube, ← rs_sq]
      field_simp
    rw [he, ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul] at h1
    obtain ⟨hl',hu'⟩ := abs_le.mp h1
    unfold band
    rw [abs_le]
    constructor <;> linarith
)

theorem Fixed745.transfer (lam : ℝ) (n : ℕ) {w d : ℝ} (hw : 0 < w) (hd : 0 ≤ d)
    (P : SimpleGraph (Fin n) → Prop)
    (h : ∀ m ∈ window lam n w, uniform n m P ≤ d) :
    probability lam n P ≤ d + avg lam n * (1 - (edgeProbability lam n : ℝ)) / w ^ 2 := (
  by
    have ht := on_bound lam n (window lam n w) P hd h
    rw [outside_eq] at ht
    exact ht.trans (add_le_add_right (chebyshev lam n hw) _)
)

theorem Fixed745.rare_slices (lam : ℝ) (n : ℕ) (I : Finset ℕ)
    (P : SimpleGraph (Fin n) → Prop) {δ : ℝ} (hδ : 0 < δ) :
    probability lam n (fun G ↦ size G ∈ I ∧ δ ≤ uniform n (size G) P) ≤
      probability lam n P / δ := (
  by
    let J := I.filter fun m ↦ δ ≤ uniform n m P
    have hf : (fun G : SimpleGraph (Fin n) ↦ size G ∈ I ∧ δ ≤ uniform n (size G) P) =
        fun G ↦ size G ∈ J := by funext G; simp [J]
    rw [hf, total_on, le_div_iff₀ hδ, Finset.sum_mul]
    refine le_trans ?_ (show probability lam n (fun G ↦ size G ∈ J ∧ P G) ≤ probability lam n P
      from probability_mono fun G h ↦ h.2)
    rw [mixture_on]
    exact Finset.sum_le_sum fun m hm ↦
      mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hm).2 (probability_nonneg _ _ _)
)

theorem Fixed745.increasing_lower (lam : ℝ) {n m : ℕ} (hm : m ≤ n.choose 2)
    (P : SimpleGraph (Fin n) → Prop) (hp : ∀ ⦃G H⦄, G ≤ H → P G → P H) :
    probability lam n P ≤ uniform n m P + probability lam n (fun G ↦ m < size G) := (
  by
    have h := on_bound lam n (Finset.range (m+1)) P (u_nonneg n m P) fun j hj ↦
      u_increasing P hp (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hm
    simpa only [Finset.mem_range, Nat.lt_succ_iff, not_le] using h
)

theorem Fixed745.gap {A : ℝ} {n m : ℕ} (ha : 0 ≤ A) (hn : 2 ≤ n)
    (ht : 2 * width A ≤ rootScale n) (hm : band A n m) :
    avg (shifted (-(width A)) n) n + criticalScale n ≤ (m:ℝ) ∧
    (m:ℝ) + criticalScale n ≤ avg (shifted (width A) n) n := (
  by
    have hB : 0 ≤ width A := by unfold width; positivity
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hs : 1 ≤ criticalScale n := by
      rw [← rs_sq]
      have : 1 ≤ rootScale n := by unfold width at ht; linarith
      nlinarith
    have h0 : 0 < n := by omega
    obtain ⟨hd,hd',hl,hl',hu,hu'⟩ := shifts hB h0 ht
    rw [near_avg hn hl (by linarith), near_avg hn (by linarith) hu']
    have hprod : (n:ℝ) * (width A / rootScale n) = width A * criticalScale n := by
      have hp := rs_pos h0
      rw [← rs_cube, ← rs_sq]
      field_simp
    unfold width at hprod hd hd'
    obtain ⟨lo,hi⟩ := abs_le.mp hm
    have ha' := mul_nonneg ha (zero_le_one.trans hs)
    unfold shifted width
    rw [neg_div]
    constructor <;> linarith
)

theorem Fixed745.good_slice (lam : ℝ) (n : ℕ) (I : Finset ℕ)
    (P : SimpleGraph (Fin n) → Prop) {δ : ℝ} (hδ : 0 < δ)
    (h : probability lam n P / δ < probability lam n (fun G ↦ size G ∈ I)) :
    ∃ m ∈ I, uniform n m P < δ := (
  by
    by_contra! bad
    apply h.not_ge
    exact (probability_mono fun G hg ↦ ⟨hg, bad _ hg⟩).trans (rare_slices lam n I P hδ)
)

theorem Fixed745.increasing_upper (lam : ℝ) {n m : ℕ} (hm : m ≤ n.choose 2)
    (P : SimpleGraph (Fin n) → Prop) (hp : ∀ ⦃G H⦄, G ≤ H → P G → P H) :
    uniform n m P ≤ probability lam n P + probability lam n (fun G ↦ size G < m) := (
  by
    have h := on_bound lam n (Finset.Icc m (n.choose 2)) (fun G ↦ ¬ P G)
      (u_nonneg n m (fun G ↦ ¬ P G)) (by
        intro j hj
        obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hj
        rw [u_not hm, u_not h2]
        exact sub_le_sub_left (u_increasing P hp h1 h2) 1)
    rw [probability_not, u_not hm] at h
    simp only [Finset.mem_Icc, capacity, and_true, not_le] at h
    linarith
)

theorem Fixed745.shift_root {n k h : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    {B : ℝ} (hB : 0 ≤ B) (ht : 2*B ≤ rootScale n)
    (hh : (h:ℝ) ≤ rootScale n) (r : Fin n) :
    probability (shifted B n) n (fun G ↦ k ≤ rootComponentOrder G r) ≤
      Real.exp B * ((1/pathHeightDecay) / ((h:ℝ)+1) + (h:ℝ)/k) := (
  by
    let l := shifted B n
    let P := fun G : SimpleGraph (Fin n) ↦ VertexPathFrom G Finset.univ r h
    let X := fun G : SimpleGraph (Fin n) ↦ (shortPathCount G Finset.univ r h : ℝ)
    have hn' : 0 < n := by omega
    obtain ⟨_, _, _, _, hl, hu⟩ := shifts hB hn' ht
    have hln : l ≤ n := hu.trans (by exact_mod_cast hn)
    have hkr : (0:ℝ) < k := by exact_mod_cast hk
    have hp : probability l n P ≤ Real.exp B * ((1/pathHeightDecay) / ((h:ℝ)+1)) :=
      (path_shift hn hl hln h Finset.univ r).trans
        (mul_le_mul (shift_power hn' hB hh) (ref_pathHeightBound_le hn h)
          (pathHeightBound_mem hn h).1 (Real.exp_pos _).le)
    have hm : expectation l n X ≤ Real.exp B * h := by
      refine (ref_expectation_shortPathCount_le_geometric hn' (zero_le_one.trans hl)
        hln h Finset.univ r).trans ?_
      calc
        _ ≤ ∑ _ ∈ Finset.range h, Real.exp B := by
          apply Finset.sum_le_sum
          intro j hj
          exact shift_power hn' hB ((Nat.cast_le.mpr (Finset.mem_range.mp hj).le).trans hh)
        _ = _ := by simp [mul_comm]
    have hq : probability l n (fun G ↦ (k:ℝ) ≤ X G) ≤ Real.exp B * ((h:ℝ)/k) := by
      rw [← mul_div_assoc]
      exact (probability_ge_le_expectation_div hkr (fun G ↦ Nat.cast_nonneg _)).trans
        (div_le_div_of_nonneg_right hm hkr.le)
    rw [mul_add]
    refine le_trans (probability_mono ?_) ((probability_or_le l n P _).trans (add_le_add hp hq))
    intro G hG
    by_cases he : P G
    · exact Or.inl he
    · exact Or.inr (Nat.cast_le.mpr (hG.trans (rootComponentOrder_le_shortPathCount G r he)))
)

theorem Fixed745.exponent_bound {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    {B : ℝ} (hB : 0 ≤ B) (hks : (k:ℝ) ≤ 2 * criticalScale n) :
    -(4*B^2 + 8*B) ≤ k * (-(B / rootScale n) - 2*(B / rootScale n)^2) +
      ((n.choose 2 - (n-k).choose 2 - (k-1) : ℕ) : ℝ) * ((B / rootScale n) / n) := (
  by
    have ht := rs_pos (show 0 < n by omega)
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
    have h1 : 2 * k * (B / rootScale n)^2 ≤ 4 * B^2 := by
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity : 0 < rootScale n ^ 2), rs_sq]
      linarith only [mul_le_mul_of_nonneg_right hks (sq_nonneg B)]
    have h2 : ((k:ℝ) * (k + 3) / 2 - 1) * ((B / rootScale n) / n) ≤ 8 * B := by
      have hs : (criticalScale n)^2 = rootScale n * n := by
        rw [← rs_cube, ← rs_sq]
        ring
      have hk2 : (k:ℝ) * (k + 3) / 2 - 1 ≤ 8 * (criticalScale n)^2 := by
        nlinarith only [hk', pow_le_pow_left₀ (Nat.cast_nonneg k) hks 2, sq_nonneg ((k:ℝ)-1)]
      rw [div_div, ← mul_div_assoc, div_le_iff₀ (by positivity : 0 < rootScale n * n), ← hs]
      linarith only [mul_le_mul_of_nonneg_right hk2 hB]
    rw [tree_absent_count_cast hk hkn]
    have cancel : (k:ℝ) * n * (B / rootScale n / n) = k * (B / rootScale n) := by field_simp
    linarith only [cancel, h1, h2]
)

theorem Fixed745.volume_likely {n k : ℕ} (hn : 64 ≤ n) (hk : 2 ≤ k)
    {B C δ : ℝ} (hB : 0 ≤ B) (ht : 2*B ≤ rootScale n)
    (hC : 1 ≤ C) (hd : 0 < δ) (hks : (k:ℝ) ≤ criticalScale n)
    (hgain : (2*C + 4/δ) * criticalScale n ≤
      (k:ℝ) * ∑ j ∈ Finset.Icc k (2*k), treeMean (shifted (-B) n) n j) :
    1 - δ ≤ probability (shifted (-B) n) n (fun G ↦ C * criticalScale n < volume n k G) := (
  by
    let l := shifted (-B) n
    let I := Finset.Icc k (2*k)
    let X := fun G : SimpleGraph (Fin n) ↦ (treeComponentCount G I : ℝ)
    let μ := expectation l n X
    obtain ⟨_,_,hl,hl',_⟩ := shifts hB (by omega : 0 < n) ht
    have hmean : μ = ∑ j ∈ I, treeMean l n j := expectation_treeComponentCount l n I
    have hval : (2*C + 4/δ) * criticalScale n ≤ k * μ := by rw [hmean]; exact hgain
    have hkr : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hs := criticalScale_pos (show 0 < n by omega)
    have hbig : 4/δ ≤ μ := by
      apply le_of_mul_le_mul_left _ hkr
      linarith only [hval, mul_le_mul_of_nonneg_left hks (by positivity : 0 ≤ 4/δ),
        mul_nonneg (zero_le_one.trans hC) hs.le]
    have hpos : 0 < μ := (by positivity : (0:ℝ) < 4/δ).trans_le hbig
    have hf : expectation l n (fun G ↦ X G * (X G - 1)) ≤ μ^2 := by
      rw [hmean]
      refine tree_factorial (by omega) hl hl' I ?_
      exact fun j hj ↦ lt_of_lt_of_le (by omega : 0 < k) (Finset.mem_Icc.mp hj).1
    have hfail := half_mean X hf hpos
    have hb : probability l n (fun G ↦ ¬ C * criticalScale n < volume n k G) ≤ δ := by
      apply le_trans (probability_mono ?_) (hfail.trans ((div_le_iff₀ hpos).mpr ?_))
      · intro G he
        have hsmall := le_of_not_gt he
        have hv : (k:ℝ)*X G ≤ volume n k G := tree_volume G
        change X G ≤ μ / 2
        apply le_of_mul_le_mul_left _ hkr
        linarith only [hval, hv, hsmall, (by positivity : 0 < 4/δ * criticalScale n)]
      · linarith only [(div_le_iff₀ hd).mp hbig]
    rw [probability_not] at hb
    exact sub_le_comm.mp hb
)

theorem Fixed745.sandwich {A : ℝ} {n m : ℕ} (ha : 0 ≤ A) (hn : 2 ≤ n)
    (ht : 2 * width A ≤ rootScale n) (hm : band A n m) (hcap : m ≤ n.choose 2)
    (P : SimpleGraph (Fin n) → Prop) (hp : ∀ ⦃G H⦄, G ≤ H → P G → P H) :
    probability (shifted (-(width A)) n) n P - 1 / rootScale n ≤ uniform n m P ∧
      uniform n m P ≤ probability (shifted (width A) n) n P + 1 / rootScale n := (
  by
    let l := shifted (-(width A)) n
    let u := shifted (width A) n
    have hB : 0 ≤ width A := by unfold width; positivity
    obtain ⟨_,_,hl,hl',hu,hu'⟩ := shifts hB (by omega : 0 < n) ht
    obtain ⟨lmean,umean⟩ := gap ha hn ht hm
    constructor
    · rw [sub_le_iff_le_add]
      apply (increasing_lower l hcap P hp).trans
      apply add_le_add_right
      refine le_trans (probability_mono ?_) (near_concentration hn hl (by linarith))
      intro G h
      have h' : (m : ℝ) < size G := by exact_mod_cast h
      exact le_trans (by linarith only [lmean, h']) (le_abs_self _)
    · apply (increasing_upper u hcap P hp).trans
      apply add_le_add_right
      refine le_trans (probability_mono ?_) (near_concentration hn (by linarith) hu')
      intro G h
      have h' : (size G : ℝ) < m := by exact_mod_cast h
      exact le_trans (by linarith only [umean, h']) (neg_le_abs _)
)

theorem Fixed745.volume_expectation (lam : ℝ) (n k : ℕ) :
    expectation lam n (volume n k) =
      ∑ r : Fin n, probability lam n (fun G ↦ k ≤ rootComponentOrder G r) := (
  by
    refine Eq.trans ?_ (expectation_card_filter lam n Finset.univ
      (fun r G ↦ k ≤ rootComponentOrder G r))
    congr 1
    funext G
    unfold volume largeComponentVertexCount
    congr 2
    ext r
    simp
)

theorem Fixed745.shift_tree {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    {B : ℝ} (hB : 0 ≤ B) (ht : 2*B ≤ rootScale n) (hks : (k:ℝ) ≤ 2 * criticalScale n) :
    Real.exp (-(4*B^2 + 8*B)) * treeMean 1 n k ≤ treeMean (shifted (-B) n) n k := (
  by
    obtain ⟨h,h',_⟩ := shifts hB (by omega : 0 < n) ht
    rw [shifted, neg_div, ← sub_eq_add_neg]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (exponent_bound hn hk hkn hB hks))
      (treeMean_nonneg 1 n k)).trans (mean_compare hn h h')
)

theorem Fixed745.shift_big {n k : ℕ} (hn : 2 ≤ n) {B C : ℝ} (hB : 0 ≤ B)
    (ht : 2 * B ≤ rootScale n) (hC : 1 ≤ C) (hk : C * criticalScale n ≤ k) :
    probability (shifted B n) n (big n k) ≤ Real.exp B * ((1/pathHeightDecay + 1) / C) := (
  by
    let h := ⌊rootScale n⌋₊
    let R := (1/pathHeightDecay) / ((h:ℝ) + 1) + (h:ℝ)/k
    have hn' : 0 < n := by omega
    have hkr := (mul_pos (zero_lt_one.trans_le hC) (criticalScale_pos hn')).trans_le hk
    have hk' : 0 < k := by exact_mod_cast hkr
    have hh : (h:ℝ) ≤ rootScale n := Nat.floor_le (rs_pos hn').le
    have ht' : rootScale n ≤ (h:ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have hcount : expectation (shifted B n) n (volume n k) ≤ (n:ℝ) * (Real.exp B * R) := by
      rw [volume_expectation]
      apply le_trans (Finset.sum_le_sum (fun r _ ↦ shift_root hn hk' hB ht hh r))
      simp [R]
    refine le_trans (probability_mono ?_)
      ((probability_ge_le_expectation_div (X := volume n k) hkr (fun G ↦ Nat.cast_nonneg _)).trans
        ((div_le_div_of_nonneg_right hcount hkr.le).trans ?_))
    · rintro G ⟨v,hv⟩
      exact Nat.cast_le.mpr (hv.trans (componentOrder_le_largeComponentVertexCount G _ hv))
    · have balance := ref_critical_tail_scale_bound hn' hC hk hh ht'
      calc
        _ = Real.exp B * ((n:ℝ)/k * R) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left balance (Real.exp_pos _).le
)

theorem Fixed745.gain_window {n k : ℕ} (hn : 64 ≤ n) (hk : 2 ≤ k)
    {B a : ℝ} (hB : 0 ≤ B) (ht : 2*B ≤ rootScale n)
    (ha : 0 < a) (ha1 : a ≤ 1) (hks : (k:ℝ) ≤ a^2 * criticalScale n) :
    (Real.exp (-(4*B^2 + 8*B)) * Real.exp (-19) / (4 * Real.sqrt 2)) / a * criticalScale n ≤
      (k:ℝ) * ∑ j ∈ Finset.Icc k (2*k), treeMean (shifted (-B) n) n j := (
  by
    have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hs := criticalScale_pos (show 0 < n by omega)
    have h0 : (k:ℝ) ≤ criticalScale n :=
      hks.trans (mul_le_of_le_one_left hs.le (pow_le_one₀ ha.le ha1))
    have h4 : 4 * k ≤ n := by
      have hh := four_mul_criticalScale_le hn
      exact_mod_cast (show 4 * (k:ℝ) ≤ n by linarith)
    have hcube : (2 * (k:ℝ))^3 ≤ 8 * (n:ℝ)^2 := by
      rw [← criticalScale_cube]
      have hh := pow_le_pow_left₀ hp.le h0 3
      nlinarith only [hh]
    have hl := ref_critical_window_mean_bound (by omega : 2 ≤ n) hk h4 hcube
    let R := Real.exp (-(4*B^2 + 8*B))
    have hR : 0 < R := Real.exp_pos _
    have hsum : R * (∑ j ∈ Finset.Icc k (2*k), treeMean 1 n j) ≤
        ∑ j ∈ Finset.Icc k (2*k), treeMean (shifted (-B) n) n j := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hkj,hjk⟩ := Finset.mem_Icc.mp hj
      apply shift_tree (by omega) (by omega) (by omega) hB ht
      exact (show (j:ℝ) ≤ 2*k by exact_mod_cast hjk).trans
        (mul_le_mul_of_nonneg_left h0 (by norm_num))
    have hroot : Real.sqrt k ≤ a * rootScale n := by
      apply (Real.sqrt_le_iff).mpr
      rw [mul_pow, rs_sq]
      exact ⟨mul_nonneg ha.le (rs_pos (by omega)).le,hks⟩
    have hscale : criticalScale n * Real.sqrt k ≤ a * n := by
      calc
        _ ≤ criticalScale n * (a * rootScale n) := mul_le_mul_of_nonneg_left hroot hs.le
        _ = a * n := by rw [mul_left_comm, show criticalScale n * rootScale n = n
          from criticalScale_mul_sqrt n]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hl hR.le).trans hsum) hp.le)
    change R * Real.exp (-19) / (4 * Real.sqrt 2) / a * criticalScale n ≤
      (k:ℝ) * (R * (Real.exp (-19) * n / (4 * Real.sqrt 2 * k * Real.sqrt k)))
    field_simp
    linarith
)

theorem Fixed745.no_giant {n m : ℕ} (hn : 64 ≤ n)
    {A C δ : ℝ} (hA : 0 ≤ A) (ht : 2*width A ≤ rootScale n)
    (hm : band A n m) (hcap : m ≤ n.choose 2)
    (hC : 1 ≤ C) (hlarge : Real.exp (width A) * ((1/pathHeightDecay + 1) / C) ≤ δ) :
    1 - δ - 1 / rootScale n ≤
      uniform n m (fun G ↦ ¬ big n ⌈C * criticalScale n⌉₊ G) := (
  by
    have hB : 0 ≤ width A := by unfold width; positivity
    have hu := shift_big (by omega : 2 ≤ n) hB ht hC (Nat.le_ceil _)
    have h := (sandwich hA (by omega) ht hm hcap _ big_mono).2.trans
      (add_le_add_left (hu.trans hlarge) _)
    rw [u_not hcap]
    linarith
)

theorem Fixed745.enough_volume {n m k : ℕ} (hn : 64 ≤ n) (hk : 2 ≤ k)
    {A a C δ : ℝ} (hA : 0 ≤ A) (ht : 2*width A ≤ rootScale n)
    (hm : band A n m) (hcap : m ≤ n.choose 2) (ha : 0 < a) (ha1 : a ≤ 1)
    (hC : 1 ≤ C) (hd : 0 < δ) (hks : (k:ℝ) ≤ a^2 * criticalScale n)
    (hsize : 2*C + 4/δ ≤
      Real.exp (-(4*(width A)^2 + 8*width A)) * Real.exp (-19) / (4 * Real.sqrt 2) / a) :
    1 - δ - 1 / rootScale n ≤ uniform n m (fun G ↦ C * criticalScale n < volume n k G) := (
  by
    have hB : 0 ≤ width A := by unfold width; positivity
    have hsum := (mul_le_mul_of_nonneg_right hsize (criticalScale_nonneg n)).trans
      (gain_window hn hk hB ht ha ha1 hks)
    have hk' := hks.trans (mul_le_of_le_one_left (criticalScale_nonneg n) (pow_le_one₀ ha.le ha1))
    have h := volume_likely hn hk hB ht hC hd hk' hsum
    refine (sub_le_sub_right h _).trans (sandwich hA (by omega) ht hm hcap _ ?_).1
    exact fun G H he hv ↦ hv.trans_le (volume_mono he)
)

theorem Fixed745.window_bound {n m : ℕ} (hn : 64 ≤ n)
    {A a C δ : ℝ} (hA : 0 ≤ A) (ht : 2*width A ≤ rootScale n)
    (hm : band A n m) (hcap : m ≤ n.choose 2) (ha : 0 < a) (ha1 : a ≤ 1)
    (hC : 1 ≤ C) (hd : 0 < δ) (hstart : 2 ≤ a^2 * criticalScale n)
    (hsize : 2*C + 4/δ ≤
      Real.exp (-(4*(width A)^2 + 8*width A)) * Real.exp (-19) / (4 * Real.sqrt 2) / a)
    (hlarge : Real.exp (width A) * ((1/pathHeightDecay + 1) / C) ≤ δ) :
    1 - 2*δ - 2 / rootScale n ≤ uniform n m (fun G ↦
      a^2 / 2 * criticalScale n ≤ secondOrder n G ∧ secondOrder n G ≤ C * criticalScale n) := (
  by
    let k := ⌊a^2 * criticalScale n⌋₊
    have hks : (k:ℝ) ≤ a^2 * criticalScale n := Nat.floor_le (by linarith)
    have hk : 2 ≤ k := by
      apply (Nat.le_floor_iff (by linarith : 0 ≤ a^2 * criticalScale n)).2
      norm_num
      exact hstart
    have hlo : a^2 / 2 * criticalScale n ≤ k := by
      have hf : a^2 * criticalScale n < (k:ℝ)+1 := Nat.lt_floor_add_one _
      linarith
    have h1 := enough_volume hn hk hA ht hm hcap ha ha1 hC hd hks hsize
    have h2 := no_giant hn hA ht hm hcap hC hlarge
    have hb := (add_le_add h1 h2)
    refine le_trans ?_ (((sub_le_sub_right hb 1).trans (u_inter hcap _ _)).trans (u_mono ?_))
    · exact le_of_eq (by ring)
    · intro G hG
      have hpos := mul_nonneg (zero_le_one.trans hC) (criticalScale_nonneg n)
      obtain ⟨hlo',hhi⟩ := two_from_volume G (by omega : 0 < k) hpos hG.1 hG.2
      exact ⟨hlo.trans (Nat.cast_le.mpr hlo'), hhi⟩
)

theorem Fixed745.uniform_window (A : ℝ) (hA : 0 ≤ A) (ε : ℝ) (he : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, m ≤ n.choose 2 →
      |(m:ℝ) - n / 2| ≤ A * (n:ℝ)^(2/3:ℝ) →
      1 - ε ≤ uniform n m (fun G ↦
        c * (n:ℝ)^(2/3:ℝ) ≤ (secondLargestComponentOrder G : ℝ) ∧
        (secondLargestComponentOrder G : ℝ) ≤ C * (n:ℝ)^(2/3:ℝ)) := (
  by
    let δ := ε/4
    let D := Real.exp (width A) * (1/pathHeightDecay + 1)
    let C := max 1 (D / δ)
    let g := Real.exp (-(4*(width A)^2 + 8*width A)) * Real.exp (-19) / (4 * Real.sqrt 2)
    let a := min 1 (g / (2*C + 4/δ))
    have hd : 0 < δ := by unfold δ; positivity
    have hc : 1 ≤ C := le_max_left _ _
    have hc' := zero_lt_one.trans_le hc
    have hg : 0 < g := by unfold g; positivity
    have ha : 0 < a := lt_min zero_lt_one (by positivity)
    have ha1 : a ≤ 1 := min_le_left _ _
    have hlarge : Real.exp (width A) * ((1/pathHeightDecay + 1) / C) ≤ δ := by
      rw [← mul_div_assoc, div_le_iff₀ hc', mul_comm δ]
      exact (div_le_iff₀ hd).mp (le_max_right 1 (D / δ))
    have hsize : 2*C + 4/δ ≤ g / a := by
      rw [le_div_iff₀ ha, mul_comm]
      exact (le_div_iff₀ (by positivity : 0 < 2*C + 4/δ)).mp (min_le_right 1 _)
    have hsep : a^2 / 2 < C := by linarith [pow_le_one₀ ha.le ha1 (n := 2)]
    refine ⟨a^2 / 2, C, by positivity, hsep, eventually_atTop.mp ?_⟩
    have ht := criticalScale_tendsto.const_mul_atTop (sq_pos_of_pos ha)
    filter_upwards [eventually_ge_atTop (64:ℕ), rs_tendsto.eventually_ge_atTop (2*width A),
      ht.eventually_ge_atTop 2, rs_tendsto.eventually_ge_atTop (1/δ)] with n hn hB hs hcut
    intro m hcap hm
    have herr : 1 / rootScale n ≤ δ := by
      rw [div_le_iff₀ (rs_pos (by omega : 0 < n)), mul_comm]
      exact (div_le_iff₀ hd).mp hcut
    refine le_trans ?_ (window_bound hn hA hB hm hcap ha ha1 hc hd hs hsize hlarge)
    unfold δ at *
    rw [show 2 / rootScale n = 2 * (1 / rootScale n) by ring]
    linarith only [herr]
)

theorem Fixed745.pair_window (M : ℕ → ℕ) (lam : ℝ)
    (hfeas : ∀ᶠ n in atTop, M n ≤ n.choose 2)
    (hlim : Tendsto (fun n : ℕ ↦ (2 * (M n : ℝ) - n) / ((n:ℝ)^(2/3:ℝ))) atTop (𝓝 lam))
    (ε : ℝ) (he : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ᶠ n in atTop,
      1 - ε ≤ pairProb n (M n) (fun G ↦
        c * (n:ℝ)^(2/3:ℝ) ≤ (pairRank G 2 : ℝ) ∧ (pairRank G 2 : ℝ) ≤ C * (n:ℝ)^(2/3:ℝ)) := (
  by
    let A := |lam| + 1
    obtain ⟨c,C,hc,hcC,N,hN⟩ := uniform_window A (by unfold A; positivity) ε he
    have ht := hlim.abs.eventually (gt_mem_nhds (show |lam| < A by unfold A; linarith))
    refine ⟨c,C,hc,hcC,?_⟩
    filter_upwards [ht,hfeas,eventually_ge_atTop N,eventually_gt_atTop (0:ℕ)] with n hn hm hn' hpos
    have hs := criticalScale_pos hpos
    change |(2 * (M n:ℝ) - n) / criticalScale n| < A at hn
    rw [abs_div,abs_of_pos hs,div_lt_iff₀ hs,abs_lt] at hn
    have hw : |(M n:ℝ) - n / 2| ≤ A * criticalScale n := by
      rw [abs_le]
      constructor <;> linarith
    let P := fun k : ℕ ↦ c * (n:ℝ)^(2/3:ℝ) ≤ (k:ℝ) ∧ (k:ℝ) ≤ C * (n:ℝ)^(2/3:ℝ)
    exact (hN n hn' (M n) hm hw).trans_eq (pair_probability n (M n) P).symm
)

theorem Fixed745.near_independent (A : ℝ) (hA : 0 ≤ A) (ε : ℝ) (he : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ lam : ℝ,
      |lam - 1| ≤ A / Real.sqrt ((n:ℝ)^(2/3:ℝ)) →
      1 - ε ≤ probability lam n (fun G ↦
        c * (n:ℝ)^(2/3:ℝ) ≤ (secondLargestComponentOrder G : ℝ) ∧
        (secondLargestComponentOrder G : ℝ) ≤ C * (n:ℝ)^(2/3:ℝ)) := (
  by
    obtain ⟨c,C,hc,hcC,N,hN⟩ := uniform_window (A+2) (by linarith) (ε/2) (half_pos he)
    refine ⟨c,C,hc,hcC, eventually_atTop.mp ?_⟩
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (2:ℕ),
      rs_tendsto.eventually_ge_atTop A, rs_tendsto.eventually_ge_atTop (2/ε),
      criticalScale_tendsto.eventually_ge_atTop 1] with n hn hn2 ha hr hs
    intro lam hd
    have ht := rs_pos (show 0 < n by omega)
    have hl : |lam-1| ≤ 1 := hd.trans ((div_le_one ht).mpr ha)
    have h0 : 0 ≤ lam := by linarith [(abs_le.mp hl).1]
    have h2 : lam ≤ 2 := by linarith [(abs_le.mp hl).2]
    let E := fun G : SimpleGraph (Fin n) ↦
      c * criticalScale n ≤ secondOrder n G ∧ secondOrder n G ≤ C * criticalScale n
    have hb : probability lam n (fun G ↦ ¬ E G) ≤ ε/2 +
        probability lam n (fun G ↦ size G ∉ window lam n (criticalScale n)) := by
      apply on_bound lam n _ _ (half_pos he).le
      intro m hm
      have hcap := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
      have hu : 1 - ε/2 ≤ uniform n m E :=
        hN n hn m hcap (near_band hn2 h0 h2 hs hd hm)
      rw [u_not hcap]
      linarith
    rw [probability_not, outside_eq] at hb
    have ht' : 1 / rootScale n ≤ ε/2 := by
      rw [div_le_iff₀ ht]
      linarith [(div_le_iff₀ he).mp hr]
    change 1 - ε ≤ probability lam n E
    linarith only [hb, (near_concentration hn2 h0 h2).trans ht']
)
