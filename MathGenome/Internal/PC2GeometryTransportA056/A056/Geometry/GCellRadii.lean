import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GCellRadii
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GCellTiling
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.Round
import Mathlib.Topology.MetricSpace.HausdorffDistance

open Set Metric Module
open scoped Pointwise
namespace A056.Geometry.GCellRadii
open GLattice GCellTiling
open private mem_scaled_unit from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GAttainMinima

variable {n : ℕ} (B : E n ≃ₗ[ℝ] E n)

theorem packing_iff [NeZero n] (B : E n ≃ₗ[ℝ] E n) (r : ℝ) (hr : 0 ≤ r) :
    ballPacking (lattice B) r ↔ r ≤ euclideanMinimum (lattice B) 0 / 2 := by
  have h := firstMinimum (lattice B) ⟨B,rfl⟩
  obtain ⟨u,hu,hn,he⟩ := h.1
  constructor
  · intro hp
    rcases hr.eq_or_lt with hr | hr
    · rw [← hr, ← he]
      positivity
    have hd := hp (show (⟨u,hu⟩ : lattice B) ≠ 0 from fun e => hn (congrArg Subtype.val e))
    change Disjoint (interior (closedBall u r)) (interior (closedBall 0 r)) at hd
    rw [interior_closedBall', interior_closedBall', disjoint_ball_ball_iff hr hr] at hd
    change r + r ≤ dist u 0 at hd
    rw [dist_zero_right, he] at hd
    linarith
  · intro hr' v w hne
    rw [interior_closedBall', interior_closedBall']
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    exact le_trans (by linarith : r + r ≤ euclideanMinimum (lattice B) 0)
      (h.2 ⟨_,(lattice B).sub_mem v.property w.property,
        sub_ne_zero.mpr (fun e => hne (Subtype.ext e)),rfl⟩)

theorem radius_eq :
    IsGreatest ((fun x => ‖x‖) '' voronoiCell (lattice B)) (coveringRadius (lattice B)) ∧
    coveringRadius (lattice B) = ⨆ x : E n, infDist x (lattice B : Set (E n)) := by
  obtain ⟨_,hc,_,h0⟩ := shape B
  obtain ⟨y,hy,hm⟩ := hc.exists_isMaxOn ⟨0,interior_subset h0⟩ continuous_norm.continuousOn
  have hg : IsGreatest ((fun x => ‖x‖) '' voronoiCell (lattice B)) ‖y‖ := by
    refine ⟨⟨y,hy,rfl⟩, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hm hx
  unfold coveringRadius
  rw [hg.csSup_eq]
  refine ⟨hg, Eq.symm (IsGreatest.csSup_eq (s := range
    (fun x : E n => infDist x (lattice B : Set (E n)))) ⟨⟨y,?_⟩,?_⟩)⟩
  · apply le_antisymm
    · simpa using (infDist_le_dist_of_mem (x := y) (s := (lattice B : Set (E n)))
        (lattice B).zero_mem)
    · apply (le_infDist ⟨0,(lattice B).zero_mem⟩).mpr
      intro v hv
      rw [dist_eq_norm]
      exact hy v hv
  · rintro _ ⟨x,rfl⟩
    obtain ⟨v,hv⟩ := nearest B x
    apply (infDist_le_dist_of_mem (s := (lattice B : Set (E n))) v.property).trans
    rw [dist_eq_norm]
    exact hm ((mem_translate_iff B x v).mpr hv)

theorem covering_iff (r : ℝ) (_hr : 0 ≤ r) :
    ballCovering (lattice B) r ↔ coveringRadius (lattice B) ≤ r := by
  have hg := (radius_eq B).1
  constructor
  · intro h
    obtain ⟨x,hx,e⟩ := hg.1
    rw [← e]
    obtain ⟨v,hv⟩ := mem_iUnion.mp (eq_univ_iff_forall.mp h x)
    rw [mem_closedBall, dist_eq_norm] at hv
    exact (hx _ v.property).trans hv
  · intro h
    apply eq_univ_iff_forall.mpr
    intro x
    obtain ⟨v,hv⟩ := nearest B x
    refine mem_iUnion.mpr ⟨v,?_⟩
    rw [mem_closedBall, dist_eq_norm]
    exact (hg.2 ⟨_,(mem_translate_iff B x v).mpr hv,rfl⟩).trans h

private theorem upper [NeZero n] :
    coveringRadius (lattice B) ≤ (∑ i, euclideanMinimum (lattice B) i) / 2 := by
  obtain ⟨hp, _, u, hu, hm⟩ := attainMinima (unitBody (E n)) (lattice B) ⟨B,rfl⟩
    (by change -closedBall (0 : E n) 1 = closedBall 0 1
        rw [neg_closedBall, neg_zero])
    ⟨0, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ zero_lt_one)⟩
  have hcard : Fintype.card (Fin n) = finrank ℝ (E n) := by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin]
  let b := basisOfLinearIndependentOfCardEqFinrank hu hcard
  have hb : ⇑b = u := coe_basisOfLinearIndependentOfCardEqFinrank hu hcard
  obtain ⟨x,hx,he⟩ := (radius_eq B).1.1
  let a := b.repr x
  have ha : ∑ i, a i • u i = x := by rw [← hb]; exact b.sum_repr x
  let v := ∑ i, (round (a i) : ℝ) • u i
  have hv : v ∈ lattice B := by
    apply Submodule.sum_mem
    intro i _
    rw [Int.cast_smul_eq_zsmul]
    exact (lattice B).smul_mem _ (hm i).1
  have hd : x - v = ∑ i, (a i - round (a i)) • u i := by
    simp only [sub_smul, Finset.sum_sub_distrib, ha, v]
  rw [← he]
  refine (hx v hv).trans ?_
  rw [hd, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  have hi : ‖u i‖ ≤ euclideanMinimum (lattice B) i :=
    (mem_scaled_unit (hp i).le _).mp (hm i).2
  exact (mul_le_mul_of_nonneg_right (abs_sub_round (a i)) (norm_nonneg _)).trans
    (by linarith)

/-- A subspace containing the differences of overlapping centers contains every
lattice point, since the balls in the zero coset cannot be separated from the rest. -/
private theorem span_of_cover (r : ℝ) (hr : 0 < r)
    (hc : ∀ x : E n, ∃ v : lattice B, dist x v.val < r)
    (S : Submodule ℝ (E n))
    (hs : ∀ v ∈ lattice B, ‖v‖ ≤ 2 * r → v ∈ S) : S = ⊤ := by
  let U := ⋃ v : lattice B, ⋃ (_ : v.val ∈ S), ball v.val r
  let W := ⋃ v : lattice B, ⋃ (_ : v.val ∉ S), ball v.val r
  have hcover : (univ : Set (E n)) ⊆ U ∪ W := by
    intro x _
    obtain ⟨v,hv⟩ := hc x
    by_cases h : v.val ∈ S
    · exact Or.inl (mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨h,hv⟩⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨h,hv⟩⟩)
  have hzero : (univ ∩ U).Nonempty :=
    ⟨0,mem_univ _,mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨S.zero_mem,mem_ball_self hr⟩⟩⟩
  rw [eq_top_iff, ← (columns B).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  by_contra hi
  let w : lattice B := ⟨columns B i, Submodule.subset_span (mem_range_self i)⟩
  have hw : (univ ∩ W).Nonempty :=
    ⟨w.val,mem_univ _,mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨hi,mem_ball_self hr⟩⟩⟩
  obtain ⟨x,_,hx,hy⟩ := isPreconnected_univ U W
    (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball)
    (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball) hcover hzero hw
  obtain ⟨u,hu⟩ := mem_iUnion.mp hx
  obtain ⟨v,hv⟩ := mem_iUnion.mp hy
  obtain ⟨hu,hxu⟩ := mem_iUnion.mp hu
  obtain ⟨hv,hxv⟩ := mem_iUnion.mp hv
  have hd : ‖v.val - u.val‖ ≤ 2 * r := by
    rw [← dist_eq_norm, two_mul]
    exact (dist_triangle_right _ _ x).trans
      (add_le_add (dist_comm x v.val ▸ (mem_ball.mp hxv).le)
        (dist_comm x u.val ▸ (mem_ball.mp hxu).le))
  have h := S.add_mem (hs _ ((lattice B).sub_mem v.property u.property) hd) hu
  exact hv (by simpa using h)

private theorem lower [NeZero n] :
    euclideanMinimum (lattice B) (Fin.rev 0) / 2 ≤ coveringRadius (lattice B) := by
  by_contra! h
  obtain ⟨r,hr,hr'⟩ := exists_between h
  obtain ⟨y,_,he⟩ := (radius_eq B).1.1
  have hμ : 0 ≤ coveringRadius (lattice B) := he ▸ norm_nonneg y
  have hp := hμ.trans_lt hr
  have hc : ∀ x : E n, ∃ v : lattice B, dist x v.val < r := by
    intro x
    have hc := (covering_iff B _ hμ).mpr le_rfl
    obtain ⟨v,hv⟩ := mem_iUnion.mp (eq_univ_iff_forall.mp hc x)
    exact ⟨v,(mem_closedBall.mp hv).trans_lt hr⟩
  have ht : 0 < 2 * r := by positivity
  have hmin : euclideanMinimum (lattice B) (Fin.rev 0) ≤ 2 * r := by
    unfold euclideanMinimum successiveMinimum
    refine csInf_le ⟨0,fun _ h => h.1.le⟩ ⟨ht,?_⟩
    have hspan := span_of_cover B r hp hc
      (Submodule.span ℝ ((lattice B : Set (E n)) ∩
        (2 * r) • (unitBody (E n) : Set (E n))))
      (fun v hv hvr => Submodule.subset_span ⟨hv,(mem_scaled_unit ht.le v).mpr hvr⟩)
    rw [hspan, finrank_top, finrank_euclideanSpace_fin]
    exact (Fin.rev (0 : Fin n)).isLt
  linarith

theorem bounds [NeZero n] (B : E n ≃ₗ[ℝ] E n) :
    euclideanMinimum (lattice B) (Fin.rev 0) / 2 ≤ coveringRadius (lattice B) ∧
    coveringRadius (lattice B) ≤ (∑ i, euclideanMinimum (lattice B) i) / 2 :=
  ⟨lower B,upper B⟩

end A056.Geometry.GCellRadii
