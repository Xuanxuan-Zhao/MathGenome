import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Trees
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HBaseProduct
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HProductTripod
import Batteries.Tactic.OpenPrivate

/-! The zero-error case of the four-point inequality. -/

open Set unitInterval

namespace Geo05

noncomputable section

open SegmentSpec (ArcInterval arcStart arcEnd arcParameter)
open private unitParameter arcParameter_unitParameter from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Segments
open private cyclic_side_order from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HTripodFibers

variable {X : Type*} [MetricSpace X]

private theorem uniqueSegments_of_zeroFibers (hG : Geodesic X)
    (hf : UniformTripodFiberBound X 0) (x y : X) :
    Subsingleton (GeodesicSegment x y) := by
  have h := ((uniformTripodFiberBound_iff hG 0).mp hf).2
  have hu : Subsingleton (UnitSegment x y) := ⟨fun p q => by
    apply Subtype.ext
    funext r
    apply dist_eq_zero.mp
    exact le_antisymm (h x y y p q r r rfl (by
      rw [Metric.gromovProduct_self]
      exact r.property.2)) dist_nonneg⟩
  exact ⟨fun p q => (UnitSegment.equivGeodesicSegment x y).symm.injective (hu.elim _ _)⟩

private theorem range_normalized_graph {x y : X} (p : UnitSegment x y) (f : ℝ → ℝ) :
    range (fun t : I => (f ((t : ℝ) * dist x y), (UnitSegment.normalize p).val t)) =
      range (fun r : ArcInterval x y => (f r.val, p.val r)) := by
  change range ((fun r : ArcInterval x y => (f r.val, p.val r)) ∘ arcParameter x y) = _
  rw [range_comp, (show Function.Surjective (arcParameter x y) from
    fun r => ⟨unitParameter r, arcParameter_unitParameter r⟩).range_eq, image_univ]

private abbrev LegInterval (T : GeodesicTriangle X) (i : Fin 3) :=
  Icc (0 : ℝ) (tripodLegLength T i)

private def frontArc (T : GeodesicTriangle X) (i : Fin 3) (r : LegInterval T i) :
    ArcInterval (T.v i) (T.v (i + 1)) :=
  ⟨r.val, r.property.1, by
    linarith only [r.property.2, tripodLegLength_add T i, tripodLegLength_nonneg T (i + 1)]⟩

private def backArc (T : GeodesicTriangle X) (i : Fin 3) (r : LegInterval T (i + 1)) :
    ArcInterval (T.v i) (T.v (i + 1)) :=
  ⟨dist (T.v i) (T.v (i + 1)) - r.val, by
    linarith only [r.property.2, tripodLegLength_add T i, tripodLegLength_nonneg T i],
    sub_le_self _ r.property.1⟩

private def legEnd (T : GeodesicTriangle X) (i : Fin 3) : LegInterval T i :=
  ⟨tripodLegLength T i, tripodLegLength_nonneg T i, le_rfl⟩

private theorem backArc_legEnd (T : GeodesicTriangle X) (i : Fin 3) :
    backArc T i (legEnd T (i + 1)) = frontArc T i (legEnd T i) := by
  apply Subtype.ext
  change dist (T.v i) (T.v (i + 1)) - tripodLegLength T (i + 1) = tripodLegLength T i
  linarith only [tripodLegLength_add T i]

private theorem side_agree (T : GeodesicTriangle X) (hf : TripodFiberBound T 0)
    (i : Fin 3) (r : LegInterval T (i + 1)) :
    triangleSidePoint T ⟨i, backArc T i r⟩ =
      triangleSidePoint T ⟨i + 1, frontArc T (i + 1) r⟩ := by
  apply dist_eq_zero.mp
  apply le_antisymm (hf.2 _ _ ((tripodComparison_adjacent_eq_iff T i _ _).mpr
    ⟨sub_sub_cancel _ _, r.property.2⟩)) dist_nonneg

private theorem isTripod_of_zeroFibers (T : GeodesicTriangle X) (hf : TripodFiberBound T 0) :
    IsTripod T := by
  let center (i : Fin 3) := triangleSidePoint T ⟨i, frontArc T i (legEnd T i)⟩
  let b := center 0
  have hstep (i : Fin 3) : center i = center (i + 1) := by
    simpa only [center, backArc_legEnd] using side_agree T hf i (legEnd T (i + 1))
  have hcenter (i : Fin 3) : center i = b := by
    fin_cases i
    · rfl
    · exact (hstep 0).symm
    · exact ((hstep 0).trans (hstep 1)).symm
  have hlen (i : Fin 3) : dist (T.v i) b = tripodLegLength T i := by
    rw [← hcenter i]
    exact (triangleSidePoint_dist_endpoints T i _).1
  let legArc (i : Fin 3) (r : ArcInterval (T.v i) b) : LegInterval T i :=
    ⟨r.val, r.property.1, r.property.2.trans_eq (hlen i)⟩
  let side (i : Fin 3) := GeodesicSegment.toUnitSegment (T.side i)
  let leg (i : Fin 3) : UnitSegment (T.v i) b := by
    refine ⟨fun r => (side i).val (frontArc T i (legArc i r)),
      isometry_iff_dist_eq.mpr ?_, ?_, ?_⟩
    · intro r s
      rw [(side i).property.1.dist_eq]
      rfl
    · exact (side i).property.2.1
    · have h : legArc i (arcEnd (T.v i) b) = legEnd T i := Subtype.ext (hlen i)
      change (side i).val (frontArc T i (legArc i (arcEnd (T.v i) b))) = b
      rw [h]
      exact hcenter i
  have hleg (i : Fin 3) (r : ArcInterval (T.v i) b) :
      (leg i).val r = triangleSidePoint T ⟨i, frontArc T i (legArc i r)⟩ := rfl
  have hinter (i : Fin 3) :
      range (UnitSegment.normalize (leg i)).val ∩
        range (UnitSegment.normalize (leg (i + 1))).val = {b} := by
    ext z
    constructor
    · rintro ⟨⟨s, rfl⟩, t, ht⟩
      let r := arcParameter (T.v i) b s
      let q := arcParameter (T.v (i + 1)) b t
      change (leg (i + 1)).val q = (leg i).val r at ht
      rw [hleg, hleg, ← side_agree T hf i (legArc (i + 1) q)] at ht
      have harc : backArc T i (legArc (i + 1) q) = frontArc T i (legArc i r) :=
        (side i).property.1.injective ht
      have he : dist (T.v i) (T.v (i + 1)) - (q : ℝ) = (r : ℝ) :=
        congrArg Subtype.val harc
      have hrend : r = arcEnd (T.v i) b := by
        apply Subtype.ext
        change (r : ℝ) = dist (T.v i) b
        linarith only [he, tripodLegLength_add T i, hlen i, hlen (i + 1),
          r.property.2, q.property.2]
      apply Set.mem_singleton_iff.mpr
      change (leg i).val r = b
      exact (congrArg (leg i).val hrend).trans (leg i).property.2.2
    · intro hz
      obtain rfl := Set.mem_singleton_iff.mp hz
      exact ⟨⟨1, (UnitSegment.normalize (leg i)).val.target⟩,
        ⟨1, (UnitSegment.normalize (leg (i + 1))).val.target⟩⟩
  refine ⟨b, fun i => UnitSegment.normalize (leg i), ?_, ?_⟩
  · intro i j hij
    rcases cyclic_side_order hij with rfl | rfl
    · exact hinter i
    · rw [inter_comm]
      exact hinter j
  · intro i
    dsimp only
    refine ⟨by rw [hlen, hlen, tripodLegLength_add], ?_⟩
    have hnorm : UnitSegment.normalize (side i) = T.side i :=
      (UnitSegment.equivGeodesicSegment _ _).apply_symm_apply (T.side i)
    have hside := range_normalized_graph (side i) (fun r => r)
    have hfront := range_normalized_graph (leg i) (fun r => r)
    have hback := range_normalized_graph (leg (i + 1))
      (fun r => dist (T.v i) (T.v (i + 1)) - r)
    rw [← hnorm, hside, hfront, hback]
    have hback_leg (r : ArcInterval (T.v (i + 1)) b) :
        (side i).val (backArc T i (legArc (i + 1) r)) = (leg (i + 1)).val r :=
      side_agree T hf i (legArc (i + 1) r)
    ext z
    constructor
    · rintro ⟨r, rfl⟩
      by_cases hr : (r : ℝ) ≤ tripodLegLength T i
      · let q : ArcInterval (T.v i) b := ⟨r.val, r.property.1, hr.trans_eq (hlen i).symm⟩
        have he : frontArc T i (legArc i q) = r := Subtype.ext rfl
        exact Or.inl ⟨q, Prod.ext rfl (congrArg (side i).val he)⟩
      · let q : ArcInterval (T.v (i + 1)) b :=
          ⟨dist (T.v i) (T.v (i + 1)) - r.val, sub_nonneg.mpr r.property.2, by
            linarith only [le_of_not_ge hr, hlen (i + 1), tripodLegLength_add T i]⟩
        have he : backArc T i (legArc (i + 1) q) = r :=
          Subtype.ext (sub_sub_cancel _ _)
        exact Or.inr ⟨q, Prod.ext (sub_sub_cancel _ _)
          ((hback_leg q).symm.trans (congrArg (side i).val he))⟩
    · rintro (⟨r, rfl⟩ | ⟨r, rfl⟩)
      · exact ⟨frontArc T i (legArc i r), rfl⟩
      · exact ⟨backArc T i (legArc (i + 1) r), Prod.ext rfl (hback_leg r)⟩

/-- A geodesic metric space with zero four-point error is a real tree. -/
theorem isRealTree_of_fourPoint_zero (hG : Geodesic X) (hF : FourPoint X 0) :
    IsRealTree X := by
  have hp : ∀ o : X, ProductInequality o 0 := fun o => by
    simpa only [zero_div] using productInequality_of_fourPoint hF o
  have hf : UniformTripodFiberBound X 0 := by
    simpa only [mul_zero] using uniformTripodFiberBound_of_productInequality hG le_rfl hp
  exact ⟨hG, uniqueSegments_of_zeroFibers hG hf, fun T => isTripod_of_zeroFibers T (hf.2 T)⟩

end

end Geo05
