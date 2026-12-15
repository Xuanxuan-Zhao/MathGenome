import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KGlueJoins
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KGlueSegments
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KInheritance
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KGluing

/-! Reshetnyak gluing using triangle inheritance. -/

set_option autoImplicit false

open Metric Set unitInterval
open Geo05.SplitBoundSpec (triangle firstTriangle secondTriangle)
open LinearAlgebraicGroups.Geometry.GeodesicSegment (reverse subpath)

namespace Geo05.KGluing

private theorem comparison_of_cat {M : Type*} [MetricSpace M] (h : CAT 0 M)
    (T : GeodesicTriangle M) : UpperComparison 0 T :=
  h.2 T (by simp [Specs.Geo05.KModels.DValue])

/-- Pull back each chosen side along the isometry of its piece. -/
private theorem comparison_of_isometric_piece {M Z : Type*} [MetricSpace M] [MetricSpace Z]
    {f : Z → M} (hf : Isometry f) (hcat : CAT 0 Z)
    (hc : GeodesicConvex (range f)) (T : GeodesicTriangle M)
    (hv : ∀ i, T.v i ∈ range f) : UpperComparison 0 T := by
  classical
  choose v hv using hv
  have hs (i : Fin 3) (t : I) : ∃ z, f z = (T.side i).val t :=
    hc (show T.v i ∈ range f from ⟨v i, hv i⟩)
      (show T.v (i + 1) ∈ range f from ⟨v (i + 1), hv (i + 1)⟩) (T.side i) t
  choose g hg using hs
  let p (i : Fin 3) : Path (v i) (v (i + 1)) :=
    { toFun := g i
      continuous_toFun := hf.isEmbedding.continuous_iff.mpr (by
        have he : f ∘ g i = (T.side i).val := funext (hg i)
        rw [he]
        exact (T.side i).val.continuous)
      source' := hf.injective ((hg i 0).trans ((T.side i).val.source.trans (hv i).symm))
      target' := hf.injective ((hg i 1).trans ((T.side i).val.target.trans (hv (i + 1)).symm)) }
  let U : GeodesicTriangle Z := ⟨v, fun i => ⟨p i, fun s t => by
    change dist (g i s) (g i t) = dist s t * dist (v i) (v (i + 1))
    rw [← hf.dist_eq (g i s) (g i t), ← hf.dist_eq (v i) (v (i + 1)), hg, hg, hv, hv]
    exact (T.side i).property s t⟩⟩
  apply (upperComparison_iff_cyclic 0 T).mpr
  intro i s t
  have h := (upperComparison_iff_cyclic 0 U).mp (comparison_of_cat hcat U) i s t
  rw [modelSideDistance_next] at h ⊢
  change dist (g i s) (g (i + 1) t) ≤ _ at h
  rw [← hg i s, ← hg (i + 1) t, hf.dist_eq]
  simpa only [show U.v = v from rfl, ← hv, hf.dist_eq] using h

/-- Move the final side to the front, preserving all side orientations. -/
private theorem comparison_rotate {M : Type*} [MetricSpace M] {a b c : M}
    {ab : GeodesicSegment a b} {bc : GeodesicSegment b c} {ca : GeodesicSegment c a}
    (h : UpperComparison 0 (triangle ab bc ca)) :
    UpperComparison 0 (triangle ca ab bc) := by
  apply (upperComparison_iff_cyclic 0 _).mpr
  intro i s t
  fin_cases i
  · have h' := (upperComparison_iff_cyclic 0 _).mp h 2 s t
    rw [modelSideDistance_next] at h' ⊢
    exact h'
  · have h' := (upperComparison_iff_cyclic 0 _).mp h 0 s t
    rw [modelSideDistance_next] at h' ⊢
    exact h'
  · have h' := (upperComparison_iff_cyclic 0 _).mp h 1 s t
    rw [modelSideDistance_next] at h' ⊢
    exact h'

private theorem comparison_mixed {M : Type*} [MetricSpace M] {L R : Set M}
    (hgeo : Geodesic M)
    (left : ∀ T : GeodesicTriangle M, (∀ i, T.v i ∈ L) → UpperComparison 0 T)
    (right : ∀ T : GeodesicTriangle M, (∀ i, T.v i ∈ R) → UpperComparison 0 T)
    {a b c : M} (ab : GeodesicSegment a b) (bc : GeodesicSegment b c)
    (ca : GeodesicSegment c a) (ha : a ∈ L) (hb : b ∈ R) (hc : c ∈ R)
    (hcross : ∀ {x y : M} (p : GeodesicSegment x y),
      (x ∈ L ∧ y ∈ R ∨ x ∈ R ∧ y ∈ L) → ∃ t : I, p.val t ∈ L ∩ R) :
    UpperComparison 0 (triangle ab bc ca) := by
  -- Use the oriented side from b to a that appears in the second triangle
  -- of the outer cut. The seam times may be endpoints of either side.
  obtain ⟨s, hs⟩ := hcross (reverse ab) (Or.inr ⟨hb, ha⟩)
  obtain ⟨t, ht⟩ := hcross ca (Or.inr ⟨hc, ha⟩)
  have hex := SegmentLaws.geodesic_iff_normalized.mp hgeo
  obtain ⟨br⟩ := hex b (ca.val t)
  obtain ⟨rq⟩ := hex (ca.val t) ((reverse ab).val s)
  let ar : GeodesicSegment a (ca.val t) := by simpa only [Path.target] using subpath ca 1 t
  -- Split the triangle with vertices b, a and the seam point on ca.
  have hbar := KInheritance.upperComparison_of_split (reverse ab) ar (reverse br) s rq
    (right (firstTriangle (reverse ab) s (reverse br) rq) (by
      intro i
      fin_cases i
      · exact hs.2
      · exact ht.2
      · exact hb))
    (left (secondTriangle (reverse ab) s ar rq) (by
      intro i
      fin_cases i
      · exact hs.1
      · exact ht.1
      · exact ha))
  -- Split the original triangle along br and restore the original cyclic order.
  apply comparison_rotate
  apply comparison_rotate
  apply KInheritance.upperComparison_of_split ca ab bc t br
  · apply right
    intro i
    fin_cases i
    · exact ht.2
    · exact hb
    · exact hc
  · exact comparison_rotate hbar

private theorem comparison_of_cover {M : Type*} [MetricSpace M] {L R : Set M}
    (hgeo : Geodesic M) (cover : ∀ x : M, x ∈ L ∨ x ∈ R)
    (left : ∀ T : GeodesicTriangle M, (∀ i, T.v i ∈ L) → UpperComparison 0 T)
    (right : ∀ T : GeodesicTriangle M, (∀ i, T.v i ∈ R) → UpperComparison 0 T)
    (hcross : ∀ {x y : M} (p : GeodesicSegment x y),
      (x ∈ L ∧ y ∈ R ∨ x ∈ R ∧ y ∈ L) → ∃ t : I, p.val t ∈ L ∩ R)
    (T : GeodesicTriangle M) : UpperComparison 0 T := by
  let ab : GeodesicSegment (T.v 0) (T.v 1) := T.side 0
  let bc : GeodesicSegment (T.v 1) (T.v 2) := T.side 1
  let ca : GeodesicSegment (T.v 2) (T.v 0) := T.side 2
  have cross' {x y : M} (p : GeodesicSegment x y)
      (h : x ∈ R ∧ y ∈ L ∨ x ∈ L ∧ y ∈ R) : ∃ t : I, p.val t ∈ R ∩ L := by
    obtain ⟨t, ht⟩ := hcross p (h.elim Or.inr Or.inl)
    exact ⟨t, ht.2, ht.1⟩
  have h : UpperComparison 0 (triangle ab bc ca) := by
    rcases cover (T.v 0) with ha | ha <;> rcases cover (T.v 1) with hb | hb <;>
      rcases cover (T.v 2) with hc | hc
    · exact left _ (by intro i; fin_cases i <;> assumption)
    · exact comparison_rotate (comparison_rotate
        (comparison_mixed hgeo right left ca ab bc hc ha hb cross'))
    · exact comparison_rotate (comparison_mixed hgeo right left bc ca ab hb hc ha cross')
    · exact comparison_mixed hgeo left right ab bc ca ha hb hc hcross
    · exact comparison_mixed hgeo right left ab bc ca ha hb hc cross'
    · exact comparison_rotate (comparison_mixed hgeo left right bc ca ab hb hc ha hcross)
    · exact comparison_rotate (comparison_rotate
        (comparison_mixed hgeo left right ca ab bc hc ha hb hcross))
    · exact right _ (by intro i; fin_cases i <;> assumption)
  apply (upperComparison_iff_cyclic 0 T).mpr
  intro i s t
  have h' := (upperComparison_iff_cyclic 0 _).mp h i s t
  fin_cases i <;> exact h'

/-- The quotient metric of a gluing of CAT(0) spaces along a nonempty complete
convex seam satisfies CAT(0) comparison for every choice of triangle sides. -/
theorem cat : GluingSpec.cat := by
  intro A X Y _ _ _ _ _ hX hY i j hi hj hci hcj
  have hgeo := KGlueJoins.geodesic hX hY hi hj hci hcj
  refine ⟨fun x y _ => SegmentLaws.geodesic_iff_normalized.mp hgeo x y, fun T _ => ?_⟩
  refine comparison_of_cover hgeo ?_
    (comparison_of_isometric_piece (Geo05.toGlueL_isometry hi hj) hX
      (KGlueSegments.left_convex hi hj hcj))
    (comparison_of_isometric_piece (Geo05.toGlueR_isometry hi hj) hY
      (KGlueSegments.right_convex hi hj hci)) ?_ T
  · intro x
    change x ∈ range (toGlueL hi hj) ∪ range (toGlueR hi hj)
    rw [range_toGlueL_union_toGlueR]
    trivial
  · intro x y p h
    obtain ⟨a, b, hab, hs⟩ := KGlueSegments.seam_times hi hj hci hcj p h
    refine ⟨a, ?_⟩
    rw [range_toGlueL_inter_toGlueR]
    change a ∈ p.val ⁻¹' range (toGlueL hi hj ∘ i)
    rw [hs]
    exact ⟨le_rfl, hab⟩

/-- Reshetnyak gluing in the subspace presentation, with the induced path metric. -/
theorem cat_lengthSpace_subspaces : GluingSpec.cat_lengthSpace_subspaces := by
  intro X Y _ _ S T _ _ _ hX hY hS hT e
  dsimp only
  let hi : Isometry ((↑) : S → X) := isometry_subtype_coe
  let hj : Isometry (fun a : S => (e a : Y)) := isometry_subtype_coe.comp e.isometry
  have hleft : range ((↑) : S → X) = S := Subtype.range_coe
  have hright : range (fun a : S => (e a : Y)) = T := by
    change range (((↑) : T → Y) ∘ e) = T
    rw [e.surjective.range_comp, Subtype.range_coe]
  have hci : GeodesicConvex (range ((↑) : S → X)) := hleft.symm ▸ hS
  have hcj : GeodesicConvex (range (fun a : S => (e a : Y))) := hright.symm ▸ hT
  exact ⟨cat hX hY hi hj hci hcj, KGlueJoins.lengthSpace hX hY hi hj hci hcj⟩

end Geo05.KGluing
