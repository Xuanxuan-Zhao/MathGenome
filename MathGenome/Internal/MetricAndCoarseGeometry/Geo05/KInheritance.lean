import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KSplitBound
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KSplitPlane
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KInheritance
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-! Inheritance of CAT(0) comparison under a subdivision of a chosen triangle. -/

set_option autoImplicit false

open unitInterval
open LinearAlgebraicGroups.Geometry (EuclideanPlane IsComparisonTriangle exists_comparisonTriangle)
open LinearAlgebraicGroups.Geometry.GeodesicSegment (reverse subpath)

namespace Geo05.KInheritance

open SplitBoundSpec (triangle firstTriangle secondTriangle)
open KSplitPlane (Outer point)
open private point_dist_sq from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KSplitPlane

universe u

variable {X : Type u} [MetricSpace X]

private abbrev affine (A B : EuclideanPlane) (t : I) : EuclideanPlane :=
  (1 - (t : ℝ)) • A + (t : ℝ) • B

private abbrev modelPoint (w : Fin 3 → EuclideanPlane) (i : Fin 3) (t : I) :=
  affine (w i) (w (i + 1)) t

private abbrev sidePoint (T : GeodesicTriangle X) (i : Fin 3) (t : I) :=
  (T.side i).val t

/-- An outer point of the small triangle in cyclic order (Z,P,X):
the left summand is on PX and the right summand is on XZ. -/
private abbrev OuterParameter := I ⊕ I

private def pCoeff : OuterParameter → ℝ
  | .inl t => 1 - (t : ℝ)
  | .inr _ => 0

private def xCoeff : OuterParameter → ℝ
  | .inl t => t
  | .inr t => 1 - (t : ℝ)

private def sideIndex : OuterParameter → Fin 3
  | .inl _ => 1
  | .inr _ => 2

private def fraction : OuterParameter → I
  | .inl t | .inr t => t

private abbrev outerPoint (T : GeodesicTriangle X) (q : OuterParameter) :=
  sidePoint T (sideIndex q) (fraction q)

private noncomputable abbrev outerModel (P A Z : EuclideanPlane) (q : OuterParameter) :=
  point P A Z (pCoeff q) (xCoeff q)

private theorem outer_coeff (q : OuterParameter) : Outer (pCoeff q) (xCoeff q) := by
  rw [KSplitPlane.outer_iff_edgeParameters]
  cases q with
  | inl t => exact ⟨t.property, Or.inl rfl⟩
  | inr t => exact ⟨⟨sub_nonneg.mpr t.2.2, sub_le_self _ t.2.1⟩, Or.inr rfl⟩

private theorem model_outer_eq (w : Fin 3 → EuclideanPlane) (q : OuterParameter) :
    modelPoint w (sideIndex q) (fraction q) = outerModel (w 1) (w 2) (w 0) q := by
  cases q with
  | inl t =>
    change affine (w 1) (w 2) t = point (w 1) (w 2) (w 0) (1 - (t : ℝ)) t
    rw [KSplitPlane.point_on_PX, AffineMap.lineMap_apply_module]
  | inr t =>
    change affine (w 2) (w 0) t = point (w 1) (w 2) (w 0) 0 (1 - (t : ℝ))
    rw [KSplitPlane.point_on_ZX, AffineMap.lineMap_apply_module]
    module

private theorem model_seam_eq (w : Fin 3 → EuclideanPlane) (r : I) :
    modelPoint w 0 r = point (w 1) (w 2) (w 0) r 0 := by
  rw [KSplitPlane.point_on_ZP, AffineMap.lineMap_apply_module]
  rfl

private theorem outer_le (T : GeodesicTriangle X) (h : UpperComparison 0 T)
    (w : Fin 3 → EuclideanPlane) (hw : IsComparisonTriangle T.v w)
    (q q' : OuterParameter) :
    dist (outerPoint T q) (outerPoint T q') ≤
      dist (outerModel (w 1) (w 2) (w 0) q) (outerModel (w 1) (w 2) (w 0) q') := by
  simpa only [model_outer_eq] using (KFlatBridge.upperComparison_zero_iff T).mp h
    w hw (sideIndex q) (sideIndex q') (fraction q) (fraction q')

private theorem seam_le (T : GeodesicTriangle X) (h : UpperComparison 0 T)
    (w : Fin 3 → EuclideanPlane) (hw : IsComparisonTriangle T.v w)
    (q : OuterParameter) (r : I) :
    dist (outerPoint T q) (sidePoint T 0 r) ≤
      dist (outerModel (w 1) (w 2) (w 0) q) (point (w 1) (w 2) (w 0) r 0) := by
  simpa only [model_outer_eq, model_seam_eq] using (KFlatBridge.upperComparison_zero_iff T).mp h
    w hw (sideIndex q) 0 (fraction q) r

private theorem collapsed_outer (P Z : EuclideanPlane) (q : OuterParameter) :
    outerModel P Z Z q = point P Z Z (pCoeff q) 0 := by
  simp [point]

/-- If the first subdivision side has length zero, its outer point agrees
with a point on the actual dividing segment by the first comparison. -/
private theorem collapsed_le (T₁ T₂ : GeodesicTriangle X)
    (h₁ : UpperComparison 0 T₁) (h₂ : UpperComparison 0 T₂)
    (w₁ w₂ : Fin 3 → EuclideanPlane)
    (hw₁ : IsComparisonTriangle T₁.v w₁) (hw₂ : IsComparisonTriangle T₂.v w₂)
    (hseam : ∀ r : I, sidePoint T₁ 0 r = sidePoint T₂ 0 r)
    (P B Z : EuclideanPlane)
    (h₀ : w₁ 2 = w₁ 0)
    (hB : dist (w₂ 1) (w₂ 2) = dist P B) (hBZ : dist (w₂ 2) (w₂ 0) = dist B Z)
    (hm : dist (w₂ 1) (w₂ 0) = dist P Z)
    (q q' : OuterParameter) :
    dist (outerPoint T₁ q) (outerPoint T₂ q') ≤
      dist (outerModel P Z Z q) (outerModel P B Z q') := by
  have hc := outer_coeff q
  let r : I := ⟨pCoeff q, hc.1, by linarith [hc.2.1, hc.2.2.1]⟩
  have hl := seam_le T₁ h₁ w₁ hw₁ q r
  rw [h₀, collapsed_outer, dist_self] at hl
  have he := dist_le_zero.mp hl
  rw [he, hseam, dist_comm (sidePoint T₂ 0 r), collapsed_outer,
    dist_comm (point P Z Z (pCoeff q) 0)]
  have hr := seam_le T₂ h₂ w₂ hw₂ q' r
  refine hr.trans ?_
  rw [show point P Z Z (pCoeff q) 0 = point P B Z (pCoeff q) 0 by simp [point]]
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  change dist (outerModel (w₂ 1) (w₂ 2) (w₂ 0) q')
      (point (w₂ 1) (w₂ 2) (w₂ 0) (pCoeff q) 0) ^ 2 ≤
    dist (outerModel P B Z q') (point P B Z (pCoeff q) 0) ^ 2
  rw [point_dist_sq, point_dist_sq, hB, hBZ, hm]

private theorem adjacent_outer_le (T₁ T₂ : GeodesicTriangle X)
    (h₁ : UpperComparison 0 T₁) (h₂ : UpperComparison 0 T₂)
    (w₁ w₂ : Fin 3 → EuclideanPlane)
    (hw₁ : IsComparisonTriangle T₁.v w₁) (hw₂ : IsComparisonTriangle T₂.v w₂)
    (hseam : ∀ r : I, sidePoint T₁ 0 r = sidePoint T₂ 0 r)
    (P A B Z : EuclideanPlane)
    (hA : dist (w₁ 1) (w₁ 2) = dist P A) (hAZ : dist (w₁ 2) (w₁ 0) = dist A Z)
    (hB : dist (w₂ 1) (w₂ 2) = dist P B) (hBZ : dist (w₂ 2) (w₂ 0) = dist B Z)
    (hm : dist (w₂ 1) (w₂ 0) = dist (w₁ 1) (w₁ 0))
    (hM : dist (w₁ 1) (w₁ 0) ≤ dist P Z)
    (hbal : dist B Z • (A - Z) + dist A Z • (B - Z) = 0)
    (q q' : OuterParameter) :
    dist (outerPoint T₁ q) (outerPoint T₂ q') ≤
      dist (outerModel P A Z q) (outerModel P B Z q') := by
  have hc := outer_coeff q
  have hc' := outer_coeff q'
  by_cases hAz : A = Z
  · subst A
    have h₀ : w₁ 2 = w₁ 0 := dist_eq_zero.mp (hAZ.trans (dist_self Z))
    rw [h₀] at hA
    exact collapsed_le T₁ T₂ h₁ h₂ w₁ w₂ hw₁ hw₂ hseam P B Z h₀ hB hBZ
      (hm.trans hA) q q'
  by_cases hBz : B = Z
  · subst B
    have h₀ : w₂ 2 = w₂ 0 := dist_eq_zero.mp (hBZ.trans (dist_self Z))
    rw [h₀] at hB
    rw [dist_comm (outerPoint T₁ q), dist_comm (outerModel P A Z q)]
    exact collapsed_le T₂ T₁ h₂ h₁ w₂ w₁ hw₂ hw₁ (fun r => (hseam r).symm)
      P A Z h₀ hA hAZ (hm.symm.trans hB) q' q
  obtain ⟨r, hr, h⟩ := KSplitPlane.oppositeSides P A B Z
    (w₁ 1) (w₁ 2) (w₁ 0) (w₂ 1) (w₂ 2) (w₂ 0)
    (dist A Z) (dist B Z) (dist (w₁ 1) (w₁ 0))
    (dist_pos.mpr hAz) (dist_pos.mpr hBz) rfl rfl hbal
    hA hAZ hB hBZ rfl hm hM _ _ _ _ hc hc'
  let t : I := ⟨r, hr⟩
  have h₁' := seam_le T₁ h₁ w₁ hw₁ q t
  have h₂' := seam_le T₂ h₂ w₂ hw₂ q' t
  rw [dist_comm (outerPoint T₂ q'), dist_comm (outerModel (w₂ 1) (w₂ 2) (w₂ 0) q')] at h₂'
  calc
    _ ≤ dist (outerPoint T₁ q) (sidePoint T₁ 0 t) +
        dist (sidePoint T₂ 0 t) (outerPoint T₂ q') := by
          rw [← hseam]
          exact dist_triangle _ _ _
    _ ≤ _ := (add_le_add h₁' h₂').trans h

private theorem affine_convexComb (A B : EuclideanPlane) (s t r : I) :
    affine (affine A B s) (affine A B t) r = affine A B (Set.Icc.convexComb s t r) := by
  dsimp only [affine]
  rw [Set.Icc.coe_convexComb]
  module

private theorem affine_reverse (A B : EuclideanPlane) (t : I) :
    affine B A (σ t) = affine A B t := by
  dsimp only [affine]
  rw [coe_symm_eq]
  module

private theorem cast_segment_left {a a' b : X} (h : a = a')
    (g : GeodesicSegment a b) (t : I) :
    (show GeodesicSegment a' b by simpa only [h] using g).val t = g.val t := by
  subst a'
  rfl

private theorem first_subpath {x y p : X} (xy : GeodesicSegment x y)
    (s : I) (px : GeodesicSegment p x) (pz : GeodesicSegment p (xy.val s)) (t : I) :
    outerPoint (firstTriangle xy s px pz) (.inr t) = xy.val (Set.Icc.convexComb 0 s t) :=
  cast_segment_left xy.val.source (subpath xy 0 s) t

private theorem second_subpath {x y p : X} (xy : GeodesicSegment x y)
    (s : I) (yp : GeodesicSegment y p) (pz : GeodesicSegment p (xy.val s)) (t : I) :
    outerPoint (secondTriangle xy s yp pz) (.inr t) = xy.val (Set.Icc.convexComb 1 s t) :=
  cast_segment_left xy.val.target (subpath xy 1 s) t

/-- Every point on an original side retains its label and position on an outer
side of one of the small triangles, both in the metric space and in the plane. -/
private theorem full_outer {x y p : X}
    (xy : GeodesicSegment x y) (yp : GeodesicSegment y p) (px : GeodesicSegment p x)
    (s : I) (pz : GeodesicSegment p (xy.val s))
    (w : Fin 3 → EuclideanPlane) (i : Fin 3) (t : I) :
    let Z := affine (w 0) (w 1) s
    (∃ q : OuterParameter,
      sidePoint (triangle xy yp px) i t = outerPoint (firstTriangle xy s px pz) q ∧
      modelPoint w i t = outerModel (w 2) (w 0) Z q) ∨
    (∃ q : OuterParameter,
      sidePoint (triangle xy yp px) i t = outerPoint (secondTriangle xy s yp pz) q ∧
      modelPoint w i t = outerModel (w 2) (w 1) Z q) := by
  dsimp only
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j))) i
  · rcases le_total t s with ht | ht
    · obtain ⟨r, hr⟩ : ∃ r : I, t = Set.Icc.convexComb 0 s r :=
        ⟨_, Set.Icc.eq_convexComb t.2.1 ht⟩
      refine Or.inl ⟨.inr r, ?_, ?_⟩
      · change xy.val t = _
        rw [first_subpath, hr]
      · change affine (w 0) (w 1) t =
          point (w 2) (w 0) (affine (w 0) (w 1) s) 0 (1 - (r : ℝ))
        rw [KSplitPlane.point_on_ZX, AffineMap.lineMap_apply_module, ← coe_symm_eq r]
        change affine (w 0) (w 1) t = affine (affine (w 0) (w 1) s) (w 0) (σ r)
        rw [affine_reverse (w 0) (affine (w 0) (w 1) s) r, hr]
        simpa only [show affine (w 0) (w 1) 0 = w 0 by simp [affine]]
          using (affine_convexComb (w 0) (w 1) 0 s r).symm
    · obtain ⟨r, hr⟩ : ∃ r : I, t = Set.Icc.convexComb s 1 r :=
        ⟨_, Set.Icc.eq_convexComb ht t.2.2⟩
      have ht' : t = Set.Icc.convexComb 1 s (σ r) := by
        rw [Set.Icc.convexComb_symm]
        exact hr
      refine Or.inr ⟨.inr (σ r), ?_, ?_⟩
      · change xy.val t = _
        rw [second_subpath, ← ht']
      · change affine (w 0) (w 1) t =
          point (w 2) (w 1) (affine (w 0) (w 1) s) 0 (1 - (σ r : ℝ))
        rw [KSplitPlane.point_on_ZX, AffineMap.lineMap_apply_module, ← coe_symm_eq (σ r)]
        change affine (w 0) (w 1) t = affine (affine (w 0) (w 1) s) (w 1) (σ (σ r))
        rw [affine_reverse (w 1) (affine (w 0) (w 1) s) (σ r), ht']
        simpa only [show affine (w 0) (w 1) 1 = w 1 by simp [affine]]
          using (affine_convexComb (w 0) (w 1) 1 s (σ r)).symm
  · refine Or.inr ⟨.inl (σ t), ?_, ?_⟩
    · change yp.val t = (reverse yp).val (σ t)
      rw [SegmentLaws.reverse_apply, symm_symm]
    · change affine (w 1) (w 2) t =
        point (w 2) (w 1) (affine (w 0) (w 1) s) (1 - (σ t : ℝ)) (σ t)
      rw [KSplitPlane.point_on_PX, AffineMap.lineMap_apply_module]
      exact (affine_reverse (w 1) (w 2) t).symm
  · refine Or.inl ⟨.inl t, rfl, ?_⟩
    change affine (w 2) (w 0) t = point (w 2) (w 0) (affine (w 0) (w 1) s) (1 - (t : ℝ)) t
    rw [KSplitPlane.point_on_PX, AffineMap.lineMap_apply_module]

/-- Inherit flat upper comparison for the chosen original sides from comparison
in the two triangles with inherited outer sides and the same dividing segment. -/
theorem upperComparison_of_split {x y p : X}
    (xy : GeodesicSegment x y) (yp : GeodesicSegment y p) (px : GeodesicSegment p x)
    (s : I) (pz : GeodesicSegment p (xy.val s))
    (hx : UpperComparison 0 (firstTriangle xy s px pz))
    (hy : UpperComparison 0 (secondTriangle xy s yp pz)) :
    UpperComparison 0 (triangle xy yp px) := by
  apply (KFlatBridge.upperComparison_zero_iff _).mpr
  intro w hw i j t t'
  let T₁ := firstTriangle xy s px pz
  let T₂ := secondTriangle xy s yp pz
  obtain ⟨w₁, hw₁⟩ := exists_comparisonTriangle T₁.v
  obtain ⟨w₂, hw₂⟩ := exists_comparisonTriangle T₂.v
  let Z := affine (w 0) (w 1) s
  have hZ₀ : dist (w 0) Z = (s : ℝ) * dist x y := by
    change dist (w 0) ((1 - (s : ℝ)) • w 0 + (s : ℝ) • w 1) = _
    rw [← AffineMap.lineMap_apply_module, dist_left_lineMap,
      Real.norm_eq_abs, abs_of_nonneg s.2.1, hw 0 1]
    rfl
  have hZ₁ : dist (w 1) Z = (1 - (s : ℝ)) * dist x y := by
    change dist (w 1) ((1 - (s : ℝ)) • w 0 + (s : ℝ) • w 1) = _
    rw [← AffineMap.lineMap_apply_module, dist_right_lineMap,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr s.2.2), hw 0 1]
    rfl
  have hbal : dist (w 1) Z • (w 0 - Z) + dist (w 0) Z • (w 1 - Z) = 0 := by
    rw [hZ₀, hZ₁]
    dsimp only [Z, affine]
    module
  have hA : dist (w₁ 1) (w₁ 2) = dist (w 2) (w 0) := by
    rw [hw₁ 1 2, hw 2 0]
    rfl
  have hB : dist (w₂ 1) (w₂ 2) = dist (w 2) (w 1) := by
    rw [hw₂ 1 2, hw 2 1]
    rfl
  have hAZ : dist (w₁ 2) (w₁ 0) = dist (w 0) Z := by
    rw [hw₁ 2 0, hZ₀]
    exact SegmentLaws.dist_source xy s
  have hBZ : dist (w₂ 2) (w₂ 0) = dist (w 1) Z := by
    rw [hw₂ 2 0, hZ₁]
    change dist y (xy.val s) = _
    rw [dist_comm y]
    exact SegmentLaws.dist_target xy s
  have hm : dist (w₂ 1) (w₂ 0) = dist (w₁ 1) (w₁ 0) := by
    rw [hw₂ 1 0, hw₁ 1 0]
    rfl
  have hM : dist (w₁ 1) (w₁ 0) ≤ dist (w 2) Z := by
    rw [hw₁ 1 0]
    exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp
      (KSplitBound.diagonal_sq_le xy yp px s pz hx hy w hw)
  have hXX (q q' : OuterParameter) :
      dist (outerPoint T₁ q) (outerPoint T₁ q') ≤
        dist (outerModel (w 2) (w 0) Z q) (outerModel (w 2) (w 0) Z q') :=
    (outer_le T₁ hx w₁ hw₁ q q').trans
      (KSplitPlane.sameSide (w 2) (w 0) Z (w₁ 1) (w₁ 2) (w₁ 0)
        hA hAZ hM _ _ _ _ (outer_coeff q) (outer_coeff q'))
  have hYY (q q' : OuterParameter) :
      dist (outerPoint T₂ q) (outerPoint T₂ q') ≤
        dist (outerModel (w 2) (w 1) Z q) (outerModel (w 2) (w 1) Z q') :=
    (outer_le T₂ hy w₂ hw₂ q q').trans
      (KSplitPlane.sameSide (w 2) (w 1) Z (w₂ 1) (w₂ 2) (w₂ 0)
        hB hBZ (hm.le.trans hM) _ _ _ _ (outer_coeff q) (outer_coeff q'))
  have hXY := adjacent_outer_le T₁ T₂ hx hy w₁ w₂ hw₁ hw₂ (fun _ => rfl)
    (w 2) (w 0) (w 1) Z hA hAZ hB hBZ hm hM hbal
  change dist (sidePoint (triangle xy yp px) i t) (sidePoint (triangle xy yp px) j t') ≤
    dist (modelPoint w i t) (modelPoint w j t')
  rcases full_outer xy yp px s pz w i t with ⟨q, hq, hqM⟩ | ⟨q, hq, hqM⟩ <;>
    rcases full_outer xy yp px s pz w j t' with ⟨q', hq', hq'M⟩ | ⟨q', hq', hq'M⟩ <;>
    rw [hq, hq', hqM, hq'M]
  · exact hXX q q'
  · exact hXY q q'
  · simpa only [dist_comm] using hXY q' q
  · exact hYY q q'

end Geo05.KInheritance
