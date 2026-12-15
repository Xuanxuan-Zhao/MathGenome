import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KTriangles
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KAngles
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KRound
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KHyperbolic
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KDirectionPairs
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Batteries.Tactic.OpenPrivate

noncomputable section

open unitInterval Set
open scoped RealInnerProductSpace ENNReal
open InnerProductGeometry (angle angle_nonneg angle_le_pi)
open LinearAlgebraicGroups.Geometry.GeodesicSegment (mapIsometry)

namespace Geo05.KTriangles

open KPlanes KModels
open Spec (HasLengths ComparisonTriangles SideDistances)

universe u

private theorem admissible_of_dist {X : Type*} [MetricSpace X] (κ : ℝ) (p x y : X)
    (h : ENNReal.ofReal (dist p x + dist p y + dist x y) < 2 * D κ) :
    AdmissibleLengths κ (dist p x) (dist p y) (dist x y) :=
  (admissibleLengths_iff ..).2 ⟨dist_nonneg, dist_nonneg, dist_nonneg,
    dist_triangle_right p x y, dist_triangle p x y, dist_triangle_left x y p, h⟩

private theorem indexed_dist {X : Type*} [MetricSpace X] {v : Fin 3 → X} {a b c : ℝ}
    (h : HasLengths v a b c) {i j : Fin 3}
    (ha : ENNReal.ofReal a < D κ) (hb : ENNReal.ofReal b < D κ)
    (hc : ENNReal.ofReal c < D κ) :
    ENNReal.ofReal (dist (v i) (v j)) < D κ := by
  rcases h with ⟨h₁,h₂,h₃⟩
  have h0 := (ENNReal.ofReal_le_ofReal (dist_nonneg (x := v 0) (y := v 1))).trans_lt
    (h₁ ▸ ha)
  have h₁a : ENNReal.ofReal (dist (v 0) (v 1)) < D κ := by rwa [h₁]
  have h₂b : ENNReal.ofReal (dist (v 0) (v 2)) < D κ := by rwa [h₂]
  have h₃c : ENNReal.ofReal (dist (v 1) (v 2)) < D κ := by rwa [h₃]
  fin_cases i <;> fin_cases j
  · simpa only [dist_self] using h0
  · exact h₁a
  · exact h₂b
  · exact (dist_comm (v 0) (v 1)) ▸ h₁a
  · simpa only [dist_self] using h0
  · exact h₃c
  · exact (dist_comm (v 0) (v 2)) ▸ h₂b
  · exact (dist_comm (v 1) (v 2)) ▸ h₃c
  · simpa only [dist_self] using h0

private theorem mapped_segment {Y : Type*} [MetricSpace Y] (e : Y ≃ᵢ Y)
    {p x p' x' : Y} (hp : e p = p') (hx : e x = x') (g : GeodesicSegment p x) :
    ∃ q : GeodesicSegment p' x', ∀ t : I, q.val t = e (g.val t) := by
  subst p'
  subst x'
  exact ⟨mapIsometry e.isometry g, fun _ => rfl⟩

private theorem triangle_geometry {Y : Type} [MetricSpace Y] {κ : ℝ}
    (segment : ∀ x y : Y, ENNReal.ofReal (dist x y) < D κ →
      ∃ p : GeodesicSegment x y, ∀ q : GeodesicSegment x y, q = p)
    (vertices : ∀ {X : Type u} [MetricSpace X] (v : Fin 3 → X),
      AdmissibleLengths κ (dist (v 0) (v 1)) (dist (v 0) (v 2)) (dist (v 1) (v 2)) →
      ∃ w : Fin 3 → Y, HasLengths w (dist (v 0) (v 1)) (dist (v 0) (v 2)) (dist (v 1) (v 2)))
    (congruent : ∀ (v w : Fin 3 → Y) (a b c : ℝ),
      AdmissibleLengths κ a b c → HasLengths v a b c → HasLengths w a b c →
      ∃ e : Y ≃ᵢ Y, ∀ i, e (v i) = w i) :
    ComparisonTriangles.{u, 0} κ Y := by
  refine ⟨segment, ?_, ?_⟩
  · intro X _ v hv
    have H := admissible_of_dist κ (v 0) (v 1) (v 2) hv
    obtain ⟨ha, hb, hc⟩ := KAngles.sidesLtD H
    obtain ⟨w, hw⟩ := vertices v H
    exact ⟨⟨w, fun i => Classical.choose (segment _ _ (indexed_dist hw ha hb hc))⟩, hw⟩
  · intro T T' a b c H h h'
    obtain ⟨ha, hb, hc⟩ := KAngles.sidesLtD H
    obtain ⟨e, he⟩ := congruent T.v T'.v a b c H h h'
    refine ⟨e, he, fun i t => ?_⟩
    obtain ⟨g, hg⟩ := segment _ _ (indexed_dist h' ha hb hc (i := i) (j := i + 1))
    obtain ⟨q, hq⟩ := mapped_segment e (he i) (he (i + 1)) (T.side i)
    rw [← hq, hg q, hg (T'.side i)]

private theorem zero_leg_distance {Y : Type*} [MetricSpace Y] {p x y : Y}
    (g : GeodesicSegment p x) (h : GeodesicSegment p y) (s t : I)
    (hz : dist p x = 0 ∨ dist p y = 0) :
    dist (g.val s) (h.val t) =
      sidePointDistance κ (dist p x) (dist p y) (dist x y) s t := by
  rcases hz with ha | hb
  · have he := dist_eq_zero.mp ha
    subst x
    rw [(SegmentLaws.constant_segments p).2 g s, SegmentLaws.dist_source]
    simp [sidePointDistance, Specs.Geo05.KModels.sidePointDistanceValue]
  · have he := dist_eq_zero.mp hb
    subst y
    rw [(SegmentLaws.constant_segments p).2 h t, dist_comm, SegmentLaws.dist_source]
    by_cases ha : dist p x = 0
    · simp [sidePointDistance, Specs.Geo05.KModels.sidePointDistanceValue, ha]
    · simp [sidePointDistance, Specs.Geo05.KModels.sidePointDistanceValue, ha]

private def flatSegment (p x : Flat) : GeodesicSegment p x := by
  refine ⟨{ toFun := fun t => AffineMap.lineMap p x (t : ℝ)
            continuous_toFun := AffineMap.lineMap_continuous.comp continuous_subtype_val
            source' := AffineMap.lineMap_apply_zero _ _
            target' := AffineMap.lineMap_apply_one _ _ }, ?_⟩
  intro s t
  exact dist_lineMap_lineMap p x (s : ℝ) (t : ℝ)

private theorem flat_eval {p x : Flat} (g : GeodesicSegment p x) (t : I) :
    g.val t = AffineMap.lineMap p x (t : ℝ) := by
  obtain ⟨s, hs, heq⟩ := (dist_add_dist_eq_iff (a := p) (b := g.val t) (c := x)).mp (by
    rw [SegmentLaws.dist_source, SegmentLaws.dist_target]
    ring)
  have ht : s * dist p x = (t : ℝ) * dist p x := by
    rw [← SegmentLaws.dist_source g t, ← heq, dist_left_lineMap, Real.norm_eq_abs,
      abs_of_nonneg hs.1]
  rcases mul_eq_mul_right_iff.mp ht with he | he
  · rw [← heq, he]
  · have := dist_eq_zero.mp he
    subst x
    rw [← heq, AffineMap.lineMap_same]
    rfl

private theorem flat_comparison : ComparisonTriangles.{u, 0} 0 Flat := by
  apply triangle_geometry
  · intro x y _
    refine ⟨flatSegment x y, fun q => ?_⟩
    apply Subtype.ext
    apply Path.ext
    funext t
    exact flat_eval q t
  · intro X _ v _
    obtain ⟨w, hw⟩ := LinearAlgebraicGroups.Geometry.exists_comparisonTriangle v
    exact ⟨w, hw 0 1, hw 0 2, hw 1 2⟩
  · intro v w a b c _ hv hw
    apply LinearAlgebraicGroups.Geometry.comparisonTriangle_congruent (v := w)
    · rcases hv with ⟨h₁,h₂,h₃⟩
      rcases hw with ⟨h₁',h₂',h₃'⟩
      intro i j
      fin_cases i <;> fin_cases j
      all_goals first
        | exact h₁.trans h₁'.symm
        | exact h₂.trans h₂'.symm
        | exact h₃.trans h₃'.symm
        | exact (dist_comm (v 1) (v 0)).trans ((h₁.trans h₁'.symm).trans (dist_comm (w 0) (w 1)))
        | exact (dist_comm (v 2) (v 0)).trans ((h₂.trans h₂'.symm).trans (dist_comm (w 0) (w 2)))
        | exact (dist_comm (v 2) (v 1)).trans ((h₃.trans h₃'.symm).trans (dist_comm (w 1) (w 2)))
        | simp only [dist_self]
    · intro i j
      rfl

private theorem flat_angle (p x y : Flat)
    (h : AngleDefined 0 (dist p x) (dist p y) (dist x y)) :
    angle (x - p) (y - p) = comparisonAngle 0 (dist p x) (dist p y) (dist x y) := by
  change Real.arccos _ = Real.arccos _
  congr 1
  change ⟪x - p, y - p⟫ / (‖x - p‖ * ‖y - p‖) =
    Specs.Geo05.KModels.angleCosineValue 0 (dist p x) (dist p y) (dist x y)
  rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
    sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]
  simp only [Specs.Geo05.KModels.angleCosineValue, eq_self, ite_true]
  rw [dist_comm x p, dist_comm y p]
  field_simp [h.2.1.ne', h.2.2.ne']

private theorem flat_sides : SideDistances 0 Flat := by
  refine ⟨fun g s t => g.property s t, ?_⟩
  intro p x y g h s t H
  by_cases ha : dist p x = 0
  · exact zero_leg_distance g h s t (Or.inl ha)
  by_cases hb : dist p y = 0
  · exact zero_leg_distance g h s t (Or.inr hb)
  rw [flat_eval, flat_eval]
  simp only [Specs.Geo05.KModels.sidePointDistanceValue, ha, hb, ite_false, eq_self, ite_true]
  have Hsq :
      dist (AffineMap.lineMap p x (s : ℝ)) (AffineMap.lineMap p y (t : ℝ)) ^ 2 =
      ((s : ℝ)^2 - s*t) * dist p x ^ 2 + ((t : ℝ)^2 - s*t) * dist p y ^ 2 +
        (s*t : ℝ) * dist x y ^ 2 := by
    rw [dist_eq_norm, AffineMap.lineMap_apply, AffineMap.lineMap_apply]
    change ‖((s : ℝ) • (x - p) + p) - ((t : ℝ) • (y - p) + p)‖ ^ 2 = _
    rw [add_sub_add_right_eq_sub, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm,
      dist_comm x p, dist_comm y p]
    ring
  rw [← Hsq, Real.sqrt_sq dist_nonneg]

/-- Polar coordinates on either curved comparison plane, with radii measured
in the model metric. -/
private structure PolarPlane (κ : ℝ) (Y : Type) [MetricSpace Y] where
  pole : Y
  polar : ℝ → Direction → Y
  move : ∀ p, ∃ e : Y ≃ᵢ Y, e p = pole
  rotate : ∀ A : Flat ≃ₗᵢ[ℝ] Flat, ∃ e : Y ≃ᵢ Y, e pole = pole ∧
    ∀ (a : ℝ) (u v : Direction), A u.val = v.val → e (polar a u) = polar a v
  coordinates : ∀ x, ENNReal.ofReal (dist pole x) < D κ →
    ∃ u, x = polar (dist pole x) u
  zero : ∀ u, polar 0 u = pole
  radius : ∀ (a : ℝ) (u : Direction), 0 ≤ a → ENNReal.ofReal a < D κ →
    dist pole (polar a u) = a
  radial : ∀ (a : ℝ) (u : Direction), 0 ≤ a → ENNReal.ofReal a < D κ →
    ∃ g : GeodesicSegment pole (polar a u),
      (∀ t : I, g.val t = polar ((t : ℝ) * a) u) ∧
      ∀ q : GeodesicSegment pole (polar a u), q = g
  cosine : ∀ (a b : ℝ) (u v : Direction),
    dist (polar a u) (polar b v) = oppositeLength κ a b (angle u.val v.val)

private theorem PolarPlane.shortSegment {κ Y} [MetricSpace Y] (P : PolarPlane κ Y)
    (p x : Y) (H : ENNReal.ofReal (dist p x) < D κ) :
    ∃ g : GeodesicSegment p x, ∀ q : GeodesicSegment p x, q = g := by
  obtain ⟨e, he⟩ := P.move p
  have Hd : dist P.pole (e x) = dist p x := he ▸ e.dist_eq p x
  obtain ⟨u, hu⟩ := P.coordinates (e x) (Hd ▸ H)
  rw [Hd] at hu
  obtain ⟨g, _, hg⟩ := P.radial _ u dist_nonneg H
  obtain ⟨f, hf⟩ := mapped_segment e.symm (by rw [← he, e.symm_apply_apply])
    (by rw [← hu, e.symm_apply_apply]) g
  refine ⟨f, fun q => ?_⟩
  obtain ⟨q', hq'⟩ := mapped_segment e he hu q
  apply Subtype.ext
  ext t
  apply e.injective
  rw [hf, e.apply_symm_apply, ← hq', hg q']

private theorem PolarPlane.hinge_angle {κ Y} [MetricSpace Y] (P : PolarPlane κ Y)
    {a b c : ℝ} {u v : Direction} (H : AngleDefined κ a b c)
    (hc : dist (P.polar a u) (P.polar b v) = c) :
    angle u.val v.val = comparisonAngle κ a b c := by
  obtain ⟨haD, hbD, _⟩ := KAngles.sidesLtD H.1
  apply (KAngles.oppositeLengthStrictMono H.2.1 H.2.2 haD hbD).injOn
    ⟨angle_nonneg _ _, angle_le_pi _ _⟩ (KAngles.comparisonAngleMem H)
  rw [KAngles.oppositeLengthComparisonAngle H, ← P.cosine, hc]

private theorem PolarPlane.vertices {κ Y} [MetricSpace Y] (P : PolarPlane κ Y)
    {a b c : ℝ} (H : AdmissibleLengths κ a b c) :
    ∃ w : Fin 3 → Y, HasLengths w a b c := by
  obtain ⟨haD, hbD, _⟩ := KAngles.sidesLtD H
  obtain ⟨ha, hb, _, hab, hba, hca, _⟩ := (admissibleLengths_iff ..).mp H
  let θ := comparisonAngle κ a b c
  obtain ⟨u, v, hu, hv, huv⟩ :=
    KDirectionPairs.unitVectorsWithAngle θ (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  let U : Direction := ⟨u, hu⟩
  let V : Direction := ⟨v, hv⟩
  refine ⟨![P.pole, P.polar a U, P.polar b V], P.radius a U ha haD, P.radius b V hb hbD, ?_⟩
  change dist (P.polar a U) (P.polar b V) = c
  rcases ha.eq_or_lt with h | h
  · rw [← h, P.zero, P.radius b V hb hbD]
    linarith
  rcases hb.eq_or_lt with h' | h'
  · rw [← h', P.zero, dist_comm, P.radius a U h.le haD]
    linarith
  · rw [P.cosine, show angle U.val V.val = θ from huv,
      KAngles.oppositeLengthComparisonAngle ⟨H, h, h'⟩]

private theorem PolarPlane.congruent {κ Y} [MetricSpace Y] (P : PolarPlane κ Y)
    (v w : Fin 3 → Y) (a b c : ℝ)
    (H : AdmissibleLengths κ a b c) (hv : HasLengths v a b c) (hw : HasLengths w a b c) :
    ∃ e : Y ≃ᵢ Y, ∀ i, e (v i) = w i := by
  obtain ⟨haD, hbD, _⟩ := KAngles.sidesLtD H
  obtain ⟨e, he⟩ := P.move (v 0)
  obtain ⟨f, hf⟩ := P.move (w 0)
  have chart (w : Fin 3 → Y) (h : HasLengths w a b c) (f : Y ≃ᵢ Y) (hf : f (w 0) = P.pole) :
      ∃ u z, f (w 1) = P.polar a u ∧ f (w 2) = P.polar b z := by
    have ha : dist P.pole (f (w 1)) = a := by rw [← hf, f.dist_eq, h.1]
    have hb : dist P.pole (f (w 2)) = b := by rw [← hf, f.dist_eq, h.2.1]
    obtain ⟨u, hu⟩ := P.coordinates (f (w 1)) (ha ▸ haD)
    obtain ⟨z, hz⟩ := P.coordinates (f (w 2)) (hb ▸ hbD)
    exact ⟨u, z, ha ▸ hu, hb ▸ hz⟩
  obtain ⟨u, z, hu, hz⟩ := chart v hv e he
  obtain ⟨u', z', hu', hz'⟩ := chart w hw f hf
  have unit_pair (u z u' z' : Direction) (H : ⟪u.val, z.val⟫ = ⟪u'.val, z'.val⟫) :=
    KDirectionPairs.directionPairCongruence u.val z.val u'.val z'.val
      u.property z.property u'.property z'.property H
  have directions : ∃ A : Flat ≃ₗᵢ[ℝ] Flat,
      (a = 0 ∨ A u.val = u'.val) ∧ (b = 0 ∨ A z.val = z'.val) := by
    by_cases ha : a = 0
    · obtain ⟨A, hA, _⟩ := unit_pair z z z' z' (by
        simp only [real_inner_self_eq_norm_sq, z.property, z'.property])
      exact ⟨A, Or.inl ha, Or.inr hA⟩
    by_cases hb : b = 0
    · obtain ⟨A, hA, _⟩ := unit_pair u u u' u' (by
        simp only [real_inner_self_eq_norm_sq, u.property, u'.property])
      exact ⟨A, Or.inr hA, Or.inl hb⟩
    have H' : AngleDefined κ a b c :=
      ⟨H, lt_of_le_of_ne (hv.1 ▸ dist_nonneg) (Ne.symm ha),
        lt_of_le_of_ne (hv.2.1 ▸ dist_nonneg) (Ne.symm hb)⟩
    have hl := P.hinge_angle H' (u := u) (v := z) (by rw [← hu, ← hz, e.dist_eq, hv.2.2])
    have hr := P.hinge_angle H' (u := u') (v := z') (by rw [← hu', ← hz', f.dist_eq, hw.2.2])
    obtain ⟨A, hA, hB⟩ := unit_pair u z u' z' (by
      rw [InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one u.property z.property,
        InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one u'.property z'.property, hl, hr])
    exact ⟨A, Or.inr hA, Or.inr hB⟩
  obtain ⟨A, hA, hB⟩ := directions
  obtain ⟨g, hg, hrotate⟩ := P.rotate A
  have rotate' (a : ℝ) (u v : Direction) (h : a = 0 ∨ A u.val = v.val) :
      g (P.polar a u) = P.polar a v := by
    rcases h with rfl | h
    · rw [P.zero, P.zero, hg]
    · exact hrotate _ _ _ h
  refine ⟨e.trans (g.trans f.symm), fun i => ?_⟩
  apply f.injective
  change f (f.symm (g (e (v i)))) = f (w i)
  rw [f.apply_symm_apply]
  fin_cases i
  · change g (e (v 0)) = f (w 0)
    rw [he, hf, hg]
  · change g (e (v 1)) = f (w 1)
    rw [hu, hu', rotate' _ _ _ hA]
  · change g (e (v 2)) = f (w 2)
    rw [hz, hz', rotate' _ _ _ hB]

private theorem PolarPlane.comparison {κ Y} [MetricSpace Y] (P : PolarPlane κ Y) :
    ComparisonTriangles.{u, 0} κ Y :=
  triangle_geometry P.shortSegment (fun _ H => P.vertices H) P.congruent

private theorem PolarPlane.sides {κ Y} [MetricSpace Y] (P : PolarPlane κ Y) (hk : κ ≠ 0) :
    SideDistances κ Y := by
  refine ⟨fun g s t => g.property s t, ?_⟩
  intro p x y g h s t H
  by_cases ha : dist p x = 0
  · exact zero_leg_distance g h s t (Or.inl ha)
  by_cases hb : dist p y = 0
  · exact zero_leg_distance g h s t (Or.inr hb)
  obtain ⟨haD, hbD, _⟩ := KAngles.sidesLtD H
  obtain ⟨e, he⟩ := P.move p
  have radial (x : Y) (g : GeodesicSegment p x) (H : ENNReal.ofReal (dist p x) < D κ) :
      ∃ u, e x = P.polar (dist p x) u ∧ ∀ t : I, e (g.val t) = P.polar ((t : ℝ) * dist p x) u := by
    have Hd : dist P.pole (e x) = dist p x := he ▸ e.dist_eq p x
    obtain ⟨u, hu⟩ := P.coordinates (e x) (Hd ▸ H)
    rw [Hd] at hu
    obtain ⟨q, hq, huniq⟩ := P.radial _ u dist_nonneg H
    obtain ⟨g', hg'⟩ := mapped_segment e he hu g
    exact ⟨u, hu, by rw [huniq g'] at hg'; intro t; exact (hg' t).symm.trans (hq t)⟩
  obtain ⟨u, hu, hgu⟩ := radial x g haD
  obtain ⟨v, hv, hhv⟩ := radial y h hbD
  have hangle := P.hinge_angle ⟨H, lt_of_le_of_ne dist_nonneg (Ne.symm ha),
    lt_of_le_of_ne dist_nonneg (Ne.symm hb)⟩ (u := u) (v := v)
    (by rw [← hu, ← hv, e.dist_eq])
  rw [← e.dist_eq (g.val s) (h.val t), hgu, hhv, P.cosine, hangle]
  simp [Specs.Geo05.KModels.sidePointDistanceValue, ha, hb, hk]

open private polar_coordinates scaledPoleDist polar_zero from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KRound
open private oppositeLength_neg from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KAngles

private def round_plane (κ : ℝ) (hk : 0 < κ)
    (m : MetricSpace (Spherical κ)) (hm : m.toDist.dist = KPlanes.Spec.sphericalDist κ) :
    @PolarPlane κ (Spherical κ) m := by
  letI := m
  have hd (p x : Spherical κ) : dist p x = KPlanes.Spec.sphericalDist κ p x := congrFun (congrFun hm p) x
  let R := Real.sqrt κ
  have hR : 0 < R := Real.sqrt_pos.2 hk
  refine {
    pole := KPlanes.Spec.sphericalPole κ
    polar := fun a => KPlanes.Spec.sphericalPolar κ (R * a)
    move := ?_
    rotate := ?_
    coordinates := ?_
    zero := ?_
    radius := ?_
    radial := ?_
    cosine := ?_ }
  · intro p
    obtain ⟨A, hA⟩ := KRound.moveToPole κ p
    refine ⟨⟨KRound.orthogonalEquiv κ A, Isometry.of_dist_eq (fun x y => ?_)⟩, Spherical.ext hA⟩
    rw [hd, hd]
    exact KRound.orthogonalEquiv_dist κ A x y
  · intro B
    obtain ⟨A, hA⟩ := KRound.transverseAction B
    refine ⟨⟨KRound.orthogonalEquiv κ A, Isometry.of_dist_eq (fun x y => ?_)⟩, ?_, ?_⟩
    · rw [hd, hd]
      exact KRound.orthogonalEquiv_dist κ A x y
    · apply Spherical.ext
      change A (WithLp.toLp 2 (1, 0)) = WithLp.toLp 2 (1, 0)
      rw [hA, map_zero]
    · intro a u v h
      apply Spherical.ext
      change A (WithLp.toLp 2 (Real.cos (R*a), Real.sin (R*a) • u.val)) =
        WithLp.toLp 2 (Real.cos (R*a), Real.sin (R*a) • v.val)
      rw [hA, map_smul, h]
  · intro p _
    rw [hd, scaledPoleDist κ hk]
    exact polar_coordinates κ p
  · intro u
    rw [mul_zero]
    exact polar_zero κ u
  · intro a u ha haD
    rw [hd, sphericalPoleDist κ (R*a) u (mul_nonneg hR.le ha)
      ((KRound.lt_cutoff_iff κ a hk).mp haD).le, mul_div_cancel_left₀ _ hR.ne']
  · intro a u ha haD
    obtain ⟨g, hg, huniq⟩ := KRound.radialGeodesic κ hk m hm (R*a) u
      (mul_nonneg hR.le ha) ((KRound.lt_cutoff_iff κ a hk).mp haD)
    refine ⟨g, fun t => ?_, huniq⟩
    rw [hg, show (t : ℝ) * (R*a) = R * ((t : ℝ) * a) by ring]
  · intro a b u v
    rw [hd, KRound.cosineLaw κ hk, mul_div_cancel_left₀ _ hR.ne', mul_div_cancel_left₀ _ hR.ne']

private def hyperbolic_plane (κ : ℝ) (hk : κ < 0)
    (m : MetricSpace (Hyperbolic κ)) (hm : m.toDist.dist = KPlanes.Spec.hyperbolicDist κ) :
    @PolarPlane κ (Hyperbolic κ) m := by
  letI := m
  have hd (p x : Hyperbolic κ) : dist p x = KPlanes.Spec.hyperbolicDist κ p x := congrFun (congrFun hm p) x
  let R := Real.sqrt (-κ)
  have hR : 0 < R := Real.sqrt_pos.2 (neg_pos.mpr hk)
  refine {
    pole := KPlanes.Spec.hyperbolicPole κ
    polar := fun a => KPlanes.Spec.hyperbolicPolar κ (R * a)
    move := ?_
    rotate := ?_
    coordinates := ?_
    zero := ?_
    radius := ?_
    radial := ?_
    cosine := ?_ }
  · intro p
    obtain ⟨e, he, hp⟩ := KLorentz.transitive κ p (KPlanes.Spec.hyperbolicPole κ)
    exact ⟨⟨e, KHyperbolic.lorentzIsometry m hm he⟩, hp⟩
  · intro A
    obtain ⟨e, he, hLorentz, hp⟩ := KLorentz.spatialExists κ A
    refine ⟨⟨e, KHyperbolic.lorentzIsometry m hm hLorentz⟩, hp, ?_⟩
    intro a u v h
    apply Hyperbolic.ext
    · exact (he _).1
    · change (e (KPlanes.Spec.hyperbolicPolar κ (R*a) u)).space = Real.sinh (R*a) • v.val
      rw [(he _).2]
      change A (Real.sinh (R*a) • u.val) = Real.sinh (R*a) • v.val
      rw [map_smul, h]
  · intro x _
    obtain ⟨u, hr, hx⟩ := KLorentz.polarRepresentation κ x
    refine ⟨u, ?_⟩
    conv_rhs => rw [hd, ← hx, hyperbolicPoleDist κ _ u hr, ← mul_div_assoc, mul_div_cancel_left₀ _ hR.ne']
    exact hx.symm
  · intro u
    rw [mul_zero, KLorentz.polarZero]
  · intro a u ha _
    rw [hd, hyperbolicPoleDist κ _ u (mul_nonneg hR.le ha), mul_div_cancel_left₀ _ hR.ne']
  · intro a u ha _
    let p := KPlanes.Spec.hyperbolicPole κ
    let x := KPlanes.Spec.hyperbolicPolar κ (R*a) u
    have hx : dist p x = a := by
      dsimp [p, x]
      rw [hd, hyperbolicPoleDist κ _ u (mul_nonneg hR.le ha), mul_div_cancel_left₀ _ hR.ne']
    obtain ⟨g, hg, huniq⟩ := KHyperbolic.polarSegment hk m hm
      (x := p) (y := x) (e := Equiv.refl _) (fun _ _ => rfl) rfl (mul_nonneg hR.le ha) rfl
    obtain ⟨E, hE⟩ := Geo05.segment_equiv p x
    refine ⟨E g, fun t => ?_, fun q => ?_⟩
    · rw [hE, show g.val (SegmentSpec.arcParameter p x t) = _ from hg _]
      change KPlanes.Spec.hyperbolicPolar κ (((t : ℝ) * dist p x) * R) u = _
      rw [hx, show (t : ℝ) * a * R = R * ((t : ℝ) * a) by ring]
    · exact (E.apply_symm_apply q).symm.trans (congrArg E (huniq (E.symm q)))
  · intro a b u v
    rw [hd, hyperbolicPolarDist κ (R*a) (R*b) u v, oppositeLength_neg hk,
      InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one u.property v.property]
    rfl

private def ModelFacts (κ : ℝ) {Y : Type} (d : Y → Y → ℝ) : Prop :=
  ∀ (m : MetricSpace Y), m.toDist.dist = d →
    @ComparisonTriangles.{u, 0} κ Y m ∧ @SideDistances κ Y m

private theorem ModelFacts.cast {κ : ℝ} {Y Z : Type} (h : Y = Z)
    {d : Z → Z → ℝ} (H : ModelFacts.{u} κ d) :
    ModelFacts.{u} κ (cast (congrArg (fun T => T → T → ℝ) h.symm) d) := by
  cases h
  exact H

private abbrev flatMetric : MetricSpace Flat := inferInstance

private theorem flatMetric_dist : (dist : Flat → Flat → ℝ) = flatMetric.toDist.dist := by
  rfl

private theorem flat_facts : ModelFacts.{u} 0 (dist : Flat → Flat → ℝ) := by
  intro m hm
  have Hm : m = flatMetric := MetricSpace.ext (congrArg (@Dist.mk Flat) (hm.trans flatMetric_dist))
  subst m
  exact ⟨flat_comparison, flat_sides⟩

private theorem model_geometry (κ : ℝ) : ModelFacts.{u} κ (Spec.modelDist κ) := by
  unfold Spec.modelDist
  split
  · rename_i hk
    subst κ
    exact ModelFacts.cast (by simp [KPlanes.Spec.modelPlane]) flat_facts
  · rename_i hk
    refine ModelFacts.cast (Z := if 0 < κ then Spherical κ else Hyperbolic κ)
      (by simp [KPlanes.Spec.modelPlane, hk]) ?_
    split
    · rename_i hp
      refine ModelFacts.cast (by rw [ite_eq_left hp]) ?_
      intro m hm
      let P := round_plane κ hp m hm
      exact ⟨P.comparison, P.sides hk⟩
    · rename_i hp
      refine ModelFacts.cast (by rw [ite_eq_right hp]) ?_
      intro m hm
      let P := hyperbolic_plane κ (lt_of_le_of_ne (le_of_not_gt hp) hk) m hm
      exact ⟨P.comparison, P.sides hk⟩

private theorem metric_cast_dist {Y Z : Type} (h : Y = Z) (m : MetricSpace Z) :
    ((congrArg MetricSpace h).mpr m).toDist.dist =
      (congrArg (fun T => T → T → ℝ) h).mpr m.toDist.dist := by
  cases h
  rfl

/-- The canonical comparison-plane metric has the distance used by the Specs. -/
theorem modelPlane_dist (κ : ℝ) :
    (KPlanes.instMetricSpaceModelPlane κ).toDist.dist = Spec.modelDist κ := by
  unfold KPlanes.instMetricSpaceModelPlane Spec.modelDist KPlanes.modelPlane KPlanes.Spec.modelPlane
  by_cases h : κ = 0
  · simp (config := { instances := true }) only [dite_eq_left h, id_eq]
    exact metric_cast_dist (show KPlanes.Spec.modelPlane κ = Flat from ite_eq_left h) flatMetric
  · simp (config := { instances := true }) only [dite_eq_right h, id_eq]
    let Z := if 0 < κ then Spherical κ else Hyperbolic κ
    have ht : KPlanes.Spec.modelPlane κ = Z := ite_eq_right h
    have aux (m : MetricSpace Z) (d : Z → Z → ℝ) (hd : m.toDist.dist = d) :
        ((congrArg MetricSpace ht).mpr m).toDist.dist =
          (congrArg (fun T => T → T → ℝ) ht).mpr d :=
      (metric_cast_dist ht m).trans (congrArg _ hd)
    apply aux
    by_cases hp : 0 < κ
    · simp (config := { instances := true }) only [dite_eq_left hp]
      let : Fact (0 < κ) := ⟨hp⟩
      exact metric_cast_dist (show Z = Spherical κ from ite_eq_left hp)
        (inferInstance : MetricSpace (Spherical κ))
    · simp (config := { instances := true }) only [dite_eq_right hp]
      let : Fact (κ < 0) := ⟨lt_of_le_of_ne (le_of_not_gt hp) h⟩
      exact metric_cast_dist (show Z = Hyperbolic κ from ite_eq_right hp)
        (inferInstance : MetricSpace (Hyperbolic κ))

theorem comparisonTriangles : Spec.comparisonTriangles :=
  fun κ m hm => (model_geometry κ m hm).1

theorem sideDistances : Spec.sideDistances :=
  fun κ m hm => (model_geometry.{0} κ m hm).2

/-- On consecutive cyclic sides the first parameter is measured toward the
shared vertex, so its fraction measured from that vertex is the complement. -/
theorem adjacent_side_distance (κ : ℝ) (T : GeodesicTriangle (modelPlane κ))
    (i : Fin 3) (s t : I)
    (H : AdmissibleLengths κ (dist (T.v (i + 1)) (T.v i))
      (dist (T.v (i + 1)) (T.v ((i + 1) + 1))) (dist (T.v i) (T.v ((i + 1) + 1)))) :
    dist ((T.side i).val s) ((T.side (i + 1)).val t) =
      sidePointDistance κ (dist (T.v (i + 1)) (T.v i))
        (dist (T.v (i + 1)) (T.v ((i + 1) + 1))) (dist (T.v i) (T.v ((i + 1) + 1)))
        (1 - (s : ℝ)) t := by
  have h := (sideDistances κ _ (modelPlane_dist κ)).2
    ((T.side i).reverse) (T.side (i + 1)) (σ s) t H
  rw [SegmentLaws.reverse_apply, symm_symm] at h
  exact h

private theorem round_angle (κ : ℝ) (hk : 0 < κ) (p x y : Spherical κ)
    (H : AngleDefined κ (KPlanes.Spec.sphericalDist κ p x) (KPlanes.Spec.sphericalDist κ p y) (KPlanes.Spec.sphericalDist κ x y))
    (e : Spherical κ ≃ Spherical κ)
    (he : ∀ v w, KPlanes.Spec.sphericalDist κ (e v) (e w) = KPlanes.Spec.sphericalDist κ v w)
    (hp : e p = KPlanes.Spec.sphericalPole κ)
    (r s : ℝ) (u v : Direction) (hr : 0 ≤ r) (hrπ : r < Real.pi)
    (hs : 0 ≤ s) (hsπ : s < Real.pi)
    (hx : e x = KPlanes.Spec.sphericalPolar κ r u) (hy : e y = KPlanes.Spec.sphericalPolar κ s v) :
    angle u.val v.val = comparisonAngle κ (KPlanes.Spec.sphericalDist κ p x) (KPlanes.Spec.sphericalDist κ p y)
      (KPlanes.Spec.sphericalDist κ x y) := by
  have ha : KPlanes.Spec.sphericalDist κ p x = r / Real.sqrt κ := by
    rw [← he, hp, hx, sphericalPoleDist κ _ u hr hrπ.le]
  have hb : KPlanes.Spec.sphericalDist κ p y = s / Real.sqrt κ := by
    rw [← he, hp, hy, sphericalPoleDist κ _ v hs hsπ.le]
  have hr' : 0 < r := by
    have hh := H.2.1
    rw [ha] at hh
    simpa only [zero_mul] using (lt_div_iff₀ (Real.sqrt_pos.2 hk)).mp hh
  have hs' : 0 < s := by
    have hh := H.2.2
    rw [hb] at hh
    simpa only [zero_mul] using (lt_div_iff₀ (Real.sqrt_pos.2 hk)).mp hh
  rw [ha, hb, ← he x y, hx, hy, KRound.comparisonAngle_polar κ r s hk hr' hrπ hs' hsπ]

private theorem hyperbolic_angle (κ : ℝ) (hk : κ < 0) (p x y : Hyperbolic κ)
    (H : AngleDefined κ (KPlanes.Spec.hyperbolicDist κ p x) (KPlanes.Spec.hyperbolicDist κ p y) (KPlanes.Spec.hyperbolicDist κ x y))
    (e : Hyperbolic κ ≃ Hyperbolic κ)
    (he : ∀ v w, KPlanes.Spec.hyperbolicDist κ (e v) (e w) = KPlanes.Spec.hyperbolicDist κ v w)
    (hp : e p = KPlanes.Spec.hyperbolicPole κ)
    (r s : ℝ) (u v : Direction) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hx : e x = KPlanes.Spec.hyperbolicPolar κ r u) (hy : e y = KPlanes.Spec.hyperbolicPolar κ s v) :
    angle u.val v.val = comparisonAngle κ (KPlanes.Spec.hyperbolicDist κ p x) (KPlanes.Spec.hyperbolicDist κ p y)
      (KPlanes.Spec.hyperbolicDist κ x y) := by
  let : Fact (κ < 0) := ⟨hk⟩
  let P := hyperbolic_plane κ hk inferInstance rfl
  have hR := Real.sqrt_pos.2 (neg_pos.mpr hk)
  have ha : KPlanes.Spec.hyperbolicDist κ p x = r / Real.sqrt (-κ) := by
    rw [← he, hp, hx, hyperbolicPoleDist κ _ u hr]
  have hb : KPlanes.Spec.hyperbolicDist κ p y = s / Real.sqrt (-κ) := by
    rw [← he, hp, hy, hyperbolicPoleDist κ _ v hs]
  apply P.hinge_angle H
  change KPlanes.Spec.hyperbolicDist κ
    (KPlanes.Spec.hyperbolicPolar κ (Real.sqrt (-κ) * KPlanes.Spec.hyperbolicDist κ p x) u)
    (KPlanes.Spec.hyperbolicPolar κ (Real.sqrt (-κ) * KPlanes.Spec.hyperbolicDist κ p y) v) = _
  rw [ha, hb, ← mul_div_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hR.ne', mul_div_cancel_left₀ _ hR.ne', ← hx, ← hy, he]

theorem modelAngles : Spec.modelAngles :=
  ⟨flat_angle, round_angle, hyperbolic_angle⟩

end Geo05.KTriangles
