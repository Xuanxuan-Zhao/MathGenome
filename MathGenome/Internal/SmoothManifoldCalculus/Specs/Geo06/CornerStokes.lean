import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CornerIntegration
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CornerDepth

/-! Resolved Stokes and the actual depth-one boundary integral in GEO-06 D01.04. -/

set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators

namespace Specs.Geo06.CornerStokes

open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.CornerData
  _root_.SmoothManifolds.CornerOrientationData _root_.SmoothManifolds.OrientationData
  _root_.SmoothManifolds.CornerStokesData _root_.SmoothManifolds.LocalStokesData
  Set MeasureTheory
open Specs.Geo06.CornerDepth (Stratum depth IsStratumChart)
open Specs.Geo06.CornerForms (IsPullback)
open Specs.Geo06.CornerIntegration
  (integralValue sectorInteriorValue IsAbsoluteFormValue)
universe u

/-- A boundary chart with its original corner chart and selected face coordinate. -/
structure FaceCoordinates {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : CornerManifold (n + 1) M) (T : CornerManifold n (ResolvedFaceSpace S)) where
  base : CornerChart (n + 1) M
  base_mem : base ∈ S.atlas
  normal : Fin (n + 1)
  constrained : normal.val < base.1.val
  sheet : CornerChart n (ResolvedFaceSpace S)
  sheet_mem : sheet ∈ T.atlas
  count : sheet.1 = faceConstraintCount base.1
  source : sheet.2.source = faceSheet S base normal univ
  coordinates : ∀ q ∈ sheet.2.source, (sheet.2 q).val = normal.removeNth ((base.2 q.1).val)

/-- Over the interior of the resolved space the projection identifies the
coordinate-deletion charts with the genuine boundaryless stratum charts. -/
def depth_one_identificationType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : CornerManifold (n + 1) M} {T : CornerManifold n (ResolvedFaceSpace S)},
    T.atlas = cornerMaximalExtension {e | IsResolvedFaceChart S e} →
    (∀ q : ResolvedFaceSpace S, depth S.atlas q.1 = depth T.atlas q + 1) ∧
    ∃ h : Stratum T.atlas 0 ≃ₜ Stratum S.atlas 1,
      (∀ q, (h q).val = q.val.1) ∧
      ∀ a : FaceCoordinates S T, (∃ q : Stratum T.atlas 0, q.val ∈ a.sheet.2.source) →
        ∃ d : CornerChart n (Stratum S.atlas 1),
          IsStratumChart S.atlas 1 d ∧
          d.2.source = {p | (h.symm p).val ∈ a.sheet.2.source} ∧
          ∀ q : Stratum T.atlas 0, q.val ∈ a.sheet.2.source →
            (d.2 (h q)).val = (a.sheet.2 q.val).val

/-- The localized restriction in retained-coordinate order. On the open
sector the normal coordinate is the unique vanishing constrained coordinate.
The sign is outward first and the tangent arguments insert zero in the normal
coordinate. The weight comes from the unique resolved face over the point. -/
def depthOneCoefficientValue {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : CornerManifold (n + 1) M} {T : CornerManifold n (ResolvedFaceSpace S)}
    (o : CornerOrientation S) (ω : Form S n) (a : FaceCoordinates S T)
    (ρ : ResolvedFaceSpace S → ℝ) (y : Euclidean n) : ℝ :=
  let x := a.normal.insertNth (0 : ℝ) y
  if hx : x ∈ orthantSet (n + 1) a.base.1 then
    let z : Orthant (n + 1) a.base.1 := ⟨x, hx⟩
    if ht : z ∈ a.base.2.target then
      let p := a.base.2.symm z
      let hp := a.base.2.map_target ht
      let hzero : (a.base.2 p).val a.normal = 0 := by
        rw [a.base.2.right_inv ht]
        simp [z, x]
      let q := chartFaceLift S a.base a.base_mem a.normal a.constrained ⟨p, hp, hzero⟩
      ρ q * (faceSign (signValue (o.sign a.base a.base_mem ⟨p, hp⟩)) a.normal *
        ω.field a.base a.base_mem ⟨p, hp⟩ (fun j => faceInsertion a.normal (frame n j)))
    else 0
  else 0

abbrev depthOneCoefficientType := type_of% @depthOneCoefficientValue.{u}

/-- A finite nonnegative partition on the compact support upstairs, in
coordinate-deletion charts. Its restriction gives weights at depth one. -/
structure FaceLocalization {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : CornerManifold (n + 1) M} {T : CornerManifold n (ResolvedFaceSpace S)}
    (K : Set (ResolvedFaceSpace S)) where
  size : ℕ
  charts : Fin size → FaceCoordinates S T
  weight : Fin size → ResolvedFaceSpace S → ℝ
  continuous : ∀ j, Continuous (weight j)
  nonnegative : ∀ j q, 0 ≤ weight j q
  subordinate : ∀ j, sectionSupport (weight j) ⊆ (charts j).sheet.2.source
  sum_one : ∀ q ∈ K, ∑ j, weight j q = 1

/-- The signed integral and the integral of the positive density, computed in
the genuine open face coordinates. Each localization above the support must
give these same values and at least one such localization must exist. -/
def HasDepthOneIntegrals {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : CornerManifold (n + 1) M} {T : CornerManifold n (ResolvedFaceSpace S)}
    (o : CornerOrientation S) (ω : Form S n) (β : CompactTopForm T)
    (signed absolute : ℝ) : Prop :=
  Nonempty (FaceLocalization (T := T) (formSupport β.form)) ∧
  ∀ L : FaceLocalization (T := T) (formSupport β.form),
    let f := fun j => depthOneCoefficientValue o ω (L.charts j) (L.weight j)
    let U := fun j => sectorInteriorValue n (L.charts j).sheet.1
    (∀ j, IntegrableOn (f j) (U j) ∧ IntegrableOn (fun y => |f j y|) (U j)) ∧
    signed = ∑ j, ∫ y in U j, f j y ∧
    absolute = ∑ j, ∫ y in U j, |f j y|

def depth_one_integralType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : CornerManifold (n + 1) M} {T : CornerManifold n (ResolvedFaceSpace S)}
    (o : CornerOrientation S) (b : CornerOrientation T),
    IsResolvedOrientation o b →
    ∀ (ω : Form S n) (β : CompactTopForm T), IsFaceRestriction ω β.form →
      ∃ γ : CompactTopForm T,
        IsAbsoluteFormValue b β.form γ.form ∧
        HasDepthOneIntegrals o ω β (integralValue b β) (integralValue b γ)

/-- Stokes with the common pullback and exterior derivative, signed integration
on the resolved boundary, and absolute integrability on the depth-one stratum. -/
def stokesType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : CornerManifold (n + 1) M) (o : CornerOrientation S)
    (ω : Form S n), IsRegularForm 1 ω → IsCompact (formSupport ω) →
    ∃ (T : CornerManifold n (ResolvedFaceSpace S)) (b : CornerOrientation T),
      IsResolvedOrientation o b ∧ CornerMapContDiff ⊤ T S (faceProjection S) ∧
      ∃ (η : CompactTopForm S) (β γ : CompactTopForm T),
        HasDerivative ω η.form ∧ formSupport η.form ⊆ formSupport ω ∧
        IsPullback (faceProjection S) ω β.form ∧ IsFaceRestriction ω β.form ∧
        formSupport β.form ⊆ faceProjection S ⁻¹' formSupport ω ∧
        integralValue o η = integralValue b β ∧
        IsAbsoluteFormValue b β.form γ.form ∧
        HasDepthOneIntegrals o ω β (integralValue b β) (integralValue b γ)

end Specs.Geo06.CornerStokes
