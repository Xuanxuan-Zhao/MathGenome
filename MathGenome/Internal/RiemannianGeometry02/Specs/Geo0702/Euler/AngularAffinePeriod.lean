import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.AngularPeriod

/-! The affine simplex period from the local radial and fibre-area identities. -/

set_option autoImplicit false

noncomputable section

namespace Specs.Geo0702.Euler.AngularAffinePeriod

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
open _root_.SmoothManifolds.MapData _root_.SmoothManifolds.MapClassData
open _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleMetricData
open _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.ExteriorData
open _root_.Geo0702.FrameData (BundleOrientation)
open AngularForm AngularPeriod ExteriorCalculus
open Bundle Module Set

universe u v

/-- The transgression evaluates to one on the signed affine boundary, and
its relative evaluation is one with zero Euler bulk term. -/
def affineSimplexPeriodOfFibreAreaType : Prop :=
  ∀ {n m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean (2*m)) E)]
    {B : SmoothVectorBundle S (2*m) ι E}
    (hm : 0 < m) (g : SmoothFiberMetric B) (o : BundleOrientation B)
    (p : M) (e : Basis (Fin (2*m)) ℝ (E p)),
    IsPositiveOrthonormalBasis g o p e →
    ∀ (hU : IsOpen (nonzeroSet (2*m) E))
      (ω : smoothFormValue S (2*m))
      (Ψ : smoothFormValue (angularDomain B hU) (2*m-1))
      (R : SmoothManifold (n+(2*m-1)) a (SphereBundle g))
      (hr : IsSmoothMap (angularDomain B hU) R (radialProjection g))
      (ψ : smoothFormValue R (2*m-1)),
      Ψ = pullbackValue (radialProjection g) hr (2*m-1) ψ →
      letI : TopologicalSpace (E p) := fibreTopology (r := 2*m) p
      ∀ (Q : SmoothManifold (2*m-1) .euclidean (UnitFibre g p))
        (hi : IsSmoothMap Q (angularDomain B hU) (fibreInclusion g p)),
        IsSmoothEmbedding Q (angularDomain B hU) (fibreInclusion g p) →
        (∀ i, SmoothOnBase Q (unitCoordinate e i) univ) →
        (∀ (x : UnitFibre g p) (V : Fin (2*m-1) → TangentSpace Q x),
          evaluate (TangentSpace Q x) (2*m-1)
            ((pullbackValue (fibreInclusion g p) hi (2*m-1) Ψ).val x) V =
            angularCoefficient m * sphericalArea hm Q e x V) →
        affineSimplexPeriod (hU := hU) hm p e ω Ψ

end Specs.Geo0702.Euler.AngularAffinePeriod
