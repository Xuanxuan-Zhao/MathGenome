import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.AngularForm

/-! Radial invariance of the angular transgression on the punctured bundle. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace Specs.Geo0702.Euler.AngularRadialInvariance

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
open _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleMetricData
open _root_.SmoothManifolds.MapData
open _root_.Geo0702.FrameData (BundleOrientation)
open P202.ConnectionData
open Specs.Geo0702.Euler.AngularForm Specs.Geo0702.Euler.ExteriorCalculus
  Specs.Geo0702.Euler.Pfaffian Specs.Geo0702.Euler.PfaffianVariation

universe u v

/-- The local polynomial integrals of the canonical connection and its
tautological correction are invariant under normalizing the fibre vector. -/
def radialPullbackEqType : Prop :=
  ∀ {n m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (2*m)) E)]
    {B : SmoothVectorBundle S (2*m) ι E}
    (hm : 0 < m) (g : SmoothFiberMetric B) (o : BundleOrientation B)
    (C : Connection B) (hU : IsOpen (nonzeroSet (2*m) E)),
    let T := (frameDomainValue B.totalManifold (nonzeroSet (2*m) E) hU).manifold
    let p : Punctured (r := 2*m) (E := E) → M := projection
    ∀ (hp : IsSmoothMap T S p),
      let P := P202.PullbackData.bundle B T p hp
      letI := P.space.topology
      let D := P202.Geometry.PullbackConnections.pullback B p hp P C
      ∀ (g' : SmoothFiberMetric P.space.bundle) (o' : BundleOrientation P.space.bundle)
        (s : Section P.space.bundle) (D₁ : Connection P.space.bundle)
        (Ψ : smoothFormValue T (2*m-1)),
        (∀ z, g'.form z = g.form (projection z)) →
        (∀ z, o'.fiber z = o.fiber (projection z)) →
        (∀ z, s.val z = normalizedVector g z) →
        (∀ X f z, (D₁.cov X f).val z = (D.cov X f).val z +
          correction g' D s X z (f.val z)) →
        (∀ U hV (e : LocalFrame P.space.bundle U hV),
          isPositiveOrthonormalValue g' o' e →
          IsPolynomialIntegral (2*m-1) (fun t =>
            let A₀ := connectionMatrixValue D e
            let A₁ := connectionMatrixValue D₁ e
            let Ω := curvatureMatrixValue (affineMatrix A₀ A₁ t)
            angularIntegrand hm (A₁ - A₀) Ω)
            (pullbackValue Subtype.val
              (frameDomainValue T U hV).smooth_inclusion (2*m-1) Ψ)) →
        ∃ hr : IsSmoothMap T T (fun z => (radialProjection g z).val),
          Ψ = pullbackValue (fun z => (radialProjection g z).val) hr (2*m-1) Ψ

end Specs.Geo0702.Euler.AngularRadialInvariance
