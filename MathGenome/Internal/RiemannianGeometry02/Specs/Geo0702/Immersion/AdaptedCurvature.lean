import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.FundamentalData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Specs.Geo0702.Immersion.AdaptedCurvature

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.BundleData
  _root_.SmoothManifolds.BundleMetricData _root_.SmoothManifolds.SectionExtensionData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData
open P202.CurvatureEquationsData (bundleCurvature)
open P202.TorsionMetricData (bracket)
open Specs.Geo0702.Immersion.ImmersionData (NormalData)
open Specs.Geo0702.Immersion.FundamentalData

universe u v w

variable {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean k) E)]
  {B : SmoothVectorBundle S k ι E}

/-- The metric direct sum and its adapted connection, with closed solder form
and the prescribed curvature on arbitrary smooth sections. -/
def ExistsAdaptedConnectionFor
    (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (hC : IsLeviCivita g C) (N : NormalData B) : Prop :=
  ∃ V : SumBundle B, letI := V.space.topology
  ∃ (G : SmoothFiberMetric V.space.bundle) (D : Connection V.space.bundle)
    (hθ : ThetaSmoothFor V),
    let θ : Field S → Section V.space.bundle :=
      fun X => ⟨fun p => thetaValue (E := E) p (X.val p), hθ X⟩
    G.form = sumPairingValue g N ∧
    connectionFormulaValue g C N V D ∧
    P202.TorsionMetricData.MetricCompatible V.space.bundle D G ∧
    (∀ (X Y : Field S) (p : M),
      (D.cov X (θ Y)).val p - (D.cov Y (θ X)).val p = (θ (bracket X Y)).val p) ∧
    ∀ c : ℝ, equationsValue g C hC N c →
      ∀ (X Y : Field S) (s : Section V.space.bundle) (p : M),
        (bundleCurvature D X Y s).val p =
          c • (G.form p ((θ Y).val p) (s.val p) • (θ X).val p -
            G.form p ((θ X).val p) (s.val p) • (θ Y).val p)

def ExistsAdaptedConnection : Prop :=
  ∀ {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean k) E)]
    {B : SmoothVectorBundle S k ι E}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (hC : IsLeviCivita g C) (N : NormalData B),
    ExistsAdaptedConnectionFor g C hC N

end Specs.Geo0702.Immersion.AdaptedCurvature
