import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.AdaptedCurvature
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.AugmentedConnection
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Bundles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Specs.Geo0702.Immersion.AugmentedFlat

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.BundleData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData
open P202.CurvatureEquationsData (bundleCurvature)
open _root_.Geo0702.BundleData (IndefiniteMetric IsMetricCompatible)
open Specs.Geo0702.Immersion.ImmersionData (NormalData)
open Specs.Geo0702.Immersion.FundamentalData
open Specs.Geo0702.Immersion.AugmentedConnection
universe u v w

/-- The nonzero-curvature augmentation of the adapted tangent–normal connection.
The same form is smooth and nondegenerate for either sign of the curvature. -/
def ExistsFlatAugmentation : Prop :=
  ∀ {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean k) E)]
    {B : SmoothVectorBundle S k ι E}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (hC : IsLeviCivita g C) (N : NormalData B) (c : ℝ), c ≠ 0 →
    equationsValue g C hC N c →
    ∀ (V : SumBundle B), letI := V.space.topology
    ∀ (W : AugmentedBundle V.space.bundle), letI := W.line.space.topology
    letI := W.sum.space.topology
    ∃ (D : Connection V.space.bundle) (Dhat : Connection W.sum.space.bundle)
      (Ghat : IndefiniteMetric W.sum.space.bundle (if c < 0 then 1 else 0)),
      FundamentalData.connectionFormulaValue g C N V D ∧
      adaptedFormulaValue V g N W D c Dhat ∧
      Ghat.form = (fun p => pairingValue (sumPairingValue g N p) c) ∧
      IsMetricCompatible Dhat Ghat.form ∧
      ∀ (X Y : Field S) (s : Section W.sum.space.bundle), bundleCurvature Dhat X Y s = 0

end Specs.Geo0702.Immersion.AugmentedFlat
