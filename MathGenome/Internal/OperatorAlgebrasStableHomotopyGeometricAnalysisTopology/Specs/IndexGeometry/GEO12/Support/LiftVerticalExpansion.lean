import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LiftLocalization

noncomputable section
namespace IndexGeometry.GEO12.LiftLocalization.Spec
open Psi LiftApproximation LiftBundleGeometry

def verticalExpansion : Prop :=
  LiftApproximation.Spec.productCharts → LiftApproximation.Spec.slices →
  LiftApproximation.Spec.diagonalEntry → LiftApproximation.Spec.separateEntries →
  LiftApproximation.Spec.smoothRectangle → LiftApproximation.Spec.partialActions →
  ∀ d : BundleData, ProductFrames d →
    (∃ (W : Action d.D.total d.W.total) (w : Symbol d.D.total d.W.total),
      (∀ s q, VerticalFormula d d.B s (W s) q) ∧
      (∀ q y a k ξ v, d.W.rows a q y (w _ ξ v) k =
        zeroAxis d.β y (VerticalCov d.Z q y ξ) (d.D.rows a q y v k)) ∧
      LocalExpansion W w False) ∧
    (∀ B : Action d.V d.V', Psi.Smoothing B → Intertwines d.L d.R B →
      ∃ W : Action d.D.total d.W.total, LocalExpansion W 0 True ∧
        ∀ s q, VerticalFormula d B s (W s) q)

end IndexGeometry.GEO12.LiftLocalization.Spec
