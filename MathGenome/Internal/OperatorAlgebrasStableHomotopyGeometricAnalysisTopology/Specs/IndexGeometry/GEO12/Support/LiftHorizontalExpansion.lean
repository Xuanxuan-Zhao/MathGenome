import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LiftLocalization

noncomputable section
open JointExpansions.AN19
namespace IndexGeometry.GEO12.LiftLocalization.Spec
open Psi LiftApproximation LiftBundleGeometry

def horizontalExpansion : Prop :=
  LiftApproximation.Spec.productCharts → LiftApproximation.Spec.slices →
  LiftApproximation.Spec.diagonalEntry → LiftApproximation.Spec.separateEntries →
  LiftApproximation.Spec.smoothRectangle → LiftApproximation.Spec.partialActions →
  ∀ d : BundleData, ProductFrames d →
    (∃ (H : Action d.D.total d.H.total) (h : Symbol d.D.total d.H.total),
      (∀ s, ∃ u : Fin d.P.n → d.H.total.sections,
        H s = ∑ i, u i ∧ ∀ i, HorizontalFormula d d.A s (u i) i) ∧
      (∃ u : Fin d.P.n → Symbol d.D.total d.H.total, h = ∑ i, u i ∧
        ∀ i, (∀ m ∉ d.Z.region i, ∀ ξ, u i m ξ = 0) ∧
          ∀ x (hx : x ∈ d.P.U i) y b l ξ v,
            d.H.col i x hx y b (u i _ ξ v) l =
              ((d.P.φ i x : ℂ)^2) • zeroAxis d.α x (HorizontalCov d.Z i x y ξ)
                (d.D.col i x hx y b v l)) ∧
      LocalExpansion H h False) ∧
    (∀ A : Action d.E d.E', Psi.Smoothing A →
      ∃ H : Action d.D.total d.H.total, LocalExpansion H 0 True ∧
        ∀ s, ∃ u : Fin d.P.n → d.H.total.sections,
          H s = ∑ i, u i ∧ ∀ i, HorizontalFormula d A s (u i) i)

end IndexGeometry.GEO12.LiftLocalization.Spec
