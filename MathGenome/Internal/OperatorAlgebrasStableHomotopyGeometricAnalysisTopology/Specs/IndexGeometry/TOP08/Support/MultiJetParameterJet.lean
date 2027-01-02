import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MultiJet
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter IndexGeometry.TOP08.Geometry IndexGeometry.TOP08.JetSpec
namespace IndexGeometry.TOP08.MultiJetParameterJet

def factorType : Prop :=
  ∀ {D V : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {b : Bool} {X M : Space} (p : D) (t : Time b) (x : X)
    (h : D →ₗ[ℝ] (X → V)) (R : V × X → E M) (H : (D × Time b) × E X → E M),
    let e := extChartAt X.model x
    let z := ((p,t),e x)
    let L := fderiv ℝ (fun w => R (w,x)) (h p x)
    let A := fun w => (fderiv ℝ H w).comp (ContinuousLinearMap.inr ℝ (D × Time b) (E X))
    ContMDiff (𝓘(ℝ,D).prod X.model) 𝓘(ℝ,V) ∞ (fun q : D × X => h q.1 q.2) →
    ContMDiffAt (𝓘(ℝ,V).prod X.model) 𝓘(ℝ,E M) ∞ R (h p x,x) →
    (∃ U, IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ ∞ H U) →
    (∀ᶠ q in 𝓝[univ ×ˢ range X.model] (p,e x),
      H ((q.1,t),q.2) = R (h q.1 (e.symm q.2),e.symm q.2)) →
    ∃ B : E X →L[ℝ] (V →L[ℝ] E M), ∀ d : D,
      fderiv ℝ H z ((d,0),0) = L (h d x) ∧
      ∀ v : E X, fderiv ℝ A z ((d,0),0) v =
        B v (h d x) + L (mvfderiv X.model (h d) x v)

end IndexGeometry.TOP08.MultiJetParameterJet
