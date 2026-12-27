import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.ProductTests

open TopologicalSpace P102.U4 Filter
open scoped Topology
namespace JointAnalysis.AN07

/-- Finite linear combinations of separated tests. A scalar can be absorbed in
the first factor. -/
noncomputable def productSpan {a b : ℕ} (U : Opens (Space a)) (V : Opens (Space b)) :
    Submodule ℂ (TestSpace ℂ (productOpen U V)) :=
  Submodule.span ℂ {h | ∃ (f : TestSpace ℂ U) (g : TestSpace ℂ V),
    ∀ z, h z = f (splitCoords a b z).1 * g (splitCoords a b z).2}

def Expected.productApproximation : Prop :=
  ∀ (a b : ℕ) (U : Opens (Space a)) (V : Opens (Space b))
    (h : TestSpace ℂ (productOpen U V)),
  ∃ (K : Compacts (Space (a+b))) (hK : (K : Set (Space (a+b))) ⊆ (productOpen U V : Set (Space (a+b))))
    (x : FixedSupport (a+b) ℂ K) (s : ℕ → FixedSupport (a+b) ℂ K),
    stageInclusion ℂ hK x = h ∧ (∀ n, stageInclusion ℂ hK (s n) ∈ productSpan U V) ∧
    Tendsto s atTop (𝓝 x)

end JointAnalysis.AN07
