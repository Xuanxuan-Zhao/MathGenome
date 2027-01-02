import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.KMSExistence

namespace IndexGeometry.AN10.D03.Spec
open Modular.Spec Star.Spec
universe u

/-- AN-10 Theorem 9.6, with fixed-point algebra equality stated elementwise. -/
def kms : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)) (Ω : H) (h : Setting H M Ω),
    ∃ φ : M →L[ℂ] ℂ, (∀ a, φ a = phi H M Ω a) ∧
    ∀ σ, modularGroup H M σ → implementsModular H M Ω σ →
      IsUpperKMS H M h.1 φ σ ∧
      (∀ α, IsUpperKMS H M h.1 φ α → α = σ) ∧
      (∀ x : M, (∀ t : ℝ, σ t x = x) ↔ ∀ y : M, φ (x * y) = φ (y * x)) ∧
      ((∀ (t : ℝ) (x : M), σ t x = x) ↔ ∀ x y : M, φ (x * y) = φ (y * x))

end IndexGeometry.AN10.D03.Spec
