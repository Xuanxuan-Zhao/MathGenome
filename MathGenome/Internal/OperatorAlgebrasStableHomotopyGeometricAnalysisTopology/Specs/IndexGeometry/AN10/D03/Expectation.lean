import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.ExpectedInvariant

noncomputable section
namespace IndexGeometry.AN10.D03.Spec
open Star.Spec Modular.Spec C05.Spec ExpectedInvariant.Spec
universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M N : StarSubalgebra ℂ (Operator H)}

def expectationConditions (h : N ≤ M) (Ω : H) (E : M →ₗ[ℂ] N) : Prop :=
  isNormal H H M N E ∧ E 1 = 1 ∧
  (∀ x : M, 0 ≤ x.val → 0 ≤ (E x).val) ∧
  (∀ y : N, E ⟨y.val,h y.property⟩ = y) ∧
  (∀ (y : N) (x : M), E (⟨y.val,h y.property⟩ * x) = y * E x ∧
    E (x * ⟨y.val,h y.property⟩) = E x * y) ∧
  ∀ x, phi H N Ω (E x) = phi H M Ω x

def expectation : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)) (Ω : H), Setting H M Ω →
    ∀ σ, modularGroup H M σ → implementsModular H M Ω σ →
    ∀ (N : StarSubalgebra ℂ (Operator H)), isVonNeumann H N → ∀ h : N ≤ M,
    let B := N.comap M.subtype
    ((∃ E, expectationConditions h Ω E) ↔ ∀ t, σ t '' (B : Set M) = (B : Set M)) ∧
    ∀ E, expectationConditions h Ω E →
      (∀ F, expectationConditions h Ω F → F = E) ∧
      (∀ x, (E x).val Ω = projection B Ω (x.val Ω)) ∧
      ∃ (_ : IsClosed (M : Set (Operator H))) (_ : IsClosed (N : Set (Operator H))),
        letI : CStarAlgebra M := {}
        letI : CStarAlgebra N := {}
        Expectation.Spec.CompletelyPositive M N E
end IndexGeometry.AN10.D03.Spec
