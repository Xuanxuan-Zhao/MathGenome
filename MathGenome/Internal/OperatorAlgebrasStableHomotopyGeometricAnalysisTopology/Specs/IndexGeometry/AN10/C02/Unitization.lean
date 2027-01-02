import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Star

noncomputable section
namespace IndexGeometry.AN10.C02.Unitization.Spec
open IndexGeometry.AN10.Star.Spec
universe u

/-- Lean stores the scalar first. The norm is the native C*-unitization norm. -/
def actionNorm : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] [Nontrivial A],
    ExpandedFA.CStar.Unitization.NoIdentity A →
    CompleteSpace (Unitization ℂ A) ∧
    ∀ x : Unitization ℂ A, ‖star x * x‖ = ‖x‖ ^ 2 ∧
      ‖x‖ = ‖ContinuousLinearMap.mul ℂ A x.snd + x.fst • (1 : A →L[ℂ] A)‖

def idealEmbedding : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A],
    Isometry (inclusion A) ∧ IsClosed (Set.range (inclusion A)) ∧
    ∀ (x : Unitization ℂ A) (a : A),
      x * inclusion A a ∈ Set.range (inclusion A) ∧
      inclusion A a * x ∈ Set.range (inclusion A)

def scalarQuotient : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A],
    ∃ q : Unitization ℂ A →⋆ₐ[ℂ] ℂ,
      (∀ x, q x = augmentation A x) ∧ Function.Surjective q ∧
      ∀ x, q x = 0 ↔ x ∈ Set.range (inclusion A)

def unitalCoordinates : Prop :=
  ∀ (A : Type u) [CStarAlgebra A],
    ∃ e : Unitization ℂ A ≃⋆ₐ[ℂ] (A × ℂ),
      (∀ x, e x = (x.snd + x.fst • (1 : A), augmentation A x)) ∧
      (∀ (a : A) (z : ℂ), e.symm (a, z) = Unitization.mk (z, a - z • (1 : A))) ∧
      ∀ x, ‖x‖ = max ‖(e x).1‖ ‖(e x).2‖

def zeroCoordinates : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] [Subsingleton A],
    ∃ e : Unitization ℂ A ≃⋆ₐ[ℂ] ℂ,
      (∀ x, e x = augmentation A x) ∧ ∀ x, ‖e x‖ = ‖x‖

end IndexGeometry.AN10.C02.Unitization.Spec
