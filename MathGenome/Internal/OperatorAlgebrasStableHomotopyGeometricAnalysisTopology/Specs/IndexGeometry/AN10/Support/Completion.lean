import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C02.Homomorphisms

namespace IndexGeometry.AN10.Completion.Spec
universe u v w

/-- Bounded separating families, including singleton families, with arbitrary
C*-targets (in particular bounded operators on varying Hilbert spaces). -/
def Construction : Prop :=
  ∀ (A : Type u) [NonUnitalRing A] [StarRing A] [Module ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
    (I : Type v) (E : I → Type w) [∀ i, NonUnitalCStarAlgebra (E i)]
    (ρ : ∀ i, A →⋆ₙₐ[ℂ] E i),
    (∀ a, BddAbove (Set.range fun i => ‖ρ i a‖)) →
    (∀ a b, (∀ i, ρ i a = ρ i b) → a = b) →
    ∃ (B : Type (max v w)) (_ : NonUnitalCStarAlgebra B) (j : A →⋆ₙₐ[ℂ] B),
      Function.Injective j ∧ DenseRange j ∧
      (∀ a, ‖j a‖ = ⨆ i, ‖ρ i a‖) ∧
      ∀ a, (⨆ i, ‖ρ i (star a * a)‖) = (⨆ i, ‖ρ i a‖) ^ 2

def Extension : Prop :=
  ∀ (A : Type u) [NonUnitalRing A] [StarRing A] [Module ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
    (B : Type v) [NonUnitalCStarAlgebra B] (j : A →⋆ₙₐ[ℂ] B), DenseRange j → ∀ (C : Type w) [NonUnitalCStarAlgebra C] (f : A →⋆ₙₐ[ℂ] C),
    (∀ a, ‖f a‖ ≤ ‖j a‖) → ∃! g : B →⋆ₙₐ[ℂ] C, ∀ a, g (j a) = f a

def Comparison : Prop :=
  ∀ (A : Type u) [NonUnitalRing A] [StarRing A] [Module ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
    (B : Type v) [NonUnitalCStarAlgebra B] (j : A →⋆ₙₐ[ℂ] B), DenseRange j → ∀ (C : Type w) [NonUnitalCStarAlgebra C] (k : A →⋆ₙₐ[ℂ] C),
    DenseRange k → (∀ a, ‖k a‖ ≤ ‖j a‖) →
    ∃ g : B →⋆ₙₐ[ℂ] C, Function.Surjective g ∧ ∀ a, g (j a) = k a

def Representations : Prop :=
  ∀ (A : Type u) [NonUnitalRing A] [StarRing A] [Module ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
    (B : Type v) [NonUnitalCStarAlgebra B] (j : A →⋆ₙₐ[ℂ] B), DenseRange j → ∀ (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)),
    (∀ a, ‖π (j a)‖ ≤ ‖j a‖) ∧
    (Star.Spec.Nondegenerate B H π ↔
      Dense (Submodule.span ℂ {y : H | ∃ (a : A) (x : H), π (j a) x = y} : Set H))

end IndexGeometry.AN10.Completion.Spec
