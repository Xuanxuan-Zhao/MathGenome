import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D02_01

open Set MeasureTheory
open scoped ENNReal
universe u

namespace Specs.JointAnalysis.AN03.FiniteEssentialSup

def exists_essentialSup : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) (P : Set X),
    MeasurableSet P → μ P < ∞ → ∀ A : Set (Set X),
    (∀ E ∈ A, MeasurableSet E) → (∀ E ∈ A, E ⊆ P) →
    ∃ G : Set X, G ⊆ P ∧ D02_01.essentialSupValue μ A G ∧
      ∃ F : ℕ → Finset A, G = ⋃ n, ⋃ E ∈ F n, (E : Set X)

end Specs.JointAnalysis.AN03.FiniteEssentialSup
