import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.InternalMass
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C01_05

open Set MeasureTheory MeasurableSpace
open scoped ENNReal
namespace JointAnalysis.Loeb.Expected
universe u

def loebExtension : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : Type u} [Nonempty S] {Ω : InternalSet U S}
    (M : InternalMass U Ω), IsFree U →
    ∃ ν : @Measure (realize Ω) (generateFrom M.algebra),
      ν univ < ∞ ∧ (∀ A ∈ M.algebra, ν A = M.cost A) ∧
      (∀ ρ : @Measure (realize Ω) (generateFrom M.algebra),
        (∀ A ∈ M.algebra, ρ A = M.cost A) → ρ = ν) ∧
      ν.completion.toOuterMeasure = @Measure.toOuterMeasure _ (generateFrom M.algebra) ν ∧
      (∀ E : Set (realize Ω), ν.completion E =
        ⨅ B ∈ M.algebra, ⨅ (_ : E ⊆ B), M.cost B) ∧
      ∀ E : Set (realize Ω),
        MeasurableSet[eventuallyMeasurableSpace (generateFrom M.algebra) (ae ν)] E ↔
        ∀ ε : ℝ, 0 < ε → ∃ A ∈ M.algebra, ∃ B ∈ M.algebra,
          A ⊆ E ∧ E ⊆ B ∧ M.cost (B \ A) < ENNReal.ofReal ε

end JointAnalysis.Loeb.Expected
