import MathGenome.Internal.RealAnalysis.Specs.D11.Ch02.PremeasureAgreement

open Set MeasureTheory MeasurableSpace D11.Ch02.PremeasureAgreement
open scoped ENNReal

universe u

namespace Specs.JointAnalysis.AN03.C01_04

def premeasure_extension : Prop :=
  ∀ {X : Type u} {A : Set (Set X)} {hA : IsSetAlgebra A} (p : Premeasure A hA),
    ∃ m : OuterMeasure X,
      (∀ Q : Set X, m Q =
        ⨅ (F : ℕ → Set X) (hF : ∀ n, F n ∈ A) (_ : Q ⊆ ⋃ n, F n),
          ∑' n, p.value ⟨F n, hF n⟩) ∧
      (∀ s : A, ∀ Q : Set X, m Q = m (Q ∩ s.1) + m (Q \ s.1)) ∧
      (∀ s : A, m s.1 = p.value s) ∧
      ∃ μ : @Measure X (generateFrom A),
        (∀ E : Set X, MeasurableSet[generateFrom A] E → μ E = m E) ∧
        (∀ s : A, μ s.1 = p.value s) ∧
        ((∃ F : ℕ → A, (∀ n, p.value (F n) < ∞) ∧ (⋃ n, (F n).1) = univ) →
          ∀ ν : @Measure X (generateFrom A), (∀ s : A, ν s.1 = p.value s) → ν = μ)

end Specs.JointAnalysis.AN03.C01_04
