import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.InternalMass
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C01_04

open Set MeasureTheory MeasurableSpace D11.Ch02.PremeasureAgreement
open scoped ENNReal
namespace JointAnalysis.Loeb.Expected
universe u

def finiteSubcover : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : Type u} [Nonempty S] {Ω : InternalSet U S}
    (M : InternalMass U Ω), IsFree U →
    ∀ E ∈ M.algebra, ∀ F : ℕ → Set (realize Ω), (∀ n, F n ∈ M.algebra) →
      E ⊆ ⋃ n, F n → ∃ I : Finset ℕ, E ⊆ ⋃ n ∈ I, F n

def costPremeasure : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : Type u} [Nonempty S] {Ω : InternalSet U S}
    (M : InternalMass U Ω), IsFree U →
    ∃ h : IsSetAlgebra M.algebra, ∃ p : Premeasure M.algebra h,
      ∀ A : M.algebra, p.value A = M.cost A.val

def costExtension : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : Type u} [Nonempty S] {Ω : InternalSet U S}
    (M : InternalMass U Ω), IsFree U →
    ∃ ν : @Measure (realize Ω) (generateFrom M.algebra),
      ν univ < ∞ ∧ (∀ A ∈ M.algebra, ν A = M.cost A) ∧
      (∀ ρ : @Measure (realize Ω) (generateFrom M.algebra),
        (∀ A ∈ M.algebra, ρ A = M.cost A) → ρ = ν) ∧
      ∀ E : Set (realize Ω), ν E =
        ⨅ (F : ℕ → Set (realize Ω)) (_ : ∀ n, F n ∈ M.algebra)
          (_ : E ⊆ ⋃ n, F n), ∑' n, M.cost (F n)

end JointAnalysis.Loeb.Expected
