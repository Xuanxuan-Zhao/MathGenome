import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D05_04

open Function Set MeasureTheory MeasurableSpace
open scoped symmDiff
namespace JointAnalysis.Loeb.Expected
universe u v

def internalRepresentative : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : Type u} [Nonempty S] {Ω : InternalSet U S}
    (M : InternalMass U Ω), IsFree U →
    ∀ ν : @Measure (realize Ω) (generateFrom M.algebra),
    (∀ A ∈ M.algebra, ν A = M.cost A) →
    ∀ E : Set (realize Ω),
    MeasurableSet[eventuallyMeasurableSpace (generateFrom M.algebra) (ae ν)] E →
    ∃ C ∈ M.algebra, ν.completion (C ∆ E) = 0

def internalPartition : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : Type u} [Nonempty S] {Ω : InternalSet U S}
    (M : InternalMass U Ω), IsFree U →
    ∀ ν : @Measure (realize Ω) (generateFrom M.algebra),
    (∀ A ∈ M.algebra, ν A = M.cost A) →
    ∀ (I : Type v) [Finite I] (E : I → Set (realize Ω)),
    (∀ i, MeasurableSet[eventuallyMeasurableSpace (generateFrom M.algebra) (ae ν)] (E i)) →
    Pairwise (Disjoint on E) → (⋃ i, E i) = univ →
    ∃ C : I → Set (realize Ω), (∀ i, C i ∈ M.algebra) ∧
      Pairwise (Disjoint on C) ∧ (⋃ i, C i) = univ ∧
      ∀ i, ν.completion (C i ∆ E i) = 0

end JointAnalysis.Loeb.Expected
