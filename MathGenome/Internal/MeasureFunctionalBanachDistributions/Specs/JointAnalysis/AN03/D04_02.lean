import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D04_01
import Mathlib.MeasureTheory.Constructions.Polish.Basic

universe u

namespace Specs.JointAnalysis.AN03.D04_02

def continuous_surjection : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [PolishSpace X] [Nonempty X],
    ∃ f : (ℕ → ℕ) → X, Continuous f ∧ Function.Surjective f

def analyticSet_iff_range : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] {A : Set X}, A.Nonempty →
    (D04_01.analyticSetValue A ↔ ∃ f : (ℕ → ℕ) → X, Continuous f ∧ Set.range f = A)

def analyticSet_iff_mathlib : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] (A : Set X),
    D04_01.analyticSetValue A ↔ MeasureTheory.AnalyticSet A

end Specs.JointAnalysis.AN03.D04_02
