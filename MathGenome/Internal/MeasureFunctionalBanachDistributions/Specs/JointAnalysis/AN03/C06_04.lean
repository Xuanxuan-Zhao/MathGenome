import MathGenome.Internal.RealAnalysis.D11.Ch18.RadonPredicates

open Set MeasureTheory TopologicalSpace
open scoped ENNReal
universe u

namespace Specs.JointAnalysis.AN03.C06_04

def innerRegularOfCountableUnion : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (μ : @Measure X (borel X)), D11.Ch18.isRadon μ →
    ∀ E : Set X, MeasurableSet[borel X] E →
      (∃ A : ℕ → Set X,
        (∀ n, MeasurableSet[borel X] (A n) ∧ μ (A n) < ∞) ∧ (⋃ n, A n) = E) →
      μ E = ⨆ (K : Set X) (_ : K ⊆ E) (_ : IsCompact K), μ K

def sigmaCompactRadon : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SigmaCompactSpace X] (μ : @Measure X (borel X)), D11.Ch18.isRadon μ →
    SigmaFinite μ ∧ ∀ E : Set X, MeasurableSet[borel X] E →
      μ E = ⨆ (K : Set X) (_ : K ⊆ E) (_ : IsCompact K), μ K

def secondCountableCompactFinite : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] (μ : @Measure X (borel X)),
    (∀ K, IsCompact K → μ K < ∞) →
    SigmaFinite μ ∧ D11.Ch18.isRadon μ ∧ ∀ E : Set X, MeasurableSet[borel X] E →
      μ E = ⨆ (K : Set X) (_ : K ⊆ E) (_ : IsCompact K), μ K

end Specs.JointAnalysis.AN03.C06_04
