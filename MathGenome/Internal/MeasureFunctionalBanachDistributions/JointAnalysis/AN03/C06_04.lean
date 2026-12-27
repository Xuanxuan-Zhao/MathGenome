import MathGenome.Internal.RealAnalysis.D11.Ch18.RadonSigmaFiniteInner
import MathGenome.Internal.RealAnalysis.D11.Ch18.SecondCountableBorelRegular

open Set MeasureTheory TopologicalSpace
open scoped ENNReal
universe u

namespace JointAnalysis.AN03.C06_04

theorem innerRegularOfCountableUnion :
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (μ : @Measure X (borel X)), D11.Ch18.isRadon μ →
    ∀ E : Set X, MeasurableSet[borel X] E →
      (∃ A : ℕ → Set X,
        (∀ n, MeasurableSet[borel X] (A n) ∧ μ (A n) < ∞) ∧ (⋃ n, A n) = E) →
      μ E = ⨆ (K : Set X) (_ : K ⊆ E) (_ : IsCompact K), μ K := by
  intro X _ _ _ μ hμ E hE hcover
  exact D11.Ch18.RadonSigmaFiniteInner.countable_union_inner_regular μ hμ E hE hcover

theorem sigmaCompactRadon :
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SigmaCompactSpace X] (μ : @Measure X (borel X)), D11.Ch18.isRadon μ →
    SigmaFinite μ ∧ ∀ E : Set X, MeasurableSet[borel X] E →
      μ E = ⨆ (K : Set X) (_ : K ⊆ E) (_ : IsCompact K), μ K := by
  intro X _ _ _ _ μ hμ
  obtain ⟨hσ, _, hinner⟩ := D11.Ch18.RadonSigmaFiniteInner.sigmaCompact_regular μ hμ
  exact ⟨hσ, hinner⟩

theorem secondCountableCompactFinite :
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] (μ : @Measure X (borel X)),
    (∀ K, IsCompact K → μ K < ∞) →
    SigmaFinite μ ∧ D11.Ch18.isRadon μ ∧ ∀ E : Set X, MeasurableSet[borel X] E →
      μ E = ⨆ (K : Set X) (_ : K ⊆ E) (_ : IsCompact K), μ K := by
  intro X _ _ _ _ μ hfin
  exact D11.Ch18.SecondCountableBorelRegular.second_countable_regular μ hfin

end JointAnalysis.AN03.C06_04
