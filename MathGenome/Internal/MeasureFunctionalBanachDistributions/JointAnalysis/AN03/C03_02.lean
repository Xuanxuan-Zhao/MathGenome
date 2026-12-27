import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C03_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C03_01
import MathGenome.Internal.RealAnalysis.D11.Ch14.Hahn
import MathGenome.Internal.RealAnalysis.D11.Ch14.TotalVariation

open MeasureTheory Set
open scoped ENNReal

universe u v
open D11.Ch14 D11.Ch14.ScalarInterfaces
namespace JointAnalysis.AN03.C03_02

theorem hahn {X : Type u} [MeasurableSpace X] (ν : SignedMeasure X) :
    ∃ P N : Set X, (MeasurableSet P ∧ ∀ A, MeasurableSet A → A ⊆ P → 0 ≤ ν A) ∧
      (MeasurableSet N ∧ ∀ B, MeasurableSet B → B ⊆ N → ν B ≤ 0) ∧
      Disjoint P N ∧ P ∪ N = univ :=
  Hahn.hahn_exists ν

theorem jordan {X : Type u} [MeasurableSpace X] (ν : SignedMeasure X) :
    ∃ μ η : Measure X, IsFiniteMeasure μ ∧ IsFiniteMeasure η ∧ μ ⟂ₘ η ∧
      (∀ E, MeasurableSet E → ν E = (μ E).toReal - (η E).toReal) ∧
      ν.variation = μ + η ∧
      (∀ P N : Set X,
        (MeasurableSet P ∧ ∀ A, MeasurableSet A → A ⊆ P → 0 ≤ ν A) →
        (MeasurableSet N ∧ ∀ B, MeasurableSet B → B ⊆ N → ν B ≤ 0) →
        Disjoint P N → P ∪ N = univ → ∀ E, MeasurableSet E →
          (μ E).toReal = ν (E ∩ P) ∧ (η E).toReal = -ν (E ∩ N)) ∧
      (∀ a b : Measure X, IsFiniteMeasure a → IsFiniteMeasure b → a ⟂ₘ b →
        (∀ E, MeasurableSet E → ν E = (a E).toReal - (b E).toReal) →
        a = μ ∧ b = η) := by
  obtain ⟨hs, he⟩ := Jordan.jordan_decomposition ν
  refine ⟨Jordan.positivePart ν, Jordan.negativePart ν, inferInstance, inferInstance,
    (positiveSingular_native_iff _ _).mp hs, he,
    TotalVariation.signed_totalVariation_eq_jordan ν, ?_, ?_⟩
  · intro P N hp hn hd hu E hE
    obtain ⟨h₁, h₂⟩ := Jordan.jordan_hahn_formula ν P N hp hn hd hu E hE
    rw [h₁, h₂, ENNReal.toReal_ofReal (hp.2 _ (hE.inter hp.1) inter_subset_right),
      ENNReal.toReal_ofReal (neg_nonneg.mpr (hn.2 _ (hE.inter hn.1) inter_subset_right))]
    exact ⟨rfl, rfl⟩
  · intro a b ha hb hab h
    exact Jordan.jordan_unique ν a b ((positiveSingular_native_iff a b).mpr hab) h

theorem complex_parts {X : Type u} [MeasurableSpace X] (ν : ComplexMeasure X) :
    (∃ r i : SignedMeasure X, ∀ E : Set X, r E = (ν E).re ∧ i E = (ν E).im) ∧
      IsFiniteMeasure ν.variation :=
  ⟨⟨ν.re, ν.im, fun _ => ⟨rfl, rfl⟩⟩, TotalVariation.complex_finite ν⟩

theorem variation_laws {X : Type u} [MeasurableSpace X] {K : Type v} [NormedAddCommGroup K]
    (ν : VectorMeasure X K) :
    ν.variation ∅ = 0 ∧ (∀ E : Set X, 0 ≤ ν.variation E) ∧
      ∀ E : ℕ → Set X, (∀ i, MeasurableSet (E i)) →
        (Pairwise fun i j => Disjoint (E i) (E j)) →
        ν.variation (⋃ i, E i) = ∑' i, ν.variation (E i) :=
  ⟨measure_empty, fun _ => bot_le, fun _ hm hd => measure_iUnion hd hm⟩

end JointAnalysis.AN03.C03_02
