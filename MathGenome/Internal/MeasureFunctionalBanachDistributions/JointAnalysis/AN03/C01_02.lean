import MathGenome.Internal.RealAnalysis.D11.Ch01.MeasureBoundsContinuity
import MathGenome.Internal.RealAnalysis.D11.Ch01.GeneratorUniqueness
import Mathlib.MeasureTheory.Measure.Trim

open Set MeasureTheory Filter MeasurableSpace
open scoped ENNReal Topology

universe u

namespace JointAnalysis.AN03.C01_02

theorem continuity_from_below :
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) (E : ℕ → Set X) (A : Set X),
    (∀ n, MeasurableSet (E n)) → Monotone E → (⋃ n, E n) = A →
    Monotone (fun n => μ (E n)) ∧ (⨆ n, μ (E n)) = μ A ∧
      Tendsto (fun n => μ (E n)) atTop (𝓝 (μ A)) := by
  intro X m μ E A
  exact D11.Ch01.MeasureBoundsContinuity.continuity_from_below μ E A

theorem continuity_from_above :
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) (E : ℕ → Set X) (A : Set X),
    (∀ n, MeasurableSet (E n)) → Antitone E → (⋂ n, E n) = A →
    (∃ j, μ (E j) < ∞) →
    Antitone (fun n => μ (E n)) ∧ (⨅ n, μ (E n)) = μ A ∧
      Tendsto (fun n => μ (E n)) atTop (𝓝 (μ A)) := by
  intro X m μ E A
  exact D11.Ch01.MeasureBoundsContinuity.continuity_from_above μ E A

theorem agreement_on_generators :
  ∀ {X : Type u} [m : MeasurableSpace X] (μ ν : Measure X) (P : Set (Set X)),
    generateFrom P ≤ m → (∀ s ∈ P, ∀ t ∈ P, s ∩ t ∈ P) →
    (∀ s ∈ P, μ s = ν s) → ∀ E : ℕ → Set X, (∀ n, E n ∈ P) →
    Monotone E → (⋃ n, E n) = univ → (∀ n, μ (E n) < ∞) →
    ∀ A, MeasurableSet[generateFrom P] A → μ A = ν A := by
  intro X m μ ν P hm hP heq E hE hmono hcover hfin A hA
  have hagree : ∀ s ∈ P, μ.trim hm s = ν.trim hm s := by
    intro s hs
    have h : MeasurableSet[generateFrom P] s := measurableSet_generateFrom hs
    rw [trim_measurableSet_eq hm h, trim_measurableSet_eq hm h, heq s hs]
  have htrim : μ.trim hm = ν.trim hm := by
    refine D11.Ch01.GeneratorUniqueness.exhaustion_generator_uniqueness (m := generateFrom P)
      _ _ P rfl hP hagree E hE hmono hcover ?_
    intro n
    have h : MeasurableSet[generateFrom P] (E n) := measurableSet_generateFrom (hE n)
    rw [← hagree _ (hE n), trim_measurableSet_eq hm h]
    exact ⟨hfin n, hfin n⟩
  rw [← trim_measurableSet_eq (μ := μ) hm hA, htrim, trim_measurableSet_eq hm hA]

end JointAnalysis.AN03.C01_02
