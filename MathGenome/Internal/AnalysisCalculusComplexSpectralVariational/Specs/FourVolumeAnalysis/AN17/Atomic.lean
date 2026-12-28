import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open MeasureTheory Set Metric Function

namespace Specs.FourVolumeAnalysis.AN17

/-- X may in particular be the compact subtype given by the closure of Ω. -/
def smallPieces : Prop :=
  ∀ {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ],
    let D := {x : X | 0 < μ {x}}
    D.Countable ∧ ∀ δ : ℝ, 0 < δ →
      (∃ r : ℝ, 0 < r ∧ ∀ x : X, μ.real (ball x r ∩ Dᶜ) ≤ δ) ∧
      ∃ (n : ℕ) (P : Fin n → Set X), Pairwise (Disjoint on P) ∧
        (⋃ i, P i) = Dᶜ ∧ ∀ i, MeasurableSet (P i) ∧ μ.real (P i) ≤ δ

def atomicDefect : Prop :=
  ∀ {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (S q : ℝ), 0 < S → 2 < q →
    (∀ F : Set X, MeasurableSet F → ν.real F ≤ S ^ (-q / 2) * μ.real F ^ (q / 2)) →
    ∃ A : Set X, A.Countable ∧
      (∀ x ∈ A, 0 < ν.real {x} ∧ S * ν.real {x} ^ (2 / q) ≤ μ.real {x}) ∧
      ν = Measure.sum (fun x : A => ν {x.val} • Measure.dirac x.val)

end Specs.FourVolumeAnalysis.AN17
