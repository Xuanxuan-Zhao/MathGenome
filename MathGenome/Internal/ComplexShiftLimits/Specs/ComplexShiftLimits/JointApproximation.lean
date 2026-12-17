import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

open Filter MeasureTheory TopologicalSpace
open scoped Topology

namespace ComplexShiftLimits.JointApproximationSpec

/-- Adjoin an observation using continuous readings of the retained coordinate.
The residue applications take `R` to be the profinite integers and the readings
to factor through finite quotients. The topology on `R` stays fixed. -/
def jointApproximation : Prop :=
  ∀ {Ω : ℕ → Type} {Ω₀ A R E : Type}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω₀]
    [TopologicalSpace A] [PseudoMetrizableSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace R] [PseudoMetrizableSpace R] [SecondCountableTopology R]
    [MeasurableSpace R] [BorelSpace R]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : ∀ n, Measure (Ω n)) (μ₀ : Measure Ω₀)
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure μ₀]
    (X : ∀ n, Ω n → A × R) (X₀ : Ω₀ → A × R)
    (Y : ∀ n, Ω n → E) (Y₀ : Ω₀ → E) (F : ℕ → R → E),
    (∀ b, Continuous (F b)) →
    (∀ n, AEMeasurable (Y n) (μ n)) →
    AEMeasurable Y₀ μ₀ →
    TendstoInDistribution X atTop X₀ μ μ₀ →
    TendstoInMeasure μ₀ (fun b ω => F b (X₀ ω).2) atTop Y₀ →
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun b => limsup (fun n => (μ n).real {ω | ε < dist (Y n ω) (F b (X n ω).2)})
        atTop) atTop (𝓝 0)) →
    TendstoInDistribution (fun n ω => (X n ω, Y n ω)) atTop
      (fun ω => (X₀ ω, Y₀ ω)) μ μ₀

end ComplexShiftLimits.JointApproximationSpec
