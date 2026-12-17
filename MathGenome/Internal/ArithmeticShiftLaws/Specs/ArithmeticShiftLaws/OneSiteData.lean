import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.EulerMeans
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PhaseClass

open Filter
open scoped BigOperators

namespace ArithmeticShiftLaws.OneSiteDataSpec

open CoreSpec PhaseClassSpec EulerMeansSpec

/-- A bounded continuous test of finitely many tight observations at the same
sample point can be averaged to arbitrary limiting accuracy using finite Euler
integrals. The window and the bounds on the phase expansion are fixed at each
accuracy, while the coefficients and prime-power phases may vary with the row. -/
def oneSiteDataStatement : Prop :=
  ∀ (k : ℕ) {A : Fin k → Type*}
    [∀ i, CommRing (A i)] [∀ i, Algebra ℂ (A i)] [∀ i, FiniteDimensional ℂ (A i)]
    (V : ∀ i, ℕ → A i), (∀ i, IsMultiplicative (V i)) →
    ∀ (N : ℕ → ℕ) (hN : IsCutoffSequence N) (L : ∀ i, ℕ → A i →ₗ[ℂ] ℂ),
    (∀ i, IsTight N hN (fun j n => L i j (V i n))) →
    ∀ (ψ : BoundedContinuousFunction (Fin k → ℂ) ℂ) (ε : ℝ), 0 < ε →
      ∃ (M : ℕ) (δ : ℝ) (w : ℝ → ℝ)
        (c : ℕ → Fin M → ℂ) (v : ℕ → Fin M → Phase),
        0 < δ ∧ δ < 1 / 4 ∧ IsWindow δ w ∧
        (∀ j a, ‖c j a‖ ≤ (M : ℝ)) ∧ (∀ j a, IsMultiplicative (v j a)) ∧
        limsup (fun j => prefixAverage (N j) (fun n =>
          ‖ψ (fun i => L i j (V i n)) - ∑ a, c j a * (v j a n : ℂ)‖)) atTop < ε ∧
        limsup (fun j =>
          ‖prefixAverage (N j) (fun n => ψ (fun i => L i j (V i n))) -
            ∑ a, c j a * truncatedMean (N j) (v j a) w‖) atTop < ε

end ArithmeticShiftLaws.OneSiteDataSpec
