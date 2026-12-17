import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Polynomial
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ResidueSampling

open Filter MeasureTheory
open scoped Topology BigOperators

namespace ComplexShiftLimits.JointTaylorSpec

open ShiftSpec PolynomialSpec ResidueSpec ResidueSamplingSpec

noncomputable section

/-- Separation at each lower degree, with exponents extended by zero to the
moving entries that do not have a lower coefficient at that degree. -/
def IsSeparated {m : ℕ} (D : ℕ) (d : Fin m → Positive)
    (N : ℕ → Positive) (τ : ℕ → Fin m → ℝ) : Prop :=
  ∀ a < D, ∀ l : Fin m → ℤ, l ≠ 0 →
    (∀ i, (d i : ℕ) ≤ a → l i = 0) →
    Tendsto (fun j =>
      |∑ i, (l i : ℝ) * τ j i| / ((N j : ℕ) : ℝ) ^ a) atTop atTop

/-- The lower angular coefficients for the whole family, including degree zero. -/
abbrev LowerIndex {m : ℕ} (d : Fin m → Positive) :=
  Σ i : Fin m, Fin (d i : ℕ)

/-- The independent uniform angles use one coordinate for each entry and degree. -/
def inputLaw {m : ℕ} (d : Fin m → Positive) :
    ProbabilityMeasure ((ProfiniteInt × ℝ) × (LowerIndex d → ℝ)) :=
  ⟨(residuePositionLaw : Measure _).prod
    (Measure.pi fun _ : LowerIndex d => (uniformAngle : Measure ℝ)), inferInstance⟩

/-- The fixed entries and the polynomial entries all use the same position. -/
def limitLaw {b m : ℕ} (d : Fin m → Positive) (β : Fin m → ℝ)
    (t : Fin b → ℝ) (η : Fin b → Circle) : MarkedLaw (Fin b ⊕ Fin m → Circle) :=
  (inputLaw d).map fun x =>
    (x.1.1, x.1.2, fun h i => Sum.elim
      (fun k => fixedPhasePath (t k) (η k) x.1.2 h)
      (fun k => polynomialPhasePath (d k) (β k) x.1.2 (fun a => x.2 ⟨k, a⟩) h) i)

/-- The exact bounded twists and the varying moving twists carry the respective
deterministic rotations on positive arguments. -/
def row {b m : ℕ} (t : Fin b → ℝ) (τ : Fin m → ℝ)
    (c : Fin b → Circle) (ρ : Fin m → Circle) : Path (Fin b ⊕ Fin m → Circle) :=
  extend fun n i => Sum.elim (fun k => c k * twist (t k) n.val)
    (fun k => ρ k * twist (τ k) n.val) i

def jointTaylorStatement : Prop :=
  ∀ {b m : ℕ} (D : ℕ) (N : ℕ → Positive)
    (d : Fin m → Positive) (β : Fin m → ℝ) (τ : ℕ → Fin m → ℝ)
    (t : Fin b → ℝ) (c : ℕ → Fin b → Circle) (η : Fin b → Circle)
    (ρ : ℕ → Fin m → Circle),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    (∀ i, (d i : ℕ) ≤ D) →
    (∀ i, HasPolynomialScale (d i) (β i) N (fun j => τ j i)) →
    IsSeparated D d N τ →
    (∀ k, Tendsto (fun j => c j k * twist (t k) (N j : ℕ)) atTop (𝓝 (η k))) →
    IsMarkedShiftLimitAlong (fun j => row t (τ j) (c j) (ρ j)) N (limitLaw d β t η)

end
end ComplexShiftLimits.JointTaylorSpec
