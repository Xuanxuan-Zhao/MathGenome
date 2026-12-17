import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Core
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.Order.LiminfLimsup

open Filter MeasureTheory
open scoped BigOperators

namespace ArithmeticShiftLaws.PhaseClassSpec

open CoreSpec

/-- Uniform norm tails under the common positive-prefix sampling law. -/
def IsTight {E : Type*} [Norm E] (N : ℕ → ℕ) (hN : IsCutoffSequence N)
    (X : ℕ → ℕ → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ j : ℕ,
    (uniformPrefix (N j) (hN.1 j) : Measure ℕ) {n | K < ‖X j n‖} < ENNReal.ofReal ε

/-- A single bound for the scalar row values on the positive integers. -/
def IsUniformlyBounded (T : ℕ → ℕ → ℂ) : Prop :=
  ∃ B : ℝ, ∀ j n : ℕ, 0 < n → ‖T j n‖ ≤ B

/-- Approximation in ordinary prefix mean by a uniformly bounded number of phases,
with the same bound on coefficient moduli. The witnesses may vary with the row. -/
def IsPhaseApproximable (N : ℕ → ℕ) (T : ℕ → ℕ → ℂ) : Prop :=
  IsUniformlyBounded T ∧
    ∀ ε : ℝ, 0 < ε → ∃ (M : ℕ) (c : ℕ → Fin M → ℂ) (v : ℕ → Fin M → Phase),
      (∀ j a, ‖c j a‖ ≤ (M : ℝ)) ∧
      (∀ j a, IsMultiplicative (v j a)) ∧
      limsup (fun j => prefixAverage (N j) (fun n =>
        ‖T j n - ∑ a : Fin M, c j a * (v j a n : ℂ)‖)) atTop < ε

/-- The one-site test requirement for the phase approximation class. -/
def PhaseApproximationTests {E : Type*} [TopologicalSpace E]
    (N : ℕ → ℕ) (X : ℕ → ℕ → E) : Prop :=
  ∀ ψ : BoundedContinuousFunction E ℂ, IsPhaseApproximable N (fun j n => ψ (X j n))

/-- Tightness and phase approximation after every bounded continuous complex test. -/
def InPhaseApproximationClass {E : Type*} [NormedAddCommGroup E]
    (N : ℕ → ℕ) (hN : IsCutoffSequence N) (X : ℕ → ℕ → E) : Prop :=
  IsTight N hN X ∧ PhaseApproximationTests N X

abbrev IsTightType := type_of% @IsTight
abbrev IsUniformlyBoundedType := type_of% @IsUniformlyBounded
abbrev IsPhaseApproximableType := type_of% @IsPhaseApproximable
abbrev PhaseApproximationTestsType := type_of% @PhaseApproximationTests
abbrev InPhaseApproximationClassType := type_of% @InPhaseApproximationClass

end ArithmeticShiftLaws.PhaseClassSpec
