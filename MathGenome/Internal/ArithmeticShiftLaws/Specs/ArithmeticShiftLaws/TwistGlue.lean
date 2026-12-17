import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ShiftLaw
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Filter MeasureTheory
open scoped Topology

namespace ArithmeticShiftLaws.TwistGlueSpec

noncomputable section

/-- The phase (n^{it}) on positive integers. The signed extension specifies
its default separately. -/
def archimedeanTwist (t : ℝ) (n : ℕ) : Circle :=
  Circle.exp (t * Real.log (n : ℝ))

abbrev archimedeanTwistType := type_of% archimedeanTwist

/-- A single finite time interval works for every target on the old primes. -/
def primeTwistCover : Prop :=
  ∀ (Q : Finset ℕ), CoreSpec.IsPrimeSet Q → ∀ ε : ℝ, 0 < ε →
    ∃ T : ℝ, 0 ≤ T ∧ ∀ z : Q → Circle,
      ∃ t : ℝ, t ∈ Set.Icc 0 T ∧ ∀ p : Q,
        dist (archimedeanTwist t p.val) (z p) < ε

/-- Glue all components on one common subsequence of the given cutoffs. -/
def glueTwists : Prop :=
  ∀ (l : ℕ) (N : ℕ → ℕ) (rows : ℕ → Fin l → CoreSpec.Phase),
    CoreSpec.IsCutoffSequence N →
    (∀ k i, CoreSpec.IsCompletelyMultiplicative (rows k i)) →
    ∃ (φ : ℕ → ℕ) (g : Fin l → CoreSpec.Phase) (t : ℕ → Fin l → ℝ),
      StrictMono φ ∧ (∀ i, CoreSpec.IsCompletelyMultiplicative (g i)) ∧
      (∀ j i, |t j i| ≤ (N (φ j) : ℝ) / ((j : ℝ) + 1)) ∧
      ∀ i, Tendsto (fun j => CoreSpec.prefixAverage (N (φ j)) fun n =>
        dist (g i n) (rows (φ j) i n * archimedeanTwist (t j i) n)) atTop (𝓝 0)

/-- Every weak limit of the jointly sampled twists is supported on constant paths. -/
def constantTwistLimits : Prop :=
  ∀ (l : ℕ) (N : ℕ → ℕ+) (t : ℕ → Fin l → ℝ) (default : Fin l → Circle)
    (μ : ShiftLawSpec.ProcessLaw (Fin l → Circle)),
    (∀ i, Tendsto (fun j => |t j i| / (N j : ℕ)) atTop (𝓝 0)) →
    ShiftLawSpec.IsJointShiftLimit default (fun j i => archimedeanTwist (t j i)) N μ →
    ∀ᵐ x ∂(μ : Measure (ShiftLawSpec.Path (Fin l → Circle))), ∀ h : ℤ, x h = x 0

end
end ArithmeticShiftLaws.TwistGlueSpec
