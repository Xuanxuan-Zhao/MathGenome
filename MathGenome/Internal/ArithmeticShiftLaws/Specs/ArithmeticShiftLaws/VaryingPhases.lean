import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.FixedProblem

open MeasureTheory

namespace ArithmeticShiftLaws.VaryingPhasesSpec

open CoreSpec ShiftLawSpec ResidueSpecs
set_option synthInstance.maxSize 512

local instance : PolishSpace Circle :=
  (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace

/-- At each site, keep the finite tuple and its lifts by every fixed positive divisor. -/
abbrev LiftedPhaseLetter (k : ℕ) := (Fin k → Circle) × (Fin k → ℕ+ → ℂ)

local instance (k : ℕ) : BorelSpace (LiftedPhaseLetter k) :=
  inferInstanceAs (BorelSpace ((Fin k → Circle) × (Fin k → ℕ+ → ℂ)))

noncomputable def liftedPhaseRow {k : ℕ} (v : Fin k → Phase) (n : ℕ) :
    LiftedPhaseLetter k :=
  (fun i => v i n, fun i d => divisibilityLift d (fun m => (v i m : ℂ)) n)

/-- Lemma 11.1 with the lifts, residue and rescaled position recorded at every site.
A single ordinary prefix draw supplies all coordinates. -/
def varyingPhaseProductStatement : Prop :=
  FixedProblemSpec.fixedPhaseProductValue →
  ∀ (k : ℕ) (v : ℕ → Fin k → Phase), (∀ j i, IsMultiplicative (v j i)) →
    ∀ (default : LiftedPhaseLetter k) (N : ℕ → ℕ+)
      (μ : ProcessLaw (profiniteIntValue × ℝ × LiftedPhaseLetter k)),
      IsExpandedMarkedShiftLimit default (fun j => liftedPhaseRow (v j)) N μ →
      ConditionalLawSpec.hasConditionalProductValue.{0, 0} μ

end ArithmeticShiftLaws.VaryingPhasesSpec
