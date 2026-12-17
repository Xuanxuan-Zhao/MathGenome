import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.GaussianLaw
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.AmplitudeProduct

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace ArithmeticShiftLaws.FilteredSignLawSpec

open ResidueSpecs

noncomputable section

def cutoff (j : ℕ) : ℕ+ := ⟨j + 1, Nat.succ_pos j⟩

def sign (x : ℝ) : ℂ := if x < 0 then -1 else 1

def signRow (N n : ℕ) : ℂ := sign (CountRowsSpec.centeredOmega N n)

/-- The one-site sign law, realized by the sign of a standard normal. -/
def signMeasure : Measure ℂ := (gaussianReal 0 1).map sign

instance : IsProbabilityMeasure signMeasure :=
  by unfold signMeasure; infer_instance

def fairSignStatement : Prop :=
  signMeasure {-1} = 1 / 2 ∧ signMeasure {1} = 1 / 2

abbrev Marked (E : Type*) := profiniteIntValue × ℝ × E

/-- Independent signs at the integer sites, independent also of the two marks. -/
def signSource : ProbabilityMeasure ((profiniteIntValue × ℝ) × (ℤ → ℂ)) :=
  ⟨residuePositionLawValue.toMeasure.prod (Measure.infinitePi fun _ : ℤ => signMeasure),
    inferInstance⟩

def liftLaw (N : ℕ+) : ProbabilityMeasure (Marked (ℤ × ℕ+ → ℂ)) :=
  (CoreSpec.uniformPrefix N.val N.pos).map fun n =>
    (diagonalValue n, (n : ℝ) / (N.val : ℝ), fun i =>
      if (i.2.val : ℤ) ∣ (n : ℤ) + i.1 then
        CoreSpec.signedExtension 1 (fun m => signRow N.val (m / i.2.val)) ((n : ℤ) + i.1)
      else 0)

def liftTarget : ProbabilityMeasure (Marked (ℤ × ℕ+ → ℂ)) :=
  signSource.map fun x =>
    (x.1.1, x.1.2, fun i =>
      if residueValue i.2.val (translateValue i.1 x.1.1) = 0 then x.2 i.1 else 0)

def liftedSignConvergenceStatement : Prop :=
  Tendsto (fun j => liftLaw (cutoff j)) atTop (𝓝 liftTarget)

def filteredLaw (J : ℕ → ℂ) (N : ℕ+) : ProbabilityMeasure (Marked (ℤ → ℂ)) :=
  (CoreSpec.uniformPrefix N.val N.pos).map fun n =>
    (diagonalValue n, (n : ℝ) / (N.val : ℝ), fun h =>
      CoreSpec.signedExtension 0 (CoreSpec.dirichletConvolution J (signRow N.val))
        ((n : ℤ) + h))

def filteredTarget (J : ℕ → ℂ) : ProbabilityMeasure (Marked (ℤ → ℂ)) :=
  signSource.map fun x =>
    (x.1.1, x.1.2, fun h => AmplitudeProductSpec.amplitude J (translateValue h x.1.1) * x.2 h)

def filteredSignConvergenceStatement : Prop :=
  ∀ (J : ℕ → ℂ), CoreSpec.IsMultiplicative J → TailCriteriaSpec.PrimeTailCriterion J →
    Tendsto (fun j => filteredLaw J (cutoff j)) atTop (𝓝 (filteredTarget J))

abbrev signRowType := type_of% @signRow
abbrev filteredLawType := type_of% @filteredLaw
abbrev filteredTargetType := type_of% @filteredTarget
abbrev liftLawType := type_of% @liftLaw
abbrev liftTargetType := type_of% @liftTarget

end
end ArithmeticShiftLaws.FilteredSignLawSpec
