import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PhaseClass
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ShiftLaw

open Filter MeasureTheory
open scoped BigOperators

namespace ArithmeticShiftLaws.ReducedSumSpec

open CoreSpec PhaseClassSpec ShiftLawSpec

/-- Linear independence on the domain of positive integers. -/
def reducedSumTightStatement : Prop :=
  ∀ {r : ℕ} (m : Fin r → ℕ → ℂ),
    (∀ i, IsMultiplicative (m i)) →
    LinearIndependent ℂ (fun i (n : ℕ+) => m i n) →
    ∀ (N : ℕ → ℕ) (hN : IsCutoffSequence N) (c : ℕ → Fin r → ℂ),
      IsTight N hN (fun j n => ∑ i, c j i * m i n) →
      ∀ i, IsTight N hN (fun j n => c j i * m i n)

/-- Sum the coordinates at each site of a joint path of summands. -/
def sitewiseSum {r : ℕ} (x : Path (Fin r → ℂ)) : Path ℂ :=
  fun h => ∑ i, x h i

abbrev sitewiseSumType := type_of% @sitewiseSum

/-- Both sets of limits use subsequences of the same prescribed cutoffs. -/
def reducedSumShiftLimitsStatement : Prop :=
  ∀ {r : ℕ} (m : Fin r → ℕ → ℂ),
    (∀ i, IsMultiplicative (m i)) →
    LinearIndependent ℂ (fun i (n : ℕ+) => m i n) →
    ∀ (N : ℕ → ℕ+) (c : Fin r → ℂ), (∀ i, c i ≠ 0) →
    ∀ (d : ℂ) (e : Fin r → ℂ) (μ : ProcessLaw ℂ),
      IsOrdinaryShiftLimit d (fun _ n => ∑ i, c i * m i n) N μ ↔
      ∃ ν, IsJointShiftLimit e (fun _ i n => c i * m i n) N ν ∧ μ = ν.map sitewiseSum

/-- In the cancellation example neither summand is tight. -/
def reducedSumCounterexampleStatement : Prop :=
  IsMultiplicative (fun n : ℕ => (n : ℂ)) ∧
    ¬ LinearIndependent ℂ (fun (_ : Fin 2) (n : ℕ+) => ((n : ℕ) : ℂ)) ∧
    ∀ (N : ℕ → ℕ) (hN : IsCutoffSequence N),
      IsTight N hN (fun _ n => (n : ℂ) - (n : ℂ)) ∧
      ¬ IsTight N hN (fun _ n => (n : ℂ)) ∧
      ¬ IsTight N hN (fun _ n => -(n : ℂ))

end ArithmeticShiftLaws.ReducedSumSpec
