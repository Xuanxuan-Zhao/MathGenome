import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Entropy
import Mathlib.Dynamics.Ergodic.Ergodic

/-!
The path laws are those of `ShiftLimits.ProcessSpec`. The entropy rates in bits,
completed observation and kernel fields, completed past, future and two-sided tails,
and the maximal zero-entropy field are those of `ComplexShiftLimits.EntropySpec`.
-/

namespace ArithmeticShiftLaws.ConditionalLawSpec

open MeasureTheory
open ShiftLimits.ProcessSpec
open ComplexShiftLimits.EntropySpec
open scoped Function

universe u v

noncomputable section

/-- A conditional product joining with first coordinate the background and second
coordinate the observation. The conditioning field sees the entire background path.
Each site contributes one law on the whole letter alphabet. -/
def isConditionalProductJoiningValue.{a, e} {A : Type a} {E : Type e}
    [MeasurableSpace A] [MeasurableSpace E] [StandardBorelSpace A] [StandardBorelSpace E]
    (joint : ProcessLaw (A × E))
    (K : Path (A × E) → Path (ProbabilityMeasure E)) : Prop :=
  let μ : Measure (Path (A × E)) := joint
  let G := observedField μ (fun x i => (x i).1) Set.univ
  Stationary joint ∧ processEntropy (firstProcessMarginal joint) = 0 ∧
    (∀ i : ℤ, @IsConditionalLaw _ _ MeasurableSpace.pi _ μ G
      (fun x => (x i).2) (fun x => K x i)) ∧
    ∀ J : Finset ℤ,
      @IsConditionalLaw _ _ MeasurableSpace.pi _ μ G
        (fun x (i : J) => (x i).2) (finiteKernelProduct K J)

/-- An observation law has the conditional product property if it admits a stationary
joining with a zero-entropy background whose conditional laws factor over sites.
The background alphabet ranges over standard Borel spaces in universe `v`. -/
def hasConditionalProductValue {E : Type u} [MeasurableSpace E] [StandardBorelSpace E]
    (law : ProcessLaw E) : Prop :=
  ∃ (A : Type v) (mA : MeasurableSpace A) (_ : @StandardBorelSpace A mA)
    (joint : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E)),
    secondProcessMarginal joint = law ∧ isConditionalProductJoiningValue joint K

/-- Shift invariance and the zero-one law for invariant events modulo null sets. -/
def isErgodicValue {E : Type u} [MeasurableSpace E] (law : ProcessLaw E) : Prop :=
  Ergodic (shift : Path E → Path E) (law : Measure (Path E))

/-- Ergodicity for every positive iterate of the shift. -/
def isTotallyErgodicValue {E : Type u} [MeasurableSpace E] (law : ProcessLaw E) : Prop :=
  ∀ n : ℕ+, Ergodic ((shift : Path E → Path E)^[n.val]) (law : Measure (Path E))

/-- Ergodicity of the diagonal shift on two independent copies of the path. -/
def isWeaklyMixingValue {E : Type u} [MeasurableSpace E] (law : ProcessLaw E) : Prop :=
  let μ : Measure (Path E) := law
  Ergodic (fun xy : Path E × Path E => (shift xy.1, shift xy.2)) (μ.prod μ)

set_option linter.checkUnivs false in
abbrev IsConditionalProductJoiningType := type_of% @isConditionalProductJoiningValue
abbrev HasConditionalProductType := type_of% @hasConditionalProductValue
abbrev IsErgodicType := type_of% @isErgodicValue
abbrev IsTotallyErgodicType := type_of% @isTotallyErgodicValue
abbrev IsWeaklyMixingType := type_of% @isWeaklyMixingValue

end

end ArithmeticShiftLaws.ConditionalLawSpec
