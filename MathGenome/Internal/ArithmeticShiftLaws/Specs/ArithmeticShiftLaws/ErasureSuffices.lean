import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.EntropyRates
import Mathlib.Probability.Kernel.CondDistrib

open MeasureTheory ProbabilityTheory
open ShiftLimits.ProcessSpec
open ComplexShiftLimits.EntropySpec

namespace ArithmeticShiftLaws.ErasureSufficesSpecs

noncomputable section

/-- Restriction of a path to the indicated sites. -/
def restrictSites {A : Type*} (J : Set ℤ) (x : Path A) (j : J) : A := x j

/-- The uncompleted field of the observations at the indicated sites. -/
@[instance_reducible]
def siteField {A : Type*} [MeasurableSpace A] (J : Set ℤ) : MeasurableSpace (Path A) :=
  MeasurableSpace.comap (restrictSites (A := A) J) inferInstance

/-- The equality of prediction entropy and erasure entropy at the origin. -/
def ErasureEquality {A : Type*} [MeasurableSpace A] [Finite A] (μ : ProcessLaw A) : Prop :=
  conditionalEntropyBits (μ : Measure (Path A)) (siteField (Set.Iio 0)) (fun x => x 0) =
    conditionalEntropyBits (μ : Measure (Path A)) (siteField ({0}ᶜ)) (fun x => x 0)

/-- The canonical regular conditional law of a letter given its strict past.
The versions at different sites are obtained by translating the version at zero. -/
def pastKernel {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Finite A] (μ : ProcessLaw A) (x : Path A) (i : ℤ) :
    ProbabilityMeasure A := by
  letI : Nonempty (Path A) := nonempty_of_isProbabilityMeasure μ.toMeasure
  letI : Nonempty A := Nonempty.map (fun y : Path A => y 0) inferInstance
  exact ⟨condDistrib (fun y : Path A => y 0) (restrictSites (Set.Iio 0)) (μ : Measure (Path A))
      (restrictSites (Set.Iio 0) (fun j => x (j + i))), inferInstance⟩

/-- Under erasure equality the stationary path of prediction laws is
measurable in the completed remote past. -/
def RemotePrediction : Prop :=
  ∀ {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    (μ : ProcessLaw A), Stationary μ → ErasureEquality μ →
      (∀ i : ℤ, IsConditionalLaw (μ : Measure (Path A))
        (observedField (μ : Measure (Path A)) id (Set.Iio i))
        (fun x => x i) (fun x => pastKernel μ x i)) ∧
      Measurable[remotePast (μ : Measure (Path A)) id] (pastKernel μ)

/-- Under erasure equality the law of the whole path of prediction laws
is stationary and has zero entropy. -/
def PredictionEntropy : Prop :=
  ∀ {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    (μ : ProcessLaw A), Stationary μ → ErasureEquality μ →
      Stationary (μ.map (pastKernel μ)) ∧ processEntropy (μ.map (pastKernel μ)) = 0

/-- Given the whole path of prediction laws, the conditional distribution
at any finite set of sites is the product of the corresponding laws. -/
def PredictionProduct : Prop :=
  ∀ {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    (μ : ProcessLaw A), Stationary μ → ErasureEquality μ →
      ∀ J : Finset ℤ, IsConditionalLaw (μ : Measure (Path A))
        (kernelField (μ : Measure (Path A)) (pastKernel μ))
        (finiteProjection J) (finiteKernelProduct (pastKernel μ) J)

end

end ArithmeticShiftLaws.ErasureSufficesSpecs
