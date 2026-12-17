import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PowerLift
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ObservablePowers
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.BackgroundJoining
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PhaseModel

open MeasureTheory
open ShiftLimits.ProcessSpec (Path ProcessLaw Stationary iid circleHaar pairPaths)
open ShiftLimits.LiftingSpec (uniformRoots)
open ComplexShiftLimits.BackgroundJoiningSpec (Marks)
open ComplexShiftLimits.PowerLiftSpec (powerPath powerLaw rootTags)
open ComplexShiftLimits.PowerIndexSpec (powerIndex)
open ComplexShiftLimits.PhaseModelSpec (MarkedPhaseSample liftMarkedPhase)

namespace ComplexShiftLimits.LiftWithResiduesSpec

noncomputable section

/-- The extra background letters can include the polynomial phase, with the actual
residue and position paths supplied by the marked-limit expansion. -/
abbrev Background (F : Type*) := Path (F × Marks)

def markedSample {F : Type*} (b : Background F) (x : Path Circle) : MarkedPhaseSample :=
  ((b 0).2.1, ((b 0).2.2 : ℝ), x)

def pairNoise (r : ℕ+) (ρ : ProbabilityMeasure Circle) :
    ProbabilityMeasure (Circle × Circle) :=
  ⟨(uniformRoots r : Measure Circle).prod (ρ : Measure Circle), inferInstance⟩

/-- Moving case on the actual stationary realization. The signal is a measurable
letter function of the background, for example the local factor times the
polynomial phase. -/
def movingLift : Prop :=
  ∀ {F : Type*} [MeasurableSpace F]
    (μ : ProcessLaw (Circle × (Circle × (F × Marks))))
    (signal : F × Marks → Circle) (_hsignal : Measurable signal)
    (r : ℕ+) (ρ : ProbabilityMeasure Circle),
    let X := fun (x : Path (Circle × (Circle × (F × Marks)))) i => (x i).1
    let G := fun (x : Path (Circle × (Circle × (F × Marks)))) i => (x i).2.1
    let B := fun (x : Path (Circle × (Circle × (F × Marks)))) i => (x i).2.2
    let W := powerPath (r : ℕ) ∘ X
    let C := rootTags r ∘ X
    let μB := μ.map B
    Stationary μ → EntropySpec.processEntropy μB = 0 →
    (r : ℕ) = powerIndex (μ.map X) →
    (μ : Measure _).map (fun x => (B x, G x)) =
      (μB : Measure (Background F)).prod (iid ρ : Measure (Path Circle)) →
    (∀ᵐ x ∂(μ : Measure _), W x = fun i => signal (B x i) * G x i) →
    NoiseSpec.stabilizer ρ = {1} ∧
    (∃ decodeA decodeG : Path Circle → Path Circle,
      Measurable decodeA ∧ Measurable decodeG ∧
      ∀ᵐ x ∂(μ : Measure _), decodeA (W x) = (fun i => signal (B x i)) ∧
        decodeG (W x) = G x) ∧
    (μ : Measure _).map (fun x => (pairPaths (C x) (G x), B x)) =
      (iid (pairNoise r ρ) : Measure (Path (Circle × Circle))).prod (μB : Measure _) ∧
    μ.map (fun x => markedSample (B x) (X x)) =
      liftMarkedPhase r (μ.map (fun x => markedSample (B x) (W x)))

/-- The fixed case has noise identically one, hence powered word equal to the signal.
The root tags are independent of the entire background. -/
def fixedLift : Prop :=
  ∀ {F : Type*} [MeasurableSpace F]
    (μ : ProcessLaw (Circle × (F × Marks)))
    (signal : F × Marks → Circle) (_hsignal : Measurable signal) (r : ℕ+),
    let X := fun (x : Path (Circle × (F × Marks))) i => (x i).1
    let B := fun (x : Path (Circle × (F × Marks))) i => (x i).2
    let W := powerPath (r : ℕ) ∘ X
    let C := rootTags r ∘ X
    let μB := μ.map B
    Stationary μ → EntropySpec.processEntropy μB = 0 →
    (r : ℕ) = powerIndex (μ.map X) →
    (∀ᵐ x ∂(μ : Measure _), W x = fun i => signal (B x i)) →
    (μ : Measure _).map (fun x => (C x, B x)) =
      (iid (uniformRoots r) : Measure (Path Circle)).prod (μB : Measure _) ∧
    μ.map (fun x => markedSample (B x) (X x)) =
      liftMarkedPhase r (μ.map (fun x => markedSample (B x) (W x)))

/-- At index zero, the Haar word and the whole background have product law,
including the actual marks at the origin. -/
def haarWithResidues : Prop :=
  ∀ {F : Type*} [MeasurableSpace F]
    (μ : ProcessLaw (Circle × (F × Marks))),
    let X := fun (x : Path (Circle × (F × Marks))) i => (x i).1
    let B := fun (x : Path (Circle × (F × Marks))) i => (x i).2
    let μB := μ.map B
    Stationary μ → EntropySpec.processEntropy μB = 0 → powerIndex (μ.map X) = 0 →
    (μ : Measure _).map (fun x => (X x, B x)) =
      (iid circleHaar : Measure (Path Circle)).prod (μB : Measure _) ∧
    (μ.map (fun x => markedSample (B x) (X x))).toMeasure =
      ((iid circleHaar : Measure (Path Circle)).prod (μB : Measure (Background F))).map
        (fun p => markedSample p.2 p.1)

end
end ComplexShiftLimits.LiftWithResiduesSpec
