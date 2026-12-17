import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.IndependentSigns
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.SignedResidues
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.KernelRecovery

open Filter MeasureTheory ProbabilityTheory
open ShiftLimits.ProcessSpec
open ComplexShiftLimits.EntropySpec
open scoped Topology NNReal ENNReal

namespace ArithmeticShiftLaws.SignsAndCountsSpec

open ResidueSpecs ScaleReadingsSpec SignedResiduesSpec IndependentSignsSpec

noncomputable section

abbrev Coordinates := ℝ × ℝ × ℝ × ℝ × ℝ × ℕ
abbrev Observation := (profiniteIntValue × ℝ) × (ℚ → Coordinates)

/-- The real value of the sign encoded by the Boolean Liouville row. -/
def signValue (b : Bool) : ℝ := if b then -1 else 1

def observedRows (θ : ℝ) (N n : ℕ) (s : ℚ) : Coordinates :=
  let arg := primitiveArgument s n
  let μ := CoreSpec.signedExtension 0 (fun m => (ArithmeticFunction.moebius m : ℝ)) arg
  let a := CoreSpec.signedExtension 0 (fun m => (CountRowsSpec.eulerTotient m : ℝ) / m) arg
  let g := CoreSpec.signedExtension 0 (CountRowsSpec.centeredOmega N) arg
  let q := CoreSpec.signedExtension 0 (CountRowsSpec.poissonPrimeCount θ N) arg
  (signValue (primitiveSign n s), μ, a, g, μ * g, q)

def observedLaw (θ : ℝ) (N : ℕ+) : ProbabilityMeasure Observation :=
  (CoreSpec.uniformPrefix N N.pos).map fun n : ℕ =>
    (((n : profiniteIntValue), (n : ℝ) / (N : ℕ)), observedRows θ N n)

def limitingRows (x : SignedObservation) (s : ℚ) : Coordinates :=
  let z := primitiveResidue s x.2.1.1
  let ε := signValue (x.1 s)
  let μ := squarefreeMask z * ε
  let g := x.2.2.1 s
  (ε, μ, totientMask z, g, μ * g, x.2.2.2 s)

def limitingLaw (θ : ℝ≥0) : ProbabilityMeasure Observation :=
  (markedSignedCountsTarget θ).map (fun x => (x.2.1, limitingRows x))

set_option synthInstance.maxSize 512 in
def signsAndCountsLawStatement : Prop :=
  APhaseEstimatesSpec.PhaseInverseEstimate → EDataSpec.RoughSeparation →
    ∀ θ : ℝ≥0, 0 < θ → ∀ N : ℕ → ℕ+,
      Tendsto (fun j => (N j : ℕ)) atTop atTop →
      Tendsto (fun j => observedLaw θ (N j)) atTop (𝓝 (limitingLaw θ))

abbrev SignPair := ℝ × ℝ

def signOfReal (g : ℝ) : ℝ := if g < 0 then -1 else 1

def pairRow (N n : ℕ) : SignPair :=
  let μ := (ArithmeticFunction.moebius n : ℝ)
  (μ, μ * signOfReal (CountRowsSpec.centeredOmega N n))

/-- The same sampling law as for the full observation, specialized to the
integer-shift pair. The Poisson coordinates and the position are discarded. -/
def pairPath (x : SignedObservation) : Path SignPair :=
  fun h =>
    let r := limitingRows x (h : ℚ)
    (r.2.1, r.2.1 * signOfReal r.2.2.2.1)

def pairLimit : ProcessLaw SignPair :=
  (markedSignedCountsTarget 1).map (fun x => pairPath x)

def residuePath (x : SignedObservation) : Path profiniteIntValue :=
  fun h => translateValue h x.2.1.1

def fairRealSign : ProbabilityMeasure ℝ :=
  ⟨bernoulliMeasure (-1 : ℝ) 1 ⟨1 / 2, by norm_num, by norm_num⟩, inferInstance⟩

def pairKernel (x : SignedObservation) (h : ℤ) : ProbabilityMeasure SignPair :=
  if squarefreeMask (residuePath x h) = 1 then
    ⟨fairRealSign.toMeasure.prod fairRealSign.toMeasure, inferInstance⟩
  else ⟨Measure.dirac (0, 0), inferInstance⟩

def visibleMask (x : Path SignPair) : Path ℝ := fun h => |(x h).1|

set_option synthInstance.maxSize 512 in
def signsPairShiftLawStatement : Prop :=
  APhaseEstimatesSpec.PhaseInverseEstimate → EDataSpec.RoughSeparation →
    ∀ N : ℕ → ℕ+, Tendsto (fun j => (N j : ℕ)) atTop atTop →
      Tendsto (fun j => ShiftLawSpec.ordinaryEmpiricalLaw (0, 0) (pairRow (N j)) (N j))
        atTop (𝓝 pairLimit)

def signsPairEntropyStatement : Prop :=
  let p := markedSignedCountsTarget 1
  let P : Measure SignedObservation := p
  Stationary (p.map (fun x => pairPaths (residuePath x) (pairPath x))) ∧
  processEntropy (p.map residuePath) = 0 ∧
  RecoveryBridgeSpecs.RealizationProduct P residuePath pairPath pairKernel ∧
  (∀ x h, visibleMask (pairPath x) h = squarefreeMask (residuePath x h)) ∧
  IsPinskerField pairLimit inferInstance
    (observedField (pairLimit : Measure (Path SignPair)) visibleMask Set.univ) ∧
  processEntropy pairLimit = ENNReal.ofReal (2 * squarefreeDensity)

end
end ArithmeticShiftLaws.SignsAndCountsSpec
