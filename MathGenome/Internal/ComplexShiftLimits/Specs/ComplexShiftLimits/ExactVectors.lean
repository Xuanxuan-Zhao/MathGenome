import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointTests
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CentredLocal

open Filter MeasureTheory
open scoped BigOperators Topology

namespace ComplexShiftLimits.ExactVectorSpec

open ShiftSpec ResidueSpec JointTestSpec

noncomputable section

/-- The scalar character word of a fixed phase, read from a single starting integer. -/
def phaseWord (F : Phase) (n : ℕ) : Path Circle :=
  fun h => extend (fun m => F m.val) ((n : ℤ) + h)

/-- Read an integer character at each site of a tuple word. -/
def wordCharacter {ι : Type*} [Fintype ι] (v : ι → ℤ)
    (x : Path (ι → Circle)) : Path Circle :=
  fun h => ∏ i, x h i ^ v i

/-- The deterministic, uncentred word over the actual residue of the starting integer. -/
def exactResidueWord (χ : ModelCharacter) (w : Phase) (η : Circle)
    (z : ProfiniteInt) : Path Circle :=
  fun h => localFactorPath χ w z h * η

def centreCorrectionStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] (χ : ι → ModelCharacter) (w : ι → Phase) (m : ι → ℤ),
    (∀ i, AdmissiblePhase (w i)) →
    ∃ (ξ : ModelCharacter) (u : Phase) (κ : Circle),
      (∏ i, (characterStar (χ i) * w i) ^ m i) = characterStar ξ * u ∧
      AdmissiblePhase u ∧
      (let d : Nat.Primes → ℝ := fun p =>
        principalAngle u p - ∑ i, (m i : ℝ) * principalAngle (w i) p
       Summable (({p | d p ≠ 0} : Set Nat.Primes).indicator
         (fun p => (p.val : ℝ)⁻¹)) ∧
       Summable (fun p => |d p * valuationMean p|)) ∧
      Tendsto (fun N : Positive =>
        centreRotation u N.val / ∏ i, centreRotation (w i) N.val ^ m i)
        atTop (𝓝 κ)

def exactVectorsSubgroupStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] (g : ι → Phase),
    ∃ L : AddSubgroup (ι → ℤ), ∀ v,
      v ∈ L ↔ HasExactCharacterCentre (phaseCharacter g v)

/-- Attach the exact word to any convergent observations retaining the actual residue. -/
def adjoinExactWordStatement : Prop :=
  ∀ {A : Type} [TopologicalSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A]
    (N : ℕ → Positive) (x : ℕ → ℕ → A) (μ : ProbabilityMeasure (A × ProfiniteInt))
    (F : Phase) (χ : ModelCharacter) (w : Phase) (η : Circle),
    F = characterStar χ * w → AdmissiblePhase w →
    Tendsto (fun n : Positive => centreRotation w n.val) atTop (𝓝 η) →
    Tendsto (fun j => (N j).val) atTop atTop →
    Tendsto (fun j => (uniformPrefix (N j)).map
      (fun n : ℕ => (x j n, (n : ProfiniteInt)))) atTop (𝓝 μ) →
    Tendsto (fun j => (uniformPrefix (N j)).map
      (fun n : ℕ => ((x j n, (n : ProfiniteInt)), phaseWord F n))) atTop
      (𝓝 (μ.map fun y => (y, exactResidueWord χ w η y.2)))

/-- Full convergence of an exact word together with the starting residue. -/
def fullExactWordStatement : Prop :=
  ∀ (F : Phase) (χ : ModelCharacter) (w : Phase) (η : Circle),
    F = characterStar χ * w → AdmissiblePhase w →
    Tendsto (fun N : Positive => centreRotation w N.val) atTop (𝓝 η) →
    Tendsto (fun N : Positive => (uniformPrefix N).map
      (fun n : ℕ => ((n : ProfiniteInt), phaseWord F n))) atTop
      (𝓝 (ProbabilityMeasure.map (⟨residueHaar, inferInstance⟩ : ProbabilityMeasure ProfiniteInt)
        fun z => (z, exactResidueWord χ w η z)))

/-- In every marked tuple limit the projected character is that same residue word. -/
def exactWordInJointLimitStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] (g : ι → Phase) (v : ι → ℤ)
    (N : ℕ → Positive) (μ : ProbabilityMeasure (Path (ι → Circle) × ProfiniteInt))
    (χ : ModelCharacter) (w : Phase) (η : Circle),
    phaseCharacter g v = characterStar χ * w → AdmissiblePhase w →
    Tendsto (fun n : Positive => centreRotation w n.val) atTop (𝓝 η) →
    Tendsto (fun j => (N j).val) atTop atTop →
    Tendsto (fun j => (uniformPrefix (N j)).map
      (fun n : ℕ => ((fun h i => phaseWord (g i) n h), (n : ProfiniteInt)))) atTop (𝓝 μ) →
    ∀ᵐ y ∂(μ : Measure (Path (ι → Circle) × ProfiniteInt)),
      wordCharacter v y.1 = exactResidueWord χ w η y.2

abbrev phaseWordType := type_of% phaseWord
abbrev wordCharacterType := type_of% @wordCharacter
abbrev exactResidueWordType := type_of% exactResidueWord

end
end ComplexShiftLimits.ExactVectorSpec
