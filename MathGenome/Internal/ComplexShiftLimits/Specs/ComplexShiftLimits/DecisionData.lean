import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Approximation
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PhaseModel
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.NoiseData
import Mathlib.Data.PNat.Find

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BoundedContinuousFunction

namespace ComplexShiftLimits.DecisionDataSpec

noncomputable section

abbrev CompactMarkedPart := Set.Icc (0 : ℝ) 1 × NoiseDataSpec.Angle

/-- The measure θ²μ on the rectangle that includes size zero. -/
def markEnergyMeasure (μ : Measure NoiseDataSpec.MarkedPart) : Measure CompactMarkedPart :=
  (μ.withDensity fun u => ENNReal.ofReal ((u.2 : ℝ) ^ 2)).map fun u =>
    (⟨(u.1 : ℝ), u.1.property.1.le, u.1.property.2⟩, u.2)

/-- Weak convergence against bounded continuous real functions.
Each use has finite measures, including after restriction to a positive strip. -/
def HasWeakMeasureLimit {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (μ : ℕ → Measure E) (ν : Measure E) : Prop :=
  ∀ φ : E →ᵇ ℝ, Tendsto (fun j => ∫ x, φ x ∂(μ j)) atTop (𝓝 (∫ x, φ x ∂ν))

/-- The limiting marked intensity, energy at size zero, residual rotation, and
the threshold used to isolate the size-zero contribution. -/
structure ResidualMarkData where
  intensity : Measure NoiseDataSpec.MarkedPart
  jump : NoiseDataSpec.JumpMeasure
  rotation : Circle
  threshold : ℕ → ℝ

/-- The limiting measures and centre come from the same residual rows.
The shrinking threshold isolates precisely the energy contributing to the jump law. -/
def IsResidualMarkData (N : ℕ → ShiftSpec.Positive) (g : ℕ → ShiftSpec.Phase)
    (a : ResidualMarkData) : Prop :=
  let μj := fun j => NoiseDataSpec.primeMarkMeasure (N j) (g j)
  let E := fun j => markEnergyMeasure (μj j)
  NoiseDataSpec.IsNoiseIntensity a.intensity ∧
  (∀ δ > 0, HasWeakMeasureLimit (fun j => (μj j).restrict (NoiseDataSpec.markStrip δ))
    (a.intensity.restrict (NoiseDataSpec.markStrip δ))) ∧
  HasWeakMeasureLimit E
    (markEnergyMeasure a.intensity +
      (a.jump : Measure NoiseDataSpec.Angle).map (fun θ => (⟨0, le_rfl, zero_le_one⟩, θ))) ∧
  Tendsto (fun j => NoiseDataSpec.noiseRotation (μj j)) atTop (𝓝 a.rotation) ∧
  (∀ j, 0 < a.threshold j) ∧ Antitone a.threshold ∧
  Tendsto a.threshold atTop (𝓝 0) ∧
  HasWeakMeasureLimit
    (fun j => ((E j).restrict {u | (u.1 : ℝ) ≤ a.threshold j}).map Prod.snd)
    (a.jump : Measure NoiseDataSpec.Angle)

/-- The unnormalized residual law built from the same limiting marks and centre. -/
def IsDecisionResidualLaw (a : ResidualMarkData) (ρ : ProbabilityMeasure Circle) : Prop :=
  ∃ (κ : Kernel NoiseSpec.PartSize NoiseDataSpec.Angle) (_ : IsMarkovKernel κ)
    (Q : NoiseDataSpec.MarkedPartition → ℝ) (J : ProbabilityMeasure Circle),
    NoiseDataSpec.IsNoiseDisintegration a.intensity κ ∧
    NoiseDataSpec.IsCompensatedPartitionSum a.intensity 1 κ Q ∧
    NoiseDataSpec.IsJumpLaw a.jump J ∧
    ρ = NoiseDataSpec.rotatedNoiseLaw a.rotation J κ Q

/-- Parameters for a successful approximation of one power. -/
inductive PoweredDecisionData where
  | fixed (χ : ResidueSpec.ModelCharacter) (freq : ℕ → ℝ)
      (w : ShiftSpec.Phase) (t : ℝ) (η : Circle)
  | moving (χ : ResidueSpec.ModelCharacter) (freq : ℕ → ℝ)
      (w : ShiftSpec.Phase) (d : ShiftSpec.Positive) (β : ℝ) (centre : Circle)
      (noise : ResidualMarkData)

/-- The argument v is the fixed phase whose prime values are being approximated,
namely the bth power of f in a positive power decision. -/
def IsPoweredDecisionData (v : ShiftSpec.Phase) (N : ℕ → ShiftSpec.Positive) :
    PoweredDecisionData → Prop
  | .fixed χ freq w t η =>
      ApproximationSpec.IsFixedCharacterApproximation v N χ freq ∧
      Tendsto freq atTop (𝓝 t) ∧ ApproximationSpec.IsExactPretence v χ w t ∧
      Tendsto (fun j => PhaseModelSpec.fixedPhaseCentre w t (N j)) atTop (𝓝 η)
  | .moving χ freq w d β centre noise =>
      let g := ApproximationSpec.movingResidual v χ w freq
      ApproximationSpec.IsFixedCharacterApproximation v N χ freq ∧
      PolynomialSpec.HasPolynomialScale d β N freq ∧
      (∀ p : ℕ, p.Prime →
        Tendsto (fun j => (v / (ResidueSpec.characterStar χ * ShiftSpec.twist (freq j))) p)
          atTop (𝓝 (w p))) ∧
      ResidueSpec.AdmissiblePhase w ∧
      ShiftLimits.Phase.RowConditions (fun j => (N j : ℕ)) g ∧
      Tendsto (fun j => ResidueSpec.centreRotation w (N j)) atTop (𝓝 centre) ∧
      IsResidualMarkData N g noise

/-- A negative decision excludes every further subsequence and every fixed
primitive character with a polynomial frequency bound. -/
def IsNegativePowerDecision (f : ShiftSpec.Phase) (N : ℕ → ShiftSpec.Positive)
    (b : ShiftSpec.Positive) : Prop :=
  ∀ s : ℕ → ℕ, StrictMono s →
    ¬ ApproximationSpec.HasFixedCharacterApproximation (f ^ (b : ℕ)) (N ∘ s)

/-- The positive indices 𝒥 on the given cutoffs. -/
def decidedPowers (f : ShiftSpec.Phase) (N : ℕ → ShiftSpec.Positive) :
    Set ShiftSpec.Positive :=
  {b | ∃ a : PoweredDecisionData, IsPoweredDecisionData (f ^ (b : ℕ)) N a}

/-- One sequence of cutoffs carries the decisions for all positive powers. -/
def IsSimultaneousPowerDecision (f : ShiftSpec.Phase) (N : ℕ → ShiftSpec.Positive) : Prop :=
  Tendsto (fun j => (N j : ℕ)) atTop atTop ∧
    ∀ b : ShiftSpec.Positive, b ∈ decidedPowers f N ∨ IsNegativePowerDecision f N b

/-- The signed candidate for the approximation subgroup. -/
def signedDecidedPowers (f : ShiftSpec.Phase) (N : ℕ → ShiftSpec.Positive) : Set ℤ :=
  {k | k = 0 ∨ ∃ b ∈ decidedPowers f N, k = (b : ℕ) ∨ k = -((b : ℕ) : ℤ)}

/-- The least successful positive index, when one exists. -/
def firstDecidedPower (f : ShiftSpec.Phase) (N : ℕ → ShiftSpec.Positive)
    (h : (decidedPowers f N).Nonempty) : ShiftSpec.Positive := by
  classical
  exact PNat.find h

/-- The one-site noise used to construct the predicted law for these data. -/
def IsDecisionNoiseLaw : PoweredDecisionData → ProbabilityMeasure Circle → Prop
  | .fixed .., ρ => ρ = ⟨Measure.dirac 1, inferInstance⟩
  | .moving _ _ _ _ _ _ noise, ρ => IsDecisionResidualLaw noise ρ

/-- The predicted powered word, jointly with the actual residue model and
the same position used to form the Archimedean phase. In the moving branch
the background centre is absorbed by the uniform constant coefficient. -/
def predictedPoweredMarkedLaw (a : PoweredDecisionData)
    (ρ : {ρ : ProbabilityMeasure Circle // IsDecisionNoiseLaw a ρ}) : ShiftSpec.MarkedLaw Circle :=
  match a with
  | .fixed χ _ w t η =>
      PhaseModelSpec.poweredPhaseMarkedLaw χ w (PolynomialSpec.fixedPhasePositionLaw t η) ρ.val
  | .moving χ _ w d β _ _ =>
      PhaseModelSpec.poweredPhaseMarkedLaw χ w (PolynomialSpec.polynomialPhasePositionLaw d β) ρ.val

/-- Y_b is the predicted law of the powered word for the data at index b. -/
def predictedPoweredLaw (a : PoweredDecisionData)
    (ρ : {ρ : ProbabilityMeasure Circle // IsDecisionNoiseLaw a ρ}) : ShiftSpec.ProcessLaw Circle :=
  (predictedPoweredMarkedLaw a ρ).map (fun x => x.2.2)

abbrev CompactMarkedPartType := type_of% CompactMarkedPart
abbrev markEnergyMeasureType := type_of% @markEnergyMeasure
abbrev HasWeakMeasureLimitType := type_of% @HasWeakMeasureLimit
abbrev ResidualMarkDataType := type_of% ResidualMarkData
abbrev ResidualMarkDataValue : Type := ResidualMarkData
abbrev IsResidualMarkDataType := type_of% @IsResidualMarkData
abbrev IsDecisionResidualLawType := type_of% @IsDecisionResidualLaw
abbrev PoweredDecisionDataType := type_of% PoweredDecisionData
abbrev PoweredDecisionDataValue : Type := PoweredDecisionData
abbrev IsPoweredDecisionDataType := type_of% @IsPoweredDecisionData
abbrev IsNegativePowerDecisionType := type_of% @IsNegativePowerDecision
abbrev decidedPowersType := type_of% @decidedPowers
abbrev IsSimultaneousPowerDecisionType := type_of% @IsSimultaneousPowerDecision
abbrev signedDecidedPowersType := type_of% @signedDecidedPowers
abbrev firstDecidedPowerType := type_of% @firstDecidedPower
abbrev IsDecisionNoiseLawType := type_of% @IsDecisionNoiseLaw
abbrev predictedPoweredMarkedLawType := type_of% @predictedPoweredMarkedLaw
abbrev predictedPoweredLawType := type_of% @predictedPoweredLaw

end
end ComplexShiftLimits.DecisionDataSpec
