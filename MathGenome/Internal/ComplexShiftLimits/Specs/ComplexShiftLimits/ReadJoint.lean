import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CharacterDecision
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LatticeLift

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.ReadJointSpec
noncomputable section

open ShiftSpec NoiseSpec LatticeSpec JointModelSpec ProjectedWordSpec
open ApproximationSpec ScaleBasisSpec CommonPartitionSpec

/-- The row of a fixed phase tuple, sampled at the same integer at every coordinate. -/
def tupleRow {s : ℕ} (f : Fin s → Phase) : Path (Torus s) :=
  jointRow (fun i n => f i n.val)

abbrev tupleRowType := type_of% @tupleRow

/-- The result of reading a single extraction, with its decisions, common prime
steps, full marked law, and intrinsic lattice. -/
def ReadsJoint {s b l D : ℕ} (f : Fin s → Phase) (N : ℕ → Positive)
    (a : JointModelData s b l) (τ : Frequency a.lattice) : Prop :=
  0 < D ∧
  (∀ (v : ExponentVector s) (κ : ℕ → ℕ), StrictMono κ →
    (v ∈ a.lattice ↔ HasFixedCharacterApproximation (phaseCharacter f v) (N ∘ κ))) ∧
  Extracted D f a N τ ∧ IsUnnormalizedJointModel a ∧
  IsMarkedShiftLimitAlong (fun _ => projectedRow f a.basis) N (jointProjectedMarkedLaw a) ∧
  (let g := residual f a (fun j i => τ j (a.basis (Fin.natAdd b i)))
   (∀ j, IsIntervalStepMark (commonMark (N j) (g j))) ∧
   ∀ v : ExponentVector l, Tendsto (fun j => torusFourierMoment
     (stepNoiseLaw (commonMark (N j) (g j))) v) atTop (𝓝 (torusFourierMoment a.ρ v))) ∧
  IsMarkedShiftLimitAlong (fun _ => tupleRow f) N (jointModelMarkedLaw a) ∧
  characterLattice (jointModelLaw a) =
    Submodule.span ℤ (latticeRowMap a.basis '' {u | torusFourierMoment (jointNoiseLaw a) u ≠ 0})

abbrev ReadsJointType := type_of% @ReadsJoint

def readJointStatement : Prop :=
  ∀ {s : ℕ} (f : Fin s → Phase) (N : ℕ → Positive),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    ∃ (σ : ℕ → ℕ) (b l D : ℕ) (a : JointModelData s b l) (τ : Frequency a.lattice),
      StrictMono σ ∧ ReadsJoint (D := D) f (N ∘ σ) a τ

/-- The excluded characters vanish for every fixed residue class and continuous
position weight along a sequence on which the decisions hold. -/
def offLatticeWeightedStatement : Prop :=
  ∀ {s : ℕ} (f : Fin s → Phase) (N : ℕ → Positive)
    (Λ : Submodule ℤ (ExponentVector s)),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    (∀ (v : ExponentVector s) (κ : ℕ → ℕ), StrictMono κ →
      HasFixedCharacterApproximation (phaseCharacter f v) (N ∘ κ) → v ∈ Λ) →
    ∀ (F : Finset ℤ) (v : ℤ → ExponentVector s), (∃ h ∈ F, v h ∉ Λ) →
    ∀ (d : Positive) (r : ZMod d.val) (W : ℝ → ℂ), ContinuousOn W (Set.Icc 0 1) →
    Tendsto (fun j => ((∑ n ∈ Finset.Icc 1 (N j : ℕ),
      W ((n : ℝ) / (N j : ℕ)) * ((if (n : ZMod d.val) = r then 1 else 0) *
        LatticeLiftSpec.wordCharacter F v
          (ShiftLimits.ProcessSpec.shiftedRow (tupleRow f) n))) / ((N j : ℕ) : ℂ)))
      atTop (𝓝 0)

def readJointCompleteStatement : Prop :=
  ∀ {s : ℕ} (f : Fin s → Phase) (N : ℕ → Positive)
    (X : ProcessLaw (Torus s)),
    IsShiftLimitAlong (fun _ => tupleRow f) N X →
    ∃ (σ : ℕ → ℕ) (b l D : ℕ) (a : JointModelData s b l) (τ : Frequency a.lattice),
      StrictMono σ ∧ ReadsJoint (D := D) f (N ∘ σ) a τ ∧ X = jointModelLaw a

end
end ComplexShiftLimits.ReadJointSpec
