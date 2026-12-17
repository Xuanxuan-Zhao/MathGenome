import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ProjectedWord

open Filter
open scoped Topology

namespace ComplexShiftLimits.CharacterDecisionSpec

open ShiftSpec LatticeSpec ApproximationSpec JointModelSpec ScaleBasisSpec
open ProjectedWordSpec CommonPartitionSpec NoiseSpec

/-- Decide all characters along one extraction. The decision is unchanged on
every further subsequence. The successful lattice carries the adapted projected
model with its actual residue and position marks, and its residual law is
computed by the common prime steps. -/
def characterDecisionStatement : Prop :=
  ∀ {s : ℕ} (f : Fin s → Phase) (N : ℕ → Positive),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    ∃ (σ : ℕ → ℕ) (b l D : ℕ) (a : JointModelData s b l)
      (τ : Frequency a.lattice),
      StrictMono σ ∧ 0 < D ∧
      (∀ (v : ExponentVector s) (κ : ℕ → ℕ), StrictMono κ →
        (v ∈ a.lattice ↔
          HasFixedCharacterApproximation (phaseCharacter f v) ((N ∘ σ) ∘ κ))) ∧
      Extracted D f a (N ∘ σ) τ ∧ IsUnnormalizedJointModel a ∧
      IsMarkedShiftLimitAlong (fun _ => projectedRow f a.basis) (N ∘ σ)
        (jointProjectedMarkedLaw a) ∧
      (let g := residual f a (fun j i => τ j (a.basis (Fin.natAdd b i)))
       (∀ j, IsIntervalStepMark (commonMark (N (σ j)) (g j))) ∧
       ∀ v : ExponentVector l,
         Tendsto (fun j => torusFourierMoment
           (stepNoiseLaw (commonMark (N (σ j)) (g j))) v)
           atTop (𝓝 (torusFourierMoment a.ρ v)))

end ComplexShiftLimits.CharacterDecisionSpec
