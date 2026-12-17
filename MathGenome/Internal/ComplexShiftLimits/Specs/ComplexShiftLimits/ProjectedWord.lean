import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointModel
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ScaleBasis
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CommonPartition
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointTaylor
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PrimeExtraction

open Filter MeasureTheory Module
open scoped Topology BigOperators Asymptotics

namespace ComplexShiftLimits.ProjectedWordSpec

open ShiftSpec ResidueSpec LatticeSpec ApproximationSpec JointModelSpec ScaleBasisSpec
open CommonPartitionSpec PolynomialSpec

noncomputable section

/-- A character of the fixed tuple, extended completely multiplicatively. -/
def phaseCharacter {s : ℕ} (f : Fin s → Phase) (v : ExponentVector s) : Phase :=
  ∏ i, f i ^ v i

/-- Evaluate all adapted basis characters at the same integer. -/
def projectedRow {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (f : Fin s → Phase) (basis : Basis (Fin m) ℤ L) : Path (NoiseSpec.Torus m) :=
  jointRow (fun i n => phaseCharacter f (basis i).val n.val)

/-- The moving residuals after removing the fixed character, prime limit and twist. -/
def residual {s b l : ℕ} (f : Fin s → Phase) (a : JointModelData s b l)
    (τ : ℕ → Fin l → ℝ) (j : ℕ) (i : Fin l) : Phase :=
  let k := Fin.natAdd b i
  movingResidual (phaseCharacter f (a.basis k).val) (a.χ k) (a.w k) (fun n => τ n i) j

/-- The arithmetic parameters determined along a single extracted sequence. -/
def Extracted {s b l : ℕ} (D : ℕ) (f : Fin s → Phase) (a : JointModelData s b l)
    (N : ℕ → Positive) (τ : Frequency a.lattice) : Prop :=
  let U := fun j => ((N j : ℕ) : ℝ)
  let d := Fin.append (0 : Fin b → ℕ) (fun i => (a.degree i : ℕ))
  let β := Fin.append a.t a.β
  let t := fun j i => τ j (a.basis (Fin.natAdd b i))
  IsAdaptedFrequencyBasis U τ D a.basis d β ∧
  (∀ k, IsFixedCharacterApproximation (phaseCharacter f (a.basis k).val) N (a.χ k)
    (fun j => τ j (a.basis k))) ∧
  (∀ i, IsExactPretence (phaseCharacter f (a.basis (Fin.castAdd l i)).val)
    (a.χ (Fin.castAdd l i)) (a.w (Fin.castAdd l i)) (a.t i)) ∧
  (∀ k, AdmissiblePhase (a.w k)) ∧
  (∀ k (p : Nat.Primes), Tendsto (fun j =>
    phaseCharacter f (a.basis k).val p.val /
      (characterStar (a.χ k) p.val * twist (τ j (a.basis k)) p.val))
    atTop (𝓝 (a.w k p.val))) ∧
  Tendsto (fun j => jointFixedCentre a (N j)) atTop (𝓝 a.η) ∧
  ResidualRows N (residual f a t) ∧
  Tendsto (fun j => singleSiteLaw (N j) (residual f a t j)) atTop (𝓝 a.ρ)

/-- The projected limit over the actual residue and position, with all parameters
extracted jointly from the supplied cutoffs. -/
def projectedWordStatement : Prop :=
  ∀ {s m D : ℕ} {L : Submodule ℤ (ExponentVector s)} (f : Fin s → Phase)
    (basis : Basis (Fin m) ℤ L) (N : ℕ → Positive) (τ : Frequency L),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    (∀ i, ∃ χ, IsFixedCharacterApproximation (phaseCharacter f (basis i).val) N χ
      (fun j => τ j (basis i))) →
    (∀ i, BoundedAt (fun j => ((N j : ℕ) : ℝ)) τ D (basis i)) →
    ∃ (σ : ℕ → ℕ) (b l : ℕ) (a : JointModelData s b l)
      (hL : a.lattice = L),
      StrictMono σ ∧
      Extracted D f a (N ∘ σ) (hL ▸ (τ ∘ σ)) ∧
      IsUnnormalizedJointModel a ∧
      IsMarkedShiftLimitAlong (fun _ => projectedRow f a.basis) (N ∘ σ)
        (jointProjectedMarkedLaw a)

end
end ComplexShiftLimits.ProjectedWordSpec
