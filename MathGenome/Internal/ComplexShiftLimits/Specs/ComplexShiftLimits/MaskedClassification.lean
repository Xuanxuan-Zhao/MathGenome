import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MaskedNecessity
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MaskedRealization

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.MaskedClassificationSpec

open ShiftSpec JointMaskedSpec JointModelSpec PowerCorrectionSpec
open MaskedNecessitySpec

noncomputable section
open Classical

/-- Restore the original labels and use the function supported at one for
each discarded entry. All limits use a single subsequence of the given cutoffs. -/
def realizeRestoredJointMaskedAlongStatement : Prop :=
  ∀ {s k b l : ℕ} {X : ProcessLaw (Fin s → ℂ)} (e : Fin k ≃ Retained X)
    (d : JointMaskedModelData k b l) (N : ℕ → Positive),
    (∀ i, IsAdmissibleJointMaskCoordinate (d.coordinate i)) →
    IsAdmissibleJointModel d.phase →
    Tendsto (fun i => (N i : ℕ)) atTop atTop →
    Tendsto (fun i => jointMaskedCentre d (N i)) atTop
      (𝓝 ((fun j => (d.coordinate j).drift), d.phase.η)) →
    ∃ (g : Fin k → Phase) (f : Fin s → Positive → ℂ) (σ : ℕ → ℕ),
      StrictMono σ ∧
      IsMarkedShiftLimitAlong (fun _ => jointRow (fun j n => g j (n : ℕ)))
        (N ∘ σ) (jointModelMarkedLaw d.phase) ∧
      (∀ j, f j 1 = 1 ∧ IsMultiplicative (f j)) ∧
      (∀ i (p : Nat.Primes) (ν : ℕ),
        f (e i).val (⟨p.val, p.property.pos⟩ ^ ν) =
          (d.coordinate i).correction p ν * radialPhasePower (d.coordinate i).logWeight
            (g i) p ν) ∧
      (∀ i, IsCompletePowerCorrection (d.coordinate i).correction →
        IsCompletelyMultiplicative (f (e i).val)) ∧
      (∀ j, processMarginal j X = BadPrimesSpec.zeroLaw →
        f j = fun n => if n = 1 then 1 else 0) ∧
      IsMarkedShiftLimitAlong (fun _ => jointRow f) (N ∘ σ)
        ((jointMaskedMarkedLaw d).map fun x => (x.1, x.2.1, restoreMaskedWord e x.2.2))

/-- Classification with the canonical extraction for fixed functions. The set
`C` specifies which coordinates must be completely multiplicative. -/
def maskedClassificationStatement : Prop :=
  maskedNecessityStatement ∧
    ∀ {s : ℕ} (X : ProcessLaw (Fin s → ℂ)) (C : Set (Fin s)),
      (∃ (f : Fin s → Positive → ℂ) (N : ℕ → Positive),
        (∀ j, IsMultiplicative (f j)) ∧ (∀ j ∈ C, IsCompletelyMultiplicative (f j)) ∧
        IsOrdinaryShiftLimitAlong (fun n j => f j n) N X) ↔
      ∃ (k b l : ℕ) (e : Fin k ≃ Retained X) (d : JointMaskedModelData k b l),
        IsAdmissibleJointMaskedModel d ∧
        (∀ i, (e i).val ∈ C → IsCompletePowerCorrection (d.coordinate i).correction) ∧
        (jointMaskedLaw d).map (restoreMaskedWord e) = X

/-- The all-zero word occurs along every diverging sequence of cutoffs,
with completely multiplicative coordinates and with the actual sampling marks. -/
def zeroMaskedClassificationStatement : Prop :=
  IsCompletelyMultiplicative (fun n : Positive => if n = 1 then (1 : ℂ) else 0) ∧
    MaskedRealizationSpec.realizeZeroTupleStatement

end
end ComplexShiftLimits.MaskedClassificationSpec
