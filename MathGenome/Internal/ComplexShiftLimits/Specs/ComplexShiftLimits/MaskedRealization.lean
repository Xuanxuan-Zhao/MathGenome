import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.GeneralModulus
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointMasked
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointRealization

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.MaskedRealizationSpec

open ShiftSpec NoiseSpec JointModelSpec JointMaskedSpec PowerCorrectionSpec

/-- Realize the prescribed prime powers on a subsequence of any cutoffs
witnessing the common cluster point, keeping the actual residues and position. -/
def realizeJointMaskedAlongStatement : Prop :=
  ∀ {s b l : ℕ} (d : JointMaskedModelData s b l) (N : ℕ → Positive),
    (∀ j, IsAdmissibleJointMaskCoordinate (d.coordinate j)) →
    IsAdmissibleJointModel d.phase →
    Tendsto (fun k => (N k : ℕ)) atTop atTop →
    Tendsto (fun k => jointMaskedCentre d (N k)) atTop
      (𝓝 ((fun j => (d.coordinate j).drift), d.phase.η)) →
    ∃ (g : Fin s → Phase) (f : Fin s → Positive → ℂ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      IsMarkedShiftLimitAlong (fun _ => jointRow (fun j n => g j (n : ℕ)))
        (N ∘ φ) (jointModelMarkedLaw d.phase) ∧
      (∀ j, f j 1 = 1 ∧ IsMultiplicative (f j) ∧
        (∀ (p : Nat.Primes) (ν : ℕ),
          f j (⟨p.val, p.property.pos⟩ ^ ν) =
            (d.coordinate j).correction p ν * radialPhasePower (d.coordinate j).logWeight (g j) p ν) ∧
        (IsCompletePowerCorrection (d.coordinate j).correction →
          IsCompletelyMultiplicative (f j))) ∧
      IsMarkedShiftLimitAlong (fun _ => jointRow f) (N ∘ φ) (jointMaskedMarkedLaw d)

/-- A missing index denotes a discarded coordinate. The map also allows
reordering the retained coordinates when returning to the original list. -/
def restoreDiscardedStatement : Prop :=
  ∀ {s t : ℕ} (index : Fin t → Option (Fin s)) (f : Fin s → Positive → ℂ)
    (N : ℕ → Positive) (μ : MarkedLaw (Fin s → ℂ)),
    IsMarkedShiftLimitAlong (fun _ => jointRow f) N μ →
    IsMarkedShiftLimitAlong
      (fun _ => jointRow (fun j n =>
        match index j with
        | some i => f i n
        | none => if n = 1 then 1 else 0)) N
      (μ.map fun x => (x.1, x.2.1, fun h j =>
        match index j with
        | some i => x.2.2 h i
        | none => 0)) ∧
    IsCompletelyMultiplicative (fun n : Positive => if n = 1 then (1 : ℂ) else 0)

/-- Existence for the joint cluster specified by the masked model. -/
def realizeJointMaskedStatement : Prop :=
  ∀ {s b l : ℕ} (d : JointMaskedModelData s b l),
    IsAdmissibleJointMaskedModel d →
    ∃ (f : Fin s → Positive → ℂ) (N : ℕ → Positive),
      (∀ j, f j 1 = 1 ∧ IsMultiplicative (f j) ∧
        (IsCompletePowerCorrection (d.coordinate j).correction →
          IsCompletelyMultiplicative (f j))) ∧
      IsMarkedShiftLimitAlong (fun _ => jointRow f) N (jointMaskedMarkedLaw d)

/-- The list consisting entirely of discarded coordinates has full convergence
with the same actual residue and position marks. -/
def realizeZeroTupleStatement : Prop :=
  ∀ (t : ℕ) (N : ℕ → Positive),
    Tendsto (fun k => (N k : ℕ)) atTop atTop →
    IsMarkedShiftLimitAlong
      (fun _ => jointRow (fun (_ : Fin t) (n : Positive) => if n = 1 then (1 : ℂ) else 0)) N
      (ResidueSamplingSpec.residuePositionLaw.map
        (fun x => (x.1, x.2, fun (_ : ℤ) (_ : Fin t) => (0 : ℂ))))

end ComplexShiftLimits.MaskedRealizationSpec
