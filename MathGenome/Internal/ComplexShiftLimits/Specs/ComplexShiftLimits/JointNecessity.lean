import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ProjectedWord
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LatticeLift
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.VectorSupport

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.JointNecessitySpec

open ShiftSpec NoiseSpec ResidueSpec LatticeSpec LatticeLiftSpec LatticeKernelSpec
open JointModelSpec ProjectedWordSpec

/-- The signal and the innovations in the normalized projected model are
measurable functions of the observed projected word, up to null sets. -/
def JointModelNoiseRecovered {s b l : ℕ} (a : JointModelData s b l) : Prop :=
    ∃ (S G : Path (Torus (b + l)) → Path (Torus (b + l))),
      Measurable S ∧ Measurable G ∧
      ∀ᵐ x ∂(jointModelInputLaw a : Measure (JointModelSample a)),
        S (jointProjectedSample a x).2.2 = jointSignalWord a x.1 x.2.1.1 x.2.1.2 ∧
        G (jointProjectedSample a x).2.2 = x.2.2

/-- The lift of the projected model is obtained by taking the common model
input and adding independent iid Haar tags. Thus the tags and vector
innovations are iid pairs independent of the residue, position and lower
polynomial coefficients. -/
def jointModelIndependentLiftStatement : Prop :=
  ∀ {s b l : ℕ} (a : JointModelData s b l),
    (jointModelMarkedLaw a : Measure (ProfiniteInt × ℝ × Path (Torus s))) =
      ((jointModelInputLaw a : Measure (JointModelSample a)).prod
        (ShiftLimits.ProcessSpec.iid (torusKernelHaar a.basis) : Measure (Path (torusKernel a.basis)))).map
          (fun x =>
            let y := jointProjectedSample a x.1
            (y.1, y.2.1, fun h => torusSection a.basis (y.2.2 h) * (x.2 h : Torus s)))

/-- Necessity in Theorem L along a further subsequence of the prescribed
cutoffs. The fixed centres converge along the same subsequence as the
lift over the intrinsic lattice with both sampling marks, including rank zero. -/
def jointNecessityStatement : Prop :=
  ∀ {s : ℕ} (f : Fin s → Phase) (N : ℕ → Positive) (X : ProcessLaw (Torus s)),
    IsOrdinaryShiftLimitAlong (fun n i => f i (n : ℕ)) N X →
    ∃ (σ : ℕ → ℕ) (b l : ℕ) (a : JointModelData s b l),
      StrictMono σ ∧ a.lattice = characterLattice X ∧ IsAdmissibleJointModel a ∧
      jointModelLaw a = X ∧ JointModelNoiseRecovered a ∧
      Tendsto (fun i => jointFixedCentre a (N (σ i))) atTop (𝓝 a.η) ∧
      IsMarkedShiftLimitAlong (fun _ => jointRow (fun i n => f i (n : ℕ))) (N ∘ σ)
        (jointModelMarkedLaw a)

end ComplexShiftLimits.JointNecessitySpec
