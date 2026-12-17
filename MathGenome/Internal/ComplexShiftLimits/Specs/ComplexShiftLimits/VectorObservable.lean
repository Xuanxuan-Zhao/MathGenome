import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.VectorFinite
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MaskedKernel
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.HaarDisplacement
import Mathlib.Topology.Algebra.Group.Quotient

open MeasureTheory

namespace ComplexShiftLimits.VectorObservableSpec

noncomputable section

open JointMaskedSpec
open MaskedKernelSpec (BackgroundLetter)
open ResidueSpec (ProfiniteInt)
open ShiftSpec (Path shift)
open NoiseSpec (Torus)
open VectorAmbiguitySpec (admissible ambiguity Pair degrees localFactors)

abbrev Sample (s b l : ℕ) := Path (BackgroundLetter b l × (Fin s → ℂ))

def residue {s b l : ℕ} (x : Sample s b l) : ProfiniteInt := (x 0).1.1

def observation {s b l : ℕ} (x : Sample s b l) : Path (Fin s → ℂ) :=
  fun h => (x h).2

/-- Remove the residue factor from the retained latent signal. -/
def polynomialPath {s b l : ℕ} (d : JointMaskedModelData s b l)
    (x : Sample s b l) (i : Fin (b + l)) : Path Circle :=
  fun h => (x h).1.2.2 i / localFactors d (x h).1.1 i

def topVector {s b l : ℕ} (d : JointMaskedModelData s b l) (x : Sample s b l) :
    Torus (b + l) :=
  fun i => TopCoordinatesSpec.leadingDifference (degrees d i) (polynomialPath d x i)

def displacementAndRatio {s b l : ℕ} (d : JointMaskedModelData s b l)
    (x : Sample s b l × Sample s b l) : Pair (b + l) :=
  (Multiplicative.ofAdd (residue x.2 - residue x.1), topVector d x.2 / topVector d x.1)

/-- For admissible data this closed subgroup equals the finite ambiguity group. -/
def ambiguityGroup {s b l : ℕ} (d : JointMaskedModelData s b l) : Subgroup (Torus (b + l)) :=
  (Subgroup.closure (ambiguity d)).topologicalClosure

abbrev TopQuotient {s b l : ℕ} (d : JointMaskedModelData s b l) :=
  Torus (b + l) ⧸ ambiguityGroup d

noncomputable instance {s b l : ℕ} (d : JointMaskedModelData s b l) :
    MeasurableSpace (TopQuotient d) := borel _

instance {s b l : ℕ} (d : JointMaskedModelData s b l) : BorelSpace (TopQuotient d) := ⟨rfl⟩

def quotientTop {s b l : ℕ} (d : JointMaskedModelData s b l) (x : Sample s b l) :
    TopQuotient d :=
  QuotientGroup.mk (topVector d x)

def stationaryCouplingAdmissibleStatement : Prop :=
  ∀ {s b l : ℕ} (d : JointMaskedModelData s b l), IsAdmissibleJointMaskedModel d →
    ∀ (π : Measure (Sample s b l × Sample s b l)) [IsProbabilityMeasure π],
      π.map Prod.fst = (MaskedKernelSpec.jointLaw d : Measure _) →
      π.map Prod.snd = (MaskedKernelSpec.jointLaw d : Measure _) →
      MeasurePreserving (Prod.map shift shift) π π →
      (∀ᵐ x ∂π, observation x.1 = observation x.2) →
      ∀ᵐ x ∂π, admissible d (displacementAndRatio d x)

def observableQuotientStatement : Prop :=
  ∀ {s b l : ℕ} (d : JointMaskedModelData s b l), IsAdmissibleJointMaskedModel d →
    (ambiguityGroup d : Set (Torus (b + l))) = ambiguity d ∧
    ∃ f : Path (Fin s → ℂ) → TopQuotient d, Measurable f ∧
      quotientTop d =ᵐ[(MaskedKernelSpec.jointLaw d : Measure (Sample s b l))]
        f ∘ observation

end
end ComplexShiftLimits.VectorObservableSpec
