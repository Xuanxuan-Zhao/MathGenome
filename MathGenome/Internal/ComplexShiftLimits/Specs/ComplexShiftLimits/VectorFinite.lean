import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.VectorAmbiguity

open MeasureTheory

namespace ComplexShiftLimits.VectorFiniteSpec

open JointMaskedSpec (JointMaskedModelData IsAdmissibleJointMaskedModel jointMaskedRadius)
open ResidueSpec (ProfiniteInt residueHaar)
open VectorAmbiguitySpec (admissible ambiguity degrees)
open NoiseSpec (Torus)

/-- The retained coordinates are simultaneously live on a set of positive Haar measure. -/
def commonLivePositiveStatement : Prop :=
  ∀ {s b l : ℕ} (M : JointMaskedModelData s b l),
    IsAdmissibleJointMaskedModel M →
    0 < residueHaar {z : ProfiniteInt | ∀ j, 0 < jointMaskedRadius M z j}

/-- A single positive step bounds the orders of all coordinate ratios over zero displacement. -/
def zeroDisplacementOrdersStatement : Prop :=
  ∀ {s b l : ℕ} (M : JointMaskedModelData s b l),
    IsAdmissibleJointMaskedModel M →
    ∃ d : ℕ, 0 < d ∧
      ∀ t : Torus (b + l), admissible M (1, t) →
        ∀ i, t i ^ (d ^ degrees M i) = 1

/-- The projection of the admissible pairs to top ratios is finite. -/
def finiteAmbiguityStatement : Prop :=
  ∀ {s b l : ℕ} (M : JointMaskedModelData s b l),
    IsAdmissibleJointMaskedModel M → (ambiguity M).Finite

end ComplexShiftLimits.VectorFiniteSpec
