import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Entropy.Arc

open MeasureTheory Set
open scoped ENNReal

namespace ShiftLimits.ArcExamplesSpec

open ArcSpec EntropySpec ProcessSpec

noncomputable section

/-- The unit mass at a circle point. -/
def circlePointLaw (z : Circle) : ProbabilityMeasure Circle :=
  ⟨Measure.dirac z, inferInstance⟩

/-- Give weight p to z and weight 1 - p to its antipode. -/
def antipodalLaw (z : Circle) (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    ProbabilityMeasure Circle :=
  ⟨ENNReal.ofReal p • Measure.dirac z + ENNReal.ofReal (1 - p) • Measure.dirac (-z),
    ⟨by
      simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem
        (mem_univ _), mul_one]
      rw [← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2), add_sub_cancel, ENNReal.ofReal_one]⟩⟩

abbrev circlePointLawType := type_of% @circlePointLaw
abbrev antipodalLawType := type_of% @antipodalLaw

/-- The starts of arcs that contain a specified point. -/
def hitStarts (α : ℝ) (z : Circle) : Set Circle :=
  {u | z ∈ translatedArc α u}

def antipodalHitStartsStatement : Prop :=
  ∀ α : ℝ, IsArcLength α → ∀ z : Circle,
    Disjoint (hitStarts α z) (hitStarts α (-z)) ∧
      (circleHaar : Measure Circle).real (hitStarts α z) = α ∧
      (circleHaar : Measure Circle).real (hitStarts α (-z)) = α

def arcEntropyPointStatement : Prop :=
  ∀ α : ℝ, IsArcLength α → ∀ z : Circle, arcEntropy α (circlePointLaw z) = 0

def arcEntropyHaarStatement : Prop :=
  ∀ α : ℝ, IsArcLength α → arcEntropy α circleHaar = binaryEntropy α

def arcEntropyAntipodalStatement : Prop :=
  ∀ α : ℝ, IsArcLength α → ∀ (z : Circle) (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1),
    arcEntropy α (antipodalLaw z p hp) = 2 * α * binaryEntropy p

def arcEntropyUniformAntipodalStatement : Prop :=
  ∀ α : ℝ, IsArcLength α → ∀ z : Circle,
    arcEntropy α (antipodalLaw z (1 / 2) (by norm_num)) = 2 * α

end

end ShiftLimits.ArcExamplesSpec
