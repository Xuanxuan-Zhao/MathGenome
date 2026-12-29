import MathGenome.RealAnalysis.Topics.D11.Ch12
import MathGenome.SingleVariableAnalysis.BoundedVariation

open Set
open scoped ENNReal

namespace Specs.FourVolumes.AN01

abbrev variationType := (ℝ → ℝ) → ℝ → ℝ → ℝ≥0∞
noncomputable def variationValue : variationType := D11.Ch12.variation

abbrev BVType := (ℝ → ℝ) → ℝ → ℝ → Prop
def BVValue : BVType := D11.Ch12.BV

abbrev globalVariationType := (ℝ → ℝ) → ℝ≥0∞
noncomputable def globalVariationValue : globalVariationType := D11.Ch12.globalVariation

abbrev GloballyBVType := (ℝ → ℝ) → Prop
def GloballyBVValue : GloballyBVType := D11.Ch12.GloballyBV

abbrev RightContinuousOnType := (ℝ → ℝ) → ℝ → ℝ → Prop
def RightContinuousOnValue : RightContinuousOnType :=
  fun F a b => ∀ x ∈ Ico a b, ContinuousWithinAt F (Ioc x b) x

abbrev jumpType := (ℝ → ℝ) → ℝ → ℝ
noncomputable def jumpValue : jumpType := fun F x => F x - Function.leftLim F x

def variation_selfType : Prop := ∀ (F : ℝ → ℝ) (a : ℝ), variationValue F a a = 0

def variation_eq_totalVariationType : Prop :=
  ∀ (F : ℝ → ℝ) {u v : ℝ}, u ≤ v →
    variationValue F u v = SingleVariableAnalysis.BV.totalVariation F u v

end Specs.FourVolumes.AN01
