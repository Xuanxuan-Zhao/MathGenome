import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.D02_02

open Set MeasureTheory

namespace Specs.FourVolumes.AN01

def compactNormalization_nbvType : Prop :=
  ∀ (F : ℝ → ℝ) (a b : ℝ), a < b → BVValue F a b → RightContinuousOnValue F a b →
    NBVValue (compactNormalizationValue F a b)

def dF_totalVariation_compl_IocType : Prop :=
  ∀ (F : ℝ → ℝ) (a b : ℝ), a < b → BVValue F a b → RightContinuousOnValue F a b →
    (dFValue F a b).totalVariation (Ioc a b)ᶜ = 0

def dF_IocType : Prop :=
  ∀ (F : ℝ → ℝ) (a b : ℝ), a < b → BVValue F a b → RightContinuousOnValue F a b →
    ∀ u v : ℝ, a ≤ u → u < v → v ≤ b →
      dFValue F a b (Ioc u v) = F v - F u

def dF_totalVariation_IocType : Prop :=
  ∀ (F : ℝ → ℝ) (a b : ℝ), a < b → BVValue F a b → RightContinuousOnValue F a b →
    ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
      (dFValue F a b).totalVariation (Ioc u v) = variationValue F u v

def dF_singletonType : Prop :=
  ∀ (F : ℝ → ℝ) (a b : ℝ), a < b → BVValue F a b → RightContinuousOnValue F a b →
    ∀ x ∈ Ioc a b, dFValue F a b {x} = jumpValue F x

end Specs.FourVolumes.AN01
