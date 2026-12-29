import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.CompactSupport
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.CompactMeasures

open Set MeasureTheory

namespace Specs.FourVolumes.AN01

def compactStieltjesType : Prop :=
  ∀ (F : ℝ → ℝ) (a b : ℝ), a < b → BVValue F a b → RightContinuousOnValue F a b →
    IsCompactStieltjesValue F a b (dFValue F a b) ∧
    (∀ ν, IsCompactStieltjesValue F a b ν → ν = dFValue F a b) ∧
    (∃! μ : SignedMeasure (Icc a b), IsCompactStieltjesValue F a b (μ.map Subtype.val)) ∧
    (∀ x ∈ Ioc a b, dFValue F a b {x} = jumpValue F x) ∧
    (∀ u v : ℝ, a ≤ u → u < v → v ≤ b →
      (dFValue F a b).totalVariation (Ioc u v) = variationValue F u v)

def compactStieltjes_converseType : Prop :=
  ∀ (a b : ℝ), a < b → ∀ μ : SignedMeasure (Icc a b),
    μ.map Subtype.val {a} = 0 → ∀ c : ℝ,
    let F := fun x : ℝ => c + μ.map Subtype.val (Ioc a x)
    BVValue F a b ∧ RightContinuousOnValue F a b ∧ F a = c ∧
      dFValue F a b = μ.map Subtype.val

def dF_add_constType : Prop :=
  ∀ (F : ℝ → ℝ) (a b : ℝ), a < b → BVValue F a b → RightContinuousOnValue F a b →
    ∀ c : ℝ, dFValue (fun x => F x + c) a b = dFValue F a b

end Specs.FourVolumes.AN01
