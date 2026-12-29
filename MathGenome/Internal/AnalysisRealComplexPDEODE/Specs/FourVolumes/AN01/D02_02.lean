import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.SignedData

open Set MeasureTheory

namespace Specs.FourVolumes.AN01

def stieltjesMeasure_IicType : Prop :=
  ∀ (H : ℝ → ℝ), NBVValue H → ∀ t : ℝ, stieltjesMeasureValue H (Iic t) = H t

def stieltjesMeasure_uniqueType : Prop :=
  ∀ (H : ℝ → ℝ), NBVValue H → ∀ μ : SignedMeasure ℝ,
    (∀ t : ℝ, μ (Iic t) = H t) → μ = stieltjesMeasureValue H

def stieltjesMeasure_IocType : Prop :=
  ∀ (H : ℝ → ℝ), NBVValue H → ∀ u v : ℝ, u < v →
    stieltjesMeasureValue H (Ioc u v) = H v - H u

def stieltjesMeasure_singletonType : Prop :=
  ∀ (H : ℝ → ℝ), NBVValue H → ∀ v : ℝ, stieltjesMeasureValue H {v} = jumpValue H v

def stieltjesMeasure_totalVariation_IocType : Prop :=
  ∀ (H : ℝ → ℝ), NBVValue H → ∀ u v : ℝ, u ≤ v →
    (stieltjesMeasureValue H).totalVariation (Ioc u v) = variationValue H u v

def cumulative_stieltjes_inverseType : Prop :=
  ∀ μ : SignedMeasure ℝ, NBVValue (fun t => μ (Iic t)) ∧
    stieltjesMeasureValue (fun t => μ (Iic t)) = μ

end Specs.FourVolumes.AN01
