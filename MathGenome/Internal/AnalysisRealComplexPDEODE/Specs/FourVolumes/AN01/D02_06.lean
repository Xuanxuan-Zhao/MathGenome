import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.SignedNullSets
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.CompactDensity
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.D01_02
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.D02_04

open Set MeasureTheory
open scoped ENNReal Function

namespace Specs.FourVolumes.AN01

def acCompactStieltjesType : Prop :=
  ∀ {a b : ℝ} (hab : a < b) (F : ℝ → ℝ), BVValue F a b → RightContinuousOnValue F a b →
    let m := volume.restrict (Icc a b)
    let μ := dFValue F a b
    let represents := fun h : ℝ → ℝ => IntegrableOn h (Icc a b) ∧
      ∀ x ∈ Icc a b, F x = F a + ∫ t in a..x, h t
    (acValue F a b ↔ μ.totalVariation ≪ m) ∧
    (acValue F a b ↔ ∃ h, represents h) ∧
    ((∀ s : Set ℝ, s ⊆ Icc a b → MeasurableSet s → volume s = 0 → μ s = 0) ↔
      μ.totalVariation ≪ m) ∧
    (μ.totalVariation ≪ m →
      ∃ (S : Set ℝ → ℝ) (V : Set ℝ → ℝ≥0∞),
        (∀ s t : Set ℝ, MeasurableSet t → s =ᵐ[m] t →
          S s = μ t ∧ V s = μ.totalVariation t) ∧
        (∀ s : Set ℝ, m s = 0 → S s = 0 ∧ V s = 0) ∧
        (∀ g : ℕ → Set ℝ, (∀ n, NullMeasurableSet (g n) m) →
          Pairwise (Disjoint on g) →
          HasSum (fun n => S (g n)) (S (⋃ n, g n)) ∧
          V (⋃ n, g n) = ∑' n, V (g n))) ∧
    (∀ h, represents h →
      μ = m.withDensityᵥ h ∧
      μ.totalVariation = m.withDensity (fun x => ENNReal.ofReal |h x|) ∧
      (∀ᵐ x ∂m, HasDerivAt F (h x) x) ∧ h =ᵐ[m] deriv F) ∧
    (acValue F a b → ∀ f : ℝ → ℝ, ContinuousOn f (Icc a b) →
      let J := ∫ t in a..b, f t * deriv F t
      IntegrableOn (fun t => f t * deriv F t) (Icc a b) ∧
      (∫ᵛ x, f x ∂•μ) = J ∧
      D02_10.meshValue hab f F J ∧ D02_10.refinementValue hab f F J)

end Specs.FourVolumes.AN01
