import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.RankFiber
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C06_01

open Set
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C04.ConstantRank

namespace Specs.FourVolumeAnalysis.AN02

def rankMultiplier : Prop :=
  ∀ {n m : ℕ} (U : Set (E n)) (f : E n → ℝ) (G : E n → E m)
    (a : E n) (c : E m) (k : ℕ),
    IsOpen U → ContDiffOn ℝ 2 f U → ContDiffOn ℝ 2 G U →
    a ∈ U → G a = c → NeighborhoodRank G a k →
    IsLocalExtrOn f (U ∩ G ⁻¹' {c}) a →
    ∃ L : E m →L[ℝ] ℝ, fderiv ℝ f a = L.comp (fderiv ℝ G a)

def multiplier_eqOn_range : Prop :=
  ∀ {n m : ℕ} (f : E n → ℝ) (G : E n → E m) (a : E n)
    (L₁ L₂ : E m →L[ℝ] ℝ),
    fderiv ℝ f a = L₁.comp (fderiv ℝ G a) →
    fderiv ℝ f a = L₂.comp (fderiv ℝ G a) →
    EqOn L₁ L₂ (LinearMap.range (fderiv ℝ G a).toLinearMap)

end Specs.FourVolumeAnalysis.AN02
