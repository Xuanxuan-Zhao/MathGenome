import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Wirtinger
import Mathlib.Analysis.Convolution

noncomputable section
open MeasureTheory Filter Metric
open scoped ContDiff Topology Convolution
namespace FourVolumeAnalysis.AN04

def planeModulus (F : ℂ → ℂ) (t : ℝ) : ℝ :=
  sSup {a | ∃ z w : ℂ, ‖z - w‖ ≤ t ∧ a = ‖F z - F w‖}

def PlaneMollifier (ρ : ℂ → ℂ) : Prop :=
  IsPlaneTest (ball 0 1) ρ ∧ (∀ z, (‖ρ z‖ : ℂ) = ρ z) ∧ (∫ z, ρ z) = 1

def planeDilate (ρ : ℂ → ℂ) (δ : ℝ) (z : ℂ) : ℂ :=
  (δ ^ 2)⁻¹ • ρ (δ⁻¹ • z)

def planeSmooth (F ρ : ℂ → ℂ) (δ : ℝ) : ℂ → ℂ :=
  F ⋆[ContinuousLinearMap.mul ℝ ℂ] (planeDilate ρ δ)

namespace Expected

def compactExtension : Prop :=
  ∀ (K : Set ℂ), IsCompact K → ∀ f : K → ℂ, Continuous f →
    ∃ F : ℂ → ℂ, Continuous F ∧ HasCompactSupport F ∧ ∀ z : K, F z = f z

def modulusLimit : Prop :=
  ∀ F : ℂ → ℂ, Continuous F → HasCompactSupport F →
    Tendsto (planeModulus F) (𝓝[>] 0) (𝓝 0)

def mollifierExists : Prop := ∃ ρ, PlaneMollifier ρ

def smoothBounds : Prop :=
  ∀ ρ, PlaneMollifier ρ → ∀ F, Continuous F → HasCompactSupport F →
  ∀ δ : ℝ, 0 < δ →
    ContDiff ℝ ∞ (planeSmooth F ρ δ) ∧ HasCompactSupport (planeSmooth F ρ δ) ∧
    ∀ z, ‖planeSmooth F ρ δ z - F z‖ ≤ planeModulus F δ ∧
      ‖dbar (planeSmooth F ρ δ) z‖ ≤ planeModulus F δ * (∫ w, ‖dbar ρ w‖) / δ

end Expected
end FourVolumeAnalysis.AN04
