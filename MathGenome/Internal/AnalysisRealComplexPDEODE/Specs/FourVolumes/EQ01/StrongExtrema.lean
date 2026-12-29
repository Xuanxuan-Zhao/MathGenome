import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Gaussian
import MathGenome.Internal.LinearPDE.P201Specs.Heat.StrongMaximum

noncomputable section
open Set P201Specs.Heat
open scoped ContDiff
namespace FourVolumes.EQ01.StrongExtrema.Spec
open FourVolumes.EQ01.Spatial.Spec

def componentMaximum : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (Ω : Set (Space n)), IsOpen Ω →
  ∀ (T : ℝ) (u : SpaceTime n → ℝ),
  ContinuousOn u (heatCylinder Ω T) →
  IsClassicalCaloricOn u (openHeatCylinder Ω T) →
  ∀ x₀ ∈ Ω, ∀ t₀ ∈ Ioc 0 T,
  (∀ z ∈ heatCylinder Ω T, u z ≤ u (x₀,t₀)) →
  ∀ x ∈ connectedComponentIn Ω x₀, ∀ t ∈ Ioc 0 t₀, u (x,t) = u (x₀,t₀)

def sharpness : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (Ω : Set (Space n)), IsOpen Ω → Bornology.IsBounded Ω →
  ∀ (T t₀ : ℝ), 0 < t₀ → t₀ < T →
  ∃ y : Space n, y ∉ closure Ω ∧
    let u := fun z : SpaceTime n => -Gaussian.Spec.causalKernel n (z.1 - y, z.2 - t₀)
    ContDiffOn ℝ ∞ u (Ω ×ˢ univ) ∧
    IsClassicalCaloricOn u (Ω ×ˢ univ) ∧
    (∀ x ∈ Ω, ∀ k : ℕ, iteratedFDeriv ℝ k u (x,t₀) = 0) ∧
    (∀ x ∈ Ω, ∀ t ≤ t₀, u (x,t) = 0) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioc t₀ T, u (x,t) < 0)

end FourVolumes.EQ01.StrongExtrema.Spec
