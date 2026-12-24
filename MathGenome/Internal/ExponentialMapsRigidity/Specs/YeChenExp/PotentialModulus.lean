import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CauchyKernel
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace Specs.YeChenExp.PotentialModulus

/-- Uniform boundedness, absolute convergence, and the small-distance estimate
for the integral representative of the potentials. -/
def UniformPotentialEstimate {ι : Type*} (u : ι → ℂ → ℂ) (α : ℝ) : Prop :=
  (∀ i z, Integrable (fun w => u i w * CauchyKernel.cauchyKernel (z - w))
    Base.planeArea) ∧
  ∃ B C δ : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ 0 < δ ∧
    (∀ i z, ‖CauchyKernel.cauchyPotential (u i) z‖ ≤ B) ∧
    ∀ i z z', 0 < dist z z' → dist z z' ≤ δ →
      ‖CauchyKernel.cauchyPotential (u i) z - CauchyKernel.cauchyPotential (u i) z'‖ ≤
        C * (if α = 1 then dist z z' * (1 + |Real.log (dist z z')|)
             else dist z z' ^ α)

def cauchyPotential_mass_modulus_type : Prop :=
  ∀ {ι : Type*} (u : ι → ℂ → ℂ) (K : Set ℂ) (α : ℝ),
    IsCompact K → 0 < α → α ≤ 1 →
    (∀ i, MemLp (u i) 2 Base.planeArea) →
    (∀ i, ∀ᵐ w ∂Base.planeArea, w ∉ K → u i w = 0) →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ i, (∫⁻ w, ‖u i w‖ₑ ∂Base.planeArea) ≤ ENNReal.ofReal M) →
    (∃ A R : ℝ, 0 ≤ A ∧ 0 < R ∧
      ∀ i z r, 0 < r → r ≤ R →
        (∫⁻ w in ball z r, ‖u i w‖ₑ ∂Base.planeArea) ≤ ENNReal.ofReal (A * r ^ (1 + α))) →
    UniformPotentialEstimate u α

/-- The coefficient can incorporate the bounded Beltrami coefficient and a cutoff. -/
def cauchyPotential_l2_modulus_type : Prop :=
  ∀ {ι : Type*} (b f : ι → ℂ → ℂ) (K : Set ℂ) (α : ℝ),
    IsCompact K → 0 < α → α ≤ 1 →
    (∀ i, AEStronglyMeasurable (b i) Base.planeArea) →
    (∀ i, MemLp (f i) 2 Base.planeArea) →
    (∀ i, ∀ᵐ w ∂Base.planeArea, w ∉ K → b i w * f i w = 0) →
    (∃ L : ℝ, 0 ≤ L ∧ ∀ i, ∀ᵐ w ∂Base.planeArea, ‖b i w‖ ≤ L) →
    (∃ A R : ℝ, 0 ≤ A ∧ 0 < R ∧
      ∀ i z r, 0 < r → r ≤ R →
        eLpNorm (f i) 2 (Base.planeArea.restrict (ball z r)) ≤ ENNReal.ofReal (A * r ^ α)) →
    UniformPotentialEstimate (fun i w => b i w * f i w) α

def cauchyPotential_bounded_modulus_type : Prop :=
  ∀ {ι : Type*} (u : ι → ℂ → ℂ) (K : Set ℂ),
    IsCompact K →
    (∀ i, AEStronglyMeasurable (u i) Base.planeArea) →
    (∀ i, ∀ᵐ w ∂Base.planeArea, w ∉ K → u i w = 0) →
    (∃ L : ℝ, 0 ≤ L ∧ ∀ i, ∀ᵐ w ∂Base.planeArea, ‖u i w‖ ≤ L) →
    UniformPotentialEstimate u 1

end Specs.YeChenExp.PotentialModulus
