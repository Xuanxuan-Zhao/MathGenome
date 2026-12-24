import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.WeakData
import Mathlib.Analysis.Asymptotics.Defs

noncomputable section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology ContDiff

namespace Specs.YeChenExp.CauchyKernel

abbrev cauchyKernel_type := ℂ → ℂ

/-- The fundamental solution for the convention
`∂̄ = (∂ₓ + i ∂ᵧ)/2`. Division gives a total representative at zero. -/
def cauchyKernel : cauchyKernel_type := fun z => 1 / ((Real.pi : ℂ) * z)

abbrev cauchyPotential_type := (ℂ → ℂ) → ℂ → ℂ

/-- The area integral defining the Cauchy potential. For compactly supported
square-integrable data, absolute convergence is asserted almost everywhere. -/
def cauchyPotential : cauchyPotential_type :=
  fun u z => ∫ w, u w * cauchyKernel (z - w) ∂Base.planeArea

def cauchyKernel_locallyIntegrable_type : Prop :=
  LocallyIntegrable cauchyKernel Base.planeArea

def cauchyKernel_fundamental_type : Prop :=
  ∀ φ : ℂ → ℂ, WeakData.IsWeakTest univ φ →
    -(∫ z, cauchyKernel z * WeakData.wirtingerBar
      ((fderiv ℝ φ z) 1) ((fderiv ℝ φ z) Complex.I) ∂Base.planeArea) = φ 0

def cauchyPotential_ae_integrable_type : Prop :=
  ∀ (u : ℂ → ℂ) (K : Set ℂ), IsCompact K → MemLp u 2 Base.planeArea →
    (∀ᵐ z ∂Base.planeArea, z ∉ K → u z = 0) →
    ∀ᵐ z ∂Base.planeArea, Integrable (fun w => u w * cauchyKernel (z - w)) Base.planeArea

/-- The constant is uniform over data essentially supported in the fixed compact
set K. The difference estimate specifies continuity on that whole subspace. -/
def cauchyPotential_local_l2_type : Prop :=
  ∀ (K S : Set ℂ), IsCompact K → IsCompact S →
    ∃ C : ℝ≥0, ∀ u v : ℂ → ℂ, MemLp u 2 Base.planeArea → MemLp v 2 Base.planeArea →
      (∀ᵐ z ∂Base.planeArea, z ∉ K → u z = 0) →
      (∀ᵐ z ∂Base.planeArea, z ∉ K → v z = 0) →
      MemLp (cauchyPotential u) 2 (Base.planeArea.restrict S) ∧
      eLpNorm (cauchyPotential u - cauchyPotential v) 2 (Base.planeArea.restrict S) ≤
        (C : ℝ≥0∞) * eLpNorm (u - v) 2 Base.planeArea

def cauchyPotential_dbar_type : Prop :=
  ∀ (u : ℂ → ℂ) (K : Set ℂ), IsCompact K → MemLp u 2 Base.planeArea →
    (∀ᵐ z ∂Base.planeArea, z ∉ K → u z = 0) →
    WeakData.HasWeakDbarOn univ (cauchyPotential u) u

def cauchyPotential_smooth_type : Prop :=
  ∀ u : ℂ → ℂ, ContDiff ℝ ∞ u → HasCompactSupport u → ContDiff ℝ ∞ (cauchyPotential u)

def cauchyPotential_decay_type : Prop :=
  ∀ u : ℂ → ℂ, ContDiff ℝ ∞ u → HasCompactSupport u →
    Asymptotics.IsBigO (cocompact ℂ) (cauchyPotential u) (fun z : ℂ => ‖z‖⁻¹)

def cauchyPotential_derivatives_l2_type : Prop :=
  ∀ u : ℂ → ℂ, ContDiff ℝ ∞ u → HasCompactSupport u →
    MemLp (fderiv ℝ (cauchyPotential u)) 2 Base.planeArea

end Specs.YeChenExp.CauchyKernel
