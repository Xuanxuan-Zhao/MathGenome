import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Spatial
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section
open MeasureTheory Set Real
open scoped ContDiff
namespace FourVolumes.EQ01.Sector.Spec
open FourVolumes.EQ01.Spatial.Spec

def sector : Domain 2 :=
  ⟨{x | ‖x‖ < 1 ∧ (0 < x 1 ∨ x 0 < 0)}, by
    exact (isOpen_lt continuous_norm continuous_const).inter
      ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)).union
        (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const))⟩

def polar (r θ : ℝ) : Space 2 := !₂[r * cos θ, r * sin θ]

def Cutoff (χ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧
    (∀ r ∈ Icc 0 a, χ r = 1) ∧ ∀ r ≥ b, χ r = 0

def profile (χ : ℝ → ℝ) (θ r : ℝ) := χ r * r ^ (2 / 3 : ℝ) * sin (2 * θ / 3)

def radialSecond (χ : ℝ → ℝ) (θ : ℝ) := deriv (deriv (profile χ θ))

def radialClaim : Prop :=
  ∀ χ, Cutoff χ → ∃ a c : ℝ, 0 < a ∧ a < 1 ∧ 0 < c ∧
    ∀ θ ∈ Ioo (π / 2) π,
      (∀ r ∈ Ioo 0 a, c * r ^ (-4 / 3 : ℝ) ≤ |radialSecond χ θ r|) ∧
      ¬ IntegrableOn (fun r => r * (radialSecond χ θ r)^2) (Ioo 0 a)

def geometry : Prop :=
  P201.IsBoundedLipschitzOpen sector ∧ IsConnected (sector : Set (Space 2))

def cutoffExists : Prop := ∃ χ, Cutoff χ

def exampleClaim : Prop :=
  ∀ χ, Cutoff χ → ∃ u : Space 2 → ℝ,
    (∀ r ∈ Ioo 0 1, ∀ θ ∈ Ioo 0 (3 * π / 2), u (polar r θ) = profile χ θ r) ∧
    ContinuousOn u (closure (sector : Set (Space 2))) ∧
    EqOn u 0 (frontier (sector : Set (Space 2))) ∧
    ContDiffOn ℝ ∞ u (sector : Set (Space 2)) ∧
    (∃ a > (0 : ℝ), ∀ x ∈ sector, ‖x‖ < a → laplacian u x = 0) ∧
    (∃ v : H10 ℝ sector, u =ᵐ[domainMeasure sector] ⇑(P201.hZeroUnderlying sector v)) ∧
    (MemLp (laplacian u) 2 (domainMeasure sector) ∧
      P201.distributionLaplacian (P201.regularDistribution sector u) =
        P201.regularDistribution sector (laplacian u)) ∧
    ¬ MemH sector 2 u
end FourVolumes.EQ01.Sector.Spec
