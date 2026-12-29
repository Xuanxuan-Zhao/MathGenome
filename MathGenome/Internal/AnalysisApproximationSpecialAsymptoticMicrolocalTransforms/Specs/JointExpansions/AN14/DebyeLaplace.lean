import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C05_BESSEL_K_INTEGRAL
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C02_LAPLACE
import Mathlib.Analysis.SpecialFunctions.Arsinh

open MeasureTheory Filter Set Metric Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace JointExpansions.AN14.DebyeLaplace
open AN15 AN15.Laplace
abbrev E := Laplace.Space 1
def coord : E ≃ₗᵢ[ℝ] ℝ := (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm
def phase (z t : ℝ) := z * Real.cosh t - t
def center (z : ℝ) := Real.arsinh (1/z)
def d (z : ℝ) := Real.sqrt (1 + z^2)
def eta (z : ℝ) := d z - center z
def shifted (z : ℝ) (x : E) := phase z (center z + coord x)
def jac (X : E → E) := density (fun _ => 1) 0 X
def lead (ν z : ℝ) :=
  Real.sqrt (Real.pi / (2 * ν)) * (Real.sqrt (d z))⁻¹ * Real.exp (-ν * eta z)

namespace Specs
def whole : Prop := ∀ ν z : ℝ, 0 < ν → 0 < z →
  besselK ν (↑(ν*z) : ℂ) =
    (∫ t : ℝ, Real.exp (-ν * phase z t) • (1 : ℂ)) / 2

def minimum : Prop := ∀ z : ℝ, 0 < z →
  phase z (center z) = eta z ∧
  (∀ t, z / 2 * (t - center z)^2 ≤ phase z t - eta z) ∧
  fderiv ℝ (shifted z) 0 = 0 ∧
  ∀ x y, hess (shifted z) 0 x y = d z * ⟪x,y⟫

def uniform : Prop := ∀ a b : ℝ, 0 < a →
  ∃ R > 0, ∃ X : Icc a b → E → E,
  (∀ i, X i 0 = 0 ∧ ContDiffOn ℝ ∞ (X i) (ball 0 R) ∧
    (∀ u ∈ ball (0 : E) R, shifted i (X i u) = eta i + ‖u‖^2/2) ∧
    (∃ W : E → E, W 0 = 0 ∧ fderiv ℝ W 0 = Real.sqrt (d i) • ContinuousLinearMap.id ℝ E ∧
      (∀ u ∈ ball (0 : E) R, W (X i u) = u)) ∧
    jac (X i) 0 = ((Real.sqrt (d i))⁻¹ : ℝ)) ∧
  ∀ N : ℕ, 1 ≤ N → ∃ C > (0 : ℝ), ∀ᶠ ν : ℝ in atTop, ∀ i : Icc a b,
    ∃ e : ℂ, ‖e‖ ≤ C / ν^N ∧
      besselK ν (↑(ν*i.val) : ℂ) = lead ν i •
        (((Real.sqrt (d i) : ℂ) *
          (∑ j ∈ Finset.range N, (Laplacian.laplacian^[j] (jac (X i))) 0 /
            (2 ^ j * (j.factorial : ℂ) * (ν : ℂ)^j))) + e)
end Specs
end JointExpansions.AN14.DebyeLaplace
