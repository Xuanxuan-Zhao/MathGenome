import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.EquatorAverage
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.LegendreEquation

noncomputable section
open MeasureTheory Polynomial Specs.JointExpansions.AN13
namespace JointExpansions.AN16.Funk

def latitude (z : S) (t r : ℝ) (h : t^2 + r^2 = 1) (w : Circle z) : S :=
  ⟨t • z.val + r • w.val.val, by
    have hw : ‖w.val.val‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
    have ho := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.val.property
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, ho,
      norm_smul, norm_smul, hw, mem_sphere_zero_iff_norm.mp z.property,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
    simpa using h⟩

def zonal (z : S) (p : ℂ[X]) (x : S) : ℂ := p.eval (inner ℝ z.val x.val : ℂ)

namespace Expected
def zonalLaplacian : Prop := ∀ z p x,
  sphereLaplacian (zonal z p) x =
    zonal z ((1-Polynomial.X^2) * derivative (derivative p) - 2*Polynomial.X * derivative p) x

def zonalAverage : Prop := ∀ l, ∀ f ∈ sphericalHarmonics l, ∀ z : S,
  ∃ g ∈ sphericalHarmonics l, g z = f z ∧
    g = zonal z (C (f z) * (legendre l).map (algebraMap ℝ ℂ)) ∧
    ∀ (t r : ℝ) (h : t^2 + r^2 = 1) (x : S), inner ℝ z.val x.val = t →
      (∫ w, f (latitude z t r h w) ∂arc z) = g x
end Expected
end JointExpansions.AN16.Funk
