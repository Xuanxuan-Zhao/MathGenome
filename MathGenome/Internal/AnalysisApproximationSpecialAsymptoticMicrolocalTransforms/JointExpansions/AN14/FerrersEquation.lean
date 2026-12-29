import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.FerrersEquation
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C02_GAUSS
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
open Complex Filter Topology
namespace JointExpansions.AN14

private def argT (x : ℝ) : ℝ := (1-x)/2

private lemma argT_disk {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) : ‖(argT x : ℂ)‖ < 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
  unfold argT
  constructor <;> linarith [hx.1, hx.2]

theorem ferrersP_series : Specs.ferrersP_series := by
  intro ν μ x hx
  dsimp only
  rw [show (1 - (1-x)/2) / ((1-x)/2) = (1+x)/(1-x) by
    have h : 1-x ≠ 0 := by linarith [hx.2]
    field_simp
    <;> ring]
  exact (regGauss_disk (-ν) (ν+1) (1-μ) _ (argT_disk hx)).1.mul_left (ferrersFactor μ x)

theorem ferrersP_holomorphic : Specs.ferrersP_holomorphic := by
  intro x hx p
  apply DifferentiableAt.mul
  · unfold ferrersFactor
    fun_prop
  · let f : ℂ × ℂ → GaussPoint := fun q => (-q.1,q.1+1,1-q.2,argT x)
    have hf : DifferentiableAt ℂ f p := by unfold f; fun_prop
    exact (regGauss_holomorphic (f p) (argT_disk hx)).comp p hf


private lemma denom_ne {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) : 1 - (x : ℂ)^2 ≠ 0 := by
  exact_mod_cast (show 1-x^2 ≠ 0 by nlinarith [hx.1,hx.2])

private lemma factor_deriv (μ : ℂ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    HasDerivAt (ferrersFactor μ) (ferrersFactor μ x * (μ/(1-(x : ℂ)^2))) x := by
  have hp : 1+x ≠ 0 := by linarith [hx.1]
  have hm : 1-x ≠ 0 := by linarith [hx.2]
  have h := ((((hasDerivAt_id' x).const_add 1).div
    ((hasDerivAt_id' x).const_sub 1) hm).log (div_ne_zero hp hm))
  have he : HasDerivAt (fun u : ℝ => Real.log ((1+u)/(1-u))) (2/(1-x^2)) x := by
    convert h using 1
    have hd : 1-x^2 ≠ 0 := by nlinarith [hx.1,hx.2]
    simp only [Pi.div_apply]
    field_simp
    <;> ring
  refine HasDerivAt.congr_deriv (he.ofReal_comp.mul_const (μ/2)).cexp ?_
  unfold ferrersFactor
  push_cast
  ring

private lemma pull_deriv {v : ℂ → ℂ} {x : ℝ} (hv : AnalyticAt ℂ v (argT x)) :
    HasDerivAt (fun u : ℝ => v (argT u)) (-deriv v (argT x) / 2) x := by
  have ht : HasDerivAt argT (-1/2) x := ((hasDerivAt_id' x).const_sub 1).div_const 2
  have h := hv.differentiableAt.hasDerivAt.comp_ofReal.scomp x ht
  rw [Complex.real_smul] at h
  push_cast at h
  exact h.congr_deriv (by ring)

private def sol (ν μ : ℂ) := regularizedGaussSeries (-ν) (ν+1) (1-μ)

private lemma sol_an (ν μ : ℂ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    AnalyticAt ℂ (sol ν μ) (argT x) :=
  (regGauss_disk _ _ _ _ (argT_disk hx)).2.1

private lemma prod_deriv (ν μ : ℂ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    HasDerivAt (ferrersP ν μ)
      (ferrersFactor μ x * (μ/(1-(x : ℂ)^2)) * sol ν μ (argT x) +
       ferrersFactor μ x * (-deriv (sol ν μ) (argT x) / 2)) x :=
  (factor_deriv μ hx).mul (pull_deriv (sol_an ν μ hx))

private def flux (μ : ℂ) (v : ℂ → ℂ) (u : ℝ) :=
  ferrersFactor μ u * (μ * v (argT u) - (1-(u : ℂ)^2)/2 * deriv v (argT u))

private lemma flux_eq (ν μ : ℂ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    (fun u : ℝ => (1-(u : ℂ)^2) * deriv (ferrersP ν μ) u) =ᶠ[𝓝 x]
      flux μ (sol ν μ) := by
  filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu
  rw [(prod_deriv ν μ hu).deriv]
  unfold flux
  have hd := denom_ne hu
  field_simp
  ring

private lemma flux_algebra (ν μ X g v w r : ℂ) (hd : 1-X^2 ≠ 0)
    (h : (1-X)/2 * (1-(1-X)/2) * r +
      (1-μ - (-ν+(ν+1)+1)*((1-X)/2))*w - -ν*(ν+1)*v = 0) :
    g * (μ/(1-X^2)) * (μ*v - (1-X^2)/2*w) +
      g * (μ*(-w/2) - (-X*w + (1-X^2)/2*(-r/2))) =
    -(ν*(ν+1) - μ^2/(1-X^2)) * (g*v) := by
  rw [← add_zero (-(ν*(ν+1) - μ^2/(1-X^2)) * (g*v)), ← mul_zero g, ← h]
  field_simp
  ring

theorem ferrersP_equation : Specs.ferrersP_equation := by
  intro ν μ x hx
  refine ⟨(prod_deriv ν μ hx).differentiableAt, ?_⟩
  have hd : HasDerivAt (fun u : ℝ => (1-(u : ℂ)^2)/2) (-(x : ℂ)) x := by
    refine ((((hasDerivAt_id' x).ofReal_comp.pow 2).const_sub 1).div_const 2).congr_deriv ?_
    simp
    <;> ring
  have ha := sol_an ν μ hx
  have hf := (factor_deriv μ hx).mul
    (((pull_deriv ha).const_mul μ).sub (hd.mul (pull_deriv ha.deriv)))
  refine (hf.congr_deriv ?_).congr_of_eventuallyEq (flux_eq ν μ hx)
  apply flux_algebra ν μ x _ _ _ _ (denom_ne hx)
  have hg : gaussOperator (-ν) (ν+1) (1-μ) (sol ν μ) (argT x) = 0 :=
    (regGauss_disk _ _ _ _ (argT_disk hx)).2.2
  unfold gaussOperator argT at hg
  push_cast at hg
  unfold argT
  push_cast
  exact hg

end JointExpansions.AN14
