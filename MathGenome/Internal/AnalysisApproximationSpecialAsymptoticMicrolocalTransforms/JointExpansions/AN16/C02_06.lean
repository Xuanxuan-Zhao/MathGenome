import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C02_06
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.RectangleShift
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C02_02
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch08.ResidueComputation
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open MeasureTheory Complex Filter D12Complex.Residue
open scoped Topology
namespace JointExpansions.AN16

theorem inverseLineShift : Expected.inverseLineShift := rectangleShift

private lemma mellinPower {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (x : ℂ) ^ (-s) = exp (-(Real.log x : ℂ) * s) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ofReal_log hx.le]
  congr 1
  ring

theorem mellinShift : Expected.mellinShift := by
  intro a b Ω P F hab ho hs hp hd decay f hf he
  have shift := rectangleShift a b Ω P F hab ho hs hp hd decay
  have lines : Integrable (onLine a F) ∧ Integrable (onLine b F) := by
    have h := shift (fun s => (↑(1 : ℝ) : ℂ) ^ (-s)) (.inr ⟨1, one_pos, rfl⟩)
    unfold onLine
    simpa using And.intro h.1 h.2.1
  let c := (2 * (Real.pi : ℂ))⁻¹
  refine ⟨‖c‖ * ∫ τ, ‖onLine a F τ‖, mul_nonneg (norm_nonneg _)
    (integral_nonneg fun _ => norm_nonneg _), ?_⟩
  intro x ℓ hl
  let H := fun s : ℂ => (x : ℂ) ^ (-s) * F s
  have hr := ((absoluteLines b f).2 hf).1.2 (he ▸ lines.2) |>.2.2 x ℓ hl
  have right : Specs.JointExpansions.AN16.verticalIntegral b H = ℓ := by
    rw [← hr]
    unfold verticalValue Specs.JointExpansions.AN16.verticalIntegral
    congr 1
    apply integral_congr_ae
    filter_upwards with τ
    have eq := congrFun he τ
    unfold onLine at eq
    dsimp only [H]
    rw [mellinPower hl.1, eq, ofReal_neg, mul_comm (-(Real.log x : ℂ))]
  have hsx : ℓ = Specs.JointExpansions.AN16.verticalIntegral a H + ∑ z ∈ P, residue H z :=
    right.symm.trans (shift _ (.inr ⟨x, hl.1, rfl⟩)).2.2
  refine ⟨hsx, ?_⟩
  rw [hsx, add_sub_cancel_right, Specs.JointExpansions.AN16.verticalIntegral, norm_mul]
  have hn : ∀ τ : ℝ, ‖H (a + I * τ)‖ = x ^ (-a) * ‖onLine a F τ‖ := by
    intro τ
    dsimp only [H]
    rw [norm_mul, mellinPower hl.1, norm_exp,
      Real.rpow_def_of_pos hl.1]
    simp [onLine]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)).trans ?_
  simp_rw [hn]
  rw [integral_const_mul]
  exact le_of_eq (by unfold c; ring)

theorem mellinPole : Expected.mellinPole := by
  intro F g z m U hm hz hg he
  let n := m - 1
  refine ⟨fun j => (n.factorial : ℂ)⁻¹ * n.choose j * (-1 : ℂ)^j *
    iteratedDeriv (n-j) g z, ?_⟩
  intro x hx
  let w := -(Real.log x : ℂ)
  let h := fun s : ℂ => exp (w*s)
  have hh : Differentiable ℂ h := by unfold h; fun_prop
  have hg' : DifferentiableOn ℂ g U := fun s hs => (hg.2 s hs).differentiableWithinAt
  have hc : ContDiffAt ℂ n g z := (hg'.analyticAt (hg.1.mem_nhds hz)).contDiffAt
  have hk : ContDiffAt ℂ n h z := by unfold h; fun_prop
  rw [D12Complex.ResidueComputation.residue_pole_formula _ (h * g) z m U hm hz
    ⟨hg.1, fun s hs => (hh s).mul (hg.2 s hs)⟩ ?_, iteratedDeriv_mul hk hc,
    mellinPower hx, show n + 1 = m from Nat.sub_add_cancel hm, Finset.mul_sum, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro j _
    unfold h
    rw [iteratedDeriv_cexp_const_mul]
    unfold w
    rw [neg_pow]
    ring
  · filter_upwards [he] with s hs
    rw [Pi.mul_apply, hs, mellinPower hx]
    unfold h w
    ring

end JointExpansions.AN16
