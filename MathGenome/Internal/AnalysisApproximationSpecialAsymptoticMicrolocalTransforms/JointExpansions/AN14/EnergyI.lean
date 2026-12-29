import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.EnergyI
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace JointExpansions.AN14.Painleve.EnergyRow

theorem L_I (x y : ℂ) (hy : y ≠ 0) : I.L x y = -1 / y^2 := by
  have hn := ((hasDerivAt_const y (1 : ℂ)).fun_div (hasDerivAt_id' y) hy).deriv
  change deriv (I.n x) y = _ at hn
  simp [L, m, equation, A, B, hn]

theorem primitiveAt_I (p : Parameters) (x y : ℂ) (hy : y ≠ 0) :
    I.PrimitiveAt p primitiveI x y := by
  have hc := ((((hasDerivAt_id' y).pow 3).const_mul (-4 : ℂ)).sub
    ((hasDerivAt_id' y).const_mul (2*x))).deriv
  have hp := (hasDerivAt_const y (-1 : ℂ)).fun_div
    (((hasDerivAt_id' y).pow 2).const_mul (2 : ℂ)) (by dsimp; exact mul_ne_zero two_ne_zero (pow_ne_zero _ hy))
  unfold PrimitiveAt D
  rw [L_I x y hy]
  change deriv (I.c p x) y = _ at hc
  rw [hc]
  simp only [n, equation, B, m, C, deriv_const]
  convert hp using 1
  · rfl
  norm_num
  field_simp
  ring

theorem J_I (p : Parameters) (x y : ℂ) (hy : y ≠ 0) :
    I.J p primitiveI x y = -x / y + 1 / (2*y^4) := by
  have hc := ((hasDerivAt_const x (-4*y^3)).sub
    (((hasDerivAt_id' x).const_mul (2 : ℂ)).mul_const y)).deriv
  unfold J R
  rw [L_I x y hy]
  change deriv (fun t => I.c p t y) x = _ at hc
  rw [hc]
  simp only [c, equation, n, C, primitiveI, deriv_const]
  field_simp
  ring

theorem energyI : Spec.energyI := by
  intro p
  constructor
  · intro x y hy
    exact ⟨by simp [m, equation, A]; exact deriv_const y (1 : ℂ), primitiveAt_I p x y hy⟩
  refine ⟨fun a => -(a.2^2) / 2, fun a => -(a.2^2),
    fun a => -a.1 * a.2 + a.2^4 / 2, ?_, ?_⟩
  · intro a
    have hw : AnalyticAt ℂ (fun b : ℂ × ℂ => b.2) a := analyticAt_snd
    have hx : AnalyticAt ℂ (fun b : ℂ × ℂ => b.1) a := analyticAt_fst
    exact ⟨(hw.pow 2).neg.div_const, (hw.pow 2).neg,
      (hx.neg.mul hw).add (hw.pow 4).div_const⟩
  · intro x y hy
    rw [L_I x y hy, J_I p x y hy]
    unfold primitiveI
    refine ⟨?_, ?_, ?_⟩ <;> field_simp

end JointExpansions.AN14.Painleve.EnergyRow
