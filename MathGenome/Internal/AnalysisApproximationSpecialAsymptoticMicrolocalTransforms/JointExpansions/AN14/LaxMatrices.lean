import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.LaxMatrices
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.HamiltonianI
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

namespace JointExpansions.AN14
noncomputable section

def laxRI (q : ℂ → ℂ) (x t : ℂ) := x - q t

def laxQI (q p : ℂ → ℂ) (x t : ℂ) :=
  4 * x ^ 3 + 2 * t * x + 2 * hamiltonianI t (q t) (p t)

def laxAI (q p : ℂ → ℂ) (x t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; laxQI q p x t - p t / laxRI q x t, 1 / laxRI q x t]

def laxBI (q p : ℂ → ℂ) (x t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-p t / (2 * laxRI q x t), 1 / (2 * laxRI q x t);
    laxQI q p x t / (2 * laxRI q x t), -p t / (2 * laxRI q x t)]

/-- Discrepancy in the order B_x - A_t + BA - AB. -/
def laxCurvatureI (q p : ℂ → ℂ) (x t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    deriv (fun y => laxBI q p y t i j) x - deriv (fun s => laxAI q p x s i j) t +
    (laxBI q p x t * laxAI q p x t) i j - (laxAI q p x t * laxBI q p x t) i j

theorem laxQI_at_q (q p : ℂ → ℂ) (t : ℂ) : laxQI q p (q t) t = p t ^ 2 := by
  unfold laxQI hamiltonianI Specs.JointExpansions.AN14.hamiltonianI
  ring

private theorem expandQ (q p : ℂ → ℂ) (x t : ℂ) :
    laxQI q p x t = p t ^ 2 + (12 * q t ^ 2 + 2 * t) * (x - q t) +
      12 * q t * (x - q t) ^ 2 + 4 * (x - q t) ^ 3 := by
  rw [← laxQI_at_q q p t]
  unfold laxQI
  ring

set_option maxHeartbeats 800000 in
theorem laxCurvatureI_formula {q p : ℂ → ℂ} {x t : ℂ}
    (hq : DifferentiableAt ℂ q t) (hp : DifferentiableAt ℂ p t)
    (hr : laxRI q x t ≠ 0) :
    laxCurvatureI q p x t =
      !![0, 0; (p t * deriv q t - p t ^ 2) / laxRI q x t ^ 2 +
        (deriv p t - (6 * q t ^ 2 + t)) / laxRI q x t -
        2 * (deriv (fun s => hamiltonianI s (q s) (p s)) t + q t),
        (p t - deriv q t) / laxRI q x t ^ 2] := by
  have hH : DifferentiableAt ℂ (fun s => hamiltonianI s (q s) (p s)) t := by
    unfold hamiltonianI Specs.JointExpansions.AN14.hamiltonianI
    fun_prop
  have hX : HasDerivAt (fun y => laxQI q p y t) (12 * x ^ 2 + 2 * t) x := by
    have h := ((((hasDerivAt_id' x).pow 3).const_mul 4).add
      ((hasDerivAt_id' x).const_mul (2 * t))).add_const (2 * hamiltonianI t (q t) (p t))
    convert h using 1 <;> first | rfl | norm_num <;> ring
  have hT : HasDerivAt (fun s => laxQI q p x s)
      (2 * x + 2 * deriv (fun s => hamiltonianI s (q s) (p s)) t) t := by
    have h := ((((hasDerivAt_id' t).const_mul 2).mul_const x).const_add
      (4 * x ^ 3)).add (hH.hasDerivAt.const_mul 2)
    convert h using 1 <;> first | rfl | ring
  have hx : HasDerivAt (fun y => 2 * laxRI q y t) (2 * 1) x :=
    ((hasDerivAt_id' x).sub_const (q t)).const_mul 2
  have ht : HasDerivAt (fun s => laxRI q x s) (-deriv q t) t :=
    hq.hasDerivAt.const_sub x
  have hn : 2 * laxRI q x t ≠ 0 := mul_ne_zero two_ne_zero hr
  have hb := ((hasDerivAt_const x (-p t)).fun_div hx hn).deriv
  have ha := ((hasDerivAt_const x (1 : ℂ)).fun_div hx hn).deriv
  have hd := (hX.fun_div hx hn).deriv
  have hu := ((hasDerivAt_const t (1 : ℂ)).fun_div ht hr).deriv
  have hv := (hT.fun_sub (hp.hasDerivAt.fun_div ht hr)).deriv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-one_div, laxCurvatureI, laxAI, laxBI, Matrix.mul_apply, Fin.sum_univ_two,
      hb, ha, hd, hu, hv] <;>
    (try simp only [expandQ]) <;>
    unfold laxRI at hr ⊢ <;> field_simp <;> ring

theorem laxFlatI_iff {q p : ℂ → ℂ} {t : ℂ}
    (hq : DifferentiableAt ℂ q t) (hp : DifferentiableAt ℂ p t) :
    (∀ x, laxRI q x t ≠ 0 → laxCurvatureI q p x t = 0) ↔
      HasDerivAt q (p t) t ∧ HasDerivAt p (6 * q t ^ 2 + t) t := by
  constructor
  · intro flat
    have atShift (z : ℂ) (hz : z ≠ 0) := by
      have hr : laxRI q (q t + z) t ≠ 0 := by simpa [laxRI] using hz
      have h := flat _ hr
      rw [laxCurvatureI_formula hq hp hr, show laxRI q (q t + z) t = z by simp [laxRI]] at h
      exact h
    have hpos := atShift 1 one_ne_zero
    have hneg := atShift (-1) (neg_ne_zero.mpr one_ne_zero)
    have hq' := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) hpos
    have h₁ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hpos
    have h₂ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hneg
    norm_num at hq' h₁ h₂
    have eqp : deriv p t = 6 * q t ^ 2 + t := by
      linear_combination (h₁ - h₂) / 2
    exact ⟨(sub_eq_zero.mp hq').symm ▸ hq.hasDerivAt, eqp ▸ hp.hasDerivAt⟩
  · rintro ⟨dq, dp⟩ x hr
    rw [laxCurvatureI_formula hq hp hr, dq.deriv, dp.deriv,
      (hasDerivAt_hamiltonianI dq dp).deriv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_two]

end
end JointExpansions.AN14
