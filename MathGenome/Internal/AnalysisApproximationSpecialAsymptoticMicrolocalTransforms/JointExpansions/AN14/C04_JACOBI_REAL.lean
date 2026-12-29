import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.EllipticData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C04_JACOBI_REAL
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
namespace JointExpansions.AN14.Jacobi
open Legendre Real

def am (m : ℝ) := Function.invFun (fun φ => F φ m)
def sn (m u : ℝ) := sin (am m u)
def cn (m u : ℝ) := cos (am m u)
def dn (m u : ℝ) := √(1 - m * sn m u ^ 2)

variable {m : ℝ} (hm : 0 < m) (h1 : m < 1)
include hm h1

private theorem rad_pos (x : ℝ) : 0 < 1 - m * sin x ^ 2 := by
  exact sub_pos.mpr ((mul_le_of_le_one_right hm.le (sin_sq_le_one x)).trans_lt h1)

private theorem wpos (x : ℝ) : 0 < weight m x :=
  Real.sqrt_pos.2 (rad_pos hm h1 x)

theorem derivF (x : ℝ) : HasDerivAt (fun t => F t m) (1 / weight m x) x := by
  have hc : Continuous (fun t => 1 / weight m t) := by
    apply continuous_const.div _ (fun t => (wpos hm h1 t).ne')
    unfold weight Specs.JointExpansions.AN14.Legendre.weight
    fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem monoF : StrictMono (fun t => F t m) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(derivF hm h1 x).deriv]
  exact one_div_pos.mpr (wpos hm h1 x)

omit hm h1 in
private theorem Fzero : F 0 m = 0 := by simp [F]

theorem bijectiveF : Function.Bijective (fun t => F t m) := by
  refine ⟨(monoF hm h1).injective, ?_⟩
  have hd (x : ℝ) : HasDerivAt (fun t => F t m - t) (1 / weight m x - 1) x :=
    (derivF hm h1 x).sub (hasDerivAt_id' x)
  have hmono : Monotone (fun t => F t m - t) := by
    apply monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
    intro x
    rw [(hd x).deriv, sub_nonneg, le_div_iff₀ (wpos hm h1 x), one_mul]
    exact Real.sqrt_le_one.mpr (sub_le_self _ (mul_nonneg hm.le (sq_nonneg _)))
  have hc : Continuous (fun t => F t m) := continuous_iff_continuousAt.mpr
    fun x => (derivF hm h1 x).continuousAt
  intro u
  have hl := hmono (min_le_right u 0)
  have hr := hmono (le_max_right u 0)
  simp only [Fzero, sub_zero] at hl hr
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc
    ((min_le_left u 0).trans (le_max_left u 0)) hc.continuousOn
    (show u ∈ Set.Icc (F (min u 0) m) (F (max u 0) m) from
      ⟨(sub_nonpos.mp hl).trans (min_le_left _ _), (le_max_left _ _).trans (sub_nonneg.mp hr)⟩)
  exact ⟨x, hx⟩

theorem shiftF (x : ℝ) : F (x + π) m = F x m + 2 * K m := by
  have hr (a : ℝ) (ha : ∀ t, weight m (a - t) = weight m t) (y : ℝ) :
      F (a - y) m + F y m = 2 * F (a / 2) m := by
    have hd (t : ℝ) : HasDerivAt (fun z => F (a - z) m + F z m) 0 t := by
      have d := ((derivF hm h1 (a - t)).comp t ((hasDerivAt_id' t).const_sub a)).add
        (derivF hm h1 t)
      simpa [Function.comp_def, ha] using! d
    have e := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) y (a / 2)
    simpa only [show a - a / 2 = a / 2 by ring, two_mul] using e
  have e := hr π (by intro t; simp [weight, Specs.JointExpansions.AN14.Legendre.weight,
    Real.sin_pi_sub]) (-x)
  have d := hr 0 (by intro t; simp [weight, Specs.JointExpansions.AN14.Legendre.weight]) x
  rw [sub_neg_eq_add, add_comm π x] at e
  simp only [zero_sub, zero_div, Fzero] at d
  unfold K
  linarith

theorem derivAm (u : ℝ) : HasDerivAt (am m) (dn m u) u := by
  have b := bijectiveF hm h1
  have ri : ∀ y, F (am m y) m = y := Function.rightInverse_invFun b.2
  have h : Monotone (am m) := by
    intro x y hxy
    apply (monoF hm h1).le_iff_le.mp
    simpa only [ri] using hxy
  have c := h.continuous_of_surjective (Function.invFun_surjective b.1)
  have d := HasDerivAt.of_local_left_inverse (c.continuousAt (x := u))
    (derivF hm h1 (am m u)) (one_div_pos.mpr (wpos hm h1 _)).ne'
    (Filter.Eventually.of_forall ri)
  rw [one_div, inv_inv] at d
  exact d

theorem derivDn (u : ℝ) : HasDerivAt (dn m) (-m * sn m u * cn m u) u := by
  have ds : HasDerivAt (sn m) (cn m u * dn m u) u := (derivAm hm h1 u).sin
  have hp : 0 < 1 - m * sn m u ^ 2 := rad_pos hm h1 _
  have hd : 0 < dn m u := Real.sqrt_pos.2 hp
  have d := (((ds.pow 2).const_mul m).const_sub 1).sqrt hp.ne'
  have e : -m * sn m u * cn m u =
      -(m * (2 * sn m u * (cn m u * dn m u))) / (2 * dn m u) := by
    field_simp
    <;> ring
  rw [e]
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using! d

omit hm h1 in
theorem realInversion :
  ∀ (m : ℝ), 0 < m → m < 1 →
    Function.Bijective (fun φ => F φ m) ∧
    (∀ φ, am m (F φ m) = φ) ∧
    (∀ u, F (am m u) m = u) ∧
    (sn m 0 = 0 ∧ cn m 0 = 1 ∧ dn m 0 = 1) ∧
    (sn m (K m) = 1 ∧ cn m (K m) = 0 ∧ dn m (K m) = √(1 - m)) ∧
    ∀ u : ℝ,
      HasDerivAt (am m) (dn m u) u ∧
      sn m u ^ 2 + cn m u ^ 2 = 1 ∧
      dn m u ^ 2 + m * sn m u ^ 2 = 1 ∧
      HasDerivAt (sn m) (cn m u * dn m u) u ∧
      HasDerivAt (cn m) (-sn m u * dn m u) u ∧
      HasDerivAt (dn m) (-m * sn m u * cn m u) u ∧
      am m (u + 2 * K m) = am m u + π ∧
      sn m (u + 2 * K m) = -sn m u ∧
      cn m (u + 2 * K m) = -cn m u ∧
      dn m (u + 2 * K m) = dn m u
    := by
  intro m hm h1
  have b := bijectiveF hm h1
  have l : ∀ x, am m (F x m) = x := Function.leftInverse_invFun b.1
  have r : ∀ u, F (am m u) m = u := Function.rightInverse_invFun b.2
  have z := l 0
  rw [Fzero] at z
  refine ⟨b, l, r, ?_, ?_, ?_⟩
  · simp [sn, cn, dn, z]
  · simp [sn, cn, dn, K, l]
  intro u
  have a := derivAm hm h1 u
  have s : am m (u + 2 * K m) = am m u + π := by
    apply b.1
    change F (am m (u + 2 * K m)) m = F (am m u + π) m
    rw [r, shiftF hm h1, r]
  refine ⟨a, sin_sq_add_cos_sq _, ?_, a.sin, a.cos, derivDn hm h1 u, s, ?_, ?_, ?_⟩
  · have hp : 0 < 1 - m * sn m u ^ 2 := rad_pos hm h1 _
    rw [dn, Real.sq_sqrt hp.le, sub_add_cancel]
  · simp [sn, s, sin_add_pi]
  · simp [cn, s, cos_add_pi]
  · simp [dn, sn, s, sin_add_pi]

end JointExpansions.AN14.Jacobi
