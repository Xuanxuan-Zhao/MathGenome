import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C01_MULTIPLICATION
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C01_BOHR
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.MultiplicationConstant

open Filter Topology Finset Set
namespace JointExpansions.AN14

section
open Real

private noncomputable def F (m : ℕ) (x : ℝ) :=
  (m : ℝ)^x * ∏ j ∈ range m, Gamma ((x+j)/m)

private lemma F_pos {m : ℕ} (hm : 0 < (m : ℝ)) {x : ℝ} (hx : 0 < x) :
    0 < F m x :=
  mul_pos (rpow_pos_of_pos hm _) (prod_pos fun j _ => Gamma_pos_of_pos (by positivity))

private lemma F_step {m : ℕ} (hm : 0 < (m : ℝ)) {x : ℝ} (hx : 0 < x) :
    F m (x+1) = x * F m x := by
  have h := prod_range_succ' (fun j : ℕ => Gamma ((x+j)/m)) m
  rw [prod_range_succ, add_div, div_self hm.ne', Gamma_add_one (by positivity)] at h
  simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one,
    show ∀ j : ℝ, x+(j+1) = x+1+j by intros; ring] at h
  rw [← mul_assoc] at h
  have he := mul_right_cancel₀ (Gamma_pos_of_pos (show 0 < x/m by positivity)).ne'
    h
  unfold F
  rw [rpow_add hm, rpow_one, ← he]
  field_simp

private lemma F_conv {m : ℕ} (hm : 0 < (m : ℝ)) :
    ConvexOn ℝ (Ioi 0) (log ∘ fun x => F m x / F m 1) := by
  have hl (x : ℝ) (hx : 0 < x) :
      log (F m x / F m 1) = x * log m +
        (∑ j ∈ range m, log (Gamma ((x+j)/m))) - log (F m 1) := by
    have hp (j : ℕ) : 0 < Gamma ((x+j)/m) := Gamma_pos_of_pos (by positivity)
    rw [log_div (F_pos hm hx).ne' (F_pos hm zero_lt_one).ne']
    unfold F
    rw [log_mul (by positivity) (prod_pos (fun j _ => hp j)).ne', log_rpow hm,
      log_prod (fun j _ => (hp j).ne')]
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz := (convex_Ioi (0 : ℝ) (𝕜 := ℝ)) hx hy ha hb hab
  change 0 < x at hx
  change 0 < y at hy
  change 0 < a*x+b*y at hz
  simp only [Function.comp_apply, hl _ hz, hl x hx, hl y hy, smul_eq_mul]
  have hs : (∑ j ∈ range m, log (Gamma ((a*x+b*y+j)/m))) ≤
      ∑ j ∈ range m, (a*log (Gamma ((x+j)/m)) + b*log (Gamma ((y+j)/m))) := by
    refine sum_le_sum fun j _ => ?_
    have h := convexOn_log_Gamma.2
      (show 0 < (x+j)/m by positivity) (show 0 < (y+j)/m by positivity) ha hb hab
    simp only [Function.comp_apply, smul_eq_mul] at h
    rw [show (a*x+b*y+j)/m = a*((x+j)/m)+b*((y+j)/m) by
      field_simp
      nlinarith [congrArg (fun t : ℝ => t * j) hab]]
    exact h
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hs
  linarith [congrArg (fun t : ℝ => t * log (F m 1)) hab]

private lemma real_formula (m : ℕ) (hm : 1 ≤ m) (t : ℝ) (ht : 0 < t) :
    (∏ j ∈ range m, Gamma (t+j/(m : ℝ))) =
      (2*π)^(((m : ℝ)-1)/2) * (m : ℝ)^(1/2-m*t) * Gamma (m*t) := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast hm
  have h1 := F_pos hp zero_lt_one
  have he := Gamma_bohrMollerup_unique (fun x => F m x / F m 1)
    (fun x hx => div_pos (F_pos hp hx) h1) (div_self h1.ne')
    (fun x hx => by rw [F_step hp hx, mul_div_assoc]) (F_conv hp)
  have hc : F m 1 = (2*π)^(((m : ℝ)-1)/2) * √(m : ℝ) := by
    refine tendsto_nhds_unique ?_ (multiplicationConstant m hm)
    refine (tendsto_const_nhds (x := F m 1)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact (div_eq_iff (Gamma_pos_of_pos hx).ne').mpr
      (((div_eq_iff h1.ne').mp (he hx)).trans (mul_comm _ _)) |>.symm
  have h := (div_eq_iff h1.ne').mp (he (show 0 < (m : ℝ)*t by positivity))
  rw [hc, sqrt_eq_rpow, F, mul_comm (m : ℝ) t] at h
  simp only [add_div, mul_div_cancel_right₀ _ hp.ne'] at h
  rw [rpow_sub hp, mul_comm (m : ℝ) t]
  have hn := (rpow_pos_of_pos hp (t*m)).ne'
  rw [← mul_div_assoc, div_mul_eq_mul_div, eq_div_iff hn]
  linear_combination h
end

open Complex
private lemma cast_formula (m : ℕ) (hm : 1 ≤ m) (t : ℝ) (ht : 0 < t) :
    (∏ j ∈ range m, Gamma ((t : ℂ)+j/(m : ℂ))) =
      (2*(Real.pi : ℂ))^(((m : ℂ)-1)/2) * (m : ℂ)^(1/2-m*(t : ℂ)) *
        Gamma (m*(t : ℂ)) := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast hm
  have h := congrArg Complex.ofReal (real_formula m hm t ht)
  rw [ofReal_mul, ofReal_mul, ofReal_cpow (by positivity), ofReal_cpow hp.le,
    ofReal_prod] at h
  simp only [← Gamma_ofReal, ofReal_add, ofReal_div, ofReal_natCast,
    ofReal_mul, ofReal_ofNat, ofReal_sub, ofReal_one] at h
  exact h

theorem gaussMultiplication : Specs.gaussMultiplication := by
  intro m hm
  have hn : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  let L := fun z : ℂ => ∏ j ∈ range m, Gamma (z+j/(m : ℂ))
  let R := fun z : ℂ => (2*(Real.pi : ℂ))^(((m : ℂ)-1)/2) *
    (m : ℂ)^(1/2-m*z) * Gamma (m*z)
  have hl : Differentiable ℂ (fun z => (L z)⁻¹) := by
    simp only [L, ← prod_inv_distrib]
    refine Differentiable.fun_finsetProd
      (f := fun j : ℕ => fun z : ℂ => (Gamma (z+j/(m : ℂ)))⁻¹) ?_
    intro j _
    exact differentiable_one_div_Gamma.comp (differentiable_id.add (differentiable_const _))
  have hr : Differentiable ℂ (fun z => (R z)⁻¹) := by
    simp only [R, mul_inv, ← cpow_neg]
    refine ((differentiable_const _).mul ?_).mul
      (differentiable_one_div_Gamma.comp (differentiable_id.const_mul (m : ℂ)))
    intro z
    exact DifferentiableAt.const_cpow (by fun_prop) (Or.inl hn)
  constructor
  · change Meromorphic L
    have h : Meromorphic L⁻¹ := fun z => (hl.analyticAt z).meromorphicAt
    simpa using h.inv
  · have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 1) (𝓝[≠] 1) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨tendsto_nhdsWithin_of_tendsto_nhds continuous_ofReal.continuousAt,
        eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht => ofReal_ne_one.mpr ht)⟩
    have he : (fun z => (L z)⁻¹) = fun z => (R z)⁻¹ := by
      refine AnalyticOnNhd.eq_of_frequently_eq
        (hl.differentiableOn.analyticOnNhd isOpen_univ)
        (hr.differentiableOn.analyticOnNhd isOpen_univ) (ht.frequently ?_)
      refine ((Eventually.filter_mono nhdsWithin_le_nhds) ?_).frequently
      filter_upwards [eventually_gt_nhds zero_lt_one] with t h
      exact congrArg Inv.inv (cast_formula m hm t h)
    intro z
    exact inv_injective (congrFun he z)

theorem legendreDuplication : Specs.legendreDuplication := by
  intro z
  rw [Gamma_mul_Gamma_add_half]
  ring

end JointExpansions.AN14
