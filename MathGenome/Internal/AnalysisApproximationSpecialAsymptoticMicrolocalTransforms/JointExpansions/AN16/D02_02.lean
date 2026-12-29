import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.D02_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.ExteriorAbel
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C05_01
import Batteries.Tactic.OpenPrivate

open MeasureTheory Filter Set Metric JointExpansions.AN19
open scoped Topology RealInnerProductSpace
namespace JointExpansions.AN16.D02_02
open ExteriorAbel
open private planeDim from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C05_01

private lemma squareChange (h : ℝ → ℂ) (t : ℝ) {k : ℕ} (hk : 0 < k) :
    abel ((k : ℝ) / 2) h t =
      (2 : ℝ) • ∫ r in Ioi (0 : ℝ), r ^ (k - 1) • h (t + r ^ 2) := by
  have shift : abel ((k : ℝ) / 2) h t =
      ∫ v in Ioi (0 : ℝ), v ^ ((k : ℝ) / 2 - 1) • h (t + v) := by
    rw [abel, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self _ t]
    apply integral_congr_ae
    filter_upwards with v
    simp [indicator, add_comm v t]
  rw [shift, ← integral_comp_rpow_Ioi_of_pos (p := 2) (by norm_num), ← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change 0 < r at hr
  dsimp only
  rw [show (2:ℝ)-1 = 1 by norm_num, Real.rpow_one, smul_smul,
    ← Real.rpow_mul hr.le, Real.rpow_two, smul_smul, mul_assoc]
  have e : r * r ^ (2 * ((k:ℝ)/2 - 1)) = r ^ (k-1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub hk, Nat.cast_one,
      show (k:ℝ)-1 = 1 + 2 * ((k:ℝ)/2 - 1) by ring,
      Real.rpow_add hr, Real.rpow_one]
  rw [e]

private lemma recover {h : ℝ → ℂ} (hh : Profile h) {a T : ℝ} (ha : 0 < a)
    (hT : 0 ≤ T) (hz : ∀ t, T < t → abel a h t = 0) (t : ℝ) (ht : T < t) :
    h t = 0 := by
  obtain ⟨M,hM⟩ := exists_nat_gt a
  have hm : 0 < M := by exact_mod_cast ha.trans hM
  have hb := sub_pos.mpr hM
  have he : abel M h =ᶠ[𝓝 t] (0 : ℝ → ℂ) := by
    filter_upwards [lt_mem_nhds ht] with w hw
    have eq := composition hh ha hb (hT.trans_lt hw)
    rw [add_sub_cancel] at eq
    have z : abel (M-a) (abel a h) w = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro u hu
      rw [hz u (lt_trans hw hu), smul_zero]
    rw [z] at eq
    exact (smul_eq_zero.mp eq.symm).resolve_left (beta_pos hb ha).2.ne'
  have d := he.iteratedDeriv_eq M
  rw [differentiation hh hm (hT.trans_lt ht), iteratedDeriv_const_zero] at d
  exact (smul_eq_zero.mp d).resolve_left (mul_ne_zero (by simp) (by positivity))

variable {n : ℕ} (f : SchwartzMap (E n) ℂ) (h : ℝ → ℂ)
  (hf : ∀ x, f x = h (‖x‖ ^ 2))

include hf in
private lemma radialProfile (v : Direction n) : Profile h := by
  have hs (u : ℝ) (hu : 0 ≤ u) : ‖Real.sqrt u • v.val‖ ^ 2 = u := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hu]
  constructor
  · refine (f.continuous.comp (Real.continuous_sqrt.smul
      (continuous_const (y := v.val)))).continuousOn.congr ?_
    intro u hu
    change h u = f (Real.sqrt u • v.val)
    rw [hf, hs u (le_of_lt hu)]
  intro m
  obtain ⟨C, _, hc⟩ := f.decay (2*m) 0
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
  simpa only [norm_iteratedFDeriv_zero, pow_mul, hf, hs u hu] using
    hc (Real.sqrt u • v.val)

include hf in
private lemma radialZero (hn : 2 ≤ n) (v : Direction n) (t : ℝ) (ht : 0 ≤ t)
    (hr : R f v (Real.sqrt t) = 0) :
    abel (((n-1 : ℕ) : ℝ) / 2) h t = 0 := by
  have hk : 0 < n - 1 := by omega
  have hd := planeDim v
  let : Nontrivial (perp v) := Module.finrank_pos_iff (R := ℝ) |>.mp (hd.symm ▸ hk)
  have eq : (∫ y : perp v, h (t + ‖y‖ ^ 2)) = R f v (Real.sqrt t) := by
    unfold R subspaceVolume
    apply integral_congr_ae
    filter_upwards with y
    have hz : ⟪Real.sqrt t • v.val, y.val⟫ = 0 := by
      rw [inner_smul_left, Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property,
        mul_zero]
    have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hz
    simp only [← sq] at hp
    rw [hf, hp, norm_smul,
      norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ht]
    rfl
  have z := eq.trans hr
  rw [integral_fun_norm_addHaar volume (fun r => h (t + r ^ 2)), hd,
    ← Nat.cast_smul_eq_nsmul ℝ] at z
  have hp : 0 < volume.real (ball (0 : perp v) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
  rw [squareChange h t hk,
    (smul_eq_zero.mp ((smul_eq_zero.mp z).resolve_left (by positivity))).resolve_left hp.ne',
    smul_zero]

theorem radialSupport : Expected.radialSupport := by
  intro n hn f h hf A hA hz x hx
  let v : Direction n := ⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1:ℝ), by
    simp⟩
  rw [hf]
  have hk : 0 < n - 1 := by omega
  refine recover (radialProfile f h hf v) (a := ((n-1 : ℕ) : ℝ) / 2)
    (by positivity) (sq_nonneg A) ?_ _ (by nlinarith)
  intro t ht
  have ht' := (sq_nonneg A).trans ht.le
  apply radialZero f h hf hn v t ht'
  apply hz
  rw [abs_of_nonneg (Real.sqrt_nonneg t)]
  nlinarith [Real.sq_sqrt ht', Real.sqrt_nonneg t]

end JointExpansions.AN16.D02_02
