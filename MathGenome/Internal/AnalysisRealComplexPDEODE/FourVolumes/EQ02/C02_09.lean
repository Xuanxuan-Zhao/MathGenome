import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C02_09
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.MovingFixedPoint
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

open Set Real Filter Topology MeasureTheory
noncomputable section
universe v w
namespace FourVolumes.EQ02

theorem commonRate : Specs.FourVolumes.EQ02.commonRate.{v,w} :=
  movingFixedPoint

namespace Volterra
variable {d e : ℝ} {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma undo (l : ℝ) (s : Icc d e) (x : C(Icc d e, E)) :
    weight (-l) s (weight l s x) = x := by
  ext t
  simp only [weight, ContinuousMap.coe_mk, smul_smul, ← exp_add, neg_mul, neg_neg,
    add_neg_cancel, exp_zero, one_smul]

private lemma wsub (l : ℝ) (s : Icc d e) (x y : C(Icc d e, E)) :
    weight l s (x - y) = weight l s x - weight l s y := by
  ext t
  simp [weight, smul_sub]

private lemma point (l : ℝ) (s t : Icc d e) (x : C(Icc d e, E)) :
    ‖x t‖ ≤ exp (l * |t.val - s.val|) * ‖weight l s x‖ := by
  calc
    _ = ‖weight (-l) s (weight l s x) t‖ := by rw [undo]
    _ ≤ _ := by
      change ‖exp (-(-l * |t.val - s.val|)) • weight l s x t‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _), neg_mul, neg_neg]
      exact mul_le_mul_of_nonneg_left ((weight l s x).norm_coe_le_norm t) (exp_pos _).le

private lemma equivNorm {l : ℝ} (hl : 0 < l) (s : Icc d e) (x : C(Icc d e, E)) :
    exp (-(l * (e - d))) * ‖x‖ ≤ ‖weight l s x‖ ∧ ‖weight l s x‖ ≤ ‖x‖ := by
  constructor
  · rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
    apply (x.norm_le (by positivity)).mpr
    intro t
    apply (point l s t x).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr
      ⟨by linarith [t.property.1, s.property.2], by linarith [t.property.2, s.property.1]⟩) hl.le)
  · apply ((weight l s x).norm_le (norm_nonneg _)).mpr
    intro t
    simp only [weight, ContinuousMap.coe_mk, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
      (neg_nonpos.mpr (by positivity)))).trans (x.norm_coe_le_norm t)

private lemma integralBound {a t l C : ℝ} (hl : 0 < l) (hC : 0 ≤ C)
    (f : ℝ → E) (hf : ∀ r ∈ uIcc a t, ‖f r‖ ≤ C * exp (l * |r - a|)) :
    exp (-(l * |t - a|)) * ‖∫ r in a..t, f r‖ ≤ C / l := by
  obtain ⟨c, hc, he⟩ : ∃ c : ℝ, |c| = l ∧
      ∀ r ∈ uIcc a t, c * r + -(c * a) = l * |r - a| := by
    rcases le_total a t with h | h
    · refine ⟨l, abs_of_pos hl, fun r hr => ?_⟩
      rw [uIcc_of_le h] at hr
      rw [abs_of_nonneg (sub_nonneg.mpr hr.1)]
      ring
    · refine ⟨-l, by rw [abs_neg, abs_of_pos hl], fun r hr => ?_⟩
      rw [uIcc_of_ge h] at hr
      rw [abs_of_nonpos (sub_nonpos.mpr hr.2)]
      ring
  have hb : ‖∫ r in a..t, f r‖ ≤ |∫ r in a..t, C * exp (c * r + -(c * a))| := by
    apply intervalIntegral.norm_integral_le_abs_of_norm_le _
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
    rw [he r (uIoc_subset_uIcc hr)]
    exact hf r (uIoc_subset_uIcc hr)
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  apply hb.trans
  rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hC,
    ← mul_div_assoc, mul_comm _ C, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  rw [le_div_iff₀ hl, mul_comm, ← hc, ← abs_mul,
    intervalIntegral.mul_integral_comp_mul_add, integral_exp, add_neg_cancel, exp_zero,
    he t right_mem_uIcc, hc]
  rw [abs_of_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity)))]
  linarith

variable [CompleteSpace E] {P : Type v} [TopologicalSpace P]

private lemma weightedFixed (a : P → Icc d e) {l q : ℝ} (hl : 0 < l)
    (hq : 0 ≤ q) (hq' : q < 1) (K : P → C(Icc d e, E) → C(Icc d e, E))
    (hc : ∀ x, Continuous fun p => K p x)
    (hk : ∀ p x y, ‖weight l (a p) (K p x - K p y)‖ ≤
      q * ‖weight l (a p) (x - y)‖) :
    ∃ u : P → C(Icc d e, E), Continuous u ∧
      (∀ p, K p (u p) = u p) ∧ (∀ p x, K p x = x → x = u p) ∧
      ∀ p r, ‖weight l (a p) (u p - u r)‖ ≤
        ‖weight l (a p) (K p (u r) - K r (u r))‖ / (1 - q) := by
  let T := fun p x => weight l (a p) (K p (weight (-l) (a p) x))
  have rev (p : P) (x : C(Icc d e, E)) : weight l (a p) (weight (-l) (a p) x) = x := by
    simpa only [neg_neg] using undo (-l) (a p) x
  have ht (p : P) (x y : C(Icc d e, E)) : dist (T p x) (T p y) ≤ q * dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    unfold T
    rw [← wsub]
    exact (hk p _ _).trans_eq (by rw [wsub, rev, rev])
  choose z hz hu orbit using fun p => AN01.contractionPrinciple (T p) q hq hq' (ht p)
  let u := fun p => weight (-l) (a p) (z p)
  have fixed (p : P) : K p (u p) = u p := by
    have hh := congrArg (weight (-l) (a p)) (hz p)
    unfold T at hh
    rw [undo] at hh
    exact hh
  have unique (p : P) (x : C(Icc d e, E)) (hx : K p x = x) : x = u p := by
    have hh := hu p (weight l (a p) x) (by unfold T; rw [undo, hx])
    unfold u
    rw [← hh, undo]
  have bound (p r : P) : ‖weight l (a p) (u p - u r)‖ ≤
      ‖weight l (a p) (K p (u r) - K r (u r))‖ / (1 - q) := by
    rw [fixed r, le_div_iff₀ (sub_pos.mpr hq')]
    have hh := hk p (u p) (u r)
    rw [fixed p] at hh
    simp only [wsub] at hh ⊢
    linarith [norm_sub_le_norm_sub_add_norm_sub (weight l (a p) (u p))
      (weight l (a p) (K p (u r))) (weight l (a p) (u r))]
  refine ⟨u, continuous_iff_continuousAt.mpr ?_, fixed, unique, bound⟩
  intro r
  apply tendsto_iff_dist_tendsto_zero.mpr
  let A := exp (-(l * (e - d)))
  have ha : 0 < A := exp_pos _
  have lim : Tendsto (fun p => dist (K p (u r)) (K r (u r)) / (1 - q) / A)
      (𝓝 r) (𝓝 0) := by
    simpa only [dist_self, zero_div] using
      ((((hc (u r)).dist (continuous_const (y := K r (u r)))).div_const (1-q)).div_const A).tendsto r
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => dist_nonneg) ?_
  intro p
  dsimp only
  rw [dist_eq_norm, dist_eq_norm, le_div_iff₀ ha, mul_comm]
  exact (equivNorm hl (a p) _).1.trans ((bound p r).trans
    (div_le_div_of_nonneg_right (equivNorm hl (a p) _).2 (sub_nonneg.mpr hq'.le)))

omit [CompleteSpace E] in
private lemma movingIntegral {X : Type*} [TopologicalSpace X]
    (f : X → ℝ → E) (hf : Continuous (Function.uncurry f))
    (a b : X → ℝ) (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x => ∫ r in a x..b x, f x r := by
  have prim := fun (s : X → ℝ) (hs : Continuous s) =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (a₀ := 0) hf hs
  apply ((prim b hb).sub (prim a ha)).congr
  intro x
  have h : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_interval_sub_left (h.intervalIntegrable _ _)
    (h.intervalIntegrable _ _)

end Volterra
open Volterra

theorem movingLowerLimit : Specs.FourVolumes.EQ02.movingLowerLimit.{v,w} := by
  intro P _ E _ _ _ d e h a b H L l hL hLl ha hb hH lip
  have hl : 0 < l := hL.trans_lt hLl
  have hq : 0 ≤ L / l := div_nonneg hL hl.le
  have hf (x : C(Icc d e, E)) : Continuous (Function.uncurry
      (fun z : P × Icc d e => kernel h H z.1 x z.2)) := by
    have hr : Continuous (fun z : (P × Icc d e) × ℝ => projIcc d e h z.2) :=
      continuous_projIcc.comp continuous_snd
    exact hH.comp ((continuous_snd.comp continuous_fst).prodMk
      (hr.prodMk ((x.continuous.comp hr).prodMk (continuous_fst.comp continuous_fst))))
  let F (x : C(Icc d e, E)) : C(P × Icc d e, E) :=
    ⟨fun z => b z.2 z.1 + ∫ r in (a z.1).val..z.2.val, kernel h H z.1 x z.2 r,
      (hb.comp (continuous_snd.prodMk continuous_fst)).add
        (movingIntegral _ (hf x) (fun z => (a z.1).val) (fun z => z.2.val)
          (continuous_subtype_val.comp (ha.comp continuous_fst))
          (continuous_subtype_val.comp continuous_snd))⟩
  let K := fun p x => (F x).curry p
  have hK (p : P) (x : C(Icc d e, E)) (t : Icc d e) :
      K p x t = b t p + ∫ r in (a p).val..t.val, kernel h H p x t r := rfl
  have hc (x : C(Icc d e, E)) : Continuous fun p => K p x := (F x).curry.continuous
  have rate (p : P) (x y : C(Icc d e, E)) :
      ‖weight l (a p) (K p x - K p y)‖ ≤ L / l * ‖weight l (a p) (x - y)‖ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg hq (norm_nonneg _))).mpr
    intro t
    have hi (z : C(Icc d e, E)) :
        IntervalIntegrable (kernel h H p z t) volume (a p).val t.val := by
      have hh : Continuous (kernel h H p z t) :=
        (hf z).comp ((continuous_const (y := (p,t))).prodMk continuous_id)
      exact hh.intervalIntegrable _ _
    change ‖exp (-(l * |t.val - (a p).val|)) • (K p x t - K p y t)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _), hK, hK, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (hi x) (hi y), div_mul_eq_mul_div]
    apply integralBound hl (mul_nonneg hL (norm_nonneg _))
    intro r hr
    have hr' : r ∈ Icc d e := ordConnected_Icc.uIcc_subset (a p).property t.property hr
    unfold kernel
    rw [projIcc_of_mem h hr']
    apply (lip _ _ _ _ _).trans
    rw [mul_assoc, mul_comm ‖_‖]
    exact mul_le_mul_of_nonneg_left (point l (a p) ⟨r,hr'⟩ (x - y)) hL
  exact ⟨K, hK, hc, fun p => equivNorm hl (a p), rate,
    weightedFixed a hl hq ((div_lt_one hl).mpr hLl) K hc rate⟩

end FourVolumes.EQ02
