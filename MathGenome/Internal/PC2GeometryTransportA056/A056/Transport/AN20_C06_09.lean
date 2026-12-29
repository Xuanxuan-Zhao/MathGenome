import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C06_08
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTStepVariation
import Mathlib.Analysis.Calculus.MeanValue
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C06_09
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace A056.OT.JKO
open Perturbation

variable {n : ℕ} {φ : E n → ℝ}

private lemma smoothD (h : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (fderiv ℝ φ) :=
  h.fderiv_right (by simp)

private lemma smoothGrad (h : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (gradient φ) :=
  (toDual ℝ (E n)).symm.contDiff.comp (smoothD h)

private lemma divGrad (h : ContDiff ℝ ∞ φ) (x : E n) :
    divField (gradient φ) x = Laplacian.laplacian φ x := by
  let b := stdOrthonormalBasis ℝ (E n)
  rw [divField, LinearMap.trace_eq_sum_inner _ b,
    laplacian_eq_iteratedFDeriv_orthonormalBasis φ b]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := (toDual ℝ (E n)).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x
    (((smoothGrad h).differentiable (by simp)) x).hasFDerivAt
  change HasFDerivAt ((toDual ℝ (E n)) ∘ gradient φ) _ x at e
  rw [toDual_comp_gradient] at e
  rw [iteratedFDeriv_two_apply, e.fderiv, real_inner_comm]
  rfl

private lemma boundD {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E n → F} (h : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (x : E n) :
    ‖fderiv ℝ g x‖ ≤ ⨆ z, ‖fderiv ℝ g z‖ := by
  obtain ⟨K,hK⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (h.continuous_fderiv (by simp))
  exact le_ciSup (show BddAbove (range fun w : E n => ‖fderiv ℝ g w‖) from
      ⟨K, by rintro _ ⟨w,rfl⟩; exact hK w⟩) x

set_option maxHeartbeats 400000 in
private lemma remainder (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (x y : E n) :
    |φ x - φ y - ⟪x - y, gradient φ x⟫| ≤
      (1/2 : ℝ) * (⨆ z : E n, ‖fderiv ℝ (fderiv ℝ φ) z‖) * ‖x-y‖^2 := by
  let M := ⨆ z : E n, ‖fderiv ℝ (fderiv ℝ φ) z‖
  have bound (z : E n) : ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M :=
    boundD (smoothD h) (hc.fderiv ℝ) z
  let d := y - x
  let p := fun t : ℝ => x + t • d
  let f := fun t : ℝ => φ (p t) - t * fderiv ℝ φ x d
  let df := fun t : ℝ => (fderiv ℝ φ (p t) - fderiv ℝ φ x) d
  have hf (t : ℝ) : HasDerivAt f (df t) t := by
    have hp : HasDerivAt p d t := by
      simpa [p] using (((hasDerivAt_id' t).smul_const d).const_add x)
    simpa [f, df, Function.comp_def] using!
      ((((h.differentiable (by simp)) (p t)).hasFDerivAt.comp_hasDerivAt t hp).sub
        ((hasDerivAt_id' t).mul_const (fderiv ℝ φ x d)))
  obtain ⟨t,ht,eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f df zero_lt_one
    (continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt).continuousOn
    (fun t _ => hf t) (fun s => s^2) (fun s => 2*s) (by fun_prop)
    (fun s _ => by simpa using! (hasDerivAt_id' s).pow 2)
  simp only [one_pow, zero_pow (by decide : 2 ≠ 0), sub_zero, one_mul] at eq
  have hd := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ φ) (s := univ)
    (fun z _ => (smoothD h).differentiable (by simp) z) (fun z _ => bound z)
    convex_univ (mem_univ x) (mem_univ (p t))
  rw [show p t - x = t • d by simp [p], norm_smul, Real.norm_eq_abs, abs_of_pos ht.1] at hd
  have hb : ‖df t‖ ≤ M * (t * ‖d‖) * ‖d‖ :=
    ((fderiv ℝ φ (p t) - fderiv ℝ φ x).le_opNorm d).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  rw [eq, Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith [ht.1] : 0 < 2*t)] at hb
  have he : φ x - φ y - ⟪x - y, gradient φ x⟫ = -(f 1 - f 0) := by
    rw [real_inner_comm, inner_gradient_left, ← neg_sub y x, map_neg]
    simp [f,p,d]
    ring
  rw [he, abs_neg, norm_sub_rev x y]
  apply le_of_mul_le_mul_right _ (show 0 < 2*t by linarith [ht.1])
  exact hb.trans (le_of_eq (by change M * (t * ‖d‖) * ‖d‖ = 1/2 * M * ‖d‖^2 * (2*t); ring))

open private divInt from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTPerturbation

theorem discreteEuler : Spec.discreteEuler := by
  intro n V τ m μ hs k π ho v hv hc
  obtain ⟨hn,hV,ht,hb,hf⟩ := (energy_estimate hs (k+1)).1
  have hz := (stepVariation hn hV ht (hs.2.2 k) hb hf ho v hv hc).2.2.2.1
  have hi : Integrable (fun x => fderiv ℝ V x (v x)) ((μ (k+1)).law : Measure (E n)) := by
    apply ((hV.continuous_fderiv (by simp)).clm_apply hv.continuous).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact hc
    intro x hx
    apply subset_tsupport v
    intro e
    exact hx (by simp [e])
  simp_rw [inner_gradient_left]
  rw [MeasureTheory.integral_sub (divInt hv hc _) hi]
  exact eq_sub_iff_add_eq.mpr (by linarith)

set_option maxHeartbeats 800000 in
theorem discreteFP : Spec.discreteFP := by
  intro n V τ m μ hs k φ h hc
  obtain ⟨π,ho⟩ := exists_powerOptimal (μ (k+1)) (μ k)
  have cg : HasCompactSupport (gradient φ) :=
    (hc.fderiv ℝ).comp_left (g := (toDual ℝ (E n)).symm) (map_zero _)
  have eu := discreteEuler hs k ho (gradient φ) (smoothGrad h) cg
  simp_rw [divGrad h] at eu
  have ht := hs.1.2.2.1
  unfold fpGenerator
  rw [← eu, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  let ρ := (π : Measure (E n × E n))
  let C := (1/2 : ℝ) * (⨆ z : E n, ‖fderiv ℝ (fderiv ℝ φ) z‖)
  let A := fun z : E n × E n => ‖z.1 - z.2‖ ^ 2
  let B := fun z : E n × E n => ⟪z.1 - z.2, gradient φ z.1⟫
  let D := fun z : E n × E n => φ z.1 - φ z.2
  have ha : Integrable A ρ := by
    simpa only [A, ρ, Real.rpow_two, dist_eq_norm] using
      couplingMoment one_le_two (μ (k+1)).2 (μ k).2 ho.1
  have bound : ∀ᵐ z ∂ρ, ‖D z - B z‖ ≤ C * A z :=
    Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]
      exact remainder h hc z.1 z.2
  have hi : Integrable (fun z => D z - B z) ρ := by
    have cd : Continuous D := (h.continuous.comp continuous_fst).sub (h.continuous.comp continuous_snd)
    have cb : Continuous B := (continuous_fst.sub continuous_snd).inner
      ((smoothGrad h).continuous.comp continuous_fst)
    exact (ha.const_mul C).mono' (cd.sub cb).aestronglyMeasurable bound
  obtain ⟨a,b⟩ := mem_couplings_iff.mp ho.1
  have hm := h.continuous.aestronglyMeasurable (μ := ρ.map Prod.fst)
  have hn := h.continuous.aestronglyMeasurable (μ := ρ.map Prod.snd)
  have hx : Integrable (fun z => φ z.1) ρ :=
    (integrable_map_measure hm measurable_fst.aemeasurable).mp
      (h.continuous.integrable_of_hasCompactSupport hc)
  have hy : Integrable (fun z => φ z.2) ρ :=
    (integrable_map_measure hn measurable_snd.aemeasurable).mp
      (h.continuous.integrable_of_hasCompactSupport hc)
  have hd : Integrable D ρ := hx.sub hy
  have hb : Integrable B ρ := by
    exact (hd.sub hi).congr
      (Filter.Eventually.of_forall fun z => show D z - (D z - B z) = B z from sub_sub_cancel _ _)
  have est := norm_integral_le_of_norm_le (ha.const_mul C) bound
  rw [Real.norm_eq_abs, MeasureTheory.integral_sub hd hb, integral_const_mul] at est
  have e := ho.2
  rw [planCost_power ho.1, ← wp_rpow (μ (k+1)) (μ k), EReal.coe_eq_coe_iff] at e
  simp only [Real.rpow_two, dist_eq_norm] at e
  rw [← a, ← b, MeasureTheory.integral_map measurable_fst.aemeasurable hm,
    MeasureTheory.integral_map measurable_snd.aemeasurable hn, ← MeasureTheory.integral_sub hx hy, ← e]
  exact est

end A056.OT.JKO
