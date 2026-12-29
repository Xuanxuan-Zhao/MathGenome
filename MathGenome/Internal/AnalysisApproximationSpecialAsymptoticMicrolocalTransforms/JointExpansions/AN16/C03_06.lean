import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C03_06
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C03_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C03_04
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set Filter
namespace JointExpansions.AN16

private theorem kernelSmooth (a : ℝ) : ContDiff ℝ 1 (odeKernel a) := by
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

private theorem kernelDeriv (a x : ℝ) :
    HasDerivAt (odeKernel a) (-(a : ℂ) * odeKernel a x) x := by
  unfold odeKernel
  simpa [mul_comm] using
    ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-(a : ℂ))).cexp

private theorem cancelKernel (a x : ℝ) : odeKernel a x * odeKernel (-a) x = 1 := by
  simp [odeKernel, ← Complex.exp_add]

private theorem primitiveData {a c : ℝ} {f : ℝ → ℂ} (hf : LaplaceMem c 1 f) :
    InitialDerivative (fun t => ∫ u in (0 : ℝ)..t, odeKernel (-a) u * f u)
      (fun u => odeKernel (-a) u * f u) := by
  have hi : IntegrableOn (fun u => odeKernel c u * f u) (Ioi 0) :=
    absoluteLaplace f (c : ℂ) hf
  have localInt (R : ℝ) (hR : 0 ≤ R) :
      IntervalIntegrable (fun u => odeKernel (-a) u * f u) volume 0 R := by
    have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
      (hi.mono_set Ioc_subset_Ioi_self)
    have he : (fun u => odeKernel (-a) u * f u) =
        fun u => odeKernel (-a) u * (odeKernel (-c) u * (odeKernel c u * f u)) := by
      funext u
      rw [← mul_assoc (odeKernel (-c) u), mul_comm (odeKernel (-c) u), cancelKernel, one_mul]
    rw [he]
    exact (h.continuousOn_mul (kernelSmooth _).continuous.continuousOn).continuousOn_mul
      (kernelSmooth _).continuous.continuousOn
  refine ⟨fun R hR => (complexPrimitive (localInt R hR) left_mem_uIcc).1, ?_⟩
  have hs : Ioi (0 : ℝ) ⊆ ⋃ n : ℕ, uIcc (0 : ℝ) n := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact mem_iUnion.mpr ⟨n, by rw [uIcc_of_le (Nat.cast_nonneg _)]; exact ⟨le_of_lt hx, hn.le⟩⟩
  apply ae_restrict_of_ae_restrict_of_subset hs
  exact (ae_restrict_iUnion_iff _ _).mpr fun n =>
    (complexPrimitive (localInt n (Nat.cast_nonneg _)) left_mem_uIcc).2.2

private theorem uniqueFormula {a : ℝ} {f z : ℝ → ℂ} {b : ℂ} (hz : SolvesCausal a f b z)
    (t : ℝ) (ht : 0 ≤ t) :
    z t = odeKernel a t * (b + ∫ u in (0 : ℝ)..t, odeKernel (-a) u * f u) := by
  let w := fun x => odeKernel (-a) x * z x
  have hw : AbsolutelyContinuousOnInterval w 0 t :=
    (kernelSmooth _).contDiffOn.absolutelyContinuousOnInterval.smul (hz.2.1 t ht)
  have he : (∫ x in (0 : ℝ)..t, deriv w x) =
      ∫ x in (0 : ℝ)..t, odeKernel (-a) x * f x := by
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hz.2.2] with x hx
    exact ((kernelDeriv (-a) x).mul hx).deriv.trans (by push_cast; ring)
  rw [(complexFTC hw).2.2] at he
  rw [← he, show w 0 = b by simp [w, odeKernel, hz.1], add_sub_cancel]
  dsimp [w]
  rw [← mul_assoc, cancelKernel, one_mul]

private theorem constructSolution {a c : ℝ} {f : ℝ → ℂ} (b : ℂ) (hf : LaplaceMem c 1 f) :
    ∃ y, SolvesCausal a f b y ∧
      (∀ z, SolvesCausal a f b z → EqOn z y (Ici 0)) ∧
      ∀ t : ℝ, 0 ≤ t → y t = b * odeKernel a t + WeightedConv.causal (odeKernel a) f t := by
  let g := fun u => odeKernel (-a) u * f u
  let P := fun t => ∫ u in (0 : ℝ)..t, g u
  let y := fun t => odeKernel a t * (b + P t)
  have hp := primitiveData (a := a) hf
  refine ⟨y, ⟨by simp [y, P, odeKernel], ?_, ?_⟩, ?_, ?_⟩
  · intro R hR
    have hb : ContDiff ℝ 1 (fun _ : ℝ => b) := contDiff_const
    exact (kernelSmooth a).contDiffOn.absolutelyContinuousOnInterval.smul
      (hb.contDiffOn.absolutelyContinuousOnInterval.add (hp.1 R hR))
  · filter_upwards [hp.2] with x hx
    have h : HasDerivAt P (g x) x := hx
    convert (kernelDeriv a x).mul (h.const_add b) using 1
    dsimp [g, y]
    rw [← mul_assoc (odeKernel a x) (odeKernel (-a) x), cancelKernel]
    ring
  · intro z hz t ht
    exact uniqueFormula hz t ht
  · intro t ht
    have e : (fun u => odeKernel a (t-u) * f u) = fun u => odeKernel a t * g u := by
      funext u
      dsimp [g, odeKernel]
      rw [← mul_assoc, ← Complex.exp_add]
      push_cast
      ring_nf
    unfold WeightedConv.causal
    rw [e, Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_const_mul]
    dsimp [y, P]
    ring

private theorem weightedInt {c : ℝ} {f : ℝ → ℂ} (hf : LaplaceMem c 1 f) :
    Integrable (laplaceWeight c f) halfLine :=
  memLp_one_iff_integrable.mp hf.2.2.2

private theorem ofWeightedInt {c : ℝ} {f : ℝ → ℂ}
    (hi : Integrable (laplaceWeight c f) halfLine) : LaplaceMem c 1 f := by
  refine ⟨le_rfl, by simp, ?_, memLp_one_iff_integrable.mpr hi⟩
  have h := (show Measurable (fun t : ℝ => Real.exp (c*t)) by fun_prop).aestronglyMeasurable
    (μ := halfLine) |>.smul hi.aestronglyMeasurable
  apply h.congr
  filter_upwards with x
  simp [laplaceWeight, ← mul_assoc, ← Complex.exp_add]

private theorem kernelNorm {c a : ℝ} (ha : 0 < c+a) :
    LaplaceMem c 1 (odeKernel a) ∧ (laplaceNorm c 1 (odeKernel a)).toReal = (c+a)⁻¹ := by
  have hm : AEStronglyMeasurable (laplaceWeight c (odeKernel a)) halfLine :=
    (show Measurable (fun t : ℝ => Real.exp (-c*t)) by fun_prop).aestronglyMeasurable.smul
      (kernelSmooth a).continuous.aestronglyMeasurable
  have he : (fun x => ‖laplaceWeight c (odeKernel a) x‖) =
      fun x => Real.exp (-(c+a)*x) := by
    funext x
    simp [laplaceWeight, odeKernel, Complex.norm_exp, ← Real.exp_add]
    ring_nf
  constructor
  · apply ofWeightedInt
    rw [← integrable_norm_iff hm, he]
    exact integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0
  · unfold laplaceNorm
    rw [eLpNorm_one_eq_lintegral_enorm hm, ← integral_norm_eq_lintegral_enorm hm, he,
      halfLine, integral_exp_mul_Ioi (neg_neg_of_pos ha)]
    rw [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

private theorem solutionBound {a c : ℝ} {f y : ℝ → ℂ} {b : ℂ}
    (ha : 0 < c+a) (hf : LaplaceMem c 1 f)
    (hy : ∀ t : ℝ, 0 ≤ t → y t = b * odeKernel a t + WeightedConv.causal (odeKernel a) f t) :
    LaplaceMem c 1 y ∧
    (laplaceNorm c 1 y).toReal ≤ (‖b‖ + (laplaceNorm c 1 f).toReal) / (c+a) := by
  obtain ⟨hk, hn⟩ := kernelNorm ha
  let k := odeKernel a
  let v := WeightedConv.causal k f
  obtain ⟨_, hv, hle, _⟩ := (WeightedConv.laplaceLaw c k f).2.1 hk hf
  have he : laplaceWeight c y =ᵐ[halfLine] b • laplaceWeight c k + laplaceWeight c v := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    simp [laplaceWeight, hy x (le_of_lt hx), v, k]
    ring
  refine ⟨ofWeightedInt ((((weightedInt hk).smul b).add (weightedInt hv)).congr he.symm), ?_⟩
  have h : laplaceNorm c 1 y ≤ ‖b‖ₑ * laplaceNorm c 1 k + laplaceNorm c 1 k * laplaceNorm c 1 f := by
    unfold laplaceNorm
    rw [eLpNorm_congr_ae he]
    apply (eLpNorm_add_le le_rfl).trans
    rw [eLpNorm_const_smul]
    exact add_le_add le_rfl hle
  have h₁ := ENNReal.mul_ne_top (enorm_ne_top (x := b)) hk.2.2.2.ne
  have h₂ := ENNReal.mul_ne_top hk.2.2.2.ne hf.2.2.2.ne
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁,h₂⟩) h
  rw [ENNReal.toReal_add h₁ h₂, ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_enorm, hn] at hr
  exact hr.trans_eq (by ring)

theorem causalODE : Expected.causalODE := by
  intro a c f b ha hf
  obtain ⟨y, hy, hu, he⟩ := constructSolution (a := a) b hf
  obtain ⟨hm, hb⟩ := solutionBound ha hf he
  let g := fun x => f x - a * y x
  have hg : LaplaceMem c 1 g := by
    apply ofWeightedInt
    apply ((weightedInt hf).sub ((weightedInt hm).const_mul (a : ℂ))).congr
    filter_upwards with x
    simp [laplaceWeight, g]
    ring
  refine ⟨y, hy, hu, he, hm, ?_, hb, ?_⟩
  · apply ofWeightedInt
    apply (weightedInt hg).congr
    filter_upwards [hy.2.2] with x hx
    simp only [laplaceWeight, hx.deriv, g]
  · intro s hs
    subst c
    have hn : s + a ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      simp at h'
      exact ha.ne' h'
    have hd := laplaceDerivative y g s hy.2 hm hg
    have hl : laplace g s = laplace f s - a * laplace y s := by
      unfold laplace
      rw [← integral_const_mul, ← integral_sub (absoluteLaplace f s hf)
        ((absoluteLaplace y s hm).const_mul (a : ℂ))]
      apply integral_congr_ae
      filter_upwards with x
      dsimp [g]
      ring
    rw [hl, hy.1] at hd
    have e : laplace y s = (b + laplace f s) / (s+a) := by
      apply (eq_div_iff hn).mpr
      linear_combination -hd
    refine ⟨e, fun h => ?_⟩
    rw [e, h, zero_add]
    ring

end JointExpansions.AN16
