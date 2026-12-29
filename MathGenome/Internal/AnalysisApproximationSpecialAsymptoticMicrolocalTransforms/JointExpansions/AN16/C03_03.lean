import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.WeightCoordinates
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.EndpointDecay
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C03_03
open MeasureTheory Set Filter Topology
noncomputable section
namespace JointExpansions.AN16

theorem mellinMem_iff_convergent (f : ℝ → ℂ) (s : ℂ) :
    MellinMem s.re 1 f ↔ MellinConvergent f s := by
  refine ⟨absoluteMellin f s, fun h => ?_⟩
  have hk := (mellinBridge f s).2.mpr h
  have hm : AEStronglyMeasurable f logMeasure := by
    have he : Measurable (fun x : ℝ => (Complex.exp (s * Real.log x))⁻¹) := by fun_prop
    have ht := he.aestronglyMeasurable.mul hk.aestronglyMeasurable
    refine ht.congr (Eventually.of_forall fun x => ?_)
    exact inv_mul_cancel_left₀ (Complex.exp_ne_zero _) _
  have hw : AEStronglyMeasurable (mellinWeight s.re f) logMeasure :=
    (show Measurable (fun x : ℝ => Real.exp (s.re * Real.log x)) by fun_prop).aestronglyMeasurable.smul hm
  refine ⟨le_rfl, by simp, hm, (eLpNorm_congr_norm_ae hw hk.aestronglyMeasurable ?_).trans_lt
    (memLp_one_iff_integrable.mpr hk)⟩
  filter_upwards with x
  simp [mellinKernel, mellinWeight, Complex.norm_exp]

theorem mellinScaling : Expected.mellinScaling := by
  intro f s r hr
  rw [mellinMem_iff_convergent, mellinMem_iff_convergent, (mellinBridge _ _).1,
    (mellinBridge f s).1]
  exact ⟨MellinConvergent.comp_mul_left hr, mellin_comp_mul_left f s hr⟩

theorem mellinPowerShift : Expected.mellinPowerShift := by
  intro f s a
  rw [mellinMem_iff_convergent, mellinMem_iff_convergent, (mellinBridge _ _).1,
    (mellinBridge f _).1]
  exact ⟨MellinConvergent.cpow_smul, mellin_cpow_smul f s a⟩

private theorem expPrimitive {f : ℝ → ℂ}
    (h : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval f a b)
    (a b : ℝ) (hab : a ≤ b) :
    IntervalIntegrable (fun u => Real.exp u • deriv f (Real.exp u)) volume a b ∧
    (∫ u in a..b, Real.exp u • deriv f (Real.exp u)) = f (Real.exp b) - f (Real.exp a) := by
  have he := Real.exp_le_exp.mpr hab
  obtain ⟨hi, -, hi'⟩ := complexFTC (h _ _ (Real.exp_pos a) he)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le he, ← Real.image_exp_Icc,
    integrableOn_image_iff_integrableOn_abs_deriv_smul (f' := Real.exp) measurableSet_Icc
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn] at hi
  rw [intervalIntegral.integral_of_le he, ← integral_Icc_eq_integral_Ioc, ← Real.image_exp_Icc,
    integral_image_eq_integral_abs_deriv_smul (f' := Real.exp) measurableSet_Icc
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn] at hi'
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab, intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc]
  simpa only [abs_of_pos (Real.exp_pos _)] using And.intro hi hi'

private theorem expChain {f : ℝ → ℂ}
    (h : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval f a b)
    (a b : ℝ) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (fun u => f (Real.exp u)) a b ∧
    ∀ᵐ u ∂volume.restrict (uIcc a b), HasDerivAt (fun v => f (Real.exp v))
      ((Real.exp u : ℂ) * deriv f (Real.exp u)) u := by
  let D := fun u => Real.exp u • deriv f (Real.exp u)
  have eq : (fun u => f (Real.exp u)) =
      fun u => (∫ t in a..u, D t) + f (Real.exp a) := by
    ext1 u
    rcases le_total a u with hu | hu
    · rw [show (∫ t in a..u, D t) = _ from (expPrimitive h a u hu).2, sub_add_cancel]
    · rw [intervalIntegral.integral_symm, show (∫ t in u..a, D t) = _ from
        (expPrimitive h u a hu).2, neg_sub, sub_add_cancel]
  obtain ⟨ha, -, hd⟩ := complexPrimitive (expPrimitive h a b hab).1 left_mem_uIcc
  rw [eq]
  constructor
  · exact ha.add (contDiffOn_const.absolutelyContinuousOnInterval)
  · filter_upwards [hd] with u hu
    simpa only [D, Complex.real_smul] using hu.add_const (f (Real.exp a))

private theorem logIntegral (f : ℝ → ℂ) (s : ℂ) (hf : MellinMem s.re 1 f) :
    Integrable (fun u : ℝ => Complex.exp (s*u) * f (Real.exp u)) ∧
    (∫ u : ℝ, Complex.exp (s*u) * f (Real.exp u)) = mellinTransform f s := by
  have he := Real.measurable_exp.measurableEmbedding Real.exp_injective
  have hi := (mellinBridge f s).2.mpr (absoluteMellin f s hf)
  rw [← map_exp_volume, he.integrable_map_iff] at hi
  rw [mellinTransform, ← map_exp_volume, he.integral_map]
  simpa only [Function.comp_def, mellinKernel, Real.log_exp] using
    And.intro hi (rfl : (∫ u : ℝ, Complex.exp (s*u) * f (Real.exp u)) = _)

private theorem integralZero {F D : ℝ → ℂ} (hi : Integrable F) (hd : Integrable D)
    (h : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval F a b ∧
      ∀ᵐ x ∂volume.restrict (uIcc a b), HasDerivAt F (D x) x) :
    (∫ x, D x) = 0 := by
  have he : deriv F =ᵐ[volume] D := by
    have hall : ∀ᵐ x : ℝ, ∀ n : ℕ, x ∈ uIcc (-(n : ℝ)) n → deriv F x = D x := by
      apply ae_all_iff.mpr
      intro n
      apply (ae_restrict_iff' measurableSet_uIcc).mp
      filter_upwards [(h (-n) n (by simp)).2] with x hx using hx.deriv
    filter_upwards [hall] with x hx
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    exact hx n (Icc_subset_uIcc (abs_lt.mp hn |>.imp le_of_lt le_of_lt))
  have hi' := hd.congr he.symm
  obtain ⟨hb, ht⟩ := endpointDecay (fun a b hab => (h a b hab).1) hi hi'
  rw [← integral_congr_ae he, ← sub_self (0 : ℂ)]
  apply tendsto_nhds_unique (intervalIntegral_tendsto_integral hi'
    tendsto_neg_atTop_atBot tendsto_id)
  apply (ht.sub (hb.comp tendsto_neg_atTop_atBot)).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact (complexFTC (h (-x) x (neg_le_self hx)).1).2.2.symm

theorem mellinEuler : Expected.mellinEuler := by
  intro f s h hf hd
  obtain ⟨hi, ei⟩ := logIntegral f s hf
  obtain ⟨hj, ej⟩ := logIntegral _ s hd
  have hz := integralZero hi ((hi.const_mul s).add hj) (by
    intro a b hab
    obtain ⟨ha, he⟩ := expChain h a b hab
    have hw : ContDiff ℝ 1 (fun u : ℝ => Complex.exp (s*u)) := by
      have hcast : ContDiff ℝ 1 (fun u : ℝ => (u : ℂ)) := Complex.ofRealCLM.contDiff
      exact (contDiff_const.mul hcast).cexp
    refine ⟨hw.contDiffOn.absolutelyContinuousOnInterval.smul ha, ?_⟩
    filter_upwards [he] with u hu
    have hs := (((hasDerivAt_id' u).ofReal_comp.const_mul s).cexp).mul hu
    convert hs using 1
    simp only [Pi.add_apply, Complex.ofReal_one]
    ring)
  simp only [Pi.add_apply] at hz
  rw [integral_add (hi.const_mul s) hj, integral_const_mul, ei, ej] at hz
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hz)

private theorem natShift (f : ℝ → ℂ) (s : ℂ) (k : ℕ) :
    (MellinMem s.re 1 (fun x => (x : ℂ)^k * f x) ↔ MellinMem (s+k).re 1 f) ∧
    mellinTransform (fun x => (x : ℂ)^k * f x) s = mellinTransform f (s+k) := by
  simpa only [Complex.cpow_natCast] using mellinPowerShift f s k

theorem mellinHigher : Expected.mellinHigher := by
  intro f s m
  induction m with
  | zero => simp
  | succ k ih =>
    intro hm ha
    have prev := ih (fun i hi => hm i (Nat.le_succ_of_le hi))
      (fun i hi => ha i (Nat.lt_succ_of_lt hi))
    let g := iteratedDeriv k f
    have eq : (fun x : ℝ => (x : ℂ)^(k+1) * iteratedDeriv (k+1) f x) =
        fun x : ℝ => (x : ℂ)^k * ((x : ℂ) * deriv g x) := by
      ext1 x
      rw [iteratedDeriv_succ, pow_succ, mul_assoc]
    have hd := hm (k+1) le_rfl
    rw [eq] at hd ⊢
    rw [(natShift _ s k).2, mellinEuler g _ (ha k (Nat.lt_succ_self k))
      ((natShift g s k).1.mp (hm k (Nat.le_succ k))) ((natShift _ s k).1.mp hd),
      ← (natShift g s k).2, show mellinTransform (fun x => (x : ℂ)^k * g x) s = _ from prev,
      Finset.prod_range_succ, pow_succ]
    ring

end JointExpansions.AN16
