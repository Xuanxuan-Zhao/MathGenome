import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.PeriodicPrimitive
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

noncomputable section
open Set MeasureTheory Filter Metric intervalIntegral
open scoped Topology Interval
namespace JointExpansions.AN15.Averaging
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {P : ℝ} {U : Set E} {q : ℝ → E → F} {d : ℝ → E → E →L[ℝ] F}

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [CompleteSpace F] in
private theorem timeCont (h : Joint U q) {x : E} (hx : x ∈ U) :
    Continuous (fun t => q t x) :=
  Continuous.comp h ((continuous_const (y := (⟨x,hx⟩ : U))).prodMk continuous_id)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [CompleteSpace F] in
private theorem compactBound (h : Joint U q) {K : Set E} {I : Set ℝ}
    (hk : IsCompact K) (hs : K ⊆ U) (hi : IsCompact I) :
    ∃ B : ℝ, ∀ x ∈ K, ∀ t ∈ I, ‖q t x‖ ≤ B := by
  let := isCompact_iff_compactSpace.mp hk
  let := isCompact_iff_compactSpace.mp hi
  have hc : Continuous (fun p : K × I => q p.2 p.1) :=
    Continuous.comp h (((continuous_subtype_val.comp continuous_fst).subtype_mk
      (fun p : K × I => hs p.1.property)).prodMk (continuous_subtype_val.comp continuous_snd))
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨B, fun x hx t ht => hB (⟨x,hx⟩,⟨t,ht⟩) (mem_univ _)⟩

omit [NormedSpace ℝ E] [CompleteSpace F] in
private theorem meanCont (P : ℝ) (h : Joint U q) :
    Continuous (fun x : U => mean P q x) :=
  (continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun (x : U) t => q t x) h 0 P).const_smul _

omit [NormedSpace ℝ E] [CompleteSpace F] in
private theorem subCont (P : ℝ) (h : Joint U q) :
    Joint U (fun t x => q t x - mean P q x) :=
  Continuous.sub h ((meanCont P h).comp continuous_fst)

omit [NormedSpace ℝ E] [CompleteSpace F] in
private theorem primCont (P : ℝ) (h : Joint U q) : Joint U (primitive P q) :=
  continuous_parametric_primitive_of_continuous (μ := volume) (a₀ := 0)
    (f := fun (x : U) t => q t x - mean P q x) (subCont P h)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem zeroInt (hp : 0 < P) {x : E} (h : Continuous (fun t => q t x)) :
    (∫ t in (0 : ℝ)..P, q t x - mean P q x) = 0 := by
  rw [integral_sub (h.intervalIntegrable _ _) intervalIntegrable_const, intervalIntegral.integral_const,
    sub_zero, mean, smul_smul, mul_inv_cancel₀ hp.ne', one_smul, sub_self]

private theorem primPer (hp : 0 < P) (h : Data P U q) {x : E} (hx : x ∈ U) :
    Function.Periodic (fun t => primitive P q t x) P := by
  have per : Function.Periodic (fun t => q t x - mean P q x) P :=
    fun t => congrArg (· - mean P q x) (h.2 x hx t)
  intro t
  dsimp only [primitive]
  rw [per.intervalIntegral_add_eq_add 0 t
    (fun a b => (timeCont (subCont P h.1) hx).intervalIntegrable a b),
    zero_add, zeroInt hp (timeCont h.1 hx), add_zero]

omit [NormedSpace ℝ F] [CompleteSpace F] in
private theorem extendBound {g : ℝ → F} {B : ℝ} (hp : 0 < P)
    (hg : Function.Periodic g P) (hb : ∀ t ∈ Icc 0 P, ‖g t‖ ≤ B) (t : ℝ) :
    ‖g t‖ ≤ B := by
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico hp t 0
  rw [zero_add] at hn
  rw [← hg.sub_zsmul_eq n]
  exact hb _ (mem_Icc_of_Ico hn)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace F] in
private theorem meanBound {x : E} {B : ℝ} (hp : 0 < P)
    (hb : ∀ t, ‖q t x‖ ≤ B) : ‖mean P q x‖ ≤ B := by
  rw [mean, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  apply le_trans (mul_le_mul_of_nonneg_left
    (norm_integral_le_of_norm_le_const (fun t _ => hb t)) (inv_nonneg.mpr hp.le))
  rw [sub_zero, abs_of_pos hp, mul_comm B, inv_mul_cancel_left₀ hp.ne']

private theorem bounds (hp : 0 < P) (h : Data P U q) {x : E} (hx : x ∈ U)
    {B : ℝ} (hb : ∀ t ∈ Icc 0 P, ‖q t x‖ ≤ B) : Bounds P q x B := by
  have hq : ∀ t, ‖q t x‖ ≤ B := extendBound hp (h.2 x hx) hb
  have hm := meanBound (q := q) hp hq
  have hn := (norm_nonneg _).trans (hq 0)
  have hh : ∀ t, ‖primitive P q t x‖ ≤ 2 * P * B := by
    apply extendBound hp (primPer hp h hx)
    intro t ht
    apply le_trans (norm_integral_le_of_norm_le_const (C := B + B)
      (fun u _ => (norm_sub_le _ _).trans (add_le_add (hq u) hm)))
    rw [sub_zero, abs_of_nonneg ht.1]
    nlinarith [mul_le_mul_of_nonneg_left ht.2 hn]
  have hc := meanBound (q := primitive P q) hp hh
  refine ⟨hm, fun t => ⟨hq t, hh t, ?_⟩⟩
  apply (norm_sub_le _ _).trans
  linarith [hh t]

theorem properties (hp : 0 < P) (h : Data P U q) : Properties P U q := by
  have hc := primCont P h.1
  refine ⟨continuousOn_iff_continuous_domRestrict.mpr (meanCont P h.1),
    ⟨hc, fun _ hx => primPer hp h hx⟩, ⟨subCont P hc, ?_⟩, ?_,
    fun _ hx _ hb => bounds hp h hx hb, ?_⟩
  · intro x hx t
    exact congrArg (· - mean P (primitive P q) x) (primPer hp h hx t)
  · intro x hx
    constructor
    · unfold mean centered
      rw [zeroInt hp (timeCont hc hx), smul_zero]
    intro t
    have c := timeCont (subCont P h.1) hx
    have hd := integral_hasDerivAt_right (c.intervalIntegrable 0 t)
      (c.stronglyMeasurableAtFilter volume _) c.continuousAt
    exact ⟨hd, hd.sub_const _⟩
  · intro K hk hs
    obtain ⟨B,hB⟩ := compactBound h.1 hk hs (isCompact_Icc (a := 0) (b := P))
    exact ⟨B, fun x hx => bounds hp h (hs hx) (hB x hx)⟩

variable [ProperSpace E]

private theorem integralDiff (hu : IsOpen U) (hq : Joint U q) (hd : Joint U d)
    (hs : Spatial U q d) (t : ℝ) {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ u in (0 : ℝ)..t, q u y)
      (∫ u in (0 : ℝ)..t, d u x) x := by
  obtain ⟨r,hr,hrU⟩ := nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds hx)
  obtain ⟨B,hB⟩ := compactBound hd (isCompact_closedBall x r) hrU
    (isCompact_uIcc (a := 0) (b := t))
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y u => q u y) (F' := fun y u => d u y) (bound := fun _ => B)
    (closedBall_mem_nhds x hr) ?_ ((timeCont hq hx).intervalIntegrable _ _)
    (timeCont hd hx).aestronglyMeasurable ?_ intervalIntegrable_const ?_
  · exact (eventually_mem_set.mpr (hu.mem_nhds hx)).mono fun y hy =>
      (timeCont hq hy).aestronglyMeasurable
  · exact Eventually.of_forall fun u hu' y hy => hB y hy u (uIoc_subset_uIcc hu')
  · exact Eventually.of_forall fun u _ y hy => hs u y (hrU hy)

private theorem meanDiff (P : ℝ) (hu : IsOpen U) (hq : Joint U q) (hd : Joint U d)
    (hs : Spatial U q d) {x : E} (hx : x ∈ U) :
    HasFDerivAt (mean P q) (mean P d x) x :=
  (integralDiff hu hq hd hs P hx).const_smul P⁻¹

/-- Apply again to the derivative field to obtain second spatial derivatives. -/
theorem lift {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {P : ℝ} {U : Set E} {q : ℝ → E → F} {d : ℝ → E → E →L[ℝ] F}
    (hp : 0 < P) (hu : IsOpen U) (h : Data P U q) (hd : Joint U d)
    (hs : Spatial U q d) : Lift P U q d := by
  have dd : Data P U d := by
    refine ⟨hd, ?_⟩
    intro x hx t
    have he : q t =ᶠ[𝓝 x] q (t + P) :=
      (eventually_mem_set.mpr (hu.mem_nhds hx)).mono fun y hy => (h.2 y hy t).symm
    exact ((hs (t + P) x hx).congr_of_eventuallyEq he).unique (hs t x hx)
  have hm := fun x (hx : x ∈ U) => meanDiff P hu h.1 hd hs hx
  have hh : Spatial U (primitive P q) (primitive P d) := by
    intro t x hx
    exact integralDiff hu (subCont P h.1) (subCont P hd)
      (fun u y hy => (hs u y hy).sub (hm y hy)) t hx
  refine ⟨dd, properties hp dd, hm, hh, ?_⟩
  intro t x hx
  exact (hh t x hx).sub (meanDiff P hu (primCont P h.1) (primCont P hd) hh hx)

theorem liftTwice {dd : ℝ → E → E →L[ℝ] E →L[ℝ] F}
    (hp : 0 < P) (hu : IsOpen U) (h : Data P U q) (hd : Joint U d)
    (hs : Spatial U q d) (hdd : Joint U dd) (hsd : Spatial U d dd) :
    Properties P U q ∧ Lift P U q d ∧ Lift P U d dd := by
  have first := lift hp hu h hd hs
  exact ⟨properties hp h, first, lift hp hu first.1 hdd hsd⟩

end JointExpansions.AN15.Averaging
