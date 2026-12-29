import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.PotentialMinimum
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.SpatialCompact
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C06_01
import Mathlib.Analysis.Calculus.ParametricIntegral
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C14ReflexiveExamples

noncomputable section
namespace FourVolumes.EQ01.PotentialMinimum
open MeasureTheory Filter Topology ExpandedFA.P1
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

section
variable {G : ℝ → ℝ} {C : ℝ} (hg : ContDiff ℝ 1 G) (hc : 0 ≤ C)
  (hb : ∀ s, |deriv G s| ≤ C * (1 + |s|))
include hg in
lemma lineDeriv (a d t : ℝ) :
    HasDerivAt (fun s => G (a + s*d)) (deriv G (a+t*d)*d) t := by
  simpa [Function.comp_def] using! ((hg.differentiable one_ne_zero (a+t*d)).hasDerivAt.comp t
    (((hasDerivAt_id' t).mul_const d).const_add a))

include hc hb in
lemma lineBound (a d t : ℝ) (ht : |t| ≤ 1) :
    ‖deriv G (a+t*d)*d‖ ≤ C*(1+‖a‖+‖d‖)*‖d‖ := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs a, Real.norm_eq_abs d]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg d)
  apply (hb _).trans
  apply mul_le_mul_of_nonneg_left _ hc
  have h := abs_add_le a (t*d)
  rw [abs_mul] at h
  linarith [mul_le_mul_of_nonneg_right ht (abs_nonneg d)]

include hg hc hb in
lemma increment (a d : ℝ) :
    ‖G (a+d)-G a‖ ≤ C*(1+‖a‖+‖d‖)*‖d‖ := by
  simpa using norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun t => G (a+t*d)) (f' := fun t => deriv G (a+t*d)*d)
    (fun t _ => (lineDeriv hg a d t).hasDerivWithinAt)
    (fun t ht => lineBound hc hb a d t (by rw [abs_of_nonneg ht.1]; exact ht.2.le))

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
local notation "H" => Lp ℝ 2 μ

def mag (u : H) : H := (Lp.memLp u).norm.toLp _
omit [IsFiniteMeasure μ] in
lemma mag_norm (u : H) : ‖mag u‖ = ‖u‖ := by
  rw [mag, Lp.norm_toLp, eLpNorm_norm _ (Lp.memLp u).aestronglyMeasurable, Lp.norm_def]
def base (u : H) : H := ((memLp_const (1 : ℝ) : MemLp _ 2 μ).add (Lp.memLp u).norm).toLp _

lemma major (u d : H) (c : ℝ) :
    Integrable (fun x => c*(1+‖u x‖+‖d x‖)*‖d x‖) μ ∧
    (∫ x, c*(1+‖u x‖+‖d x‖)*‖d x‖ ∂μ) =
      c * inner ℝ (base u + mag d) (mag d) := by
  have e : (fun x => c*(1+‖u x‖+‖d x‖)*‖d x‖) =ᵐ[μ]
      fun x => c * inner ℝ ((base u + mag d) x) (mag d x) := by
    filter_upwards [Lp.coeFn_add (base u) (mag d),
      ((memLp_const (1 : ℝ) : MemLp _ 2 μ).add (Lp.memLp u).norm).coeFn_toLp,
      (Lp.memLp d).norm.coeFn_toLp] with x hx hu hd
    change base u x = 1 + ‖u x‖ at hu
    change mag d x = ‖d x‖ at hd
    rw [hx, Pi.add_apply, hu, hd, Real.inner_apply]
    ring
  refine ⟨((L2.integrable_inner (𝕜 := ℝ) (base u + mag d) (mag d)).const_mul c).congr e.symm, ?_⟩
  rw [integral_congr_ae e, integral_const_mul, L2.inner_def]

include hg hc hb
lemma potInt (u : H) : Integrable (fun x => G (u x)) μ := by
  apply Integrable.mono' ((integrable_const ‖G 0‖).add (major (0 : H) u C).1)
    (hg.continuous.comp_aestronglyMeasurable (Lp.memLp u).aestronglyMeasurable)
  filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
  change (0 : H) x = 0 at hx
  simp only [Pi.add_apply, hx, norm_zero, add_zero]
  have h := increment hg hc hb 0 (u x)
  simp only [zero_add, norm_zero, add_zero] at h
  linarith [norm_sub_norm_le (G (u x)) (G 0)]

def pot (G : ℝ → ℝ) (u : H) := ∫ x, G (u x) ∂μ
lemma potLimit {v : ℕ → H} {u : H} (hv : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun n => pot G (v n)) atTop (𝓝 (pot G u)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hv ⊢
  have ht : Tendsto (fun n => C*((‖base u‖+‖v n-u‖)*‖v n-u‖)) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := ‖base u‖)).add hv).mul hv).const_mul C
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  let d := v n - u
  unfold pot
  rw [← integral_sub (potInt hg hc hb _) (potInt hg hc hb _)]
  refine (norm_integral_le_of_norm_le (major u d C).1 ?_).trans ?_
  · filter_upwards [Lp.coeFn_sub (v n) u] with x hx
    have h := increment hg hc hb (u x) (d x)
    change d x = v n x - u x at hx
    rwa [show u x + d x = v n x by rw [hx]; ring] at h
  rw [(major u d C).2]
  apply mul_le_mul_of_nonneg_left _ hc
  refine (real_inner_le_norm _ _).trans ?_
  simpa only [mag_norm, d] using mul_le_mul_of_nonneg_right
    (norm_add_le (base u) (mag d)) (norm_nonneg (mag d))

lemma potDeriv (u z : H) :
    Integrable (fun x => deriv G (u x) * z x) μ ∧
    HasDerivAt (fun t : ℝ => pot G (u + t • z)) (∫ x, deriv G (u x)*z x ∂μ) 0 := by
  let F := fun (t : ℝ) x => G (u x + t*z x)
  let D := fun (t : ℝ) x => deriv G (u x + t*z x)*z x
  have hm (t : ℝ) : AEStronglyMeasurable (fun x => u x + t*z x) μ :=
    (Lp.memLp u).aestronglyMeasurable.add
      ((Lp.memLp z).aestronglyMeasurable.const_mul t)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := D) (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    (Eventually.of_forall fun t => hg.continuous.comp_aestronglyMeasurable (hm t))
    (by simpa [F] using potInt hg hc hb u)
    (((hg.continuous_deriv le_rfl).comp_aestronglyMeasurable (hm 0)).mul
      (Lp.memLp z).aestronglyMeasurable)
    (bound := fun x => C*(1+‖u x‖+‖z x‖)*‖z x‖)
    (Eventually.of_forall fun x t ht => lineBound hc hb _ _ t
      (by simpa [Metric.mem_ball, Real.dist_eq] using (Metric.mem_ball.mp ht).le))
    (major u z C).1 (Eventually.of_forall fun x t _ => lineDeriv hg _ _ t)
  have e : (fun t : ℝ => pot G (u+t • z)) = fun t => ∫ x, F t x ∂μ := by
    funext t
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add u (t • z), Lp.coeFn_smul t z] with x hx hz
    simp only [F, hx, Pi.add_apply, hz, Pi.smul_apply, smul_eq_mul]
  rw [e]
  simpa only [D, zero_mul, add_zero] using h
end

section
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  (A : V →L[ℝ] W) (f : V →L[ℝ] ℝ) (P : V → ℝ)

def action (v : V) := ‖A v‖^2 / 2 + P v - f v

lemma coercive (B K : ℝ) (hp : ∀ v, B ≤ P v) (ha : ∀ v, ‖v‖ ≤ K*‖A v‖) :
    ∃ b : ℝ, ∀ v, ‖v‖ + b ≤ action A f P v := by
  refine ⟨B - ((‖f‖ + 1)*K)^2 / 2, fun v => ?_⟩
  have hf := (le_abs_self (f v)).trans (f.le_opNorm v)
  have h := mul_le_mul_of_nonneg_left (ha v) (show 0 ≤ ‖f‖ + 1 by positivity)
  unfold action
  nlinarith only [h, hf, hp v, sq_nonneg (‖A v‖ - (‖f‖ + 1)*K)]

omit [InnerProductSpace ℝ V] in
lemma minimizing (J : V → ℝ) (h : ∃ b : ℝ, ∀ v, ‖v‖ + b ≤ J v) :
    BddBelow (Set.range J) ∧ ∃ a : ℕ → V, Bornology.IsBounded (Set.range a) ∧
      Tendsto (fun n => J (a n)) atTop (𝓝 (sInf (Set.range J))) := by
  obtain ⟨b, hb⟩ := h
  have hl : BddBelow (Set.range J) := by
    refine ⟨b, ?_⟩
    rintro _ ⟨v, rfl⟩
    linarith [hb v, norm_nonneg v]
  obtain ⟨r, hr, ht, hm⟩ := exists_seq_tendsto_sInf (Set.range_nonempty J) hl
  change ∀ n, ∃ v, J v = r n at hm
  choose a ha using hm
  refine ⟨hl, a, isBounded_iff_forall_norm_le.mpr ⟨r 0 - b, ?_⟩, ?_⟩
  · rintro _ ⟨n, rfl⟩
    linarith [hr (Nat.zero_le n), ha n, hb (a n)]
  · simpa only [ha] using (show Tendsto (fun n => r n) atTop _ from ht)

lemma weakLowerSemicontinuous (a : ℕ → V) (u : V)
    (hw : ∀ L : V →L[ℝ] ℝ, Tendsto (fun n => L (a n)) atTop (𝓝 (L u)))
    (hp : Tendsto (fun n => P (a n)) atTop (𝓝 (P u)))
    : ∀ b < action A f P u, ∀ᶠ n in atTop, b < action A f P (a n) := by
  have h := (((hw ((innerSL ℝ (A u)).comp A)).sub_const (‖A u‖^2/2)).add hp).sub (hw f)
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq] at h
  have he : ‖A u‖^2 - ‖A u‖^2/2 = ‖A u‖^2/2 := by ring
  rw [he] at h
  intro b hb
  filter_upwards [h.eventually (lt_mem_nhds hb)] with n hn'
  apply lt_of_lt_of_le hn'
  unfold action
  have hn := sq_nonneg ‖A u - A (a n)‖
  rw [norm_sub_sq_real] at hn
  linarith

lemma attain [CompleteSpace V] (h : ∃ b : ℝ, ∀ v, ‖v‖ + b ≤ action A f P v)
    (hp : ∀ (a : ℕ → V) (u : V),
      (∀ L : V →L[ℝ] ℝ, Tendsto (fun n => L (a n)) atTop (𝓝 (L u))) →
      Tendsto (fun n => P (a n)) atTop (𝓝 (P u))) :
    ∃ u, ∀ v, action A f P u ≤ action A f P v := by
  obtain ⟨hl, a, hb, ht⟩ := minimizing (action A f P) h
  obtain ⟨k, hk, u, hu⟩ := C14WeakSubsequence.reflexive_weak_subsequence ℝ V
    (C14ReflexiveExamples.hilbert_reflexive ℝ V) a hb
  have hw : ∀ L : V →L[ℝ] ℝ, Tendsto (fun n => L ((a ∘ k) n)) atTop (𝓝 (L u)) := by
    rw [dualPairTopology_evaluation ℝ V, nhds_iInf] at hu
    simpa only [tendsto_iInf, nhds_induced, tendsto_comap_iff, Function.comp_def] using hu
  refine ⟨u, fun v => le_trans ?_ (csInf_le hl (Set.mem_range_self v))⟩
  by_contra! hlt
  obtain ⟨b, hb, hu'⟩ := exists_between hlt
  have hlower := weakLowerSemicontinuous A f P (a ∘ k) u hw (hp _ _ hw) b hu'
  have hupper := (ht.comp hk.tendsto_atTop).eventually (gt_mem_nhds hb)
  obtain ⟨n, hn, hn'⟩ := (hlower.and hupper).exists
  exact (not_lt_of_ge hn.le) hn'

lemma variation (u z : V) (hm : ∀ v, action A f P u ≤ action A f P v)
    (d : ℝ) (hd : HasDerivAt (fun t : ℝ => P (u+t • z)) d 0) :
    inner ℝ (A u) (A z) + d = f z := by
  have hA : HasDerivAt (fun t : ℝ => A (u+t • z)) (A z) 0 := by
    simpa only [map_add, map_smul, one_smul] using!
      (((hasDerivAt_id' (0 : ℝ)).smul_const (A z)).const_add (A u))
  have hf : HasDerivAt (fun t : ℝ => f (u+t • z)) (f z) 0 := by
    simpa only [map_add, map_smul, one_smul] using!
      (((hasDerivAt_id' (0 : ℝ)).smul_const (f z)).const_add (f u))
  have hmin : IsLocalMin (fun t : ℝ => action A f P (u+t • z)) 0 := by
    filter_upwards with t
    simpa using hm (u+t • z)
  have h := hmin.hasDerivAt_eq_zero (((hA.norm_sq.div_const 2).add hd).sub hf)
  simp only [zero_smul, add_zero] at h
  linarith
lemma weakEquation {X Y : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (T : V →L[ℝ] Lp Y 2 μ) (g : V → Lp Y 2 μ) (he : ∀ v, T v = g v)
    (i : V →L[ℝ] Lp ℝ 2 μ) (G : ℝ → ℝ) (C : ℝ) (hg : ContDiff ℝ 1 G)
    (hc : 0 ≤ C) (hC : ∀ s, |deriv G s| ≤ C*(1+|s|)) :
    ∀ u, (∀ v, action T f (fun w => pot G (i w)) u ≤ action T f (fun w => pot G (i w)) v) →
      ∀ z, (∫ x, inner ℝ (g u x) (g z x) + deriv G (i u x) * i z x ∂μ) = f z := by
  intro u hm z
  obtain ⟨hi, hd⟩ := potDeriv hg hc hC (i u) (i z)
  have hd' : HasDerivAt (fun t : ℝ => pot G (i (u+t • z)))
      (∫ x, deriv G (i u x) * i z x ∂μ) 0 := by
    simpa only [map_add, map_smul] using hd
  have hv := variation T f (fun w => pot G (i w)) u z hm _ hd'
  rw [he u, he z, L2.inner_def] at hv
  rw [integral_add (L2.integrable_inner (𝕜 := ℝ) (g u) (g z)) hi]
  exact hv

lemma solve [CompleteSpace V] {X Y : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (T : V →L[ℝ] Lp Y 2 μ) (g : V → Lp Y 2 μ) (he : ∀ v, T v = g v)
    (i : V →L[ℝ] Lp ℝ 2 μ) (G : ℝ → ℝ) (C : ℝ) (hg : ContDiff ℝ 1 G)
    (hc : 0 ≤ C) (hC : ∀ s, |deriv G s| ≤ C*(1+|s|))
    (b K : ℝ) (hb : ∀ s, b ≤ G s) (hk : ∀ v, ‖v‖ ≤ K * ‖g v‖)
    (hr : SpatialCompact.Spec.CompactEmbedding i) :
    Spec.Problem f g i G := by
  unfold Spec.Problem
  intro J
  let P := fun v => pot G (i v)
  have e : J = action T f P := by
    funext v
    simp only [J, action, P, he, pot]
  rw [e]
  refine ⟨fun v => potInt hg hc hC (i v), ?_, weakEquation f T g he i G C hg hc hC⟩
  apply attain T f P
  · apply coercive T f P (∫ _ : X, b ∂μ) K
    · intro v
      exact integral_mono (integrable_const b) (potInt hg hc hC (i v)) (fun x => hb _)
    · intro v
      rw [he]
      exact hk v
  · intro a u hw
    exact potLimit hg hc hC (hr.2.2 a u hw)
end

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1200000 in
theorem minimum : Spec.Minimum := by
  intro m Ω hΩ f G hg hlow hgrowth
  obtain ⟨b, hb⟩ := hlow
  obtain ⟨C, hC⟩ := hgrowth
  have hc : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  have hbd := P201.Dirichlet.lipschitz_isBounded Ω hΩ
  let : IsFiniteMeasure (P201.domainMeasure Ω) :=
    isFiniteMeasure_restrict.mpr hbd.measure_lt_top.ne
  obtain ⟨K, _, hk⟩ := GradientNorm.poincare (Nat.succ_pos m) ℝ Ω hbd
  have hs := solve (V := Spatial.Spec.H10 ℝ Ω) (μ := Spatial.Spec.domainMeasure Ω) f
    (GradientNorm.Spec.gradMap ℝ Ω) (fun v => P201.hGradient v.val)
    (fun v => GradientNorm.gradMap_apply v) (P201.hZeroUnderlying (𝕜 := ℝ) Ω) G C hg hc hC
    b K hb (fun v => (hk v).2) (SpatialCompact.rellich m Ω hΩ).1
  exact hs

end FourVolumes.EQ01.PotentialMinimum
