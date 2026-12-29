import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.WeightCoordinates
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C01_01
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace JointExpansions.AN16

private theorem expEmbedding : MeasurableEmbedding Real.exp :=
  Real.measurable_exp.measurableEmbedding Real.exp_injective

theorem coordinateMeasures : Expected.coordinateMeasures := by
  refine ⟨map_exp_volume, ?_, fun P => ⟨?_, ae_restrict_iff' measurableSet_Ioi⟩⟩
  · rw [← map_exp_volume, Measure.map_map Real.measurable_log Real.measurable_exp,
      show Real.log ∘ Real.exp = id from funext Real.log_exp, Measure.map_id]
  · rw [← map_exp_volume, expEmbedding.ae_map_iff]

theorem laplaceFourierLine : Expected.laplaceFourierLine := by
  intro c τ f _
  rw [laplace, halfLine, ← integral_indicator measurableSet_Ioi, fourier]
  apply integral_congr_ae
  filter_upwards with t
  by_cases h : t ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem h, indicator_of_mem h, laplaceWeight, Complex.real_smul,
      Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
  · simp [indicator_of_notMem h]

theorem mellinFourierLine : Expected.mellinFourierLine := by
  intro c τ f _
  rw [mellinTransform, ← map_exp_volume, expEmbedding.integral_map, fourier]
  apply integral_congr_ae
  filter_upwards with u
  rw [mellinKernel, Real.log_exp, Complex.real_smul, Complex.ofReal_exp,
    ← mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

private def positiveRange (p : ℝ≥0∞) : Submodule ℂ (Lp ℂ p (volume : Measure ℝ)) where
  carrier := {g | ∀ᵐ t : ℝ, t ≤ 0 → g t = 0}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℂ p (volume : Measure ℝ)] with t ht using fun _ => ht
  add_mem' := by
    intro g h hg hh
    change ∀ᵐ t : ℝ, t ≤ 0 → g t = 0 at hg
    change ∀ᵐ t : ℝ, t ≤ 0 → h t = 0 at hh
    change ∀ᵐ t : ℝ, t ≤ 0 → (g+h) t = 0
    filter_upwards [Lp.coeFn_add g h, hg, hh] with t ht h₁ h₂
    intro ht'
    rw [ht, Pi.add_apply, h₁ ht', h₂ ht', add_zero]
  smul_mem' := by
    intro a g hg
    change ∀ᵐ t : ℝ, t ≤ 0 → g t = 0 at hg
    change ∀ᵐ t : ℝ, t ≤ 0 → (a • g) t = 0
    filter_upwards [Lp.coeFn_smul a g, hg] with t ht h₁
    intro ht'
    simp [ht, h₁ ht']

private theorem positiveClosed (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (positiveRange p).carrier := by
  apply IsSeqClosed.isClosed
  intro u g hu h
  obtain ⟨ns, -, hs⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  have hz : ∀ᵐ t : ℝ, ∀ n, t ≤ 0 → u n t = 0 := ae_all_iff.mpr hu
  filter_upwards [hs, hz] with t ht ht' using fun hle =>
    tendsto_nhds_unique ht (tendsto_const_nhds.congr
      (fun n => (ht' (ns n) hle).symm))

private theorem cancelWeight (c t : ℝ) (z : ℂ) :
    Real.exp (-c*t) • Real.exp (c*t) • z = z := by
  rw [smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_smul]

private theorem cancelWeight' (c t : ℝ) (z : ℂ) :
    Real.exp (c*t) • Real.exp (-c*t) • z = z := by
  rw [smul_comm, cancelWeight]

theorem laplaceCoordinates : Expected.laplaceCoordinates := by
  intro c p hp htop
  refine ⟨positiveRange p, positiveClosed p, fun _ => Iff.rfl, ?_⟩
  let W := fun f : ℝ → ℂ => (Ioi (0 : ℝ)).indicator (laplaceWeight c f)
  let V := fun g : ℝ → ℂ => fun t : ℝ => Real.exp (c*t) • g t
  have forward (f : LaplaceSpace c p) :
      ∃ g : positiveRange p, ⇑g.val =ᵐ[volume] W f.val := by
    have hm : MemLp (W f.val) p volume := by
      exact (zeroExtension c p f.val).trans_lt f.property.2.2.2
    refine ⟨⟨_, ?_⟩, hm.coeFn_toLp⟩
    change ∀ᵐ t : ℝ, t ≤ 0 → hm.toLp _ t = 0
    filter_upwards [hm.coeFn_toLp] with t ht
    intro h
    exact ht.trans (indicator_of_notMem (not_lt.mpr h : t ∉ Ioi (0 : ℝ)) _)
  choose F hF using forward
  have recover (f : LaplaceSpace c p) : ⇑f.val =ᵐ[halfLine] V (F f).val := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards [hF f] with t ht
    intro h
    simp only [V, ht, W, indicator_of_mem h, laplaceWeight, cancelWeight']
  have lift (g : positiveRange p) : ∃ f : LaplaceSpace c p, ⇑f.val =ᵐ[halfLine] V g.val := by
    have hm : AEStronglyMeasurable (V g.val) halfLine :=
      (show Measurable (fun t : ℝ => Real.exp (c*t)) by fun_prop).aestronglyMeasurable.smul
        (Lp.stronglyMeasurable g.val).aestronglyMeasurable
    have he : W (V g.val) =ᵐ[volume] ⇑g.val := by
      have hz : ∀ᵐ t : ℝ, t ≤ 0 → g.val t = 0 := g.property
      filter_upwards [hz] with t ht
      by_cases h : 0 < t
      · simp only [W, V, indicator_of_mem (show t ∈ Ioi (0 : ℝ) from h), laplaceWeight, cancelWeight]
      · simp [W, h, ht (le_of_not_gt h)]
    have hn : LaplaceMem c p (V g.val) :=
      ⟨hp.out, htop, hm, (zeroExtension c p _).symm.trans_lt
        ((eLpNorm_congr_ae he).trans_lt (Lp.memLp g.val))⟩
    exact ⟨⟨AEEqFun.mk _ hm, (laplaceCongr _ _ (AEEqFun.coeFn_mk _ hm) c p 0).2.2.mpr hn⟩,
      AEEqFun.coeFn_mk _ hm⟩
  choose G hG using lift
  have left : Function.LeftInverse G F := fun f =>
    Subtype.ext (AEEqFun.ext ((hG (F f)).trans (recover f).symm))
  have right : Function.RightInverse G F := by
    intro g
    apply Subtype.ext
    apply Lp.ext
    have he := (recover (G g)).symm.trans (hG g)
    have hz (k : positiveRange p) : ∀ᵐ t : ℝ, t ≤ 0 → k.val t = 0 := k.property
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp he, hz g, hz (F (G g))] with t ht h₁ h₂
    by_cases h : 0 < t
    · simpa only [V, cancelWeight] using congrArg (Real.exp (-c*t) • ·) (ht h)
    · rw [h₁ (le_of_not_gt h), h₂ (le_of_not_gt h)]
  refine ⟨⟨F,G,left,right⟩, hF, hG, ?_⟩
  intro f h
  rw [Lp.edist_def, ← zeroExtension]
  apply eLpNorm_congr_ae
  refine ((hF f).sub (hF h)).trans ?_
  filter_upwards with t
  by_cases ht : 0 < t <;> simp [W, ht, laplaceWeight, smul_sub]

theorem mellinCoordinates : Expected.mellinCoordinates := by
  intro c p hp htop
  let W := fun f : ℝ → ℂ => fun u : ℝ => Real.exp (c*u) • f (Real.exp u)
  let V := fun g : ℝ → ℂ => fun x : ℝ => Real.exp (-c * Real.log x) • g (Real.log x)
  have forward (f : MellinSpace c p) :
      ∃ g : Lp ℂ p (volume : Measure ℝ), ⇑g =ᵐ[volume] W f.val := by
    have hm : MemLp (W f.val) p volume :=
      (logSubstitution c p f.val).trans_lt f.property.2.2.2
    exact ⟨_, hm.coeFn_toLp⟩
  choose F hF using forward
  have recover (f : MellinSpace c p) : ⇑f.val =ᵐ[logMeasure] V (F f) := by
    apply (coordinateMeasures.2.2 _).1.mpr
    filter_upwards [hF f] with u hu
    simp only [V, Real.log_exp, hu, W, cancelWeight]
  have lift (g : Lp ℂ p (volume : Measure ℝ)) :
      ∃ f : MellinSpace c p, ⇑f.val =ᵐ[logMeasure] V g := by
    have hm : AEStronglyMeasurable (V g) logMeasure :=
      (show Measurable (fun x : ℝ => Real.exp (-c * Real.log x)) by fun_prop).aestronglyMeasurable.smul
        ((Lp.stronglyMeasurable g).comp_measurable Real.measurable_log).aestronglyMeasurable
    have he : W (V g) =ᵐ[volume] ⇑g := by
      filter_upwards with u
      simp only [W, V, Real.log_exp, cancelWeight']
    have hn : MellinMem c p (V g) :=
      ⟨hp.out, htop, hm, (logSubstitution c p _).symm.trans_lt
        ((eLpNorm_congr_ae he).trans_lt (Lp.memLp g))⟩
    exact ⟨⟨AEEqFun.mk _ hm, (mellinCongr _ _ (AEEqFun.coeFn_mk _ hm) c p 0).2.2.mpr hn⟩,
      AEEqFun.coeFn_mk _ hm⟩
  choose G hG using lift
  have left : Function.LeftInverse G F := fun f =>
    Subtype.ext (AEEqFun.ext ((hG (F f)).trans (recover f).symm))
  have right : Function.RightInverse G F := by
    intro g
    apply Lp.ext
    have he := (recover (G g)).symm.trans (hG g)
    filter_upwards [(coordinateMeasures.2.2 _).1.mp he] with u hu
    simpa only [V, Real.log_exp, cancelWeight'] using congrArg (Real.exp (c*u) • ·) hu
  refine ⟨⟨F,G,left,right⟩, hF, hG, ?_⟩
  intro f h
  rw [Lp.edist_def, ← logSubstitution]
  apply eLpNorm_congr_ae
  refine ((hF f).sub (hF h)).trans ?_
  filter_upwards with u
  simp only [W, Pi.sub_apply, smul_sub]

end JointExpansions.AN16
