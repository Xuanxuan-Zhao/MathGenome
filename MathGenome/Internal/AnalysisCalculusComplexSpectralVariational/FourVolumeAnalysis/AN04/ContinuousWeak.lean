import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.WeakPlane
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

noncomputable section
open MeasureTheory Filter ContinuousLinearMap
open scoped Convolution Topology ContDiff
namespace FourVolumeAnalysis.AN04.ContinuousWeak

private def smooth (b : ℂ → ℝ) (v : ℂ → ℂ) :=
  b ⋆[lsmul ℝ ℝ, volume] v

private theorem test (b : ℂ → ℝ) (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b)
    (x : ℂ) : IsPlaneTest Set.univ (fun t => ↑(b (x - t))) := by
  refine ⟨Complex.ofRealCLM.contDiff.comp (hb.comp (contDiff_const.sub contDiff_id)),
    ?_, Set.subset_univ _⟩
  exact (hc.comp_homeomorph (Homeomorph.subLeft x)).comp_left (show Complex.ofReal 0 = 0 by simp)

private theorem testDeriv (b : ℂ → ℝ) (hb : ContDiff ℝ ∞ b) (x t e : ℂ) :
    fderiv ℝ (fun y => (↑(b (x - y)) : ℂ)) t e = -↑(fderiv ℝ b (x - t) e) := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp t
    (((hb.differentiable (by simp)) (x - t)).hasFDerivAt.comp t
      ((hasFDerivAt_id (𝕜 := ℝ) t).const_sub x))
  change fderiv ℝ (Complex.ofRealCLM ∘ b ∘ (fun y => x - y)) t e = _
  rw [h.fderiv]
  simp

private theorem column (v p : ℂ → ℂ) (b : ℂ → ℝ) (hb : ContDiff ℝ ∞ b)
    (x e : ℂ) (h : planePairing Set.univ p (fun t => ↑(b (x - t))) =
      -planePairing Set.univ v (fun t =>
        fderiv ℝ (fun y => (↑(b (x - y)) : ℂ)) t e)) :
    (v ⋆[(lsmul ℝ ℝ).flip, volume] (fun a => fderiv ℝ b a e)) x = smooth b p x := by
  simp only [planePairing, Measure.restrict_univ, testDeriv b hb, mul_neg,
    integral_neg, neg_neg] at h
  rw [smooth, convolution_def, convolution_eq_swap]
  change (∫ t, fderiv ℝ b (x - t) e • v t) = ∫ t, b (x - t) • p t
  simpa only [Complex.real_smul, mul_comm] using h.symm

private theorem smooth_deriv (v p q : ℂ → ℂ) (hv : Continuous v)
    (hw : HasWeakPartialsL2 Set.univ v p q)
    (b : ℂ → ℝ) (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) (x : ℂ) :
    HasFDerivAt (smooth b v) (weakDifferential (smooth b p) (smooth b q) x) x := by
  let L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := lsmul ℝ ℝ
  have hi := hv.locallyIntegrable (μ := volume)
  have h := hc.hasFDerivAt_convolution_right L.flip hi (hb.of_le (by simp)) x
  rw [convolution_flip] at h
  have ht := hw.2.2.2.2 _ (test b hb hc x)
  let D := (v ⋆[L.flip.precompR ℂ, volume] fderiv ℝ b) x
  have hD (e : ℂ) : D e = (v ⋆[L.flip, volume] (fun a => fderiv ℝ b a e)) x :=
    convolution_precompR_apply L.flip hi (hc.fderiv ℝ) (hb.continuous_fderiv (by simp)) x e
  have h1 : D 1 = smooth b p x := (hD 1).trans (column v p b hb x 1 ht.1)
  have hI : D Complex.I = smooth b q x := (hD _).trans (column v q b hb x _ ht.2)
  have he : D = weakDifferential (smooth b p) (smooth b q) x := by
    ext z : 1
    have hz : z.re • (1 : ℂ) + z.im • Complex.I = z := by
      simp [Complex.real_smul]
    calc
      D z = D (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg D hz.symm
      _ = _ := by rw [map_add, map_smul, map_smul, h1, hI]; rfl
  rw [← he]
  exact h

private theorem joint (b : ℕ → ContDiffBump (0 : ℂ))
    (hb : Tendsto (fun i => (b i).rOut) atTop (𝓝 0))
    (v : ℂ → ℂ) (hv : Continuous v) (x : ℂ) :
    Tendsto (fun i : ℕ × ℂ => smooth ((b i.1).normed volume) v i.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (v x)) :=
  ContDiffBump.convolution_tendsto_right (φ := fun i : ℕ × ℂ => b i.1)
    (g := fun _ => v) (μ := volume) (hb.comp tendsto_fst)
    (Eventually.of_forall fun _ => hv.aestronglyMeasurable)
    ((hv.tendsto x).comp tendsto_snd) tendsto_snd

private theorem continuous_columns :
    Continuous (fun w : ℂ × ℂ =>
      Complex.reCLM.smulRight w.1 + Complex.imCLM.smulRight w.2) :=
  (((smulRightL ℝ ℂ ℂ) Complex.reCLM).continuous.comp continuous_fst).add
    (((smulRightL ℝ ℂ ℂ) Complex.imCLM).continuous.comp continuous_snd)

private theorem uniformColumns (p q : ℂ → ℂ) (P Q : ℕ → ℂ → ℂ)
    (hd : Continuous (weakDifferential p q)) (x : ℂ)
    (hP : Tendsto (fun i : ℕ × ℂ => P i.1 i.2) (atTop ×ˢ 𝓝 x) (𝓝 (p x)))
    (hQ : Tendsto (fun i : ℕ × ℂ => Q i.1 i.2) (atTop ×ˢ 𝓝 x) (𝓝 (q x))) :
    TendstoUniformlyOnFilter (fun n => weakDifferential (P n) (Q n))
      (weakDifferential p q) atTop (𝓝 x) := by
  have h := (continuous_columns.tendsto (p x, q x)).comp (hP.prodMk_nhds hQ)
  intro u hu
  exact (((hd.tendsto x).comp tendsto_snd).prodMk_nhds h) (nhds_le_uniformity _ hu)

/-- Continuous weak real partials on the plane give the classical real differential. -/
theorem continuousWeak (v p q : ℂ → ℂ) (hv : Continuous v) (hp : Continuous p)
    (hq : Continuous q) (hw : HasWeakPartialsL2 Set.univ v p q) :
    ContDiff ℝ 1 v ∧ ∀ z, HasFDerivAt v (weakDifferential p q z) z := by
  have hd : Continuous (weakDifferential p q) :=
    continuous_columns.comp (hp.prodMk hq)
  obtain ⟨r, _, hr, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let b : ℕ → ContDiffBump (0 : ℂ) :=
    fun n => ⟨r n / 2, r n, half_pos (hr n), half_lt_self (hr n)⟩
  have hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := ht
  let S := fun n => smooth ((b n).normed volume)
  let D := fun n => weakDifferential (S n p) (S n q)
  have hlim (x : ℂ) : TendstoUniformlyOnFilter D (weakDifferential p q) atTop (𝓝 x) :=
    uniformColumns p q (fun n => S n p) (fun n => S n q) hd x
      (joint b hb p hp x) (joint b hb q hq x)
  have H (x : ℂ) : HasFDerivAt v (weakDifferential p q x) x := by
    refine hasFDerivAt_of_tendstoUniformlyOnFilter (f := fun n => S n v)
      (hlim x) (Eventually.of_forall fun i => ?_) (Eventually.of_forall fun y => ?_)
    · exact smooth_deriv v p q hv hw _ (b i.1).contDiff_normed
        (b i.1).hasCompactSupport_normed i.2
    · exact ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hb hv y
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun x => (H x).differentiableAt, ?_⟩, H⟩
  rwa [show fderiv ℝ v = weakDifferential p q from funext fun x => (H x).fderiv]

end FourVolumeAnalysis.AN04.ContinuousWeak
