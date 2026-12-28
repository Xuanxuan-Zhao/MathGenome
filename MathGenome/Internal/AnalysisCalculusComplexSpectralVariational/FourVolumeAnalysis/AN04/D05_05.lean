import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D05_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.PotentialDensity
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.SmoothPotential
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.Beurling
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

open MeasureTheory Metric Filter Topology Complex
open scoped ContDiff ENNReal
namespace FourVolumeAnalysis.AN04
open PotentialDensity PotentialBound

theorem cauchyPotentialMultiplier : Expected.cauchyPotentialMultiplier :=
  ⟨beurling_fourier_iff, beurling_add, beurling_smul, norm_beurling,
    memPlaneH2_beurling, planeH2Norm_beurling⟩

noncomputable section

private def op (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :=
  (2 : ℂ)⁻¹ • (fderiv ℝ f z 1 + c • fderiv ℝ f z I)

private lemma op_plus : op I = dbar := by
  funext f z
  simp [op, dbar, div_eq_inv_mul]

private lemma op_minus : op (-I) = wirtinger := by
  funext f z
  simp [op, wirtinger, div_eq_inv_mul, sub_eq_add_neg]

private lemma op_smooth {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (c : ℂ) :
    ContDiff ℝ ∞ (op c f) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact (contDiff_const (c := (2 : ℂ)⁻¹)).smul ((hd.clm_apply contDiff_const).add
    ((contDiff_const (c := c)).smul (hd.clm_apply contDiff_const)))

private lemma op_comm {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (c d : ℂ) :
    op c (op d f) = op d (op c f) := by
  funext z
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have h (v : ℂ) := (hd.differentiable (by simp) z).hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) v z)
  have he (a : ℂ) := (((h 1).add ((h I).const_smul a)).const_smul ((2 : ℂ)⁻¹)).fderiv
  have hs := (hf.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)
  unfold op
  erw [he d, he c]
  simp [hs.eq 1 I]
  ring

private lemma ibp {f φ : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hφ : IsPlaneTest Set.univ φ)
    (c : ℂ) : planePairing Set.univ (op c f) φ = -planePairing Set.univ f (op c φ) := by
  have hi (v : ℂ) : Integrable (fun x => fderiv ℝ f x v * φ x) volume :=
    (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left
  have hj (v : ℂ) : Integrable (fun x => f x * fderiv ℝ φ x v) volume :=
    (hf.continuous.mul ((hφ.1.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport (hφ.2.1.fderiv_apply ℝ v).mul_left
  have e (v : ℂ) := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := f) (g := φ) (hi v) (hj v)
    ((hf.continuous.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left)
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hφ.1.differentiable (by simp) x)
  simp only [planePairing, setIntegral_univ, op, smul_eq_mul]
  have aux (a b x y : ℂ) : a * (b * (x + c * y)) = b * (a * x + c * (a * y)) := by ring
  simp_rw [aux (f _) (2 : ℂ)⁻¹, mul_assoc ((2 : ℂ)⁻¹), add_mul, mul_assoc c]
  rw [integral_const_mul, integral_const_mul, integral_add (hi 1) ((hi I).const_mul c),
    integral_add (hj 1) ((hj I).const_mul c), integral_const_mul, integral_const_mul, e, e]
  ring

private lemma pair_congr {f g : ℂ → ℂ} (e : f =ᵐ[volume] g) (φ : ℂ → ℂ) :
    planePairing Set.univ f φ = planePairing Set.univ g φ := by
  simp only [planePairing, setIntegral_univ]
  apply integral_congr_ae
  filter_upwards [e] with z hz using congrArg (· * φ z) hz

private lemma smooth_weak {h : ℂ → ℂ} (hd : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (hh : MemLp h 2 volume) :
    EqOnPlaneTests Set.univ (planePairing Set.univ h)
      (testDerivative dbar (planePairing Set.univ (cauchyPotential h))) ∧
    EqOnPlaneTests Set.univ (planePairing Set.univ (beurling (hh.toLp h)))
      (testDerivative wirtinger (planePairing Set.univ (cauchyPotential h))) := by
  obtain ⟨hv, he, _, hw⟩ := SmoothPotential.smoothPotential h hd hc
  rw [← op_plus] at he
  rw [← op_minus] at hw
  refine ⟨⟨isOpen_univ, fun φ hφ => ?_⟩, ?_⟩
  · simpa only [he, op_plus, testDerivative] using ibp hv hφ I
  let w := hw.toLp _
  let b := beurling (hh.toLp h)
  have eq : w = b := by
    apply sub_eq_zero.mp
    apply eq_zero_of_dbar_eq_zero
    intro φ hφ
    have hp : MemLp (dbar φ) 2 volume := by
      have ht := (hφ.2.1.fderiv_apply ℝ I).comp_left
        (g := fun a : ℂ => I * a) (mul_zero _)
      rw [← op_plus]
      apply (op_smooth hφ.1 I).continuous.memLp_of_hasCompactSupport
      rw [op_plus]
      exact ((hφ.2.1.fderiv_apply ℝ 1).add ht).comp_left
        (g := fun a : ℂ => a / 2) (zero_div _)
    rw [pair_congr (Lp.coeFn_sub w b)]
    have sub : planePairing Set.univ (⇑w - ⇑b) (dbar φ) =
        planePairing Set.univ w (dbar φ) - planePairing Set.univ b (dbar φ) := by
      simp only [planePairing, setIntegral_univ, Pi.sub_apply, sub_mul]
      exact integral_sub ((Lp.memLp w).integrable_mul hp) ((Lp.memLp b).integrable_mul hp)
    rw [sub, sub_eq_zero, pair_congr hw.coeFn_toLp, dbar_beurling _ φ hφ,
      pair_congr hh.coeFn_toLp, ← op_plus, ← op_minus]
    have e := ibp (op_smooth hv (-I)) hφ I
    rw [op_comm hv I (-I), he, ibp hd hφ (-I)] at e
    exact neg_injective e.symm
  refine ⟨isOpen_univ, fun φ hφ => ?_⟩
  change planePairing Set.univ b φ = _
  rw [← eq, pair_congr hw.coeFn_toLp, testDerivative, ← op_minus]
  exact ibp hv hφ (-I)

private lemma local_of_global {f : ℂ → ℂ} (hf : MemLp f 2 volume) :
    LocallyL2On Set.univ f :=
  fun _ _ _ => hf.mono_measure Measure.restrict_le_self

private lemma local_limit {f : ℂ → ℂ} {u : ℕ → ℂ → ℂ}
    (ht : Tendsto (fun n => eLpNorm (u n - f) 2 volume) atTop (𝓝 0))
    (b : ℂ) (s : ℝ) : Tendsto (fun n =>
      eLpNorm (u n - f) 2 (volume.restrict (closedBall b s))) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self)

theorem beurling_isometry : Isometry beurling := by
  intro x y
  have e : beurling (x - y) = beurling x - beurling y := by
    apply eq_sub_iff_add_eq.mpr
    rw [← beurling_add, sub_add_cancel]
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← e, norm_beurling]

theorem cauchyPotentialWeak : Expected.cauchyPotentialWeak := by
  rintro h hh ⟨K, hK, hs⟩
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  have sh : ∀ᵐ z ∂volume, z ∉ closedBall (0 : ℂ) r → h z = 0 := by
    filter_upwards [hs] with z hz using fun hn => hz (mt (@hr z) hn)
  have hv : LocallyL2On Set.univ (cauchyPotential h) := by
    intro C hC _
    obtain ⟨s, hsub⟩ := hC.isBounded.subset_closedBall 0
    have hb := potential_bound h 0 0 r s _ hh sh (differences_mem_ball 0 0 r s)
    exact hb.2.2.1.mono_measure (Measure.restrict_mono hsub le_rfl)
  obtain ⟨R, g, hR, _, hg, ht⟩ := smooth_disk_density h 0 r hh sh
  have mg (n : ℕ) : MemLp (g n) 2 volume :=
    (hg n).1.continuous.memLp_of_hasCompactSupport (hg n).2.1
  have sh' : ∀ᵐ z ∂volume, z ∉ closedBall (0 : ℂ) R → h z = 0 := by
    filter_upwards [sh] with z hz using fun hn => hz (mt (fun hz => closedBall_subset_closedBall hR.le hz) hn)
  have sg (n : ℕ) : ∀ᵐ z ∂volume, z ∉ closedBall (0 : ℂ) R → g n z = 0 :=
    Eventually.of_forall fun _ hn => image_eq_zero_of_notMem_tsupport (mt (fun hz => (hg n).2.2 hz) hn)
  have tv := potential_limit h g 0 R hh mg sh' sg ht
  have lv (n : ℕ) := (SmoothPotential.smoothPotential _ (hg n).1 (hg n).2.1).2.2.1
  have hw (n : ℕ) := smooth_weak (hg n).1 (hg n).2.1 (mg n)
  let B (n : ℕ) := beurling ((mg n).toLp (g n))
  have tb : Tendsto (fun n => eLpNorm (⇑(B n) - ⇑(beurling (hh.toLp h))) 2 volume)
      atTop (𝓝 0) := by
    refine ht.congr (fun n => ?_)
    unfold B
    rw [← Lp.edist_def, beurling_isometry.edist_eq, Lp.edist_toLp_toLp]
  exact ⟨hv,
    weak_derivative_limit dbar (.inl rfl) _ h (fun n => cauchyPotential (g n)) g hv
      (local_of_global hh) lv (fun n => local_of_global (mg n)) tv (local_limit ht)
      (fun n => (hw n).1),
    weak_derivative_limit wirtinger (.inr rfl) _ _ (fun n => cauchyPotential (g n))
      (fun n => ⇑(B n)) hv (local_of_global (Lp.memLp _)) lv
      (fun n => local_of_global (Lp.memLp (B n))) tv (local_limit tb) (fun n => (hw n).2)⟩

end
end FourVolumeAnalysis.AN04
