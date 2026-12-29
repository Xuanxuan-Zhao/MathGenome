import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.LowFrequencyControl
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_02
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory JointExpansions.AN19
open scoped ContDiff ComplexConjugate
open private W W_apply weight from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
namespace JointExpansions.AN16
variable {n : ℕ}

private lemma weightedMem (s : ℝ) (f : SchwartzTests n) :
    MemLp (sobolevWeight s (fourier f)) 2 volume := by
  let g := fourierSchwartz n f
  have he : sobolevWeight s (fourier f) = ⇑(W s g) := by
    funext x
    rw [W_apply, weight, show ⇑g = fourier f from TemperedTransform.forward_apply f]
  rw [he]
  exact (W s g).memLp 2 volume

private lemma pairEq {f g : E n → ℂ} (u v : SobolevCore.Hilbert n)
    (hu : ⇑u =ᵐ[volume] f) (hv : ⇑v =ᵐ[volume] g) :
    hermitian u v = l2Pairing f g := by
  rw [hermitian, L2.inner_def, l2Pairing, euclideanVolume]
  apply integral_congr_ae
  filter_upwards [hu,hv] with x hx hy
  rw [hx, hy]
  rfl

private lemma dualBound (s : ℝ) (f g : SchwartzTests n) :
    ‖l2Pairing f g‖ ≤ ‖((2 * (Real.pi : ℂ)) ^ n)⁻¹‖ *
      (lpNorm (sobolevWeight (-s) (fourier g)) 2 volume *
       lpNorm (sobolevWeight s (fourier f)) 2 volume) := by
  obtain ⟨T, ht, hp⟩ := FourierScale.plancherel n
  have hf := f.memLp 2 volume
  have hg := g.memLp 2 volume
  have h₁ := weightedMem s f
  have h₂ := weightedMem (-s) g
  have eq : l2Pairing (fourier f) (fourier g) =
      l2Pairing (sobolevWeight s (fourier f)) (sobolevWeight (-s) (fourier g)) := by
    apply integral_congr_ae
    filter_upwards with x
    have h : 0 < rho x := by unfold rho; positivity
    have e : rho x ^ (-s) * rho x ^ s = 1 := by
      rw [← Real.rpow_add h, neg_add_cancel, Real.rpow_zero]
    simp only [hermitian, RCLike.inner_apply, sobolevWeight, Complex.real_smul, map_mul,
      Complex.conj_ofReal]
    have ec : (↑(rho x ^ (-s) : ℝ) : ℂ) * ↑(rho x ^ s : ℝ) = 1 := by exact_mod_cast e
    linear_combination -fourier f x * starRingEnd ℂ (fourier g x) * ec
  rw [← pairEq _ _ hf.coeFn_toLp hg.coeFn_toLp, hp,
    pairEq _ _ (ht _ hf (f.integrable)).1 (ht _ hg (g.integrable)).1, eq,
    ← pairEq _ _ h₁.coeFn_toLp h₂.coeFn_toLp, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [Lp.norm_toLp, lpNorm, hermitian] using!
    norm_inner_le_norm (𝕜 := ℂ) (h₂.toLp _) (h₁.toLp _)

private def B (s : ℝ) := (2 : ℝ) ^ (|s| / 2) * Real.sqrt 2 ^ |s|

private lemma shiftBound (s : ℝ) (χ g : SchwartzTests n) (ξ : E n) (hξ : ‖ξ‖ ≤ 1)
    (he : ∀ y, fourier g y = fourier χ (y - ξ)) :
    lpNorm (sobolevWeight s (fourier g)) 2 volume ≤
      B s * lpNorm (sobolevWeight s (fourier χ)) 2 volume := by
  have hχ := weightedMem s χ
  have hb : 0 ≤ B s := by unfold B; positivity
  have hr : rho ξ ≤ Real.sqrt 2 := by
    apply Real.sqrt_le_sqrt
    nlinarith [norm_nonneg ξ]
  have h : ∀ᵐ y ∂volume, ‖sobolevWeight s (fourier g) y‖ ≤
      B s * ‖(sobolevWeight s (fourier χ) ∘ (fun y => y - ξ)) y‖ := by
    filter_upwards with y
    have hw := C01_02.weight_add s (y - ξ) ξ
    rw [sub_add_cancel] at hw
    have hp (z : E n) : 0 ≤ rho z := Real.sqrt_nonneg _
    simp only [Function.comp_apply, sobolevWeight, he, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg (hp _) _)]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply hw.trans
    unfold B
    rw [mul_right_comm _ (Real.sqrt 2 ^ |s|)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hp _) hr (abs_nonneg _))
      (mul_nonneg (by positivity) (Real.rpow_nonneg (hp _) _))
  have hle := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (weightedMem s g).aestronglyMeasurable h 2
  rw [eLpNorm_comp_measurePreserving hχ.aestronglyMeasurable (measurePreserving_sub_right volume ξ)] at hle
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hχ.eLpNorm_ne_top) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb] at ht
  exact ht

private lemma cutoff (K : Set (E n)) (hK : IsCompact K) :
    ∃ χ : E n → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ ∀ x ∈ K, χ x = 1 := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball 0).mp hK.isBounded
  let b : ContDiffBump (0 : E n) := ⟨|r|+1, |r|+2, by positivity, by linarith⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, fun x hx => b.one_of_mem_closedBall ?_⟩
  change dist x 0 ≤ |r|+1
  linarith [Metric.mem_ball.mp (hr hx), le_abs_self r]

theorem lowFrequencyControl : Expected.lowFrequencyControl := by
  intro n s K hK
  obtain ⟨χ, hχ, hc, h1⟩ := cutoff K hK
  let a : E n → ℂ := fun x => χ x
  have ha : ContDiff ℝ ∞ a := Complex.ofRealCLM.contDiff.comp hχ
  have hac : HasCompactSupport a := hc.comp_left Complex.ofReal_zero
  let A := hac.toSchwartzMap ha
  let M := ‖((2 * (Real.pi : ℂ)) ^ n)⁻¹‖ *
    (B (-s) * lpNorm (sobolevWeight (-s) (fourier A)) 2 volume)
  let d := (2 * Real.pi) ^ (-(n : ℝ) / 2)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨(|M|+1) / d, by positivity, ?_⟩
  intro f hf hs ξ hξ
  have hfc : HasCompactSupport f := hK.of_isClosed_subset (isClosed_tsupport _) hs
  let F := hfc.toSchwartzMap hf
  let p : E n → ℂ := fun x => Complex.exp (Complex.I * ↑(dot x ξ))
  have hp : ContDiff ℝ ∞ p := by
    have hi : ContDiff ℝ ∞ (fun x : E n => dot x ξ) := contDiff_id.inner ℝ contDiff_const
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hi)).cexp
  have hgc : HasCompactSupport (a * p) := hac.mul_right
  let G := hgc.toSchwartzMap (ha.mul hp)
  have eval : fourier f ξ = l2Pairing F G := by
    apply integral_congr_ae
    filter_upwards with x
    change _ = inner ℂ (↑(χ x) * Complex.exp (Complex.I * ↑(dot x ξ))) (f x)
    rw [RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      map_mul, Complex.conj_I, Complex.conj_ofReal]
    by_cases hx : f x = 0
    · simp [hx]
    rw [h1 x (hs (subset_tsupport f hx)), Complex.ofReal_one]
    ring
  have shift (y : E n) : fourier G y = fourier A (y - ξ) := by
    apply integral_congr_ae
    filter_upwards with x
    change Complex.exp _ * (a x * Complex.exp (Complex.I * ↑(dot x ξ))) =
      Complex.exp (-Complex.I * ↑(dot x (y - ξ))) * a x
    rw [mul_comm (a x), ← mul_assoc, ← Complex.exp_add]
    unfold dot
    rw [inner_sub_right, Complex.ofReal_sub]
    ring_nf
  rw [eval]
  apply (dualBound s F G).trans
  let L := lpNorm (sobolevWeight s (fourier F)) 2 volume
  have hl : 0 ≤ L := lpNorm_nonneg
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (shiftBound (-s) A G ξ hξ shift) hl) (norm_nonneg _)) ?_
  rw [← mul_assoc]
  change M * L ≤ (|M|+1) / d * (d * L)
  rw [← mul_assoc, div_mul_cancel₀ _ hd.ne']
  exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self M]) hl

end JointExpansions.AN16
