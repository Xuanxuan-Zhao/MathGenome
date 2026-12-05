import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Oscillatory.NonzeroCurvatureDecay
import MathGenome.Internal.HarmonicAnalysis01.AN06.Oscillation.DefiniteHessian
import Mathlib.Analysis.Calculus.MeanValue
import Batteries.Tactic.OpenPrivate

/-! The local decay estimate used for hypersurfaces of nonzero Gaussian curvature. -/

open MeasureTheory Set InnerProductSpace
open scoped ContDiff

namespace FourierAN06.Oscillatory

open AN06.Fourier AN06.Oscillation

variable {d : ℕ} {U : Set (Euclidean d)} {φ : Euclidean d → ℝ}

private theorem gradientWithin_contDiffOn_one (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U) :
    ContDiffOn ℝ 1 (gradientWithin φ U) U :=
  (toDual ℝ (Euclidean d)).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
    (hφ.fderivWithin hU.uniqueDiffOn (by simp))

/-- The derivative of the gradient represents the shared bilinear Hessian under the
Euclidean inner product. -/
theorem hessian_eq_inner_fderivWithin_gradient (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    {x : Euclidean d} (hx : x ∈ U) (w z : Euclidean d) :
    hessian U φ x w z = inner ℝ (fderivWithin ℝ (gradientWithin φ U) U x w) z := by
  let T := (toDual ℝ (Euclidean d)).toContinuousLinearEquiv.toContinuousLinearMap
  have hG := ((gradientWithin_contDiffOn_one hU hφ).differentiableOn (by simp) x hx).hasFDerivWithinAt
  have hD := T.hasFDerivAt.comp_hasFDerivWithinAt x hG
  change HasFDerivWithinAt ((toDual ℝ (Euclidean d)) ∘ gradientWithin φ U)
    (T.comp (fderivWithin ℝ (gradientWithin φ U) U x)) U x at hD
  rw [toDual_comp_gradientWithin] at hD
  change fderivWithin ℝ (fderivWithin ℝ φ U) U x w z = _
  rw [hD.fderivWithin (hU.uniqueDiffOn x hx)]
  rfl

/-- An invertible Hessian yields a uniform gradient separation bound on a smaller ball. -/
theorem localGradientSeparation : Specs.FourierAN06.Oscillatory.localGradientSeparationType := by
  intro d U φ x₀ hU hφ hx₀ hbij
  let G := gradientWithin φ U
  let H := fderivWithin ℝ G U
  have hG : ContDiffOn ℝ 1 G U := gradientWithin_contDiffOn_one hU hφ
  have hH : ContinuousOn H U :=
    (hG.fderivWithin (m := 0) hU.uniqueDiffOn (by norm_num)).continuousOn
  let e := ContinuousLinearEquiv.ofBijective (H x₀)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  let K := ‖e.symm.toContinuousLinearMap‖ + 1
  have hK : 0 < K := by dsimp [K]; positivity
  let m := K⁻¹
  have hm : 0 < m := inv_pos.mpr hK
  have hlower (z : Euclidean d) : m * ‖z‖ ≤ ‖H x₀ z‖ := by
    dsimp only [m]
    rw [inv_mul_eq_div, div_le_iff₀ hK]
    calc
      ‖z‖ = ‖e.symm.toContinuousLinearMap (H x₀ z)‖ := by simp [e]
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖H x₀ z‖ := e.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖H x₀ z‖ * K := by rw [mul_comm]; gcongr; exact le_add_of_nonneg_right zero_le_one
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  obtain ⟨r₁, hr₁, hclose⟩ :=
    Metric.continuousWithinAt_iff.mp (hH x₀ hx₀) (m / 2) (half_pos hm)
  let r := min r₀ r₁
  have hball : Metric.ball x₀ r ⊆ U := (Metric.ball_subset_ball (min_le_left _ _)).trans hball₀
  have hnear (x : Euclidean d) (hx : x ∈ Metric.ball x₀ r) : ‖H x - H x₀‖ ≤ m / 2 := by
    rw [← dist_eq_norm]
    exact (hclose (hball hx) ((Metric.mem_ball.mp hx).trans_le (min_le_right _ _))).le
  have hderiv (x : Euclidean d) (hx : x ∈ Metric.ball x₀ r) :
      HasFDerivWithinAt G (H x) (Metric.ball x₀ r) x :=
    ((hG.differentiableOn (by simp) x (hball hx)).hasFDerivWithinAt).mono hball
  have hgrad (x : Euclidean d) (hx : x ∈ Metric.ball x₀ r) :
      gradientWithin φ (Metric.ball x₀ r) x = G x := by
    simp only [G, gradientWithin, fderivWithin_of_isOpen Metric.isOpen_ball hx,
      fderivWithin_of_isOpen hU (hball hx)]
  refine ⟨r, m / 2, lt_min hr₀ hr₁, half_pos hm, hball, fun x hx y hy => ?_⟩
  rw [hgrad x hx, hgrad y hy]
  -- The convex mean value inequality integrates the derivative error along [y, x].
  have herr := (convex_ball x₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (φ := H x₀) hderiv hnear hy hx
  have htriangle : ‖H x₀ (x - y)‖ ≤ ‖G x - G y‖ + ‖G x - G y - H x₀ (x - y)‖ := by
    simpa only [norm_sub_rev (H x₀ (x - y)) (G x - G y)] using
      (norm_le_insert' (H x₀ (x - y)) (G x - G y))
  linarith [hlower (x - y)]


open private
  exists_gradientCutoff continuousOn_translatedGradient oscillatoryIntegral_norm_le
  integrableOn_oscExp_mul oscillatoryIntegral_sub dyadic_scale norm_le_of_dyadic_steps
  shell_power inner_cutoff_norm_le rpow_decay_scale
  from MathGenome.Internal.HarmonicAnalysis01.AN06.Oscillation.DefiniteHessian

open private oscExp from MathGenome.Internal.HarmonicAnalysis01.AN06.Oscillation.GradientShells

/-- Diameter bounds the volume of any subset on which the translated gradient is small. -/
private theorem gradientSublevelVolume (d : ℕ) :
    ∃ V : ℝ, 0 ≤ V ∧
      ∀ {U : Set (Euclidean d)} {φ : Euclidean d → ℝ} {c : ℝ}, 0 < c →
        (∀ x ∈ U, ∀ y ∈ U, c * ‖x - y‖ ≤
          ‖gradientWithin φ U x - gradientWithin φ U y‖) →
        ∀ (v : Euclidean d) (r : ℝ), 0 < r → ∀ {S : Set (Euclidean d)},
          (∀ x ∈ S, x ∈ U ∧ ‖translatedGradient U φ v x‖ ≤ r) →
          (volume : Measure (Euclidean d)).real S ≤ V * (r / c) ^ d := by
  let B := (volume : Measure (Euclidean d)) (Metric.closedBall 0 2)
  have hBfin : B ≠ ⊤ := measure_closedBall_lt_top.ne
  refine ⟨B.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro U φ c hc hsep v r hr S hS
  rcases S.eq_empty_or_nonempty with h | ⟨y, hy⟩
  · rw [h, measureReal_empty]
    positivity
  have hrad := div_pos hr hc
  have hsubset : S ⊆ Metric.closedBall y (r / c * 2) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm, mul_comm (r / c) 2, ← mul_div_assoc,
      le_div_iff₀ hc, mul_comm ‖x - y‖ c]
    have hdiff : translatedGradient U φ v x - translatedGradient U φ v y =
        gradientWithin φ U x - gradientWithin φ U y := by
      exact add_sub_add_right_eq_sub _ _ _
    calc
      c * ‖x - y‖ ≤ ‖translatedGradient U φ v x - translatedGradient U φ v y‖ := by
        rw [hdiff]
        exact hsep x (hS x hx).1 y (hS y hy).1
      _ ≤ ‖translatedGradient U φ v x‖ + ‖translatedGradient U φ v y‖ := norm_sub_le _ _
      _ ≤ 2 * r := by linarith [(hS x hx).2, (hS y hy).2]
  have hscale : volume (Metric.closedBall y (r / c * 2)) =
      ENNReal.ofReal ((r / c) ^ d) * B := by
    simpa [B, Euclidean] using
      Measure.addHaar_closedBall_mul_of_pos (volume : Measure (Euclidean d)) y hrad 2
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  calc
    volume S ≤ volume (Metric.closedBall y (r / c * 2)) := measure_mono hsubset
    _ = ENNReal.ofReal (B.toReal * (r / c) ^ d) := by
      rw [hscale, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hBfin, mul_comm]

private theorem shellDecay {a : Euclidean d → ℂ} {c M : ℝ}
    (hd : 0 < d) (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hc : 0 < c) (hsep : ∀ x ∈ U, ∀ y ∈ U,
      c * ‖x - y‖ ≤ ‖gradientWithin φ U x - gradientWithin φ U y‖)
    (ha : SmoothCompactAmplitude U a) (hM : 0 ≤ M) (haM : ∀ x ∈ tsupport a, ‖a x‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (lam : ℝ) (v : Euclidean d), 1 ≤ |lam| →
      ‖oscillatoryIntegral U φ a lam v‖ ≤ C * |lam| ^ (-(d : ℝ) / 2) := by
  obtain ⟨ψ, hψ, hψbd⟩ := exists_gradientCutoff d
  obtain ⟨V, hV, hvol⟩ := gradientSublevelVolume d
  obtain ⟨Csh, hCsh, hshell⟩ := gradientShellEstimate hU hφ ha hψ d hd
  obtain ⟨Cout, hCout, houter⟩ := gradientOuterEstimate hU hφ ha hψ d hd
  let B (k : ℝ) := V * (k / c) ^ d
  have hB (k : ℝ) (hk : 0 ≤ k) : 0 ≤ B k := by dsimp [B]; positivity
  let A := Csh * B 4
  have hA : 0 ≤ A := mul_nonneg hCsh (hB 4 (by norm_num))
  refine ⟨Cout + M * B 2 + 2 * A, by have := hB 2 (by norm_num); positivity, ?_⟩
  intro lam v hlam
  have ht : 0 < |lam| := zero_lt_one.trans_le hlam
  let δ : ℝ := |lam| ^ (-(1 : ℝ) / 2)
  have hδ : 0 < δ := Real.rpow_pos_of_pos ht _
  have hδ₁ : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlam (by norm_num)
  have hinv : |lam|⁻¹ = δ ^ 2 := by
    rw [← Real.rpow_natCast]
    dsimp only [δ]
    rw [← Real.rpow_mul ht.le, show -(1 : ℝ) / 2 * (↑(2 : ℕ) : ℝ) = -1 by norm_num,
      Real.rpow_neg_one]
  obtain ⟨J, hJlo, hJhi⟩ := dyadic_scale hδ hδ₁
  let β := translatedGradient U φ v
  have hvolume (k r : ℝ) (hk : 0 < k) (hr : 0 < r) {S : Set (Euclidean d)}
      (hS : ∀ x ∈ S, x ∈ U ∧ ‖β x‖ ≤ k * r) : volume.real S ≤ B k * r ^ d := by
    have h := hvol hc hsep v (k * r) (mul_pos hk hr) hS
    rwa [show k * r / c = (k / c) * r by ring, mul_pow, ← mul_assoc] at h
  let b (r : ℝ) (x : Euclidean d) := a x * (ψ (r⁻¹ • β x) : ℂ)
  let R (j : ℕ) : ℝ := 2 ^ j * δ
  let F (j : ℕ) := oscillatoryIntegral U φ (b (R j)) lam v
  have hzero {x : Euclidean d} (hx : x ∉ tsupport a) : a x = 0 :=
    image_eq_zero_of_notMem_tsupport hx
  have hmain := integrableOn_oscExp_mul ha.2.1 ha.2.2 ha.1.continuousOn
    (fun _ hx => hzero hx) hφ.continuousOn lam v
  have hb (r : ℝ) : IntegrableOn (fun x => oscExp (translatedPhase φ v) lam x * b r x) U volume := by
    have hbcont : ContinuousOn (b r) U :=
      ha.1.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn
        (hψ.1.continuous.comp_continuousOn ((continuousOn_translatedGradient hU hφ v).const_smul r⁻¹)))
    exact integrableOn_oscExp_mul ha.2.1 ha.2.2 hbcont
      (fun x hx => by simp [b, hzero hx]) hφ.continuousOn lam v
  have hstart : ‖F 0‖ ≤ M * (B 2 * δ ^ d) := by
    dsimp only [F, R]
    rw [pow_zero, one_mul]
    exact (inner_cutoff_norm_le hU ha hψ hψbd haM v lam δ hδ).trans
      (mul_le_mul_of_nonneg_left
        (hvolume 2 δ (by norm_num) hδ (fun x hx => ⟨ha.2.2 hx.1, hx.2⟩)) hM)
  have hstep (j : ℕ) (hj : j < J) :
      ‖F (j + 1) - F j‖ ≤ (A * δ ^ d) * (1 / 2 : ℝ) ^ j := by
    have hr : 0 < R j := by dsimp [R]; positivity
    have hr₁ : R j ≤ 1 := by
      apply le_trans _ hJhi
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj.le) hδ.le
    have hnext : R (j + 1) = 2 * R j := by dsimp [R]; rw [pow_succ]; ring
    have hdiff : (fun x => b (R (j + 1)) x - b (R j) x) =
        fun x => a x * ((ψ ((2 * R j)⁻¹ • β x) - ψ ((R j)⁻¹ • β x) : ℝ) : ℂ) := by
      funext x
      simp [b, hnext, mul_sub]
    dsimp only [F]
    rw [← oscillatoryIntegral_sub (hb (R (j + 1))) (hb (R j)), hdiff]
    refine (hshell v (R j) lam hr hr₁ (abs_pos.mp ht)).trans ?_
    calc
      _ ≤ Csh * |lam|⁻¹ ^ d * (R j)⁻¹ ^ (2 * d) * (B 4 * (R j) ^ d) :=
        mul_le_mul_of_nonneg_left
          (hvolume 4 (R j) (by norm_num) hr (fun x hx => ⟨ha.2.2 hx.1, hx.2.2⟩)) (by positivity)
      _ = A * ((δ ^ 2) ^ d * (R j)⁻¹ ^ (2 * d) * (R j) ^ d) := by rw [hinv]; dsimp [A]; ring
      _ ≤ A * (δ ^ d * (1 / 2 : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_left (shell_power d j hd hδ) hA
      _ = _ := (mul_assoc _ _ _).symm
  let I := oscillatoryIntegral U φ a lam v
  have hend : ‖I - F J‖ ≤ Cout * δ ^ d := by
    have hdiff : (fun x => a x - b (R J) x) =
        fun x => a x * ((1 - ψ ((R J)⁻¹ • β x) : ℝ) : ℂ) := by
      funext x
      simp [b, mul_sub]
    dsimp only [I, F]
    rw [← oscillatoryIntegral_sub hmain (hb (R J)), hdiff]
    refine (houter v (R J) lam hJlo hJhi (abs_pos.mp ht)).trans ?_
    rw [hinv]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sq_nonneg _) (by nlinarith [mul_le_mul_of_nonneg_left hδ₁ hδ.le]) d) hCout
  have hsum := norm_le_of_dyadic_steps F J (by positivity : 0 ≤ A * δ ^ d) hstep
  rw [← rpow_decay_scale ht d]
  calc
    ‖I‖ = ‖(I - F J) + F J‖ := by rw [sub_add_cancel]
    _ ≤ ‖I - F J‖ + ‖F J‖ := norm_add_le _ _
    _ ≤ Cout * δ ^ d + (M * (B 2 * δ ^ d) + 2 * (A * δ ^ d)) :=
      add_le_add hend (hsum.trans (add_le_add_left hstart _))
    _ = _ := by ring

/-- Gradient separation implies decay of order `d/2`, uniformly under linear perturbations. -/
theorem separatedGradientDecay : Specs.FourierAN06.Oscillatory.separatedGradientDecayType := by
  intro d U φ a c hd hU _ hφ hc hsep ha
  obtain ⟨M₀, hM₀⟩ := ha.2.1.exists_bound_of_continuousOn (ha.1.continuousOn.mono ha.2.2)
  let M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have haM (x : Euclidean d) (hx : x ∈ tsupport a) : ‖a x‖ ≤ M :=
    (hM₀ x hx).trans (le_max_left _ _)
  obtain ⟨C₁, hC₁, hlarge⟩ := shellDecay hd hU hφ hc hsep ha hM haM
  let C₀ := M * (volume : Measure (Euclidean d)).real (tsupport a)
  have hC₀ : 0 ≤ C₀ := mul_nonneg hM measureReal_nonneg
  let C := 1 + C₀ + C₁
  have hC : 0 < C := by dsimp [C]; positivity
  let p : ℝ := -(d : ℝ) / 2
  have hp : p ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) (by norm_num)
  have htwo : 0 < (2 : ℝ) ^ p := by positivity
  refine ⟨C / (2 : ℝ) ^ p, div_pos hC htwo, fun lam v => ?_⟩
  let t := max 1 |lam|
  have ht : 0 < t := zero_lt_one.trans_le (le_max_left _ _)
  have htbase : 1 + |lam| ≤ 2 * t := by
    have ht₁ : 1 ≤ t := le_max_left _ _
    have ht₂ : |lam| ≤ t := le_max_right _ _
    linarith
  have hrate := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + |lam|) htbase hp
  rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) ht.le] at hrate
  calc
    ‖oscillatoryIntegral U φ a lam v‖ ≤ C * t ^ p := by
      by_cases hlam : 1 ≤ |lam|
      · rw [show t = |lam| from max_eq_right hlam]
        exact (hlarge lam v hlam).trans
          (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity))
      · rw [show t = 1 from max_eq_left (le_of_not_ge hlam), Real.one_rpow, mul_one]
        exact (oscillatoryIntegral_norm_le hU ha.2.2 ha.2.1.measure_lt_top
          (fun x hx => image_eq_zero_of_notMem_tsupport hx.2) haM).trans
          (by change C₀ ≤ C; dsimp [C]; linarith)
    _ = (C / (2 : ℝ) ^ p) * ((2 : ℝ) ^ p * t ^ p) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hrate (div_nonneg hC.le htwo.le)

end FourierAN06.Oscillatory
