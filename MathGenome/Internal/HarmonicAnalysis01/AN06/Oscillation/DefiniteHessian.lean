import MathGenome.Internal.HarmonicAnalysis01.AN06.Oscillation.GradientShells
import MathGenome.Internal.HarmonicAnalysis01.AN06.Oscillation.GradientSublevel
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Oscillation.DefiniteHessian
import Batteries.Tactic.OpenPrivate

/-! Uniform oscillatory decay for a definite Hessian. -/

open MeasureTheory Set
open scoped ContDiff

namespace AN06.Oscillation

open AN06.Fourier

open private oscExp norm_scale_inv from MathGenome.Internal.HarmonicAnalysis01.AN06.Oscillation.GradientShells

noncomputable section

variable {d : ℕ} {U : Set (Euclidean d)} {φ : Euclidean d → ℝ}

private theorem exists_gradientCutoff (d : ℕ) :
    ∃ ψ : Euclidean d → ℝ, Specs.AN06.Oscillation.IsGradientCutoff ψ ∧
      ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1 := by
  let b : ContDiffBump (0 : Euclidean d) := ⟨1, 2, by norm_num, by norm_num⟩
  exact ⟨b, ⟨b.contDiff,
    fun x hx => b.one_of_mem_closedBall (by simpa [b, Metric.mem_closedBall, dist_zero_right]),
    fun x hx => b.zero_of_le_dist (by simpa [b, dist_zero_right])⟩,
    fun x => ⟨b.nonneg, b.le_one⟩⟩

private theorem continuousOn_translatedGradient (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    (v : Euclidean d) : ContinuousOn (translatedGradient U φ v) U := by
  have hD : ContDiffOn ℝ 0 (fderivWithin ℝ φ U) U :=
    hφ.fderivWithin hU.uniqueDiffOn (by simp)
  change ContinuousOn (fun x => (InnerProductSpace.toDual ℝ (Euclidean d)).symm
    (fderivWithin ℝ φ U x) + v) U
  exact ((InnerProductSpace.toDual ℝ (Euclidean d)).symm.continuous.comp_continuousOn
    hD.continuousOn).add continuousOn_const

private theorem norm_oscExp (lam : ℝ) (P : Euclidean d → ℝ) (x : Euclidean d) :
    ‖oscExp P lam x‖ = 1 := by
  simp [oscExp, Complex.norm_exp]

private theorem continuousOn_oscExp (hφ : ContinuousOn φ U) (lam : ℝ) (v : Euclidean d) :
    ContinuousOn (oscExp (translatedPhase φ v) lam) U := by
  have hlin : Continuous (fun x : Euclidean d => dot v x) :=
    (InnerProductSpace.toDual ℝ (Euclidean d) v).continuous
  have hP : ContinuousOn (translatedPhase φ v) U := hφ.add hlin.continuousOn
  exact Complex.continuous_exp.comp_continuousOn
    ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hP)).mul continuousOn_const)

private theorem oscillatoryIntegral_norm_le {b : Euclidean d → ℂ} {S : Set (Euclidean d)}
    {M lam : ℝ} {v : Euclidean d} (hU : IsOpen U) (hSU : S ⊆ U)
    (hS : (volume : Measure (Euclidean d)) S < ⊤)
    (hzero : ∀ x ∈ U \ S, b x = 0)
    (hbound : ∀ x ∈ S, ‖b x‖ ≤ M) :
    ‖oscillatoryIntegral U φ b lam v‖ ≤ M * (volume : Measure (Euclidean d)).real S := by
  change ‖∫ x in U, oscExp (translatedPhase φ v) lam x * b x ∂volume‖ ≤ _
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hSU
    (fun x hx => by rw [hzero x hx, mul_zero])]
  apply norm_setIntegral_le_of_norm_le_const_ae' hS
  filter_upwards with x hx
  simpa only [norm_mul, norm_oscExp, one_mul] using hbound x hx

private theorem integrableOn_oscExp_mul {a b : Euclidean d → ℂ}
    (ha : HasCompactSupport a) (hsub : tsupport a ⊆ U)
    (hb : ContinuousOn b U) (hzero : ∀ x ∉ tsupport a, b x = 0)
    (hφ : ContinuousOn φ U) (lam : ℝ) (v : Euclidean d) :
    IntegrableOn (fun x => oscExp (translatedPhase φ v) lam x * b x) U volume := by
  have hcompact := ((continuousOn_oscExp hφ lam v).mul hb).mono hsub
  have hsupport : Function.support (fun x => oscExp (translatedPhase φ v) lam x * b x) ⊆
      tsupport a := by
    intro x hx
    by_contra hn
    exact hx (show oscExp (translatedPhase φ v) lam x * b x = 0 by rw [hzero x hn, mul_zero])
  exact ((integrableOn_iff_integrable_of_support_subset hsupport).mp
    (hcompact.integrableOn_compact ha)).integrableOn

private theorem oscillatoryIntegral_sub {b g : Euclidean d → ℂ}
    {lam : ℝ} {v : Euclidean d}
    (hb : IntegrableOn (fun x => oscExp (translatedPhase φ v) lam x * b x) U volume)
    (hg : IntegrableOn (fun x => oscExp (translatedPhase φ v) lam x * g x) U volume) :
    oscillatoryIntegral U φ (fun x => b x - g x) lam v =
      oscillatoryIntegral U φ b lam v - oscillatoryIntegral U φ g lam v := by
  change (∫ x in U, oscExp (translatedPhase φ v) lam x * (b x - g x) ∂volume) = _
  simp_rw [mul_sub]
  exact integral_sub hb hg

private theorem dyadic_scale {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ J : ℕ, 1 / 2 ≤ 2 ^ J * δ ∧ 2 ^ J * δ ≤ 1 := by
  obtain ⟨J, hlo, hhi⟩ :=
    exists_nat_pow_near ((one_le_inv₀ hδ).mpr hδ₁) (by norm_num : (1 : ℝ) < 2)
  refine ⟨J, ?_, ?_⟩
  · rw [pow_succ] at hhi
    have hh := (mul_lt_mul_of_pos_right hhi hδ)
    rw [inv_mul_cancel₀ hδ.ne'] at hh
    linarith
  · have hh := mul_le_mul_of_nonneg_right hlo hδ.le
    rwa [inv_mul_cancel₀ hδ.ne'] at hh

/-- A geometric bound on a sequence with summably small successive differences. -/
private theorem norm_le_of_dyadic_steps (F : ℕ → ℂ) (J : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hstep : ∀ j < J, ‖F (j + 1) - F j‖ ≤ A * (1 / 2 : ℝ) ^ j) :
    ‖F J‖ ≤ ‖F 0‖ + 2 * A := by
  have hpartial (n : ℕ) (hn : n ≤ J) :
      ‖F n‖ ≤ ‖F 0‖ + 2 * A * (1 - (1 / 2 : ℝ) ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := hstep n (by omega)
      have hi := ih (by omega)
      calc
        ‖F (n + 1)‖ = ‖(F (n + 1) - F n) + F n‖ := by rw [sub_add_cancel]
        _ ≤ ‖F (n + 1) - F n‖ + ‖F n‖ := norm_add_le _ _
        _ ≤ A * (1 / 2 : ℝ) ^ n + (‖F 0‖ + 2 * A * (1 - (1 / 2 : ℝ) ^ n)) :=
          add_le_add hs hi
        _ = _ := by rw [pow_succ]; ring
  refine (hpartial J le_rfl).trans ?_
  have hnonneg : 0 ≤ 2 * A * (1 / 2 : ℝ) ^ J := by positivity
  linarith

private theorem shell_power (d j : ℕ) (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) :
    (δ ^ 2) ^ d * ((2 : ℝ) ^ j * δ)⁻¹ ^ (2 * d) * ((2 : ℝ) ^ j * δ) ^ d ≤
      δ ^ d * (1 / 2 : ℝ) ^ j := by
  let x : ℝ := 2 ^ j
  have hx : 0 < x := by dsimp [x]; positivity
  have hxi : 0 ≤ x⁻¹ := inv_nonneg.mpr hx.le
  have hx₁ : 1 ≤ x := by dsimp [x]; exact one_le_pow₀ (by norm_num)
  have hp : x⁻¹ ^ d ≤ x⁻¹ := by
    simpa only [pow_one] using
      pow_le_pow_of_le_one hxi ((inv_le_one₀ hx).2 hx₁) (show 1 ≤ d from hd)
  change (δ ^ 2) ^ d * (x * δ)⁻¹ ^ (2 * d) * (x * δ) ^ d ≤ δ ^ d * (1 / 2 : ℝ) ^ j
  have he : (δ ^ 2) ^ d * (x * δ)⁻¹ ^ (2 * d) * (x * δ) ^ d = δ ^ d * x⁻¹ ^ d := by
    rw [pow_mul ((x * δ)⁻¹) 2 d, ← mul_pow, ← mul_pow,
      ← mul_pow δ x⁻¹]
    congr 1
    field_simp
  rw [he]
  have hxinv : x⁻¹ = (1 / 2 : ℝ) ^ j := by dsimp [x]; rw [← inv_pow, one_div]
  exact mul_le_mul_of_nonneg_left (hp.trans_eq hxinv) (by positivity)

private theorem inner_cutoff_norm_le {a : Euclidean d → ℂ} {ψ : Euclidean d → ℝ} {M : ℝ}
    (hU : IsOpen U) (ha : SmoothCompactAmplitude U a)
    (hψ : Specs.AN06.Oscillation.IsGradientCutoff ψ)
    (hψbd : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1) (haM : ∀ x ∈ tsupport a, ‖a x‖ ≤ M)
    (v : Euclidean d) (lam r : ℝ) (hr : 0 < r) :
    let β := translatedGradient U φ v
    ‖oscillatoryIntegral U φ (fun x => a x * (ψ (r⁻¹ • β x) : ℂ)) lam v‖ ≤
      M * (volume : Measure (Euclidean d)).real (tsupport a ∩ {x | ‖β x‖ ≤ 2 * r}) := by
  let β := translatedGradient U φ v
  let S := tsupport a ∩ {x | ‖β x‖ ≤ 2 * r}
  have hS : (volume : Measure (Euclidean d)) S < ⊤ :=
    (measure_mono inter_subset_left).trans_lt ha.2.1.measure_lt_top
  refine oscillatoryIntegral_norm_le hU (inter_subset_left.trans ha.2.2) hS ?_ ?_
  · intro x hx
    by_cases hk : x ∈ tsupport a
    · have hn : 2 * r ≤ ‖β x‖ := (lt_of_not_ge (fun h => hx.2 ⟨hk, h⟩)).le
      have hscaled : 2 ≤ ‖r⁻¹ • β x‖ := by
        rw [norm_scale_inv r hr, le_div_iff₀ hr]
        exact hn
      change a x * (ψ (r⁻¹ • β x) : ℂ) = 0
      rw [hψ.2.2 _ hscaled, Complex.ofReal_zero, mul_zero]
    · simp [image_eq_zero_of_notMem_tsupport hk]
  · intro x hx
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hψbd _).1]
    exact (mul_le_mul_of_nonneg_left (hψbd _).2 (norm_nonneg _)).trans
      (by simpa only [mul_one] using haM x hx.1)

private theorem rpow_decay_scale {t : ℝ} (ht : 0 < t) (d : ℕ) :
    (t ^ (-(1 : ℝ) / 2)) ^ d = t ^ (-(d : ℝ) / 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  congr 1
  ring

private theorem large_frequency_decay {a : Euclidean d → ℂ} {c M : ℝ}
    (hd : 0 < d) (hU : IsOpen U) (hconv : Convex ℝ U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hdef : HasDefiniteHessian U φ c) (ha : SmoothCompactAmplitude U a)
    (hM : 0 ≤ M) (haM : ∀ x ∈ tsupport a, ‖a x‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (lam : ℝ) (v : Euclidean d), 1 ≤ |lam| →
      ‖oscillatoryIntegral U φ a lam v‖ ≤ C * |lam| ^ (-(d : ℝ) / 2) := by
  obtain ⟨ψ, hψ, hψbd⟩ := exists_gradientCutoff d
  obtain ⟨V, hV, hvol⟩ := translatedGradient_sublevel_volume d hd
  -- With d integrations by parts the volume factor leaves a power r⁻ᵈ.
  obtain ⟨Csh, hCsh, hshell⟩ := gradientShellEstimate hU hφ ha hψ d hd
  obtain ⟨Cout, hCout, houter⟩ := gradientOuterEstimate hU hφ ha hψ d hd
  have hc := hdef.1
  let B : ℝ → ℝ := fun k => V * (k / c) ^ d
  let A := Csh * B 4
  have hB {k : ℝ} (hk : 0 ≤ k) : 0 ≤ B k :=
    mul_nonneg hV.le (pow_nonneg (div_nonneg hk hdef.1.le) _)
  have hA : 0 ≤ A := mul_nonneg hCsh (hB (by norm_num))
  have hBvol (v : Euclidean d) (k r : ℝ) (hk : 0 < k) (hr : 0 < r)
      {S : Set (Euclidean d)} (hS : S ⊆ {x | x ∈ U ∧ ‖translatedGradient U φ v x‖ ≤ k * r}) :
      (volume : Measure (Euclidean d)).real S ≤ B k * r ^ d := by
    have hfactor : V * (k * r / c) ^ d = B k * r ^ d := by
      rw [show k * r / c = (k / c) * r by ring, mul_pow, mul_assoc]
    rw [← hfactor]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((measure_mono hS).trans (hvol hU hconv hφ hdef v (mul_pos hk hr)))
  refine ⟨M * B 2 + 2 * A + Cout, by have := hB (k := 2) (by norm_num); positivity, ?_⟩
  intro lam v hlam
  have ht : 0 < |lam| := zero_lt_one.trans_le hlam
  have hlam0 : lam ≠ 0 := abs_pos.mp ht
  let δ : ℝ := |lam| ^ (-(1 : ℝ) / 2)
  have hδ : 0 < δ := Real.rpow_pos_of_pos ht _
  have hδ₁ : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlam (by norm_num)
  have hδsq : |lam|⁻¹ = δ ^ 2 := by
    rw [← Real.rpow_natCast]
    change |lam|⁻¹ = (|lam| ^ (-(1 : ℝ) / 2)) ^ (2 : ℝ)
    rw [← Real.rpow_mul ht.le, show -(1 : ℝ) / 2 * 2 = -1 by norm_num, Real.rpow_neg_one]
  obtain ⟨J, hJlo, hJhi⟩ := dyadic_scale hδ hδ₁
  let β := translatedGradient U φ v
  let b : ℝ → Euclidean d → ℂ := fun r x => a x * (ψ (r⁻¹ • β x) : ℂ)
  let R : ℕ → ℝ := fun j => (2 : ℝ) ^ j * δ
  -- Successive differences of these truncated integrals are the shell integrals.
  let F : ℕ → ℂ := fun j => oscillatoryIntegral U φ (b (R j)) lam v
  have haInt : IntegrableOn (fun x => oscExp (translatedPhase φ v) lam x * a x) U volume :=
    integrableOn_oscExp_mul ha.2.1 ha.2.2 ha.1.continuousOn
      (fun _ hx => image_eq_zero_of_notMem_tsupport hx) hφ.continuousOn lam v
  have hbInt (r : ℝ) :
      IntegrableOn (fun x => oscExp (translatedPhase φ v) lam x * b r x) U volume := by
    have hβ := continuousOn_translatedGradient hU hφ v
    have hw := hψ.1.continuous.comp_continuousOn (hβ.const_smul r⁻¹)
    exact integrableOn_oscExp_mul ha.2.1 ha.2.2
      (ha.1.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn hw))
      (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]) hφ.continuousOn lam v
  have hstart : ‖F 0‖ ≤ M * B 2 * δ ^ d := by
    change ‖oscillatoryIntegral U φ (b (2 ^ (0 : ℕ) * δ)) lam v‖ ≤ _
    rw [pow_zero, one_mul, mul_assoc]
    refine (inner_cutoff_norm_le hU ha hψ hψbd haM v lam δ hδ).trans
      (mul_le_mul_of_nonneg_left (hBvol v 2 δ (by norm_num) hδ ?_) hM)
    exact fun x hx => ⟨ha.2.2 hx.1, hx.2⟩
  have hstep (j : ℕ) (hj : j < J) :
      ‖F (j + 1) - F j‖ ≤ (A * δ ^ d) * (1 / 2 : ℝ) ^ j := by
    let r := R j
    have hr : 0 < r := by dsimp [r, R]; positivity
    have hr₁ : r ≤ 1 := by
      refine le_trans ?_ hJhi
      dsimp [r, R]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hj.le) hδ.le
    have hR : R (j + 1) = 2 * r := by dsimp [R, r]; rw [pow_succ]; ring
    have hb : (fun x => b (R (j + 1)) x - b r x) =
        fun x => a x * ((ψ ((2 * r)⁻¹ • β x) - ψ (r⁻¹ • β x) : ℝ) : ℂ) := by
      funext x
      simp [b, hR, Complex.ofReal_sub, mul_sub]
    change ‖oscillatoryIntegral U φ (b (R (j + 1))) lam v -
      oscillatoryIntegral U φ (b r) lam v‖ ≤ _
    rw [← oscillatoryIntegral_sub (hbInt (R (j + 1))) (hbInt r), hb]
    refine (hshell v r lam hr hr₁ hlam0).trans ?_
    have hvol' : (volume : Measure (Euclidean d)).real
        (tsupport a ∩ {x | r ≤ ‖β x‖ ∧ ‖β x‖ ≤ 4 * r}) ≤ B 4 * r ^ d :=
      hBvol v 4 r (by norm_num) hr fun x hx => ⟨ha.2.2 hx.1, hx.2.2⟩
    calc
      _ ≤ Csh * |lam|⁻¹ ^ d * r⁻¹ ^ (2 * d) * (B 4 * r ^ d) :=
        mul_le_mul_of_nonneg_left hvol' (by positivity)
      _ = A * ((δ ^ 2) ^ d * r⁻¹ ^ (2 * d) * r ^ d) := by rw [hδsq]; dsimp [A]; ring
      _ ≤ A * (δ ^ d * (1 / 2 : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_left (shell_power d j hd hδ) hA
      _ = _ := by ring
  have hlast : ‖oscillatoryIntegral U φ a lam v - F J‖ ≤ Cout * δ ^ d := by
    have hb : (fun x => a x - b (R J) x) =
        fun x => a x * ((1 - ψ ((R J)⁻¹ • β x) : ℝ) : ℂ) := by
      funext x
      simp [b, mul_sub]
    change ‖oscillatoryIntegral U φ a lam v -
      oscillatoryIntegral U φ (b (R J)) lam v‖ ≤ _
    rw [← oscillatoryIntegral_sub haInt (hbInt (R J)), hb]
    refine (houter v (R J) lam hJlo hJhi hlam0).trans ?_
    rw [hδsq, pow_two]
    have hδ₂ : δ * δ ≤ δ := by
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right hδ₁ hδ.le)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hδ.le hδ.le) hδ₂ d) hCout
  have hsum := norm_le_of_dyadic_steps F J (by positivity : 0 ≤ A * δ ^ d) hstep
  rw [← rpow_decay_scale ht d]
  calc
    ‖oscillatoryIntegral U φ a lam v‖ =
        ‖(oscillatoryIntegral U φ a lam v - F J) + F J‖ := by rw [sub_add_cancel]
    _ ≤ ‖oscillatoryIntegral U φ a lam v - F J‖ + ‖F J‖ := norm_add_le _ _
    _ ≤ Cout * δ ^ d + (M * B 2 * δ ^ d + 2 * (A * δ ^ d)) :=
      add_le_add hlast (hsum.trans (by gcongr))
    _ = _ := by ring

/-- A uniformly definite Hessian gives decay of order `d/2`, uniformly in the linear phase. -/
theorem definiteHessian_decay : Specs.AN06.Oscillation.definiteHessianDecayType := by
  intro d U φ a c hd hU hconv hφ hdef ha
  obtain ⟨M₀, hM₀⟩ := ha.2.1.exists_bound_of_continuousOn
    (ha.1.continuousOn.mono ha.2.2)
  let M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have haM (x : Euclidean d) (hx : x ∈ tsupport a) : ‖a x‖ ≤ M :=
    (hM₀ x hx).trans (le_max_left _ _)
  obtain ⟨C₁, hC₁, hlarge⟩ := large_frequency_decay hd hU hconv hφ hdef ha hM haM
  let C₀ := M * (volume : Measure (Euclidean d)).real (tsupport a)
  let p : ℝ := -(d : ℝ) / 2
  let C := 1 + C₀ + C₁
  have hC₀ : 0 ≤ C₀ := mul_nonneg hM measureReal_nonneg
  have hC : 0 < C := by dsimp [C]; positivity
  have hp : p ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) (by norm_num)
  have htwo : 0 < (2 : ℝ) ^ p := by positivity
  refine ⟨C / (2 : ℝ) ^ p, div_pos hC htwo, ?_⟩
  intro lam v
  let t := max 1 |lam|
  have ht : 0 < t := zero_lt_one.trans_le (le_max_left _ _)
  have htbase : 1 + |lam| ≤ 2 * t := by
    have h₁ : 1 ≤ t := le_max_left _ _
    have h₂ : |lam| ≤ t := le_max_right _ _
    linarith
  have hrate := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + |lam|) htbase hp
  rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) ht.le] at hrate
  change ‖oscillatoryIntegral U φ a lam v‖ ≤ C / (2 : ℝ) ^ p * (1 + |lam|) ^ p
  calc
    _ ≤ C * t ^ p := by
      by_cases hlam : 1 ≤ |lam|
      · rw [show t = |lam| from max_eq_right hlam]
        exact (hlarge lam v hlam).trans
          (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity))
      · have hs : |lam| ≤ 1 := le_of_not_ge hlam
        rw [show t = 1 from max_eq_left hs, Real.one_rpow, mul_one]
        refine (oscillatoryIntegral_norm_le hU ha.2.2 ha.2.1.measure_lt_top
          (fun x hx => image_eq_zero_of_notMem_tsupport hx.2) haM).trans ?_
        change C₀ ≤ C
        dsimp [C]
        linarith
    _ = (C / (2 : ℝ) ^ p) * ((2 : ℝ) ^ p * t ^ p) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hrate (div_nonneg hC.le htwo.le)

end

end AN06.Oscillation
