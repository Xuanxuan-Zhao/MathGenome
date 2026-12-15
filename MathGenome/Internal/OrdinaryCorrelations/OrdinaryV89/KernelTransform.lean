import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.KernelTransform
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.StirlingMoments
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

open scoped ContDiff FourierTransform Topology
open MeasureTheory Set Filter Function
open OrdinaryV89.KernelTransformSpec

namespace OrdinaryV89.KernelTransform

noncomputable section

abbrev window := KernelTransformSpec.window
abbrev factor := KernelTransformSpec.factor
abbrev transform := KernelTransformSpec.transform

private abbrev band : Set ℝ := Icc (-2) 2

private def amplitude (Φ : ℝ → ℂ) (u : ℝ) : ℂ :=
  Φ (Real.exp u) * (Real.exp (2 * u) : ℂ)

private def weight (y a u : ℝ) : ℝ := (1 + u / y) ^ a

private theorem amplitude_smooth {Φ : ℝ → ℂ} (hΦ : KernelCutoff Φ) :
    ContDiff ℝ ∞ (amplitude Φ) :=
  (hΦ.1.comp Real.contDiff_exp).mul
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))

private theorem amplitude_support {Φ : ℝ → ℂ} (hΦ : KernelCutoff Φ) :
    tsupport (amplitude Φ) ⊆ band := by
  apply closure_minimal _ isClosed_Icc
  intro u hu
  have hn : Φ (Real.exp u) ≠ 0 := by
    intro hz
    exact hu (by simp [amplitude, hz])
  have hx := hΦ.2.2 (subset_tsupport _ hn)
  have he : 3 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have he' : Real.exp (-2) ≤ (1 / 2 : ℝ) := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    linarith
  exact ⟨by
    by_contra! h
    exact (not_lt_of_ge ((Real.exp_le_exp.mpr h.le).trans he')) hx.1,
    by
      by_contra! h
      exact (not_lt_of_ge (he.trans (Real.exp_le_exp.mpr h.le))) hx.2⟩

private theorem log_ge_four {P : ℝ} (hP : Real.exp 4 ≤ P) : 4 ≤ Real.log P :=
  (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hP)).2 hP

private theorem base_half {y u : ℝ} (hy : 4 ≤ y) (hu : u ∈ band) :
    1 / 2 ≤ 1 + u / y := by
  have : -(1 / 2 : ℝ) ≤ u / y := (le_div_iff₀ (by linarith)).2 (by
    have := hu.1
    linarith)
  linarith

private theorem weight_smoothAt {y a u : ℝ} (hy : 4 ≤ y) (hu : u ∈ band) :
    ContDiffAt ℝ ∞ (weight y a) u := by
  have hs : ContDiff ℝ ∞ (fun v : ℝ => 1 + v / y) :=
    contDiff_const.add (contDiff_id.div_const _)
  exact hs.contDiffAt.rpow_const_of_ne (by linarith [base_half hy hu])

theorem smoothWindow : smoothWindowStatement := by
  intro Φ hΦ P hP
  have hs : tsupport (window Φ P) ⊆ tsupport (amplitude Φ) := tsupport_mul_subset_left
  refine ⟨contDiff_iff_contDiffAt.mpr fun u => ?_, hs.trans (amplitude_support hΦ)⟩
  by_cases hu : u ∈ band
  · exact (amplitude_smooth hΦ).contDiffAt.mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp u (weight_smoothAt (log_ge_four hP) hu))
  · have he : window Φ P =ᶠ[𝓝 u] (0 : ℝ → ℂ) :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h => hu (amplitude_support hΦ (hs h)))
    exact contDiff_const.contDiffAt.congr_of_eventuallyEq he

theorem factorBound : factorBoundStatement :=
  StirlingMoments.localizationFactorBound

private theorem deriv_weight (y a : ℝ) :
    deriv (weight y a) = fun u => (a / y) * weight y (a - 1) u := by
  funext u
  unfold weight
  rw [show (fun u : ℝ => (1 + u / y) ^ a) =
      (fun v : ℝ => (1 + v) ^ a) ∘ fun u => y⁻¹ * u by
        ext z
        simp [div_eq_mul_inv, mul_comm]]
  change deriv (fun x : ℝ => (1 + y⁻¹ * x) ^ a) u = _
  rw [deriv_comp_mul_left y⁻¹ (fun x : ℝ => (1 + x) ^ a),
    deriv_comp_const_add (fun x : ℝ => x ^ a), Real.deriv_rpow_const]
  simp only [smul_eq_mul, div_eq_mul_inv]
  ring_nf

private theorem iteratedDeriv_weight (k : ℕ) (y a : ℝ) :
    iteratedDeriv k (weight y a) =
      fun u => (∏ j ∈ Finset.range k, (a - (j : ℝ)) / y) * weight y (a - k) u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    ext u
    rw [deriv_const_mul_field, deriv_weight, Finset.prod_range_succ, Nat.cast_succ]
    rw [show a - ((k : ℝ) + 1) = a - k - 1 by ring]
    ring

/-- The factors in the differentiated power stay bounded because the exponent has size at most
`y`, while the logarithm of the base is bounded below by `-4/y`. -/
private theorem weight_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 4 ≤ y → ∀ u ∈ band,
      ‖iteratedDeriv k (weight y (1 - (⌊y⌋₊ : ℝ))) u‖ ≤ C := by
  refine ⟨(1 + (k : ℝ)) ^ k * Real.exp (4 * (1 + k)), by positivity, ?_⟩
  intro y hy u hu
  let a : ℝ := 1 - (⌊y⌋₊ : ℝ)
  have hy' : 0 < y := by linarith
  have hm := Nat.floor_le hy'.le
  have hm' := Nat.lt_floor_add_one y
  have ha : a ≤ 0 := by
    dsimp [a]
    linarith
  have ha' : -y ≤ a := by
    dsimp [a]
    linarith
  have hb : 0 < 1 + u / y := by linarith [base_half hy hu]
  have hlog : -(4 / y) ≤ Real.log (1 + u / y) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hb)
    have hbase := base_half hy hu
    have hu' := hu.1
    have hh : -(4 / y) * (1 + u / y) ≤ u / y := by
      apply (le_div_iff₀ hy').2
      calc
        -(4 / y) * (1 + u / y) * y = -4 * (1 + u / y) := by field_simp
        _ ≤ u := by linarith
    rw [show 1 - (1 + u / y)⁻¹ = (u / y) / (1 + u / y) by
      have hsum : y + u ≠ 0 := by have := hu.1; linarith
      field_simp [hy'.ne', hsum]
      ring]
    exact (le_div_iff₀ hb).2 hh
  have hpow : weight y (a - k) u ≤ Real.exp (4 * (1 + k)) := by
    rw [weight, Real.rpow_def_of_pos hb, Real.exp_le_exp]
    calc
      _ ≤ -(4 / y) * (a - k) := mul_le_mul_of_nonpos_right hlog (by linarith)
      _ ≤ (4 / y) * (y + k) := by
        rw [neg_mul, ← mul_neg]
        gcongr
        linarith
      _ ≤ 4 * (1 + k) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hy']
        nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) by positivity) (show 0 ≤ y - 1 by linarith)]
  change ‖iteratedDeriv k (weight y a) u‖ ≤ _
  rw [iteratedDeriv_weight, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ weight y (a - k) u from Real.rpow_nonneg hb.le _)]
  apply mul_le_mul _ hpow (Real.rpow_nonneg hb.le _) (by positivity)
  simp only [Finset.abs_prod]
  rw [← show (∏ _j ∈ Finset.range k, (1 + (k : ℝ))) = (1 + (k : ℝ)) ^ k by simp]
  apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro j hj
  rw [abs_div, abs_of_pos hy', abs_of_nonpos (by linarith : a - (j : ℝ) ≤ 0),
    div_le_iff₀ hy']
  have hj' : (j : ℝ) ≤ k := by exact_mod_cast (Finset.mem_range.mp hj).le
  nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) by positivity) (show 0 ≤ y - 1 by linarith)]

private theorem compact_bound {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ band, ‖iteratedDeriv j f u‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).bddAbove_image
    (hf.continuous_iteratedDeriv j (by simp)).norm.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun u hu =>
    (hC (mem_image_of_mem _ hu)).trans (le_max_left _ _)⟩

private theorem product_bound {f g : ℝ → ℝ → ℂ}
    (hf : ∀ P u : ℝ, Real.exp 4 ≤ P → u ∈ band → ContDiffAt ℝ ∞ (f P) u)
    (hg : ∀ P u : ℝ, Real.exp 4 ≤ P → u ∈ band → ContDiffAt ℝ ∞ (g P) u)
    (bf : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ℝ, Real.exp 4 ≤ P →
      ∀ u ∈ band, ‖iteratedDeriv j (f P) u‖ ≤ C)
    (bg : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ℝ, Real.exp 4 ≤ P →
      ∀ u ∈ band, ‖iteratedDeriv j (g P) u‖ ≤ C)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ℝ, Real.exp 4 ≤ P →
      ∀ u ∈ band, ‖iteratedDeriv k (f P * g P) u‖ ≤ C := by
  choose B hB bB using bf
  choose D hD bD using bg
  refine ⟨∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * B j * D (k - j),
    Finset.sum_nonneg (fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB j)) (hD _)), ?_⟩
  intro P hP u hu
  rw [iteratedDeriv_mul ((hf P u hP hu).of_le (by simp)) ((hg P u hP hu).of_le (by simp))]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  simpa only [norm_mul, Complex.norm_natCast] using
    mul_le_mul (mul_le_mul_of_nonneg_left (bB j P hP u hu) (by positivity))
      (bD (k - j) P hP u hu) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hB j))

private theorem derivative_support (f : ℝ → ℂ) (k : ℕ) :
    tsupport (iteratedDeriv k f) ⊆ tsupport f := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih

theorem windowBounds : windowBoundsStatement := by
  intro Φ hΦ k
  let g (P : ℝ) (u : ℝ) : ℂ := weight (Real.log P) (1 - (⌊Real.log P⌋₊ : ℝ)) u
  have hg (P u : ℝ) (hP : Real.exp 4 ≤ P) (hu : u ∈ band) :
      ContDiffAt ℝ ∞ (g P) u :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp u (weight_smoothAt (log_ge_four hP) hu)
  have bg (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ℝ, Real.exp 4 ≤ P →
      ∀ u ∈ band, ‖iteratedDeriv j (g P) u‖ ≤ C := by
    obtain ⟨C, hC, h⟩ := weight_bound j
    refine ⟨C, hC, fun P hP u hu => ?_⟩
    have he := Complex.ofRealCLM.iteratedFDeriv_comp_left
      (weight_smoothAt (a := 1 - (⌊Real.log P⌋₊ : ℝ)) (log_ge_four hP) hu) (i := j) (by simp)
    have he' := congrArg (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ) ℂ =>
      L (fun _ => 1)) he
    change iteratedDeriv j (g P) u =
      (↑(iteratedDeriv j (weight (Real.log P) (1 - (⌊Real.log P⌋₊ : ℝ))) u) : ℂ) at he'
    rw [he', Complex.norm_real]
    exact h _ (log_ge_four hP) _ hu
  obtain ⟨C, hC, h⟩ := product_bound (f := fun _ => amplitude Φ) (g := g)
    (fun _ _ _ _ => (amplitude_smooth hΦ).contDiffAt) hg
    (fun j => by
      obtain ⟨D, hD, hd⟩ := compact_bound (amplitude_smooth hΦ) j
      exact ⟨D, hD, fun _ _ => hd⟩) bg k
  refine ⟨C + 1, by linarith, fun P hP u => ?_⟩
  by_cases hu : u ∈ band
  · exact (h P hP u hu).trans (by linarith)
  · have hn : u ∉ tsupport (iteratedDeriv k (window Φ P)) :=
      fun h => hu ((smoothWindow Φ hΦ P hP).2 (derivative_support _ _ h))
    have hz : iteratedDeriv k (window Φ P) u = 0 := by
      by_contra h'
      exact hn (subset_tsupport _ h')
    simp [hz]
    linarith

private theorem compact_of_band {f : ℝ → ℂ} (hf : tsupport f ⊆ band) :
    HasCompactSupport f :=
  isCompact_Icc.of_isClosed_subset isClosed_closure hf

private theorem integral_norm_le {f : ℝ → ℂ} (hf : Continuous f) (hs : tsupport f ⊆ band)
    {C : ℝ} (hC : ∀ u ∈ band, ‖f u‖ ≤ C) :
    (∫ u, ‖f u‖) ≤ 4 * C := by
  have hi : Integrable f := hf.integrable_of_hasCompactSupport (compact_of_band hs)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := band) (f := fun u => ‖f u‖)
    (fun u hu => by
      have hz : f u = 0 := by
        by_contra h
        exact hu (hs (subset_tsupport _ h))
      simp [hz])]
  have hb : IsFiniteMeasure (volume.restrict band) := inferInstance
  calc
    _ ≤ ∫ _u in band, C := setIntegral_mono_on hi.norm.integrableOn (integrable_const _)
      measurableSet_Icc hC
    _ = 4 * C := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
      norm_num [smul_eq_mul]

private abbrev frequencyScale : ℝ := 2 * Real.pi

private theorem frequencyScale_pos : 0 < frequencyScale :=
  mul_pos (by norm_num) Real.pi_pos

private theorem transform_eq_fourier (Φ : ℝ → ℂ) (P : ℝ) :
    KernelTransformSpec.transform Φ P = fun t => 𝓕 (window Φ P) (t / frequencyScale) := by
  funext t
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with u
  change window Φ P u * Complex.exp (↑(-(t * u)) * Complex.I) =
    Complex.exp (↑(-2 * Real.pi * u * (t / frequencyScale)) * Complex.I) * window Φ P u
  rw [mul_comm (window Φ P u)]
  congr 3
  dsimp [frequencyScale]
  field_simp [Real.pi_ne_zero]

private theorem smooth_fourier {f : ℝ → ℂ} (hc : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ band) : ContDiff ℝ ∞ (𝓕 f) := by
  apply Real.contDiff_fourier
  intro n _
  have h : HasCompactSupport (fun u => ‖u‖ ^ n * ‖f u‖) :=
    (compact_of_band hs).mono' fun u hu => subset_tsupport _ (by
      intro hz
      exact hu (by simp [hz]))
  exact ((continuous_norm.pow n).mul hc.continuous.norm).integrable_of_hasCompactSupport h

private def momentWeight (k : ℕ) (u : ℝ) : ℂ :=
  (-2 * Real.pi * Complex.I * (u : ℂ)) ^ k

private theorem momentWeight_smooth (k : ℕ) : ContDiff ℝ ∞ (momentWeight k) :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).pow k

theorem transformBounds : transformBoundsStatement := by
  intro Φ hΦ
  have hw (P : ℝ) (hP : Real.exp 4 ≤ P) := smoothWindow Φ hΦ P hP
  have hf (P : ℝ) (hP : Real.exp 4 ≤ P) := smooth_fourier (hw P hP).1 (hw P hP).2
  refine ⟨fun P hP => ?_, ?_⟩
  · rw [transform_eq_fourier]
    exact (hf P hP).comp (contDiff_id.div_const _)
  intro k N
  -- A frequency derivative is the Fourier transform of a spatial moment.
  let g (P : ℝ) : ℝ → ℂ := momentWeight k * window Φ P
  have hg (P : ℝ) (hP : Real.exp 4 ≤ P) : ContDiff ℝ ∞ (g P) :=
    (momentWeight_smooth k).mul (hw P hP).1
  have hgS (P : ℝ) (hP : Real.exp 4 ≤ P) : tsupport (g P) ⊆ band :=
    tsupport_mul_subset_right.trans (hw P hP).2
  have hL (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ℝ, Real.exp 4 ≤ P →
      (∫ x, ‖iteratedDeriv j (g P) x‖) ≤ C := by
    obtain ⟨D, hD, hd⟩ := product_bound (f := fun _ => momentWeight k) (g := window Φ)
      (fun _ _ _ _ => (momentWeight_smooth k).contDiffAt)
      (fun P _ hP _ => (hw P hP).1.contDiffAt)
      (fun i => by
        obtain ⟨B, hB, hb⟩ := compact_bound (momentWeight_smooth k) i
        exact ⟨B, hB, fun _ _ => hb⟩)
      (fun i => by
        obtain ⟨B, hB, hb⟩ := windowBounds Φ hΦ i
        exact ⟨B, hB.le, fun P hP u _ => hb P hP u⟩) j
    exact ⟨4 * D, by positivity, fun P hP =>
      integral_norm_le ((hg P hP).continuous_iteratedDeriv j (by simp))
        ((derivative_support _ _).trans (hgS P hP)) (hd P hP)⟩
  obtain ⟨C₀, hC₀, h₀⟩ := hL 0
  obtain ⟨Cₙ, hCₙ, hₙ⟩ := hL N
  let M : ℝ := C₀ + (frequencyScale ^ N)⁻¹ * Cₙ
  have hM : 0 ≤ M := add_nonneg hC₀ (mul_nonneg (by positivity [frequencyScale_pos]) hCₙ)
  have hdec (P : ℝ) (hP : Real.exp 4 ≤ P) (v : ℝ) :
      (1 + |v| ^ N) * ‖𝓕 (g P) v‖ ≤ M := by
    apply (Real.one_add_pow_mul_norm_fourier_le ((hg P hP).of_le (by simp)) ?_ v).trans
    · exact add_le_add (by simpa using h₀ P hP)
        (mul_le_mul_of_nonneg_left (hₙ P hP) (by positivity [frequencyScale_pos]))
    · intro j _
      exact ((hg P hP).continuous_iteratedDeriv j (by simp)).integrable_of_hasCompactSupport
        (compact_of_band ((derivative_support _ _).trans (hgS P hP)))
  refine ⟨(1 + frequencyScale) ^ N * frequencyScale⁻¹ ^ k * M + 1,
    by positivity [frequencyScale_pos], fun P hP t => ?_⟩
  have hderiv : iteratedDeriv k (𝓕 (window Φ P)) = 𝓕 (g P) := by
    rw [Real.iteratedDeriv_fourier (N := ⊤) (fun j _ => ?_) (by simp)]
    · rfl
    · exact ((continuous_id.pow j).smul (hw P hP).1.continuous).integrable_of_hasCompactSupport
        ((compact_of_band (hw P hP).2).mono' fun u hu => subset_tsupport _ (by
          intro hz
          exact hu (by simp [hz])))
  rw [transform_eq_fourier]
  simp_rw [div_eq_inv_mul]
  rw [iteratedDeriv_comp_const_smul ((hf P hP).of_le (by simp)) frequencyScale⁻¹, hderiv]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg
    (pow_nonneg (inv_nonneg.mpr frequencyScale_pos.le) _)]
  let v := frequencyScale⁻¹ * t
  have ht : |t| = frequencyScale * |v| := by
    have htv : frequencyScale * v = t := by dsimp [v]; field_simp [frequencyScale_pos.ne']
    calc
      |t| = |frequencyScale * v| := congrArg abs htv.symm
      _ = _ := by rw [abs_mul, abs_of_pos frequencyScale_pos]
  have hscale : (1 + |t|) ^ N ≤ (1 + frequencyScale) ^ N * (1 + |v| ^ N) := by
    rw [ht]
    by_cases h : |v| ≤ 1
    · have hbase : 1 + frequencyScale * |v| ≤ 1 + frequencyScale := by
        nlinarith [mul_le_mul_of_nonneg_left h frequencyScale_pos.le]
      exact (pow_le_pow_left₀ (by positivity) hbase _).trans (by
        nlinarith [mul_nonneg (show 0 ≤ (1 + frequencyScale) ^ N by positivity [frequencyScale_pos])
          (pow_nonneg (abs_nonneg v) N)])
    · have hbase : 1 + frequencyScale * |v| ≤ (1 + frequencyScale) * |v| := by linarith
      refine (pow_le_pow_left₀ (by positivity) hbase _).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
        (by positivity [frequencyScale_pos])
  change (1 + |t|) ^ N * (frequencyScale⁻¹ ^ k * ‖𝓕 (g P) v‖) ≤ _
  calc
    _ ≤ ((1 + frequencyScale) ^ N * (1 + |v| ^ N)) *
        (frequencyScale⁻¹ ^ k * ‖𝓕 (g P) v‖) :=
      mul_le_mul_of_nonneg_right hscale (by positivity [frequencyScale_pos])
    _ = ((1 + frequencyScale) ^ N * frequencyScale⁻¹ ^ k) *
        ((1 + |v| ^ N) * ‖𝓕 (g P) v‖) := by ring
    _ ≤ ((1 + frequencyScale) ^ N * frequencyScale⁻¹ ^ k) * M :=
      mul_le_mul_of_nonneg_left (hdec P hP v) (by positivity [frequencyScale_pos])
    _ ≤ _ := by linarith

theorem inversion : inversionStatement := by
  intro Φ hΦ P hP
  have hw := smoothWindow Φ hΦ P hP
  obtain ⟨C, _, hC⟩ := (transformBounds Φ hΦ).2 0 2
  have hdec : ∀ t : ℝ, ‖transform Φ P t‖ ≤ C * (1 + ‖t‖) ^ (-(2 : ℝ)) := by
    intro t
    have ht : 0 < 1 + |t| := by positivity
    rw [Real.norm_eq_abs, Real.rpow_neg ht.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      ← div_eq_mul_inv, le_div_iff₀ (pow_pos ht _)]
    simpa [mul_comm] using hC P hP t
  have hint : Integrable (transform Φ P) :=
    ((integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)).const_mul C).mono'
      (((transformBounds Φ hΦ).1 P hP).continuous.aestronglyMeasurable)
      (Eventually.of_forall hdec)
  refine ⟨hint, fun u => ?_⟩
  have hF (s : ℝ) : 𝓕 (window Φ P) s = transform Φ P (frequencyScale * s) := by
    change _ = KernelTransformSpec.transform Φ P _
    rw [transform_eq_fourier]
    simp only [mul_div_cancel_left₀ _ frequencyScale_pos.ne']
  have hintF : Integrable (𝓕 (window Φ P)) := by
    rw [show 𝓕 (window Φ P) = (fun s => transform Φ P (frequencyScale * s)) from funext hF]
    exact hint.comp_mul_left' frequencyScale_pos.ne'
  have hInv := (hw.1.continuous.integrable_of_hasCompactSupport (compact_of_band hw.2))
    |>.fourierInv_fourier_eq hintF (v := u) hw.1.continuous.continuousAt
  have he :
      (∫ t : ℝ, transform Φ P t * Complex.exp (↑(t * u) * Complex.I)) =
        frequencyScale • 𝓕⁻ (𝓕 (window Φ P)) u := by
    let f := fun s : ℝ => 𝓕 (window Φ P) s *
      Complex.exp (↑(frequencyScale * s * u) * Complex.I)
    have hf (t : ℝ) : f (t / frequencyScale) =
        transform Φ P t * Complex.exp (↑(t * u) * Complex.I) := by
      dsimp [f]
      rw [← congrFun (transform_eq_fourier Φ P) t]
      congr 3
      field_simp [frequencyScale_pos.ne']
    simp_rw [← hf]
    rw [Measure.integral_comp_div, abs_of_pos frequencyScale_pos,
      Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
    congr 1
    apply integral_congr_ae
    filter_upwards with s
    change f s = Complex.exp (↑(-2 * Real.pi * s * -u) * Complex.I) * 𝓕 (window Φ P) s
    dsimp [f, frequencyScale]
    rw [mul_comm]
    congr 3
    ring
  rw [he, hInv, Complex.real_smul, ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact_mod_cast frequencyScale_pos.ne'

end
end OrdinaryV89.KernelTransform
