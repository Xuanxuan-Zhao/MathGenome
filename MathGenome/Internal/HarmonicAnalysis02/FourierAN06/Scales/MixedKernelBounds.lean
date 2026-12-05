import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.MixedKernelBounds
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.PeetreMaximal
import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.HardyLittlewood
import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.VectorFeffermanStein
import Batteries.Tactic.OpenPrivate

open MeasureTheory Filter Metric
open scoped ENNReal NNReal ContDiff

namespace FourierAN06.Scales.MixedKernelBounds

open Specs.AN06.Fourier (Euclidean Schwartz)
open FourierAN06.Scales.PeetreMaximal (peetre scaledKernel)

noncomputable section

abbrev besovNorm := @Specs.FourierAN06.Scales.MixedKernelBounds.besovNorm
abbrev triebelLizorkinNorm := @Specs.FourierAN06.Scales.MixedKernelBounds.triebelLizorkinNorm
abbrev bandConvolution := @Specs.FourierAN06.Scales.MixedKernelBounds.bandConvolution
abbrev profilesBoundedBy := @Specs.FourierAN06.Scales.MixedKernelBounds.profilesBoundedBy

private abbrev conv := @Specs.AN06.Convolution.convolution

private def dyadicWeight (s : ℝ) (j : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s))

private def bandWeight (s : ℝ) (N : ℕ) : ℝ≥0 :=
  ((2 : ℝ) ^ ((N : ℝ) * |s|)).toNNReal

private theorem bandWeight_pos (s : ℝ) (N : ℕ) : 0 < bandWeight s N := by
  exact Real.toNNReal_pos.mpr (by positivity)

private theorem dyadicWeight_le {s : ℝ} {N : ℕ} {r : ℤ}
    (hr : r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) (k : ℤ) :
    dyadicWeight s k ≤ (bandWeight s N : ℝ≥0∞) * dyadicWeight s (k + r) := by
  have habs : |(r : ℝ)| ≤ N := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hr
    apply abs_le.mpr
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  have hrs : -(r : ℝ) * s ≤ (N : ℝ) * |s| :=
    (le_abs_self _).trans (by rw [abs_mul, abs_neg]; gcongr)
  have hpow : (2 : ℝ) ^ (-(r : ℝ) * s) ≤ (2 : ℝ) ^ ((N : ℝ) * |s|) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hrs
  rw [dyadicWeight, dyadicWeight, bandWeight, ENNReal.ofNNReal_toNNReal,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (2 : ℝ) ^ (-(r : ℝ) * s) * (2 : ℝ) ^ (((k + r : ℤ) : ℝ) * s) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      push_cast
      ring
    _ ≤ _ := by gcongr

private theorem count_norm_finite {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Countable ι] (f : ι → ℝ≥0∞) {q : ℝ≥0∞}
    (hq : q ≠ 0) (hq' : q ≠ ⊤) :
    eLpNorm f q Measure.count = (∑' j, f j ^ q.toReal) ^ (1 / q.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq hq'
    (measurable_of_countable f).aestronglyMeasurable, lintegral_count]
  simp only [enorm_eq_self]

private theorem count_norm_top {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Countable ι] (f : ι → ℝ≥0∞) :
    eLpNorm f ∞ Measure.count = ⨆ j, f j := by
  rw [eLpNorm_exponent_top (measurable_of_countable f).aestronglyMeasurable,
    eLpNormEssSup_count]
  simp only [enorm_eq_self]

/-- A sequence extended by zero has the same counting-measure norm as its restriction
to the scale set, including for the supremum norm. -/
theorem eLpNorm_count_eq_subtype {I : Set ℤ} {f : ℤ → ℝ≥0∞}
    (hf : ∀ j, j ∉ I → f j = 0) {q : ℝ≥0∞} (hq : q ≠ 0) :
    eLpNorm f q Measure.count = eLpNorm (fun j : I => f j) q Measure.count := by
  rcases eq_or_ne q ⊤ with rfl | hqt
  · simp only [count_norm_top]
    apply le_antisymm
    · refine iSup_le fun j => ?_
      by_cases hj : j ∈ I
      · exact le_iSup (fun k : I => f k) ⟨j, hj⟩
      · rw [hf j hj]
        exact bot_le
    · exact iSup_le fun j => le_iSup f j
  · simp only [count_norm_finite _ hq hqt]
    congr 1
    symm
    apply tsum_subtype_eq_of_support_subset (f := fun j => f j ^ q.toReal)
    intro j hj
    by_contra hji
    have hz : (f j) ^ q.toReal = 0 := by
      rw [hf j hji, ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hq hqt)]
    exact hj hz

private theorem count_norm_shift (v : ℤ → ℝ≥0∞) {q : ℝ≥0∞}
    (hq : q ≠ 0) (r : ℤ) : eLpNorm (fun k => v (k + r)) q Measure.count =
      eLpNorm v q Measure.count := by
  let e := Equiv.addRight r
  rcases eq_or_ne q ⊤ with rfl | hq'
  · simp only [count_norm_top]
    exact e.iSup_comp
  · simp only [count_norm_finite _ hq hq']
    rw [show (∑' k, v (k+r) ^ q.toReal) = ∑' k, v k ^ q.toReal from
      e.tsum_eq (fun k => v k ^ q.toReal)]

private theorem count_norm_band {q : ℝ≥0∞} (hq : 1 ≤ q)
    (S : Finset ℤ) (D : ℝ≥0∞) (v w : ℤ → ℝ≥0∞)
    (h : ∀ k, w k ≤ ∑ r ∈ S, D * v (k + r)) :
    eLpNorm w q Measure.count ≤ (S.card : ℝ≥0∞) * D * eLpNorm v q Measure.count := by
  let f : ℤ → ℤ → ℝ≥0∞ := fun r k => D * v (k + r)
  calc
    eLpNorm w q Measure.count ≤ eLpNorm (∑ r ∈ S, f r) q Measure.count := by
      apply eLpNorm_mono_enorm (measurable_of_countable _).aestronglyMeasurable
      simpa only [enorm_eq_self, Finset.sum_apply] using h
    _ ≤ ∑ r ∈ S, eLpNorm (f r) q Measure.count := eLpNorm_sum_le hq
    _ = _ := by
      simp only [f, eLpNorm_const_mul_ennreal (measurable_of_countable _).aestronglyMeasurable,
        count_norm_shift v (zero_lt_one.trans_le hq).ne', Finset.sum_const, nsmul_eq_mul]
      rw [mul_assoc]

private theorem count_norm_aemeasurable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℤ → X → ℝ≥0∞} (hf : ∀ j, AEMeasurable (f j) μ) {q : ℝ≥0∞} (hq : q ≠ 0) :
    AEMeasurable (fun x => eLpNorm (fun j => f j x) q Measure.count) μ := by
  rcases eq_or_ne q ⊤ with rfl | hq'
  · simpa only [count_norm_top] using AEMeasurable.iSup hf
  · simp only [count_norm_finite _ hq hq']
    exact (AEMeasurable.tsum fun j => (hf j).pow_const _).pow_const _

variable {d : ℕ}

private theorem lt_top_of_dyadicWeight_mul {s : ℝ} {j : ℤ} {t : ℝ≥0∞}
    (h : dyadicWeight s j * t < ⊤) : t < ⊤ := by
  by_contra! ht
  have hw : dyadicWeight s j ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [top_le_iff.mp ht, ENNReal.mul_top hw] at h
  exact (lt_irrefl ⊤) h

/-- Finite Besov norm supplies the individual `Lp` hypotheses of the kernel estimate. -/
theorem memLp_of_besovNorm_lt_top {p q : ℝ≥0∞} (hq : q ≠ 0) {s : ℝ}
    {g : ℤ → Euclidean d → ℂ} (hg : besovNorm p q s g < ⊤) (j : ℤ) :
    MemLp (g j) p volume := by
  let f := fun k => dyadicWeight s k * eLpNorm (g k) p volume
  have h : f j ≤ eLpNorm f q Measure.count := by
    simpa only [enorm_eq_self] using enorm_le_eLpNorm_count f j hq
  exact lt_top_of_dyadicWeight_mul (h.trans_lt hg)

/-- For measurable input blocks, finite Triebel–Lizorkin norm supplies the individual
`Lp` hypotheses of the kernel estimate. -/
theorem memLp_of_triebelLizorkinNorm_lt_top {p q : ℝ≥0∞} (hq : q ≠ 0) {s : ℝ}
    {g : ℤ → Euclidean d → ℂ} (hg : triebelLizorkinNorm p q s g < ⊤)
    (j : ℤ) (hgm : AEStronglyMeasurable (g j) volume) : MemLp (g j) p volume := by
  let f := fun x => dyadicWeight s j * ‖g j x‖ₑ
  have hfm : AEStronglyMeasurable f volume := hgm.aemeasurable.enorm.const_mul _
    |>.aestronglyMeasurable
  have h : eLpNorm f p volume ≤ triebelLizorkinNorm p q s g := by
    change eLpNorm f p volume ≤
      eLpNorm (fun x => eLpNorm (fun k => dyadicWeight s k * ‖g k x‖ₑ) q Measure.count) p volume
    apply eLpNorm_mono_enorm hfm
    intro x
    simpa only [f, enorm_eq_self] using
      enorm_le_eLpNorm_count (fun k => dyadicWeight s k * ‖g k x‖ₑ) j hq
  dsimp [f] at h
  rw [eLpNorm_const_mul_ennreal hgm.enorm.aestronglyMeasurable, eLpNorm_enorm (p := p) (g j) hgm] at h
  exact lt_top_of_dyadicWeight_mul (h.trans_lt hg)


open private norm_scaledKernel norm_scaledKernel_integrable integral_dilate
    scaledKernel_continuous from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.PeetreMaximal

private theorem scaledKernel_memLp_one (j : ℤ) (L : Schwartz d) :
    MemLp (scaledKernel j L) 1 volume :=
  memLp_one_iff_integrable.mpr
    ((integrable_norm_iff (scaledKernel_continuous L j).aestronglyMeasurable).mp
      (norm_scaledKernel_integrable L j))

private theorem scaledKernel_L1 (j : ℤ) (L : Schwartz d) :
    eLpNorm (scaledKernel j L) 1 volume = ENNReal.ofReal (∫ x, ‖L x‖ ∂volume) := by
  rw [eLpNorm_one_eq_lintegral_enorm (scaledKernel_memLp_one j L).aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm
      (memLp_one_iff_integrable.mp (scaledKernel_memLp_one j L))]
  simp_rw [norm_scaledKernel]
  exact congrArg ENNReal.ofReal (integral_dilate (s := (2 : ℝ) ^ j) (by positivity)
    (fun z : Euclidean d => ‖L z‖))

private theorem uniform_kernel_L1 (B : ℕ → ℕ → ℝ≥0) :
    ∃ U : ℝ≥0, 0 < U ∧ ∀ (L : ℤ → ℤ → Schwartz d), profilesBoundedBy L B →
      ∀ k r, eLpNorm (scaledKernel (k + r) (L k r)) 1 volume ≤ U := by
  let m := (volume : Measure (Euclidean d)).integrablePower
  let H : ℝ := (2 : ℝ) ^ m * ∫ x : Euclidean d, (1 + ‖x‖) ^ (-(m : ℝ)) ∂volume
  have hH : 0 ≤ H := mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)
  let U : ℝ := 1 + H * ((B 0 0 : ℝ) + B m 0)
  have hU : 0 < U := by dsimp [U]; positivity
  refine ⟨U.toNNReal, Real.toNNReal_pos.mpr hU, fun L hL k r => ?_⟩
  rw [scaledKernel_L1, ENNReal.ofNNReal_toNNReal]
  apply ENNReal.ofReal_le_ofReal
  have h := SchwartzMap.integral_pow_mul_iteratedFDeriv_le ℝ volume (L k r) 0 0
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Nat.zero_add] at h
  refine h.trans ?_
  calc
    _ ≤ H * ((B 0 0 : ℝ) + B m 0) :=
      mul_le_mul_of_nonneg_left (add_le_add (hL 0 0 k r) (hL m 0 k r)) hH
    _ ≤ U := by dsimp [U]; linarith

theorem besovEstimate : Specs.FourierAN06.Scales.MixedKernelBounds.besovEstimateType := by
  classical
  intro d hd s N p q hp hq B
  obtain ⟨U, hU, hkernel⟩ := uniform_kernel_L1 (d := d) B
  let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hS : 0 < S.card := Finset.card_pos.mpr ⟨0, Finset.mem_Icc.mpr (by constructor <;> omega)⟩
  let W := bandWeight s N
  have hW : 0 < W := bandWeight_pos s N
  refine ⟨S.card * W * U, by positivity, fun I L g hL _ hg => ?_⟩
  let v : ℤ → ℝ≥0∞ := fun j => dyadicWeight s j * eLpNorm (g j) p volume
  let w : ℤ → ℝ≥0∞ := fun k => dyadicWeight s k *
    eLpNorm (bandConvolution I N L g k) p volume
  change eLpNorm w q Measure.count ≤ _ * eLpNorm v q Measure.count
  push_cast
  rw [mul_assoc (S.card : ℝ≥0∞)]
  apply count_norm_band hq S
  intro k
  by_cases hk : k ∈ I
  · let f : ℤ → Euclidean d → ℂ := fun r => conv (scaledKernel (k + r) (L k r)) (g (k + r))
    have heq : bandConvolution I N L g k = ∑ r ∈ S, f r := by
      ext x
      simp [Specs.FourierAN06.Scales.MixedKernelBounds.bandConvolution, hk, S, f]
    have hyoung (r : ℤ) : eLpNorm (f r) p volume ≤ (U : ℝ≥0∞) * eLpNorm (g (k + r)) p volume := by
      have h := (AN06.Convolution.young hd 1 p p le_rfl hp hp (by simp)
        (scaledKernel (k + r) (L k r)) (g (k + r))
        (scaledKernel_memLp_one (k + r) (L k r)) (hg (k + r))).2.2
      exact h.trans (by gcongr; exact hkernel L hL k r)
    calc
      w k ≤ dyadicWeight s k * ∑ r ∈ S, eLpNorm (f r) p volume := by
        dsimp [w]
        rw [heq]
        gcongr
        exact eLpNorm_sum_le hp
      _ = ∑ r ∈ S, dyadicWeight s k * eLpNorm (f r) p volume := Finset.mul_sum ..
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro r hr
        have h := mul_le_mul' (dyadicWeight_le (s := s) hr k) (hyoung r)
        simpa only [v, W, mul_assoc, mul_left_comm] using h
  · simp [w, Specs.FourierAN06.Scales.MixedKernelBounds.bandConvolution, hk]

private abbrev ballMax := @Specs.AN06.Maximal.centeredBallMaximal

private theorem ballMax_mono_enorm {f : Euclidean d → ℂ} {g : Euclidean d → ℝ}
    (h : ∀ᵐ y ∂(volume : Measure (Euclidean d)), ‖f y‖ₑ ≤ ‖g y‖ₑ) (x : Euclidean d) :
    ballMax f x ≤ ballMax g x := by
  apply iSup_mono
  intro r
  apply iSup_mono
  intro _
  change (∫⁻ y in ball x r, ‖f y‖ₑ) / volume (ball x r) ≤
    (∫⁻ y in ball x r, ‖g y‖ₑ) / volume (ball x r)
  exact ENNReal.div_le_div_right (lintegral_mono_ae (ae_restrict_of_ae h)) _

private theorem eLpNorm_ennreal_formula {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤) :
    eLpNorm f p μ = (∫⁻ x, f x ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp' hf.aestronglyMeasurable]
  simp only [enorm_eq_self]

private theorem vector_maximal_norm (hd : 0 < d) {p q : ℝ≥0∞}
    (hp : 1 < p) (hpt : p ≠ ⊤) (hq : 1 < q) :
    ∃ A : ℝ≥0, ∀ f : ℤ → Euclidean d → ℂ, (∀ j, AEMeasurable (f j) volume) →
      let F := fun x => eLpNorm (fun j => ‖f j x‖ₑ) q Measure.count
      let G := fun x => eLpNorm (fun j => ballMax (f j) x) q Measure.count
      eLpNorm F p volume < ⊤ →
      eLpNorm G p volume ≤ (A : ℝ≥0∞) * eLpNorm F p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpR : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).mpr hp
  have hpR0 : 0 < p.toReal := zero_lt_one.trans hpR
  rcases eq_or_ne q ⊤ with rfl | hqt
  · obtain ⟨A, hA⟩ := AN06.Maximal.centeredBallMaximal_strong_finite d hd p.toReal hpR
    refine ⟨A, fun f hf => ?_⟩
    simp only [count_norm_top]
    let F : Euclidean d → ℝ≥0∞ := fun x => ⨆ j, ‖f j x‖ₑ
    let G : Euclidean d → ℝ≥0∞ := fun x => ⨆ j, ballMax (f j) x
    change eLpNorm F p volume < ⊤ → eLpNorm G p volume ≤ _ * eLpNorm F p volume
    intro hF
    have hFm : AEMeasurable F volume := AEMeasurable.iSup fun j => (hf j).enorm
    rw [eLpNorm_ennreal_formula hFm hp0 hpt] at hF
    have hFmom := (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hpR0)).mp hF
    have hFfin : ∀ᵐ x ∂volume, F x < ⊤ :=
      (ae_lt_top' (hFm.pow_const _) hFmom.ne).mono fun _ hx =>
        (ENNReal.rpow_lt_top_iff_of_pos hpR0).mp hx
    let v : Euclidean d → ℝ := fun x => (F x).toReal
    have hvm : AEMeasurable v volume := hFm.ennreal_toReal
    have hvn : eLpNorm v p volume = eLpNorm F p volume := by
      apply eLpNorm_congr_enorm_ae hvm.aestronglyMeasurable hFm.aestronglyMeasurable
      filter_upwards [hFfin] with x hx
      exact Real.enorm_toReal hx.ne
    have hvr : MemLp v (ENNReal.ofReal p.toReal) volume := by
      rw [ENNReal.ofReal_toReal hpt]
      exact hvn.trans_lt (by rwa [eLpNorm_ennreal_formula hFm hp0 hpt])
    have hM := (hA v hvr).1
    have hMm : AEMeasurable (ballMax v) volume :=
      (AN06.Maximal.centeredBallMaximal_measurable d hd v).aemeasurable
    change (∫⁻ x, ballMax v x ^ p.toReal) ^ (1 / p.toReal) ≤
      (A : ℝ≥0∞) * eLpNorm v (ENNReal.ofReal p.toReal) volume at hM
    rw [ENNReal.ofReal_toReal hpt, hvn, ← eLpNorm_ennreal_formula hMm hp0 hpt] at hM
    have hGm : AEMeasurable G volume := AEMeasurable.iSup fun j =>
      (AN06.Maximal.centeredBallMaximal_measurable d hd (f j)).aemeasurable
    refine (eLpNorm_mono_enorm hGm.aestronglyMeasurable ?_).trans hM
    intro x
    simp only [enorm_eq_self]
    refine iSup_le fun j => ballMax_mono_enorm ?_ x
    filter_upwards [hFfin] with y hy
    rw [show ‖v y‖ₑ = F y from Real.enorm_toReal hy.ne]
    exact le_iSup (fun j : ℤ => ‖f j y‖ₑ) j
  · have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
    have hqR : 1 < q.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hqt).mpr hq
    have hFS : Specs.AN06.Maximal.VectorMaximalEstimate (fun f =>
        Specs.AN06.Maximal.centeredBallMaximal f) :=
      AN06.Maximal.vectorFeffermanStein.2.2.1
    obtain ⟨A, hA⟩ := hFS d hd p.toReal q.toReal hpR hqR
    refine ⟨A, fun f hf => ?_⟩
    simp only [count_norm_finite _ hq0 hqt]
    let F := Specs.AN06.Maximal.vectorMagnitude q.toReal (fun j x => ‖f j x‖ₑ)
    let G := Specs.AN06.Maximal.vectorMagnitude q.toReal (ballMax ∘ f)
    change eLpNorm F p volume < ⊤ → eLpNorm G p volume ≤ _ * eLpNorm F p volume
    intro hF
    have hFm : AEMeasurable F volume :=
      (AEMeasurable.tsum fun j => (hf j).enorm.pow_const _).pow_const _
    rw [eLpNorm_ennreal_formula hFm hp0 hpt] at hF ⊢
    have hFmom := (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hpR0)).mp hF
    obtain ⟨hGm, _, hG⟩ := hA f hf hFmom
    have hGm' : Measurable G := hGm
    rw [eLpNorm_ennreal_formula hGm'.aemeasurable hp0 hpt]
    exact hG

private theorem eLpNorm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) (p : ℝ≥0∞) :
    eLpNorm (fun x => f x ^ (2 : ℕ)) p μ = (eLpNorm f (p * 2) μ) ^ (2 : ℕ) := by
  simpa only [enorm_eq_self, ← ENNReal.rpow_natCast, Nat.cast_ofNat, ENNReal.ofReal_ofNat]
    using eLpNorm_enorm_rpow (p := p) f hf.aestronglyMeasurable (q := 2) (by norm_num)

private def rootWeight (s : ℝ) (j : ℤ) : ℝ :=
  Real.sqrt ((2 : ℝ) ^ ((j : ℝ) * s))

private theorem rootWeight_sq (s : ℝ) (j : ℤ) :
    ENNReal.ofReal (rootWeight s j) ^ (2 : ℕ) = dyadicWeight s j := by
  rw [rootWeight, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity), dyadicWeight]

private def rootInput (s : ℝ) (g : ℤ → Euclidean d → ℂ)
    (j : ℤ) (x : Euclidean d) : ℂ :=
  (rootWeight s j * Real.sqrt ‖g j x‖ : ℝ)

private theorem rootInput_continuous {g : ℤ → Euclidean d → ℂ} (s : ℝ) (j : ℤ)
    (hg : Continuous (g j)) : Continuous (rootInput s g j) := by
  unfold rootInput
  fun_prop

private theorem rootInput_enorm (s : ℝ) (g : ℤ → Euclidean d → ℂ)
    (j : ℤ) (x : Euclidean d) :
    ‖rootInput s g j x‖ₑ = ENNReal.ofReal (rootWeight s j) * ‖Real.sqrt ‖g j x‖‖ₑ := by
  have hW : 0 ≤ rootWeight s j := Real.sqrt_nonneg _
  simp only [rootInput, ← ofReal_norm, Complex.norm_real, norm_mul,
    Real.norm_eq_abs, abs_of_nonneg hW, ENNReal.ofReal_mul hW]

private theorem rootInput_sq (s : ℝ) (g : ℤ → Euclidean d → ℂ) (j : ℤ) (x : Euclidean d) :
    ‖rootInput s g j x‖ₑ ^ (2 : ℕ) = dyadicWeight s j * ‖g j x‖ₑ := by
  rw [rootInput_enorm, mul_pow, Real.enorm_of_nonneg (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (norm_nonneg _),
    ← ofReal_norm, rootWeight_sq]

private theorem ballMax_rootInput {g : ℤ → Euclidean d → ℂ} (s : ℝ) (j : ℤ)
    (x : Euclidean d) :
    ballMax (rootInput s g j) x ^ (2 : ℕ) =
      dyadicWeight s j * ballMax (fun y => Real.sqrt ‖g j y‖) x ^ (2 : ℕ) := by
  have hsc : ballMax (rootInput s g j) x = ENNReal.ofReal (rootWeight s j) *
      ballMax (fun y => Real.sqrt ‖g j y‖) x := by
    change (⨆ r : ℝ, ⨆ (_ : 0 < r),
        (∫⁻ y in ball x r, ‖rootInput s g j y‖ₑ) / volume (ball x r)) =
      ENNReal.ofReal (rootWeight s j) * (⨆ r : ℝ, ⨆ (_ : 0 < r),
        (∫⁻ y in ball x r, ‖Real.sqrt ‖g j y‖‖ₑ) / volume (ball x r))
    simp_rw [rootInput_enorm, ENNReal.mul_iSup]
    congr 1
    funext r
    congr 1
    funext _
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_div_assoc]
  rw [hsc, mul_pow, rootWeight_sq]

private theorem enorm_le_peetre (j : ℤ) (a : ℝ) (f : Euclidean d → ℂ) (x : Euclidean d) :
    ‖f x‖ₑ ≤ peetre j a f x := by
  change ‖f x‖ₑ ≤ ⨆ y : Euclidean d,
    ENNReal.ofReal (‖f (x - y)‖ / (1 + (2 : ℝ) ^ j * ‖y‖) ^ a)
  simpa only [sub_zero, norm_zero, mul_zero, add_zero, Real.one_rpow, div_one, ofReal_norm]
    using (le_iSup (fun y : Euclidean d =>
      ENNReal.ofReal (‖f (x - y)‖ / (1 + (2 : ℝ) ^ j * ‖y‖) ^ a)) 0)

theorem triebelLizorkinEstimate :
    Specs.FourierAN06.Scales.MixedKernelBounds.triebelLizorkinEstimateType := by
  classical
  intro d hd s C hC N p q hp hpt hq B
  let a : ℝ := 2 * (d : ℝ) + 1
  have ha : 2 * (d : ℝ) < a := by dsimp [a]; linarith
  obtain ⟨H, hH, hpeetre⟩ := PeetreMaximal.bandLimitedEstimate d hd a C ha hC
  obtain ⟨m, hm⟩ := PeetreMaximal.uniformKernelEstimate d hd a ha
  let b : ℝ := max (B 0 0 : ℝ) (B m 0 : ℝ)
  have hb : 0 ≤ b := (NNReal.coe_nonneg _).trans (le_max_left _ _)
  obtain ⟨U, hU, hconv⟩ := hm b hb
  have hp1 : 1 ≤ p := Fact.out
  have hp2 : 1 < p * 2 := by
    calc
      (1 : ℝ≥0∞) < 2 := by norm_num
      _ = 1 * 2 := (one_mul _).symm
      _ ≤ p * 2 := by gcongr
  have hq2 : 1 < q * 2 := by
    calc
      (1 : ℝ≥0∞) < 2 := by norm_num
      _ = 1 * 2 := (one_mul _).symm
      _ ≤ q * 2 := by gcongr
  have hp2t : p * 2 ≠ ⊤ :=
    (ENNReal.mul_lt_top hpt (by finiteness)).ne
  obtain ⟨K, hK⟩ := vector_maximal_norm hd hp2 hp2t hq2
  let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hS : 0 < S.card := Finset.card_pos.mpr ⟨0, Finset.mem_Icc.mpr (by constructor <;> omega)⟩
  let W := bandWeight s N
  have hW : 0 < W := bandWeight_pos s N
  let D : ℝ≥0 := W * U.toNNReal * H.toNNReal
  have hD : 0 < D := mul_pos (mul_pos hW (Real.toNNReal_pos.mpr hU)) (Real.toNNReal_pos.mpr hH)
  let A : ℝ≥0 := (S.card : ℝ≥0) * D * (1 + K) ^ (2 : ℕ)
  have hA : 0 < A := by positivity
  refine ⟨A, hA, fun I L g hL _ hgs hg hfreq => ?_⟩
  let V := rootInput s g
  let P : Euclidean d → ℝ≥0∞ := fun x => eLpNorm (fun j => ‖V j x‖ₑ) (q * 2) Measure.count
  let Q : Euclidean d → ℝ≥0∞ := fun x => eLpNorm (fun j => ballMax (V j) x) (q * 2) Measure.count
  have hVm (j : ℤ) : Measurable (V j) :=
    (rootInput_continuous s j (hgs j).continuous).measurable
  have hPm : AEMeasurable P volume :=
    count_norm_aemeasurable (fun j => (hVm j).aemeasurable.enorm) (zero_lt_one.trans hq2).ne'
  have hQm : AEMeasurable Q volume :=
    count_norm_aemeasurable (fun j => (AN06.Maximal.centeredBallMaximal_measurable d hd (V j)).aemeasurable)
      (zero_lt_one.trans hq2).ne'
  change triebelLizorkinNorm p q s (bandConvolution I N L g) ≤ (A : ℝ≥0∞) * triebelLizorkinNorm p q s g
  have hin : triebelLizorkinNorm p q s g = eLpNorm P (p * 2) volume ^ (2 : ℕ) := by
    rw [← eLpNorm_sq hPm p]
    change eLpNorm (fun x => eLpNorm (fun j => dyadicWeight s j * ‖g j x‖ₑ)
      q Measure.count) p volume = _
    congr 1
    funext x
    simp_rw [← rootInput_sq]
    exact eLpNorm_sq (measurable_of_countable _).aemeasurable q
  by_cases hfin : eLpNorm P (p * 2) volume < ⊤; swap
  · have htop : eLpNorm P (p * 2) volume = ⊤ := top_le_iff.mp (le_of_not_gt hfin)
    rw [hin, htop, ENNReal.top_pow (by decide), ENNReal.mul_top (by exact_mod_cast hA.ne')]
    exact le_top
  have hQ := hK V (fun j => (hVm j).aemeasurable) hfin
  have hpoints (k r : ℤ) (hr : r ∈ S) (x : Euclidean d) :
      dyadicWeight s k * ‖conv (scaledKernel (k + r) (L k r)) (g (k + r)) x‖ₑ ≤
        (D : ℝ≥0∞) * ballMax (V (k + r)) x ^ (2 : ℕ) := by
    let j := k + r
    obtain ⟨u, hue, hus, hub, hu⟩ := hpeetre j p ((hg j).toLp (g j)) (hfreq j)
    have hug : u = g j :=
      (hus.continuous.ae_eq_iff_eq volume (hgs j).continuous).mp
        (hue.trans (MemLp.coeFn_toLp (hg j)))
    rw [hug] at hub hu
    have hconv' := hconv j (L k r) ((hL 0 0 k r).trans (le_max_left _ _))
      ((hL m 0 k r).trans (le_max_right _ _)) (g j) (hgs j).continuous hub x
    have hsingle : ‖conv (scaledKernel j (L k r)) (g j) x‖ₑ ≤
        ENNReal.ofReal U * (ENNReal.ofReal H * ballMax (fun y => Real.sqrt ‖g j y‖) x ^ (2 : ℕ)) :=
      (enorm_le_peetre _ _ _ _).trans (hconv'.trans (by gcongr; exact (hu x).2))
    change dyadicWeight s k * ‖conv (scaledKernel j (L k r)) (g j) x‖ₑ ≤
      (D : ℝ≥0∞) * ballMax (V j) x ^ (2 : ℕ)
    rw [show V = rootInput s g from rfl, ballMax_rootInput s j]
    dsimp [D]
    simp only [ENNReal.ofNNReal_toNNReal]
    exact (mul_le_mul' (dyadicWeight_le (s := s) hr k) hsingle).trans_eq (by
      ac_rfl)
  have hband (x : Euclidean d) :
      eLpNorm (fun k => dyadicWeight s k * ‖bandConvolution I N L g k x‖ₑ) q Measure.count ≤
        ((S.card : ℝ≥0∞) * D) * Q x ^ (2 : ℕ) := by
    rw [← eLpNorm_sq (μ := Measure.count) (f := fun j => ballMax (V j) x)
      (measurable_of_countable _).aemeasurable q]
    apply count_norm_band hq S
    intro k
    by_cases hk : k ∈ I
    · simp only [Specs.FourierAN06.Scales.MixedKernelBounds.bandConvolution, ite_eq_left hk]
      calc
        _ ≤ dyadicWeight s k * ∑ r ∈ S, ‖conv (scaledKernel (k + r) (L k r)) (g (k + r)) x‖ₑ :=
          mul_le_mul_right (enorm_sum_le S _) _
        _ = ∑ r ∈ S, dyadicWeight s k * ‖conv (scaledKernel (k + r) (L k r)) (g (k + r)) x‖ₑ :=
          Finset.mul_sum ..
        _ ≤ _ := Finset.sum_le_sum fun r hr => hpoints k r hr x
    · simp [Specs.FourierAN06.Scales.MixedKernelBounds.bandConvolution, hk]
  have hout (k : ℤ) : AEStronglyMeasurable (bandConvolution I N L g k) volume := by
    by_cases hk : k ∈ I
    · have heq : bandConvolution I N L g k = fun x =>
          ∑ r ∈ S, conv (scaledKernel (k + r) (L k r)) (g (k + r)) x := by
        simp [Specs.FourierAN06.Scales.MixedKernelBounds.bandConvolution, hk, S]
      rw [heq]
      apply S.aestronglyMeasurable_fun_sum
      intro r _
      exact (AN06.Convolution.young hd 1 p p le_rfl hp1 hp1 (by simp)
        (scaledKernel (k + r) (L k r)) (g (k + r))
        (scaledKernel_memLp_one (k + r) (L k r)) (hg (k + r))).2.1.aestronglyMeasurable
    · have heq : bandConvolution I N L g k = 0 := by
        simp [Specs.FourierAN06.Scales.MixedKernelBounds.bandConvolution, hk]
      rw [heq]
      exact aestronglyMeasurable_const
  have hbound :
      triebelLizorkinNorm p q s (bandConvolution I N L g) ≤
        ((S.card : ℝ≥0∞) * D) * eLpNorm Q (p * 2) volume ^ (2 : ℕ) := by
    rw [← eLpNorm_sq hQm p, ← eLpNorm_const_mul_ennreal (hQm.pow_const 2 |>.aestronglyMeasurable)]
    change eLpNorm (fun x => eLpNorm (fun k => dyadicWeight s k *
      ‖bandConvolution I N L g k x‖ₑ) q Measure.count) p volume ≤ _
    have hmeas := count_norm_aemeasurable
      (fun k => (hout k).aemeasurable.enorm.const_mul (dyadicWeight s k))
      (zero_lt_one.trans_le hq).ne'
    exact eLpNorm_mono_enorm hmeas.aestronglyMeasurable (by simpa only [enorm_eq_self] using hband)
  rw [hin]
  refine hbound.trans ?_
  have hQ' : eLpNorm Q (p * 2) volume ≤ (1 + (K : ℝ≥0∞)) * eLpNorm P (p * 2) volume :=
    hQ.trans (by gcongr; exact le_add_of_nonneg_left bot_le)
  have hQsq := pow_le_pow_left₀ (bot_le : 0 ≤ eLpNorm Q (p * 2) volume) hQ' (2 : ℕ)
  rw [mul_pow] at hQsq
  calc
    _ ≤ ((S.card : ℝ≥0∞) * D) *
        ((1 + (K : ℝ≥0∞)) ^ (2 : ℕ) * eLpNorm P (p * 2) volume ^ (2 : ℕ)) :=
      mul_le_mul_right hQsq _
    _ = _ := by
      simp only [A, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_add, ENNReal.coe_one,
        ENNReal.coe_natCast, mul_assoc]

end

end FourierAN06.Scales.MixedKernelBounds
