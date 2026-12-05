import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Oscillatory.HormanderMultiplier
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Oscillatory.SobolevMultiplierKernels
import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.ConvolutionBounds
import MathGenome.Internal.FourierSobolev.P102.U3.Mihlin

/-! The Hörmander multiplier theorem for the localized fractional Sobolev condition. -/

noncomputable section

open MeasureTheory Filter Set
open scoped FourierTransform Topology ENNReal NNReal

namespace FourierAN06.Oscillatory.HormanderMultiplier

open Specs.AN06.Fourier (Euclidean L2 l2Fourier)
open Specs.AN06.Multipliers.Mihlin
  (IsCutoff HasL2Symbol annularSymbol inverseKernel dilatedKernel finiteKernel)
open P102.U2.CZWeak (Operator Extension Compatible WeakBound CoreBound)
open P102.U2.CZLpData (Exponent StrongOperator Agrees PairwiseCompatible EndpointCompatible)
open P102.U3.Mihlin (scale block scales finiteSymbol scale_pos scale_neg scale_mono
  block_eq_sub norm_scale_neg ae_ne_zero)
open SobolevSymbolData (symbolSobolevBound annularSymbol_memLp)
open SobolevMultiplierKernels (localizedKernelEstimates finiteKernelHormander)

/-- A nonzero block can only contribute between adjacent bounding radii. -/
private theorem block_support {d : ℕ} {χ : Euclidean d → ℝ} (hχ : IsCutoff χ)
    {j : ℤ} {x : Euclidean d} (hx : block χ j x ≠ 0) :
    scale (j - 1) < ‖x‖ ∧ ‖x‖ < scale (j + 1) := by
  have hs : scale j = scale (j - 1) * 2 := by
    rw [← P102.U3.Mihlin.scale_one, ← P102.U3.Mihlin.scale_add]
    congr 1
    omega
  have ht : scale (j + 1) = scale j * 2 := by
    rw [P102.U3.Mihlin.scale_add, P102.U3.Mihlin.scale_one]
  have hz (z : Euclidean d) :
      ‖(2 : ℝ) • z‖ = 2 * ‖z‖ := by simp [norm_smul]
  constructor
  · by_contra! h
    have hsmall : ‖scale (-j) • x‖ ≤ 1 / 2 := by
      rw [norm_scale_neg, div_le_iff₀ (scale_pos j), hs]
      linarith
    apply hx
    change χ (scale (-j) • x) - χ ((2 : ℝ) • (scale (-j) • x)) = 0
    rw [hχ.2.2.1 _ (by linarith), hχ.2.2.1 _ (by rw [hz]; linarith), sub_self]
  · by_contra! h
    have hlarge : 2 ≤ ‖scale (-j) • x‖ := by
      rw [norm_scale_neg, le_div_iff₀ (scale_pos j)]
      simpa only [ht, mul_comm] using h
    apply hx
    change χ (scale (-j) • x) - χ ((2 : ℝ) • (scale (-j) • x)) = 0
    rw [hχ.2.2.2 _ hlarge, hχ.2.2.2 _ (by rw [hz]; linarith), sub_self]

private theorem block_support_pair {d : ℕ} {χ : Euclidean d → ℝ} (hχ : IsCutoff χ)
    (x : Euclidean d) (hx : x ≠ 0) : ∃ k : ℤ,
    scale k ≤ ‖x‖ ∧ ‖x‖ < scale (k + 1) ∧
      ∀ j, block χ j x ≠ 0 → j = k ∨ j = k + 1 := by
  obtain ⟨k, hk, hk'⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr hx)
    (by norm_num : (1 : ℝ) < 2)
  refine ⟨k, hk, hk', fun j hj => ?_⟩
  obtain ⟨hl, hr⟩ := block_support hχ hj
  by_contra! h
  rcases lt_or_gt_of_ne h.1 with hlt | hgt
  · exact (not_lt_of_ge ((scale_mono (by omega : j + 1 ≤ k)).trans hk)) hr
  · have hle : k + 1 ≤ j - 1 := by omega
    exact (not_lt_of_ge (hk'.le.trans (scale_mono hle))) hl

private theorem finite_block_bound {d : ℕ} {χ : Euclidean d → ℝ} {D : ℝ}
    (hχ : IsCutoff χ) (hD : 0 ≤ D) (hb : ∀ x, ‖χ x‖ ≤ D)
    (J : Finset ℤ) (x : Euclidean d) :
    ‖∑ j ∈ J, block χ j x‖ ≤ 4 * D := by
  classical
  by_cases hx : x = 0
  · subst x
    simp [P102.U3.Mihlin.block_zero_frequency, hD]
  obtain ⟨k, _, _, hk⟩ := block_support_pair hχ x hx
  let I := J.filter (fun j => block χ j x ≠ 0)
  have hI : I ⊆ ({k, k + 1} : Finset ℤ) := by
    intro j hj
    simpa using hk j (Finset.mem_filter.mp hj).2
  have hcard : I.card ≤ 2 := (Finset.card_le_card hI).trans (by simp)
  have he : ∑ j ∈ I, block χ j x = ∑ j ∈ J, block χ j x := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj hj'
    by_contra hn
    exact hj' (Finset.mem_filter.mpr ⟨hj, hn⟩)
  rw [← he]
  calc
    _ ≤ ∑ j ∈ I, ‖block χ j x‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ I, (2 * D) := Finset.sum_le_sum fun j _ => by
      rw [block_eq_sub]
      have hleft := hb (scale (-j) • x)
      have hright := hb (scale (-(j - 1)) • x)
      exact (norm_sub_le _ _).trans (by linarith)
    _ ≤ 4 * D := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard' : (I.card : ℝ) ≤ 2 := by exact_mod_cast hcard
      nlinarith

/-- On each nonzero frequency the two contributing blocks telescope exactly. -/
private theorem finite_symbol_eventually {d : ℕ} {χ : Euclidean d → ℝ}
    (hχ : IsCutoff χ) (m : Euclidean d → ℂ) (x : Euclidean d) (hx : x ≠ 0) :
    ∀ᶠ M : ℕ in atTop, finiteSymbol χ m (scales M) x = m x := by
  classical
  obtain ⟨k, hk, hk', hsupport⟩ := block_support_pair hχ x hx
  have hsmall : χ (scale (-(k + 1)) • x) = 1 := by
    apply hχ.2.2.1
    rw [norm_scale_neg, div_le_one (scale_pos _)]
    exact hk'.le
  have hlarge : χ (scale (-(k - 1)) • x) = 0 := by
    apply hχ.2.2.2
    rw [norm_scale_neg, le_div_iff₀ (scale_pos _)]
    have he : scale k = scale (k - 1) * 2 := by
      rw [← P102.U3.Mihlin.scale_one, ← P102.U3.Mihlin.scale_add]
      congr 1
      omega
    linarith
  filter_upwards [eventually_ge_atTop (k.natAbs + 1)] with M hM
  have hsub : ({k, k + 1} : Finset ℤ) ⊆ scales M := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [scales, Finset.mem_Icc]
    have hkabs : (k.natAbs : ℤ) + 1 ≤ (M : ℤ) := by exact_mod_cast hM
    rcases hj with rfl | rfl <;> omega
  have he : ∑ j ∈ ({k, k + 1} : Finset ℤ), block χ j x =
      ∑ j ∈ scales M, block χ j x := by
    apply Finset.sum_subset hsub
    intro j _ hj
    by_contra hn
    exact hj (by simpa using hsupport j hn)
  have ht : ∑ j ∈ ({k, k + 1} : Finset ℤ), block χ j x = 1 := by
    rw [Finset.sum_insert (by simp), Finset.sum_singleton,
      block_eq_sub, block_eq_sub]
    rw [show k + 1 - 1 = k by omega, hlarge, hsmall]
    ring
  simp [finiteSymbol, ← he, ht]

private theorem multiplier_exists {d : ℕ} {b : Euclidean d → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hb : AEStronglyMeasurable b volume)
    (hbound : ∀ᵐ ξ ∂volume, ‖b ξ‖ ≤ B) :
    ∃ T : Operator d, HasL2Symbol T b ∧ ‖T‖ ≤ B := by
  let hTop := memLp_top_of_bound hb B hbound
  let M := (ContinuousLinearMap.mul ℂ ℂ).holderL volume (⊤ : ℝ≥0∞) 2 2 (hTop.toLp b)
  let F := l2Fourier d
  let T := F.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    M ∘L F.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨T, ?_, ?_⟩
  · intro f
    change (F (F.symm (M (F f))) : Euclidean d → ℂ) =ᵐ[volume] _
    rw [F.apply_symm_apply]
    filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder
      (hTop.toLp b) (F f) (r := 2), hTop.coeFn_toLp] with ξ hξ hbξ
    simpa only [M, ContinuousLinearMap.holderL_apply_apply,
      ContinuousLinearMap.mul_apply', hbξ] using hξ
  · apply ContinuousLinearMap.opNorm_le_bound _ hB
    intro f
    change ‖F.symm (M (F f))‖ ≤ B * ‖f‖
    rw [F.symm.norm_map, ← F.norm_map f]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder
      (hTop.toLp b) (F f) (r := 2), hTop.coeFn_toLp, hbound] with ξ hξ hbξ hbd
    change ‖M (F f) ξ‖ ≤ B * ‖F f ξ‖
    have he : M (F f) ξ = b ξ * F f ξ := by
      simpa only [M, ContinuousLinearMap.holderL_apply_apply,
        ContinuousLinearMap.mul_apply', hbξ] using hξ
    rw [he, norm_mul]
    exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)

private theorem inverse_fourier_ae {d : ℕ} {a : Euclidean d → ℂ}
    (ha : MemLp a 2 volume) (ha1 : Integrable a) (hK : Integrable (𝓕⁻ a)) :
    𝓕 (𝓕⁻ a) =ᵐ[volume] a := by
  let ai : L2 d := 𝓕⁻ (ha.toLp a)
  have h : (ai : Euclidean d → ℂ) =ᵐ[volume] 𝓕⁻ a :=
    (P102.U3.Plancherel.inverse_compatibility (V := Euclidean d) (H := ℂ)).2 a ha ha1
  have hi := P102.U3.Plancherel.fourier_ae_integral ai (hK.congr h.symm)
  have he : (𝓕 ai : L2 d) = ha.toLp a := (l2Fourier d).apply_symm_apply _
  rw [he] at hi
  have hh : 𝓕 (𝓕⁻ a) =ᵐ[volume] 𝓕 (ai : Euclidean d → ℂ) :=
    Eventually.of_forall fun ξ => (Real.fourier_congr_ae h ξ).symm
  exact hh.trans (hi.symm.trans ha.coeFn_toLp)

private theorem finite_kernel_fourier_ae {d : ℕ} {χ : Euclidean d → ℝ}
    {m : Euclidean d → ℂ} (hχ : IsCutoff χ) (hm : MemLp m ∞ volume)
    (hL : ∀ j, Integrable (inverseKernel χ m j)) (J : Finset ℤ) :
    𝓕 (finiteKernel χ m J) =ᵐ[volume] finiteSymbol χ m J := by
  have hi (j : ℤ) : Integrable (dilatedKernel χ m j) :=
    ((hL j).comp_smul (scale_pos j).ne').smul (scale j ^ d)
  have hpiece (j : ℤ) : 𝓕 (dilatedKernel χ m j) =ᵐ[volume]
      fun ξ => m ξ * (block χ j ξ : ℂ) := by
    have he := inverse_fourier_ae (annularSymbol_memLp hχ hm j 2)
      (memLp_one_iff_integrable.mp (annularSymbol_memLp hχ hm j 1)) (hL j)
    have hmap := (Measure.quasiMeasurePreserving_smul (volume : Measure (Euclidean d))
      (scale_pos (-j)).ne').ae_eq_comp he
    filter_upwards [hmap] with ξ hξ
    change 𝓕 (inverseKernel χ m j) (scale (-j) • ξ) =
      annularSymbol χ m j (scale (-j) • ξ) at hξ
    change 𝓕 (fun x => (scale j ^ d : ℝ) • inverseKernel χ m j (scale j • x)) ξ = _
    rw [P102.U3.Mihlin.fourier_normalized_dilation _ (scale_pos j), ← scale_neg, hξ]
    exact P102.U3.Mihlin.annularSymbol_rescale χ m j ξ
  filter_upwards [ae_all_iff.mpr hpiece] with ξ hξ
  have hsum : 𝓕 (finiteKernel χ m J) ξ = ∑ j ∈ J, 𝓕 (dilatedKernel χ m j) ξ := by
    simp only [Real.fourier_eq, finiteKernel, Finset.smul_sum]
    apply integral_finsetSum
    intro j _
    exact (Real.fourierIntegral_convergent_iff ξ).mpr (hi j)
  rw [hsum, finiteSymbol, Complex.ofReal_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => hξ j


private theorem normalized_symbol_bound {d : ℕ} {m : Euclidean d → ℂ} {A : ℝ}
    (hA : 0 < A) (hmA : ∀ᵐ ξ ∂volume, ‖m ξ‖ ≤ A) :
    ∀ᵐ ξ ∂volume, ‖((A⁻¹ : ℝ) : ℂ) * m ξ‖ ≤ 1 := by
  filter_upwards [hmA] with ξ hξ
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hξ (by positivity : 0 ≤ A⁻¹)).trans_eq
    (inv_mul_cancel₀ hA.ne')

/-- Realize the normalized finite multiplier by the actual integrable kernel.
Its Fourier transform only needs to agree almost everywhere with the rough symbol. -/
private theorem normalized_finite_multiplier {d : ℕ} {χ : Euclidean d → ℝ}
    {m : Euclidean d → ℂ} {A : ℝ} (hA : 0 < A)
    (hχ : IsCutoff χ) (hm : AEStronglyMeasurable m volume) (hmA : ∀ᵐ ξ ∂volume, ‖m ξ‖ ≤ A)
    {B : ℝ≥0} (hB : ∀ J : Finset ℤ, ∀ ξ : Euclidean d,
      ‖∑ j ∈ J, block χ j ξ‖ ≤ (B : ℝ))
    {H : ℝ≥0} (J : Finset ℤ)
    (hK : Integrable (finiteKernel χ m J))
    (hF : 𝓕 (finiteKernel χ m J) =ᵐ[volume] finiteSymbol χ m J)
    (hDiff : ∀ h : Euclidean d, h ≠ 0 →
      IntegrableOn (fun x => ‖finiteKernel χ m J (x - h) - finiteKernel χ m J x‖)
        {x | 2 * ‖h‖ < ‖x‖} ∧
      (∫ x in {x | 2 * ‖h‖ < ‖x‖}, ‖finiteKernel χ m J (x - h) - finiteKernel χ m J x‖)
        ≤ (H : ℝ) * A) :
    ∃ U : Operator d, HasL2Symbol U (finiteSymbol χ (fun ξ => ((A⁻¹ : ℝ) : ℂ) * m ξ) J) ∧
      ‖U‖ ≤ (B : ℝ) ∧
      P102.U2.CZWeak.KernelHypotheses U
        (((A⁻¹ : ℝ) : ℂ) • finiteKernel χ m J) H := by
  let n : Euclidean d → ℂ := fun ξ => ((A⁻¹ : ℝ) : ℂ) * m ξ
  let K : Euclidean d → ℂ := finiteKernel χ m J
  let Kn : Euclidean d → ℂ := ((A⁻¹ : ℝ) : ℂ) • K
  have hn : ∀ᵐ ξ ∂volume, ‖n ξ‖ ≤ 1 := normalized_symbol_bound hA hmA
  have hc : Continuous (fun ξ : Euclidean d => ((∑ j ∈ J, block χ j ξ : ℝ) : ℂ)) := by
    have hχcont : Continuous χ := hχ.1.continuous
    apply Complex.continuous_ofReal.comp
    exact continuous_finsetSum J fun j _ => by
      unfold block P102.U3.Mihlin.annulus
      fun_prop
  obtain ⟨U, hU, hUnorm⟩ := multiplier_exists B.coe_nonneg
    ((hm.const_mul ((A⁻¹ : ℝ) : ℂ)).mul hc.aestronglyMeasurable) (b := finiteSymbol χ n J) (by
      filter_upwards [hn] with ξ hξ
      rw [finiteSymbol, norm_mul, Complex.norm_real]
      simpa using mul_le_mul hξ (hB J ξ) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1))
  have hKn : Integrable Kn := hK.smul _
  have hKnF : 𝓕 Kn =ᵐ[volume] finiteSymbol χ n J := by
    filter_upwards [hF] with ξ hξ
    change 𝓕 Kn ξ = _
    have he : 𝓕 Kn ξ = ((A⁻¹ : ℝ) : ℂ) • 𝓕 K ξ :=
      congrFun (VectorFourier.fourierIntegral_const_smul _ _ _ K ((A⁻¹ : ℝ) : ℂ)) ξ
    rw [he, show 𝓕 K ξ = _ from hξ]
    simp [finiteSymbol, n, mul_assoc]
  have hrep (f : L2 d) :
      (U f : Euclidean d → ℂ) =ᵐ[volume] fun x => ∫ y, Kn (x - y) * f y :=
    (P102.U3.Mihlin.convolution_representation_of_multiplier hKn (fun _ => rfl) U
      (fun f => (hU f).trans (hKnF.symm.mono fun ξ hξ =>
        congrArg (· * (l2Fourier d f) ξ) hξ)) f).2
  refine ⟨U, hU, hUnorm, hKn.locallyIntegrable.locallyIntegrableOn _, ?_, ?_⟩
  · intro f h2 S _ _
    filter_upwards [hrep (h2.toLp f)] with x hx
    intro _
    rw [hx]
    apply integral_congr_ae
    exact h2.coeFn_toLp.mono fun y hy => congrArg (Kn (x - y) * ·) hy
  · intro h hh
    obtain ⟨hi, hb⟩ := hDiff h hh
    have he (x : Euclidean d) :
        ‖Kn (x - h) - Kn x‖ₑ = ENNReal.ofReal (A⁻¹) * ‖K (x - h) - K x‖ₑ := by
      change ‖((A⁻¹ : ℝ) : ℂ) • K (x - h) - ((A⁻¹ : ℝ) : ℂ) • K x‖ₑ = _
      rw [← smul_sub, enorm_smul, ← ofReal_norm, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    change (∫⁻ x in {x : Euclidean d | 2 * ‖h‖ < ‖x‖}, ‖Kn (x - h) - Kn x‖ₑ) ≤ _
    simp_rw [he, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have he' :
        (∫⁻ x in {x : Euclidean d | 2 * ‖h‖ < ‖x‖}, ‖K (x - h) - K x‖ₑ) =
          ENNReal.ofReal (∫ x in {x : Euclidean d | 2 * ‖h‖ < ‖x‖}, ‖K (x - h) - K x‖) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => norm_nonneg _)]
      simp only [ofReal_norm]
      rfl
    rw [he', ← ENNReal.ofReal_mul (by positivity)]
    have hbound : A⁻¹ * (∫ x in {x : Euclidean d | 2 * ‖h‖ < ‖x‖}, ‖K (x - h) - K x‖)
        ≤ (H : ℝ) := by
      calc
        _ ≤ A⁻¹ * ((H : ℝ) * A) := mul_le_mul_of_nonneg_left hb (by positivity)
        _ = H := by rw [mul_left_comm, inv_mul_cancel₀ hA.ne', mul_one]
    simpa using ENNReal.ofReal_le_ofReal hbound

private theorem finite_multiplier_tendsto {d : ℕ} (hd : 1 ≤ d)
    {χ : Euclidean d → ℝ} (hχ : IsCutoff χ)
    {m : Euclidean d → ℂ} {B : ℝ≥0}
    (hm : ∀ᵐ ξ ∂volume, ‖m ξ‖ ≤ 1)
    (hB : ∀ J : Finset ℤ, ∀ ξ : Euclidean d, ‖∑ j ∈ J, block χ j ξ‖ ≤ (B : ℝ))
    {T : Operator d} {U : ℕ → Operator d}
    (hT : HasL2Symbol T m) (hU : ∀ M, HasL2Symbol (U M) (finiteSymbol χ m (scales M)))
    (f : L2 d) : Tendsto (fun M => U M f) atTop (𝓝 (T f)) := by
  let F := l2Fourier d
  let b : ℝ := B + 1
  have hconv : Tendsto (fun M => F (U M f)) atTop (𝓝 (F (T f))) := by
    apply P102.U3.Mihlin.tendsto_L2_of_dominated_eventually_eq _ _
      (fun ξ => (b : ℂ) * (F f) ξ) ((Lp.memLp (F f)).const_mul (b : ℂ))
    · intro M
      filter_upwards [hU M f, hT f, hm] with ξ huf htf hξ
      change (F (U M f) : Euclidean d → ℂ) ξ = _ at huf
      change (F (T f) : Euclidean d → ℂ) ξ = _ at htf
      rw [huf, htf, ← sub_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ b by dsimp [b]; positivity)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hfin : ‖finiteSymbol χ m (scales M) ξ‖ ≤ (B : ℝ) := by
        rw [finiteSymbol, norm_mul, Complex.norm_real]
        simpa using mul_le_mul hξ (hB (scales M) ξ) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      exact (norm_sub_le _ _).trans (add_le_add hfin hξ)
    · filter_upwards [ae_all_iff.mpr (fun M => hU M f), hT f, ae_ne_zero d hd]
        with ξ huf htf hne
      filter_upwards [finite_symbol_eventually hχ m ξ hne] with M hM
      exact (huf M).trans ((congrArg (· * F f ξ) hM).trans htf.symm)
  have hh := F.symm.continuous.tendsto (F (T f)) |>.comp hconv
  change Tendsto (fun M => F.symm (F (U M f))) atTop (𝓝 (F.symm (F (T f)))) at hh
  simpa only [F.symm_apply_apply] using hh


open ExpandedFA.SingularIntegrals.CZWeak (level_triangle measure_norm_gt_le_one
  weak_bound_of_tendstoInMeasure)

private theorem weak_core_of_shift {d : ℕ} {U : Operator d} {a C : ℝ}
    (ha : 0 ≤ a) (hC : 0 ≤ C)
    (h : CoreBound (U + (a : ℂ) • ContinuousLinearMap.id ℂ _) C) :
    CoreBound U (2 * C + 2 * a) := by
  intro f h1 h2 t ht
  let g := h2.toLp f
  let V : Operator d := U + (a : ℂ) • ContinuousLinearMap.id ℂ _
  have he : U g = V g + (-(a : ℂ)) • g := by
    change U g = (U g + (a : ℂ) • g) + (-(a : ℂ)) • g
    rw [neg_smul, add_neg_cancel_right]
  change volume {x | t < ‖U g x‖} ≤ _
  rw [he]
  apply (level_triangle (V g) ((-(a : ℂ)) • g) t).trans
  have hhalf : 0 < t / 2 := by positivity
  have hg : (↑((-(a : ℂ)) • g) : Euclidean d → ℂ) =ᵐ[volume] (-(a : ℂ)) • f :=
    (Lp.coeFn_smul _ _).trans (h2.coeFn_toLp.const_smul _)
  have hcheb :
      volume {x | t / 2 < ‖((-(a : ℂ)) • g) x‖} ≤
        ENNReal.ofReal ((2 * a) / t) * eLpNorm f 1 volume := by
    have hs : {x | t / 2 < ‖((-(a : ℂ)) • g) x‖} =ᵐ[volume]
        {x | t / 2 < ‖((-(a : ℂ)) • f) x‖} :=
      hg.mono fun x hx => by simp only [Set.mem_ofPred_eq, hx]
    rw [measure_congr hs]
    apply (measure_norm_gt_le_one volume ((-(a : ℂ)) • f) (t / 2) hhalf).trans_eq
    rw [eLpNorm_const_smul, ← mul_assoc, ← ENNReal.ofReal_inv_of_pos hhalf,
      ← ofReal_norm, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    ring
  apply (add_le_add (h f h1 h2 (t / 2) hhalf) hcheb).trans_eq
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  ring

private theorem weak_core_zero (d : ℕ) : CoreBound (0 : Operator d) 0 := by
  intro f h1 h2 t ht
  rw [zero_apply]
  apply (measure_mono_ae (t := (∅ : Set (Euclidean d))) ?_).trans (by simp)
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Euclidean d))] with x hx hxt
  change t < ‖(0 : L2 d) x‖ at hxt
  rw [hx, Pi.zero_apply, norm_zero] at hxt
  exact (ht.not_gt hxt).elim

/-- Pad the L² norm to a fixed value before invoking the convolution theorem. -/
private theorem uniform_weak_core (d : ℕ) (hd : 1 ≤ d) (H B : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (T : Operator d) (K : Euclidean d → ℂ),
      P102.U2.CZWeak.KernelHypotheses T K H → ‖T‖ ≤ (B : ℝ) → CoreBound T C := by
  obtain ⟨C₁, _, hC⟩ := AN06.SingularIntegrals.full_extension
  refine ⟨2 * C₁ d H B + 4 * B, ?_⟩
  intro T K hK hT
  rcases subsingleton_or_nontrivial (L2 d) with hsub | hnontrivial
  · have he : T = 0 := by
      apply ContinuousLinearMap.ext
      intro f
      exact Subsingleton.elim _ _
    rw [he]
    exact P102.U2.CZWeakExtension.coreBound_mono (by positivity) (weak_core_zero d)
  · obtain ⟨a, ha, haB, hnorm⟩ := P102.U3.Mihlin.exists_scalar_shift_norm T B B.coe_nonneg hT
    let V : Operator d := T + (a : ℂ) • ContinuousLinearMap.id ℂ _
    have hnn : ‖V‖₊ = B := NNReal.eq hnorm
    obtain ⟨S, _, hS, hw, _, _, _, _⟩ := hC d hd V K H
      (P102.U3.Mihlin.kernelHypotheses_add_scalar_id hK a)
    rw [hnn] at hw
    have hcore : CoreBound V (C₁ d H B) := by
      intro f h1 h2 t ht
      have hae : (S (h1.toLp f) : Euclidean d → ℂ) =ᵐ[volume]
          (V (h2.toLp f) : Euclidean d → ℂ) := by
        rw [hS f h1 h2]
        exact EventuallyEq.rfl
      have hset : {x | t < ‖V (h2.toLp f) x‖} =ᵐ[volume]
          {x | t < ‖S (h1.toLp f) x‖} :=
        hae.symm.mono fun x hx => by simp only [Set.mem_ofPred_eq, hx]
      rw [measure_congr hset]
      have he : ENNReal.ofReal ‖h1.toLp f‖ = eLpNorm f 1 volume := by
        rw [ofReal_norm, Lp.enorm_def, eLpNorm_congr_ae h1.coeFn_toLp]
      simpa only [he] using hw (h1.toLp f) t ht
    apply P102.U2.CZWeakExtension.coreBound_mono _ (weak_core_of_shift ha (by positivity) hcore)
    push_cast
    linarith

private theorem weak_core_of_limits {d : ℕ} {T : Operator d} {U : ℕ → Operator d}
    {C : ℝ} (hconv : ∀ f : L2 d, Tendsto (fun M => U M f) atTop (𝓝 (T f)))
    (hU : ∀ M, CoreBound (U M) C) : CoreBound T (2 * C) := by
  intro f h1 h2 t ht
  have he : ENNReal.ofReal ‖h1.toLp f‖ = eLpNorm f 1 volume := by
    rw [ofReal_norm, Lp.enorm_def, eLpNorm_congr_ae h1.coeFn_toLp]
  rw [← he]
  exact weak_bound_of_tendstoInMeasure
    (tendstoInMeasure_of_tendsto_Lp (hconv (h2.toLp f))) tendsto_const_nhds
    (fun M t ht => by rw [he]; exact hU M f h1 h2 t ht) t ht

private theorem weak_core_smul {d : ℕ} {T : Operator d} {A C : ℝ}
    (hA : 0 < A) (h : CoreBound T C) : CoreBound ((A : ℂ) • T) (C * A) := by
  intro f h1 h2 t ht
  have he : {x | t < ‖(((A : ℂ) • T) (h2.toLp f)) x‖} =ᵐ[volume]
      {x | t / A < ‖T (h2.toLp f) x‖} := by
    filter_upwards [Lp.coeFn_smul (A : ℂ) (T (h2.toLp f))] with x hx
    change (t < ‖((A : ℂ) • T (h2.toLp f)) x‖) = (t / A < ‖T (h2.toLp f) x‖)
    rw [hx, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA,
      div_lt_iff₀ hA, mul_comm]
  rw [measure_congr he, show C * A / t = C / (t / A) by field_simp]
  exact h f h1 h2 _ (div_pos ht hA)

private theorem agrees_smul {d : ℕ} {T : Operator d} {p : Exponent}
    {R : StrongOperator d p} (h : Agrees T p R) (a : ℂ) : Agrees (a • T) p (a • R) := by
  intro f hp h2
  simp only [smul_apply]
  exact (Lp.coeFn_smul _ _).trans (((h f hp h2).const_smul a).trans (Lp.coeFn_smul _ _).symm)


private theorem assemble_compatible_extensions {d : ℕ} (T : Operator d)
    (D : ℝ) (hD : 0 ≤ D) (hCore : CoreBound T D)
    (R : ∀ p : Exponent, StrongOperator d p) (hR : ∀ p, Agrees T p (R p)) :
    ∃ S : Extension d, Compatible T S ∧ WeakBound S (2 * D) ∧
      PairwiseCompatible R ∧ EndpointCompatible S R := by
  obtain ⟨S, hS, hw, hc, _, _, _⟩ := P102.U2.CZWeakExtension.abstract_extension d T D hD hCore
  refine ⟨S, hS, hw, ?_, ?_⟩
  · intro p q f hp hq
    exact P102.U2.CZLp.bounded_extensions_agree T p.val q.val p.lt_top.ne q.lt_top.ne
      (R p) (R q) (fun g _ h2 h => hR p g h h2) (fun g _ h2 h => hR q g h h2) f hp hq
  · intro p f h1 hp
    exact P102.U2.CZLp.strong_weak_agree T p (R p) (hR p) S hS hc f hp h1

/-- The fractional annular Sobolev bound gives a weak (1,1) extension and
compatible strong extensions on the full open range of exponents. -/
theorem hormanderMultiplier :
    Specs.FourierAN06.Oscillatory.HormanderMultiplier.hormanderMultiplierType := by
  classical
  intro d hd s hs χ hχ
  obtain ⟨D, hD⟩ := hχ.2.1.exists_bound_of_continuous hχ.1.continuous
  have hD0 := (norm_nonneg (χ 0)).trans (hD 0)
  let B : ℝ≥0 := ⟨4 * D, by positivity⟩
  have hB : ∀ J : Finset ℤ, ∀ x : Euclidean d, ‖∑ j ∈ J, block χ j x‖ ≤ (B : ℝ) :=
    finite_block_bound hχ hD0 hD
  obtain ⟨H₀, hH₀, hK⟩ := finiteKernelHormander hd hs hχ
  let H : ℝ≥0 := ⟨H₀, hH₀⟩
  obtain ⟨L, -, hL⟩ := localizedKernelEstimates hd hs hχ
  obtain ⟨W, hW⟩ := uniform_weak_core d hd H B
  obtain ⟨C, hC⟩ := P102.U3.Mihlin.uniform_cz_extension d hd H B
  refine ⟨4 * W, C, ?_⟩
  intro m hm hfinite
  let A := (symbolSobolevBound χ m s).toReal
  change symbolSobolevBound χ m s < ⊤ at hfinite
  change ∃ (T : Operator d) (S : Extension d) (R : ∀ p : Exponent, StrongOperator d p),
    HasL2Symbol T m ∧ Compatible T S ∧ WeakBound S (↑(4 * W : ℝ≥0) * A) ∧
    (∀ p, ‖R p‖ ≤ (C p : ℝ) * A) ∧
    (∀ p, Agrees T p (R p)) ∧ PairwiseCompatible R ∧ EndpointCompatible S R
  have hmA : ∀ᵐ ξ ∂volume, ‖m ξ‖ ≤ A := by
    filter_upwards [ae_le_eLpNormEssSup (f := m) (μ := volume)] with ξ hξ
    have hle : eLpNormEssSup m volume ≤ symbolSobolevBound χ m s := by
      unfold symbolSobolevBound
      exact le_self_add
    have hreal := ENNReal.toReal_mono hfinite.ne (hξ.trans hle)
    rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at hreal
  rcases eq_or_lt_of_le (show 0 ≤ A from ENNReal.toReal_nonneg) with hzero | hA
  · have hm0 : m =ᵐ[volume] 0 := hmA.mono fun x hx =>
      norm_eq_zero.mp (le_antisymm (hzero ▸ hx) (norm_nonneg _))
    let R : ∀ p : Exponent, StrongOperator d p := fun _ => 0
    have hR (p : Exponent) : Agrees (0 : Operator d) p (R p) := by
      intro f hp h2
      change ((0 : StrongOperator d p) (hp.toLp f) : Euclidean d → ℂ) =ᵐ[volume]
        (((0 : Operator d) (h2.toLp f)) : Euclidean d → ℂ)
      rw [zero_apply, zero_apply]
      exact (Lp.coeFn_zero _ _ _).trans (Lp.coeFn_zero _ _ _).symm
    obtain ⟨S, hS, hw, hp, he⟩ := assemble_compatible_extensions (0 : Operator d) 0
      le_rfl (weak_core_zero d) R hR
    refine ⟨0, S, R, ?_, hS, ?_, ?_, hR, hp, he⟩
    · intro f
      rw [zero_apply, map_zero]
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Euclidean d)), hm0] with x hx hmz
      rw [hx, hmz, Pi.zero_apply, zero_mul]
    · simpa [← hzero] using hw
    · intro p
      simp [R, ← hzero]
  · let n : Euclidean d → ℂ := fun ξ => ((A⁻¹ : ℝ) : ℂ) * m ξ
    have hn : ∀ᵐ ξ ∂volume, ‖n ξ‖ ≤ 1 := normalized_symbol_bound hA hmA
    obtain ⟨T, hT, -⟩ := multiplier_exists (by norm_num : 0 ≤ (1 : ℝ))
      (hm.aestronglyMeasurable.const_mul ((A⁻¹ : ℝ) : ℂ)) hn
    have hL1 (j : ℤ) : Integrable (inverseKernel χ m j) :=
      (hL hm hfinite j).2.2.2.2.1
    have hfiniteMultiplier (M : ℕ) :
        ∃ U : Operator d, HasL2Symbol U (finiteSymbol χ n (scales M)) ∧
          CoreBound U W ∧
          ∀ p : Exponent, ∃ R : StrongOperator d p, ‖R‖ ≤ (C p : ℝ) ∧ Agrees U p R := by
      obtain ⟨hi, -, hdiff⟩ := hK hm hfinite (scales M)
      obtain ⟨U, hU, huB, huH⟩ := normalized_finite_multiplier hA hχ
        hm.aestronglyMeasurable hmA hB (H := H) (scales M) hi
        (finite_kernel_fourier_ae hχ hm hL1 _) (fun h hh =>
          ⟨(hdiff h hh).1, (hdiff h hh).2.2.1⟩)
      exact ⟨U, hU, hW U _ huH huB, hC U _ huH huB⟩
    choose U hU hUweak hUstrong using hfiniteMultiplier
    have hconv := finite_multiplier_tendsto hd hχ hn hB hT hU
    have hCore := weak_core_smul hA (weak_core_of_limits hconv hUweak)
    have hExt (p : Exponent) := P102.U3.Mihlin.extension_of_l2_limits p (C p)
      T U hconv (fun M => hUstrong M p)
    choose R hRnorm hR using hExt
    let Tm : Operator d := (A : ℂ) • T
    let Rm : ∀ p : Exponent, StrongOperator d p := fun p => (A : ℂ) • R p
    have hRm (p : Exponent) : Agrees Tm p (Rm p) := agrees_smul (hR p) _
    obtain ⟨S, hS, hw, hp, he⟩ := assemble_compatible_extensions Tm (2 * (W : ℝ) * A)
      (by positivity) hCore Rm hRm
    refine ⟨Tm, S, Rm, ?_, hS, ?_, ?_, hRm, hp, he⟩
    · intro f
      change (l2Fourier d ((A : ℂ) • T f) : Euclidean d → ℂ) =ᵐ[volume] _
      rw [map_smul]
      filter_upwards [Lp.coeFn_smul (A : ℂ) (l2Fourier d (T f)), hT f]
        with x hx htx
      change ((A : ℂ) • l2Fourier d (T f)) x = _
      change l2Fourier d (T f) x = n x * l2Fourier d f x at htx
      rw [hx, Pi.smul_apply, htx, smul_eq_mul]
      simp only [n]
      rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hA.ne',
        Complex.ofReal_one, one_mul]
    · rw [show ↑(4 * W : ℝ≥0) * A = 2 * (2 * (W : ℝ) * A) by push_cast; ring]
      exact hw
    · intro p
      change ‖(A : ℂ) • R p‖ ≤ (C p : ℝ) * A
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA, mul_comm]
      exact mul_le_mul_of_nonneg_right (hRnorm p) hA.le

end FourierAN06.Oscillatory.HormanderMultiplier
