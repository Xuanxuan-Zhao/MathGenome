import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.HessianWeakEndpoint
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.HessianMultiplier
import MathGenome.Internal.FourierSobolev.P102.U2.MaximalTruncation

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff ENNReal NNReal Topology
namespace A056.HessianWeakEndpoint
open HessianMultiplier LaplacianKernel P102.U2 P102.U2.CZWeak P102.U2.CZLpData
open P102.U2.MaximalTruncationData P102.U2.MaximalTruncation
open ExpandedFA.SingularIntegrals.StandardConvolution

variable {d : ℕ}

-- Adapted from P102.U2.MaximalTruncation, replacing principal value agreement
-- by agreement only exterior to the support of the test.
private def Exterior (T : CZWeak.Operator d) (K : Point d → ℂ) : Prop :=
  ∀ φ : MaximalTruncationData.Tests d, ∀ᵐ x ∂volume, x ∉ tsupport φ →
    T (testL2 φ) x = ∫ y, K (x - y) * φ y

private lemma exterior_cutoff {K : Point d → ℂ} (T : CZWeak.Operator d)
    (hK : ContinuousOn K ({0}ᶜ : Set (Point d))) (hT : Exterior T K)
    (f : Point d → ℂ) (S : Set (Point d)) (h2 : MemLp f 2 volume)
    (hs : ∀ᵐ y ∂volume, y ∉ S → f y = 0)
    (χ : MaximalTruncationData.Tests d) (hχ : EqOn χ 1 S) :
    ∀ᵐ x ∂volume, x ∉ tsupport χ →
      T (h2.toLp f) x = ∫ y, K (x - y) * f y := by
  have hd := Lp.dense_hasCompactSupport_contDiff (F := ℂ)
    (μ := (volume : Measure (Point d))) (p := 2) (by norm_num)
  obtain ⟨u, hu, hul⟩ := mem_closure_iff_seq_limit.mp (hd (h2.toLp f))
  choose g hg hgcompact hgsmooth using hu
  let φ : ℕ → MaximalTruncationData.Tests d := fun n =>
    { toFun := fun y => χ y * g n y
      contDiff' := χ.contDiff.mul (hgsmooth n)
      hasCompactSupport' := χ.hasCompactSupport.mul_right
      tsupport_subset' := subset_univ _ }
  have hφ (n : ℕ) : testMultiplier χ (u n) = testL2 (φ n) := by
    apply Lp.ext
    filter_upwards [testMultiplier_coe χ (u n), testL2_coe (φ n), hg n] with y hy hz hu
    calc
      _ = χ y * u n y := hy
      _ = χ y * g n y := congrArg (fun a => χ y * a) hu
      _ = _ := hz.symm
  have hχf : testMultiplier χ (h2.toLp f) = h2.toLp f := by
    apply Lp.ext
    filter_upwards [testMultiplier_coe χ (h2.toLp f), h2.coeFn_toLp, hs] with y hy hz hsy
    rw [hy]
    by_cases h : y ∈ S
    · simp [hχ h]
    · simp [hz, hsy h]
  have hlim : Tendsto (fun n => T (testL2 (φ n))) atTop (𝓝 (T (h2.toLp f))) := by
    have ht : Tendsto (fun n => T (testMultiplier χ (u n))) atTop
        (𝓝 (T (testMultiplier χ (h2.toLp f)))) :=
      (T.continuous.tendsto _).comp
        ((testMultiplier χ).continuous.tendsto _ |>.comp hul)
    simpa only [hφ, hχf] using ht
  obtain ⟨j, hj, hjlim⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hrep : ∀ᵐ x ∂volume, ∀ n, x ∉ tsupport χ →
      T (testL2 (φ n)) x = ∫ y, K (x - y) * φ n y := by
    apply ae_all_iff.mpr
    intro n
    filter_upwards [hT (φ n)] with x hx hxc
    apply hx
    exact fun h => hxc (tsupport_mul_subset_left h)
  filter_upwards [hjlim, hrep] with x hxl hxr hx
  have hw := cutoff_weight_memLp hK χ x hx
  let P : CZWeak.L2 d →L[ℂ] ℂ :=
    (ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 2 2 (hw.toLp _)
  have hP (n : ℕ) : P (u n) = ∫ y, K (x - y) * φ n y := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hw.coeFn_toLp, hg n] with y hy hu
    simp [hy, hu, φ, mul_assoc]
  have hPf : P (h2.toLp f) = ∫ y, K (x - y) * f y := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hw.coeFn_toLp, h2.coeFn_toLp, hs] with y hy hz hsy
    simp only [hy, hz]
    by_cases h : y ∈ S
    · simp [hχ h]
    · simp [hsy h]
  have hp := (P.continuous.tendsto _).comp (hul.comp hj.tendsto_atTop)
  rw [hPf] at hp
  have hvalues : (fun n => T (testL2 (φ (j n))) x) = fun n => P (u (j n)) := by
    funext n
    exact (hxr (j n) hx).trans (hP (j n)).symm
  rw [hvalues] at hxl
  exact tendsto_nhds_unique hxl hp

/-- Countably many cutoff complements cover the exterior of the compact a.e.
support, making the exceptional set independent of the exterior point. -/
lemma exterior_compact {K : Point d → ℂ} (T : CZWeak.Operator d)
    (hK : ContinuousOn K ({0}ᶜ : Set (Point d))) (hT : Exterior T K)
    (f : Point d → ℂ) (h2 : MemLp f 2 volume) (S : Set (Point d))
    (hS : IsCompact S) (hs : ∀ᵐ y ∂volume, y ∉ S → f y = 0) :
    ∀ᵐ x ∂volume, x ∉ S →
      T (h2.toLp f) x = ∫ y, K (x - y) * f y := by
  choose χ hχ hχaway using fun x : ↥(Sᶜ) =>
    cutoff_away_point (𝕜 := ℂ) S hS x.val x.property
  let U : ↥(Sᶜ) → Set (Point d) := fun i => (tsupport (χ i))ᶜ
  have hcover : Sᶜ ⊆ ⋃ i, U i := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hχaway ⟨x, hx⟩⟩
  obtain ⟨c, hc, hcov⟩ :=
    (HereditarilyLindelofSpace.isLindelof Sᶜ).elim_countable_subcover U
      (fun i => (isClosed_tsupport (χ i)).isOpen_compl) hcover
  let : Countable c := hc.to_subtype
  have hall : ∀ᵐ x ∂volume, ∀ i : c, x ∈ U i.val →
      T (h2.toLp f) x = ∫ y, K (x - y) * f y :=
    ae_all_iff.mpr fun i => exterior_cutoff T hK hT f S h2 hs (χ i.val) (hχ i.val)
  filter_upwards [hall] with x hx hxs
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hcov hxs)
  exact hx ⟨i, hi⟩ hxi

def kernel (j k : Fin d) (x : E d) : ℂ := ↑(K j k x)

lemma regular (j k : Fin d) : ContDiffOn ℝ 1 (kernel j k) {0}ᶜ := by
  intro x hx
  have hn := norm_ne_zero_iff.mpr (show x ≠ 0 from hx)
  apply ContDiffAt.contDiffWithinAt
  apply Complex.ofRealCLM.contDiff.contDiffAt.comp x (f := K j k)
  unfold K
  have hnorm : ContDiffAt ℝ 1 (fun y : E d => ‖y‖) x := contDiffAt_norm ℝ hx
  fun_prop (disch := first | exact Or.inl hn | exact pow_ne_zero _ hn | exact hn | exact hx)

lemma scaling (j k : Fin d) {r : ℝ} (hr : 0 < r) (x : E d) :
    kernel j k (r • x) = (r ^ d)⁻¹ • kernel j k x := by
  simp only [kernel, K, norm_smul, Real.norm_of_nonneg hr.le, PiLp.smul_apply,
    smul_eq_mul, Real.rpow_neg (norm_nonneg x), Real.rpow_neg (mul_nonneg hr.le (norm_nonneg x)),
    Real.rpow_natCast, mul_pow, mul_inv_rev, Complex.real_smul]
  have e : (d : ℝ) * (r * x j) * (r * x k) / (r ^ 2 * ‖x‖ ^ 2) =
      d * x j * x k / ‖x‖ ^ 2 := by
    rw [show (d : ℝ) * (r * x j) * (r * x k) = r ^ 2 * (d * x j * x k) by ring,
      mul_div_mul_left _ _ (pow_ne_zero _ hr.ne')]
  rw [e, ← Complex.ofReal_mul]
  congr 1
  ring

lemma gradient_bound (j k : Fin d) : ∃ B : ℝ≥0, ∀ z : E d, z ≠ 0 →
    gradientNorm (kernel j k) z ≤ (B : ℝ) / ‖z‖ ^ (d+1) := by
  let F := kernel j k
  have hc : ContDiffOn ℝ 1 F {0}ᶜ := regular j k
  have hD := hc.continuousOn_fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl
  have hg : ContinuousOn (gradientNorm F) (sphere 0 1) := by
    have hs : sphere (0 : E d) 1 ⊆ {0}ᶜ := by
      rintro x hx (rfl : x = 0)
      simp at hx
    have hd := hD.mono hs
    unfold gradientNorm kernelGradientNorm
    fun_prop
  obtain ⟨B,hB⟩ := (isCompact_sphere _ _).exists_bound_of_continuousOn hg
  refine ⟨B.toNNReal, ?_⟩
  intro z hz
  let r := ‖z‖
  have hr : 0 < r := norm_pos_iff.mpr hz
  let x := r⁻¹ • z
  have hx : x ∈ sphere (0 : E d) 1 := by
    simp [x, norm_smul, r, hz]
  have ex : r • x = z := smul_inv_smul₀ hr.ne' z
  have diff (y : E d) (hy : y ≠ 0) : DifferentiableAt ℝ F y :=
    (hc.differentiableOn one_ne_zero y hy).differentiableAt
      (isClosed_singleton.isOpen_compl.mem_nhds hy)
  have hx0 : x ≠ 0 := by intro h; simp [h, hz.symm] at ex
  have h1 := (diff (r • x) (ex ▸ hz : r • x ≠ 0)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).const_smul r)
  have h2 := (diff x hx0).hasFDerivAt.const_smul ((r ^ d)⁻¹)
  have eqf : F ∘ (fun y : E d => r • y) = fun y => (r ^ d)⁻¹ • F y :=
    funext (scaling j k hr)
  rw [eqf] at h1
  have he (v : E d) : fderiv ℝ F z v = (r ^ (d+1))⁻¹ • fderiv ℝ F x v := by
    have e := DFunLike.congr_fun (h1.unique h2) v
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul, ex] at e
    rw [pow_succ, mul_inv_rev, mul_smul, ← e, inv_smul_smul₀ hr.ne']
  have eg : gradientNorm F z = (r ^ (d+1))⁻¹ * gradientNorm F x := by
    unfold gradientNorm kernelGradientNorm
    simp only [he, norm_smul, Real.norm_of_nonneg (show 0 ≤ (r ^ (d+1))⁻¹ by positivity),
      mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (show 0 ≤ (r ^ (d+1))⁻¹ by positivity)]
  change gradientNorm F z ≤ _ / r ^ (d+1)
  rw [eg, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((hB x hx).trans
    (Real.le_coe_toNNReal B))) (by positivity)

lemma core (j k : Fin d) :
    ∃ C : ℝ, ∀ (g : E d → ℂ), ContDiff ℝ ∞ g → HasCompactSupport g →
      ∀ t : ℝ, 0 < t → volume {x | t < ‖w j k g x‖} ≤
        ENNReal.ofReal (C / t) * eLpNorm g 1 volume := by
  obtain ⟨U, _, _, agree, one⟩ := exists_multiplier j k
  suffices ∃ C : ℝ, CoreBound U C by
    obtain ⟨C,hC⟩ := this
    refine ⟨C, fun g hg hc t ht => ?_⟩
    have h2 : MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport hc
    refine le_trans (measure_mono_ae ?_) (hC g (hg.continuous.memLp_of_hasCompactSupport hc) h2 t ht)
    filter_upwards [agree g hg hc h2] with x hx
    simp [hx]
  by_cases hd : d = 1
  · refine ⟨1, ?_⟩
    intro f _ h2 t ht
    rw [one hd]
    have h := meas_ge_le_mul_pow_eLpNorm_enorm volume (p := 1) (f := f)
      one_ne_zero ENNReal.one_ne_top (ε := ENNReal.ofReal t)
      (ENNReal.ofReal_pos.mpr ht).ne' (fun he => (ENNReal.ofReal_ne_top he).elim)
    simp only [ENNReal.toReal_one, ENNReal.rpow_one] at h
    rw [one_div, ENNReal.ofReal_inv_of_pos ht]
    refine le_trans (measure_mono_ae ?_) h
    filter_upwards [h2.coeFn_toLp] with x hx
    simp only [hx, ← ofReal_norm]
    exact fun hlt => ENNReal.ofReal_le_ofReal hlt.le
  have hd' : 2 ≤ d := by have := Fin.pos j; omega
  obtain ⟨B,hB⟩ := gradient_bound j k
  obtain ⟨C,hC⟩ := CZWeakExtension.weak_core
  refine ⟨_, hC d (Fin.pos j) U (kernel j k) (CZLp.smoothConstant d * B) ?_⟩
  refine ⟨(regular j k).continuousOn.locallyIntegrableOn (measurableSet_singleton _).compl,
    exterior_compact U (regular j k).continuousOn ?_,
    CZLp.smooth_difference_bound (Fin.pos j) _ B (regular j k) hB⟩
  intro φ
  filter_upwards [agree φ φ.contDiff φ.hasCompactSupport
    (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport)] with x hx hxs
  refine hx.trans ?_
  rw [off_support hd' j k φ.contDiff φ.hasCompactSupport x hxs,
    ← integral_sub_left_eq_self (fun y => K j k y • φ (x-y)) volume x]
  simp [kernel, Complex.real_smul]

theorem weak_endpoint : weakEndpoint := by
  intro m
  choose C hC using (core (d := m))
  obtain ⟨M,hM⟩ := Finite.bddAbove_range (fun p : Fin m × Fin m => C p.1 p.2)
  refine ⟨max 1 M, by positivity, ?_⟩
  intro j k g hg hc t ht
  refine (hC j k g hg hc t ht).trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right ?_ ht.le)) (bot_le))
  exact le_max_of_le_right (hM (mem_range_self (j,k)))

end A056.HessianWeakEndpoint
