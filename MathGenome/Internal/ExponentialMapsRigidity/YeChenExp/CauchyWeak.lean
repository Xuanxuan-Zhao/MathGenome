import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CauchyWeak
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CauchyKernel
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Beurling
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal ContDiff Topology

namespace YeChenExp

open Specs.YeChenExp.Beurling (dz dbar)

private theorem locallyIntegrable_of_localL2 {f : ℂ → ℂ}
    (hf : LocallyL2On univ f) : LocallyIntegrable f planeArea := by
  refine locallyIntegrable_iff.mpr fun K hK => ?_
  let : IsFiniteMeasure (planeArea.restrict K) := ⟨by simpa [hK.measurableSet] using
    (hK.measure_lt_top (μ := planeArea))⟩
  exact (hf K hK (subset_univ K)).integrable (by norm_num)

private theorem localL2_of_memLp {f : ℂ → ℂ} (hf : MemLp f 2 planeArea) :
    LocallyL2On univ f := fun _ _ _ => hf.restrict _

private theorem integral_test_restrict {f ψ : ℂ → ℂ} {K : Set ℂ}
    (hK : MeasurableSet K) (hψ : support ψ ⊆ K) :
    (∫ z in K, f z * ψ z ∂planeArea) = ∫ z, f z * ψ z ∂planeArea := by
  rw [← integral_indicator hK]
  congr 1
  funext z
  by_cases hz : z ∈ K
  · simp [hz]
  · simp [hz, notMem_support.mp (fun h => hz (hψ h))]

private theorem integrable_test {f ψ : ℂ → ℂ} (hf : LocallyIntegrable f planeArea)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun z => f z * ψ z) planeArea := by
  have hl := hf.mul_continuous hψ
  have hi := (hl.integrableOn_isCompact hc).integrable_indicator hc.measurableSet
  convert hi using 1
  funext z
  by_cases hz : z ∈ tsupport ψ
  · simp [hz]
  · simp [hz, notMem_support.mp (fun h => hz (subset_tsupport _ h))]

private def column (v : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ := fderiv ℝ f z v

private theorem continuous_column (v : ℂ) {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) :
    Continuous (column v f) :=
  (ContinuousLinearMap.apply ℝ ℂ v).continuous.comp (hf.continuous_fderiv (by simp))

private theorem compact_column (v : ℂ) {f : ℂ → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (column v f) := by
  apply (hf.fderiv ℝ).mono
  intro z hz
  contrapose! hz
  exact notMem_support.mpr (by simp [column, notMem_support.mp hz])

private theorem column_by_parts {f φ : ℂ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hφ : IsWeakTest univ φ) (v : ℂ) :
    (∫ z, column v f z * φ z ∂planeArea) = -(∫ z, f z * column v φ z ∂planeArea) := by
  have hf' := (continuous_column v hf).locallyIntegrable (μ := planeArea)
  have hfl := hf.continuous.locallyIntegrable (μ := planeArea)
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := planeArea) (v := v)
    (integrable_test hf' hφ.1.continuous hφ.2.1)
    (integrable_test hfl (continuous_column v hφ.1) (compact_column v hφ.2.1))
    (integrable_test hfl hφ.1.continuous hφ.2.1)
    (fun z _ => hf.differentiable (by simp) z)
    (fun z _ => hφ.1.differentiable (by simp) z)
  unfold column
  rw [he, neg_neg]

private def differential (c : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (column 1 f z + c * column Complex.I f z) / 2

private theorem differential_by_parts (c : ℂ) {f φ : ℂ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hφ : IsWeakTest univ φ) :
    (∫ z, differential c f z * φ z ∂planeArea) =
      -(∫ z, f z * differential c φ z ∂planeArea) := by
  have left (v : ℂ) := integrable_test
    ((continuous_column v hf).locallyIntegrable (μ := planeArea)) hφ.1.continuous hφ.2.1
  have right (v : ℂ) := integrable_test (hf.continuous.locallyIntegrable (μ := planeArea))
    (continuous_column v hφ.1) (compact_column v hφ.2.1)
  simp only [differential, div_eq_mul_inv]
  simp_rw [show ∀ a b d : ℂ, (a + c * b) * 2⁻¹ * d =
      (a * d + c * (b * d)) * 2⁻¹ by intros; ring,
    show ∀ a b d : ℂ, d * ((a + c * b) * 2⁻¹) =
      (d * a + c * (d * b)) * 2⁻¹ by intros; ring]
  rw [integral_mul_const, integral_mul_const, integral_add (left 1) ((left Complex.I).const_mul c),
    integral_add (right 1) ((right Complex.I).const_mul c), integral_const_mul,
    integral_const_mul, column_by_parts hf hφ 1, column_by_parts hf hφ Complex.I]
  ring

private theorem dz_eq_differential (f : ℂ → ℂ) : dz f = differential (-Complex.I) f := by
  funext z
  simp [dz, differential, column, Specs.YeChenExp.WeakData.wirtinger,
    sub_eq_add_neg]

private theorem smooth_dbar_ae {u : ℂ → ℂ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    dbar (cauchyPotential u) =ᵐ[planeArea] u := by
  have hv := cauchyPotential_smooth u hu hc
  have hu₂ : MemLp u 2 planeArea := hu.continuous.memLp_of_hasCompactSupport hc
  have he := cauchyPotential_dbar u (tsupport u) hc hu₂
    (Eventually.of_forall fun _ h => notMem_support.mp (fun hz => h (subset_tsupport _ hz)))
  have hcont : Continuous (dbar (cauchyPotential u)) := by
    change Continuous (differential Complex.I (cauchyPotential u))
    unfold differential
    exact ((continuous_column 1 hv).add (continuous_const.mul (continuous_column Complex.I hv))).div_const _
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable hu.continuous.locallyIntegrable
  intro g hg hgc
  let φ : ℂ → ℂ := fun z => algebraMap ℝ ℂ (g z)
  have hp : IsWeakTest univ φ := ⟨(algebraMapCLM ℝ ℂ).contDiff.comp hg,
    hgc.mono (fun z hz => by by_contra h; exact hz (by simp [φ, notMem_support.mp h])),
    subset_univ _⟩
  have heq := he.2.2.2 φ hp
  simp only [Measure.restrict_univ] at heq
  have hpart := differential_by_parts Complex.I hv hp
  change (∫ z, u z * φ z ∂planeArea) =
    -(∫ z, cauchyPotential u z * differential Complex.I φ z ∂planeArea) at heq
  change (∫ z, g z • (differential Complex.I (cauchyPotential u) z) ∂planeArea) = _
  simpa only [Algebra.smul_def, mul_comm (algebraMap ℝ ℂ _)] using hpart.trans heq.symm

private theorem smooth_dz_ae {u : ℂ → ℂ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (hu₂ : MemLp u 2 planeArea) :
    dz (cauchyPotential u) =ᵐ[planeArea] Beurling.S (hu₂.toLp u) := by
  let v := cauchyPotential u
  have hD := cauchyPotential_derivatives_l2 u hu hc
  have mem (c : ℂ) : MemLp (differential c v) 2 planeArea := by
    unfold differential
    have col (s : ℂ) : MemLp (column s v) 2 planeArea :=
      (ContinuousLinearMap.apply ℝ ℂ s).comp_memLp' hD
    simpa only [differential, div_eq_mul_inv, Pi.add_apply] using
      (((col 1).add ((col Complex.I).const_mul c)).mul_const (2 : ℂ)⁻¹)
  have hz : MemLp (dz v) 2 planeArea := dz_eq_differential v ▸ mem (-Complex.I)
  have hb : MemLp (dbar v) 2 planeArea := mem Complex.I
  have hB := Beurling.decay v (cauchyPotential_smooth u hu hc)
    (by simpa only [Metric.cobounded_eq_cocompact] using cauchyPotential_decay u hu hc) hz hb
  rw [show hb.toLp (dbar v) = hu₂.toLp u from (MemLp.toLp_eq_toLp_iff _ _).2 (smooth_dbar_ae hu hc)] at hB
  exact hz.coeFn_toLp.symm.trans (hB ▸ (EventuallyEq.rfl : hz.toLp (dz v) =ᵐ[planeArea] hz.toLp (dz v)))


private theorem tendsto_test_integrals {f : ℕ → ℂ → ℂ} {g ψ : ℂ → ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hs : support ψ ⊆ K)
    (hf : ∀ n, MemLp (f n) 2 (planeArea.restrict K)) (hg : MemLp g 2 (planeArea.restrict K))
    (ht : Tendsto (fun n => eLpNorm (f n - g) 2 (planeArea.restrict K)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, f n z * ψ z ∂planeArea) atTop
      (𝓝 (∫ z, g z * ψ z ∂planeArea)) := by
  simp_rw [← integral_test_restrict hK.measurableSet hs]
  let μ := planeArea.restrict K
  have hψ₂ : MemLp ψ 2 μ := (hψ.memLp_of_hasCompactSupport (μ := planeArea) hc).restrict _
  apply tendsto_integral_of_L1'
  · exact Eventually.of_forall fun n => memLp_one_iff_integrable.mp ((hf n).fun_mul hψ₂)
  have ht' := ENNReal.Tendsto.mul_const ht (Or.inr hψ₂.eLpNorm_ne_top)
  rw [zero_mul] at ht'
  refine tendsto_const_nhds.squeeze ht' (fun _ => zero_le) fun n => ?_
  have hh := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
    ((hf n).sub hg).aestronglyMeasurable hψ₂.aestronglyMeasurable
  change eLpNorm (f n * ψ - g * ψ) 1 μ ≤ eLpNorm (f n - g) 2 μ * eLpNorm ψ 2 μ
  simpa only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, sub_mul] using hh

private theorem compact_smooth_approx {u : ℂ → ℂ} {K : Set ℂ} (hu : MemLp u 2 planeArea)
    (hK : IsCompact K) (huK : ∀ᵐ z ∂planeArea, z ∉ K → u z = 0) :
    ∃ L : Set ℂ, IsCompact L ∧ K ⊆ L ∧ ∃ f : ℕ → ℂ → ℂ,
      (∀ n, ContDiff ℝ ∞ (f n)) ∧ (∀ n, tsupport (f n) ⊆ L) ∧
      Tendsto (fun n => eLpNorm (f n - u) 2 planeArea) atTop (𝓝 0) := by
  obtain ⟨V, hV, hKV, -, hVc⟩ := exists_open_between_and_isCompact_closure hK isOpen_univ (subset_univ K)
  obtain ⟨χ, hχ, hχ01, hχsupp, hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV hK.isClosed hKV
  have ha (n : ℕ) : ∃ g : ℂ → ℂ, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧
      eLpNorm (u - g) 2 planeArea ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
    hu.exist_eLpNorm_sub_le (by simp) (by norm_num) (by positivity)
  choose g _ hg hgu using ha
  let f (n : ℕ) (z : ℂ) := χ z • g n z
  refine ⟨closure V, hVc, hKV.trans subset_closure, f, fun n => hχ.smul (hg n), ?_, ?_⟩
  · intro n
    apply closure_mono
    rw [← hχsupp]
    exact fun z hz => by
      contrapose! hz
      exact notMem_support.mpr (by simp [f, notMem_support.mp hz])
  · have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_const_nhds.squeeze hlim (fun _ => zero_le) fun n => ?_
    apply le_trans _ (hgu n)
    apply eLpNorm_mono_ae (((hχ.smul (hg n)).continuous.aestronglyMeasurable).sub hu.aestronglyMeasurable)
    filter_upwards [huK] with z hz
    have he : χ z • u z = u z := by
      by_cases h : z ∈ K
      · simp [(hχone z).mp h]
      · simp [hz h]
    have h01 := hχ01 (mem_range_self z)
    have hnorm : ‖χ z‖ ≤ 1 := by simpa [Real.norm_of_nonneg h01.1] using h01.2
    change ‖χ z • g n z - u z‖ ≤ ‖u z - g n z‖
    calc
      _ = ‖χ z • (g n z - u z)‖ := by rw [smul_sub, he]
      _ ≤ ‖g n z - u z‖ := by
        rw [norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) hnorm
      _ = _ := norm_sub_rev _ _

private theorem continuous_differential (c : ℂ) {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) :
    Continuous (differential c f) :=
  ((continuous_column 1 hf).add (continuous_const.mul (continuous_column Complex.I hf))).div_const _

private theorem compact_differential (c : ℂ) {f : ℂ → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (differential c f) := by
  apply (hf.fderiv ℝ).mono
  intro z hz
  contrapose! hz
  simp [differential, column, notMem_support.mp hz]

private theorem sobolev_of_wirtinger {v a b : ℂ → ℂ} (hv : LocallyL2On univ v)
    (ha : MemLp a 2 planeArea) (hb : MemLp b 2 planeArea)
    (hza : HasWeakDzOn univ v a) (hbb : HasWeakDbarOn univ v b) :
    SobolevOn univ v := by
  let dx := a + b
  let dy : ℂ → ℂ := fun z => Complex.I * (a z - b z)
  have hx : LocallyL2On univ dx := localL2_of_memLp (ha.add hb)
  have hy : LocallyL2On univ dy := localL2_of_memLp ((ha.sub hb).const_mul Complex.I)
  have hl := locallyIntegrableOn_univ.mpr (locallyIntegrable_of_localL2 hv)
  refine ⟨dx, dy, hv, hx, hy,
    ⟨isOpen_univ, hl, locallyIntegrableOn_univ.mpr (locallyIntegrable_of_localL2 hx), ?_⟩,
    ⟨isOpen_univ, hl, locallyIntegrableOn_univ.mpr (locallyIntegrable_of_localL2 hy), ?_⟩⟩
  all_goals
    intro φ hφ
    have hA := hza.2.2.2 φ hφ
    have hB := hbb.2.2.2 φ hφ
    simp only [Measure.restrict_univ] at hA hB ⊢
    change (∫ z, a z * φ z ∂planeArea) = -(∫ z, v z * dz φ z ∂planeArea) at hA
    change (∫ z, b z * φ z ∂planeArea) = -(∫ z, v z * dbar φ z ∂planeArea) at hB
    have ia := integrable_test (locallyIntegrableOn_univ.mp hza.2.2.1) hφ.1.continuous hφ.2.1
    have ib := integrable_test (locallyIntegrableOn_univ.mp hbb.2.2.1) hφ.1.continuous hφ.2.1
    have iz (c : ℂ) := integrable_test (locallyIntegrableOn_univ.mp hl)
      (continuous_differential c hφ.1) (compact_differential c hφ.2.1)
    rw [dz_eq_differential] at hA
    change (∫ z, b z * φ z ∂planeArea) =
      -(∫ z, v z * differential Complex.I φ z ∂planeArea) at hB
  · simp_rw [dx, Pi.add_apply, add_mul]
    rw [integral_add ia ib, hA, hB, ← neg_add, ← integral_add (iz (-Complex.I)) (iz Complex.I)]
    congr 2
    funext z
    unfold differential column
    ring
  · simp_rw [dy, mul_assoc, sub_mul]
    rw [integral_const_mul, integral_sub ia ib, hA, hB, neg_sub_neg,
      ← neg_sub, mul_neg, ← integral_sub (iz (-Complex.I)) (iz Complex.I), ← integral_const_mul]
    congr 2
    funext z
    unfold differential column
    calc
      _ = -(Complex.I * Complex.I) * (v z * (fderiv ℝ φ z) Complex.I) := by ring
      _ = _ := by simp

theorem cauchyPotential_weak : Specs.YeChenExp.CauchyWeak.cauchyPotential_weak_type := by
  intro u K hu hK huK
  obtain ⟨L, hL, hKL, f, hf, hfL, hconv⟩ := compact_smooth_approx hu hK huK
  have huL : ∀ᵐ z ∂planeArea, z ∉ L → u z = 0 :=
    huK.mono fun _ hz hn => hz (fun hk => hn (hKL hk))
  have hfc (n : ℕ) : HasCompactSupport (f n) :=
    hL.of_isClosed_subset (isClosed_tsupport _) (hfL n)
  have hf₂ (n : ℕ) : MemLp (f n) 2 planeArea := (hf n).continuous.memLp_of_hasCompactSupport (hfc n)
  have hf0 (n : ℕ) : ∀ᵐ z ∂planeArea, z ∉ L → f n z = 0 :=
    Eventually.of_forall fun z hz =>
      notMem_support.mp (fun hn => hz (hfL n (subset_tsupport _ hn)))
  let v := cauchyPotential u
  let V (n : ℕ) := cauchyPotential (f n)
  let w := Beurling.S (hu.toLp u)
  let W (n : ℕ) := Beurling.S ((hf₂ n).toLp (f n))
  have hW : Tendsto W atTop (𝓝 w) :=
    Beurling.operator.continuous.continuousAt.tendsto.comp
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf₂ u hu).2 hconv)
  have hWe := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' W w).1 hW
  have hv : LocallyL2On univ v := by
    intro S hS _
    obtain ⟨_, h⟩ := cauchyPotential_local_l2 L S hL hS
    exact (h u u hu hu huL huL).1
  have hbar := cauchyPotential_dbar u K hK hu huK
  have hw : MemLp (w : ℂ → ℂ) 2 planeArea := Lp.memLp w
  have hdz : HasWeakDzOn univ v w := by
    refine ⟨isOpen_univ, locallyIntegrableOn_univ.mpr (locallyIntegrable_of_localL2 hv),
      locallyIntegrableOn_univ.mpr (locallyIntegrable_of_localL2 (localL2_of_memLp hw)), ?_⟩
    intro φ hφ
    simp only [Measure.restrict_univ]
    change (∫ z, w z * φ z ∂planeArea) =
      -(∫ z, v z * dz φ z ∂planeArea)
    rw [dz_eq_differential]
    let S := tsupport φ
    have hS : IsCompact S := hφ.2.1
    let ψ := differential (-Complex.I) φ
    have hψs : support ψ ⊆ S := by
      intro z hz
      by_contra h
      exact hz (by simp [ψ, differential, column, fderiv_of_notMem_tsupport ℝ h])
    obtain ⟨C, hC⟩ := cauchyPotential_local_l2 L S hL hS
    have ht := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) hconv (Or.inr ENNReal.coe_ne_top)
    rw [mul_zero] at ht
    have hVe : Tendsto (fun n => eLpNorm (V n - v) 2 (planeArea.restrict S)) atTop (𝓝 0) :=
      tendsto_const_nhds.squeeze ht (fun _ => zero_le)
        (fun n => (hC (f n) u (hf₂ n) hu (hf0 n) huL).2)
    have hWloc : Tendsto
        (fun n => eLpNorm ((W n : ℂ → ℂ) - (w : ℂ → ℂ)) 2 (planeArea.restrict S)) atTop (𝓝 0) :=
      tendsto_const_nhds.squeeze hWe (fun _ => zero_le)
        (fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self)
    have hleft := tendsto_test_integrals hS hφ.1.continuous hφ.2.1 (subset_tsupport φ)
      (fun n => (Lp.memLp (W n)).restrict _) (hw.restrict _) hWloc
    have hright := tendsto_test_integrals hS (continuous_differential _ hφ.1)
      (compact_differential _ hφ.2.1) hψs
      (fun n => (hC (f n) u (hf₂ n) hu (hf0 n) huL).1) (hv S hS (subset_univ _)) hVe
    apply tendsto_nhds_unique hleft
    refine hright.neg.congr' (Eventually.of_forall fun n => ?_)
    rw [← differential_by_parts (-Complex.I) (cauchyPotential_smooth _ (hf n) (hfc n)) hφ]
    apply integral_congr_ae
    filter_upwards [smooth_dz_ae (hf n) (hfc n) (hf₂ n)] with z hz
    change differential (-Complex.I) (V n) z * φ z = W n z * φ z
    rw [← dz_eq_differential, hz]
  exact ⟨cauchyPotential_ae_integrable u K hK hu huK,
    sobolev_of_wirtinger hv hw hu hdz hbar, hdz, hbar⟩

end YeChenExp
