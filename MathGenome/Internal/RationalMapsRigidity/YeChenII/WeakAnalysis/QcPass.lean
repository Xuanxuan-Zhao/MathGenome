import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.QcPass
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.WeakTest
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Qcweak
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Change
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set TopologicalSpace WithLp
open scoped ENNReal NNReal Topology ContDiff

noncomputable section

namespace YeChenII.QcPass

open QcPassSpec WeakTestSpec
open DiskSpec (planeArea)
open QcSpec (HasWeakPartial HasW12Derivatives PlaneWeakBeltrami wirtingerZ wirtingerBar)
open private norm_gradientPairing_le inner_conjGradient from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.WeakTest

private theorem coefficient_bound_of_limit {V : Set ℂ} {βj : ℕ → ℂ → ℂ}
    {β : ℂ → ℂ} {k : ℝ}
    (hb : ∀ n, ∀ᵐ z ∂planeArea.restrict V, ‖βj n z‖ ≤ k)
    (h : TendstoInMeasure (planeArea.restrict V) βj atTop β) :
    ∀ᵐ z ∂planeArea.restrict V, ‖β z‖ ≤ k := by
  obtain ⟨s, _, hs⟩ := h.exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.2 hb, hs] with z hzb hzs
  exact le_of_tendsto' hzs.norm (fun n => hzb (s n))

theorem bounded_coefficients_L2 : bounded_coefficients_L2_type := by
  intro V βj β k hvol hm hβ hb h
  let μ := planeArea.restrict V
  letI : IsFiniteMeasure μ := ⟨by simpa [μ] using hvol⟩
  have hβL : MemLp β 2 μ := MemLp.of_bound hβ k (coefficient_bound_of_limit hb h)
  refine tendsto_Lp_finite_of_tendstoInMeasure (by norm_num) (by norm_num) hm hβL ?_ h
  refine (uniformIntegrable_of (p := 2) (by norm_num) (by norm_num) hm ?_).1
  intro ε hε
  let C : ℝ≥0 := ⟨max k 0 + 1, by positivity⟩
  refine ⟨C, fun n => ?_⟩
  have heq : {x | C ≤ ‖βj n x‖₊}.indicator (βj n) =ᵐ[μ] 0 := by
    filter_upwards [hb n] with z hz
    have hz' : z ∉ {x | C ≤ ‖βj n x‖₊} := by
      change ¬ (C : ℝ) ≤ ‖βj n z‖
      change ¬ (max k 0 + 1) ≤ ‖βj n z‖
      linarith [le_max_left k 0]
    simp [Set.indicator_of_notMem hz']
  rw [eLpNorm_congr_ae heq, eLpNorm_zero]
  exact bot_le

private theorem memLpOn_of_Lp {V : Set ℂ} (f : PlaneL2 ℂ V) :
    QcSpec.PlaneLocallyL2 V f := by
  intro K _ hKV
  exact (Lp.memLp f).mono_measure (Measure.restrict_mono hKV le_rfl)

private def equationTest (β : ℂ → ℂ) (φ : ℂ → ℂ) (i : Fin 2) : ℂ → ℂ :=
  if i = 0 then fun z => (1 - β z) * φ z
  else fun z => Complex.I * (1 + β z) * φ z

private theorem equationTest_measurable {μ : Measure ℂ} {β φ : ℂ → ℂ}
    (hβ : AEStronglyMeasurable β μ) (hφ : AEStronglyMeasurable φ μ) (i : Fin 2) :
    AEStronglyMeasurable (equationTest β φ i) μ := by
  unfold equationTest
  split
  · exact (aestronglyMeasurable_const.sub hβ).mul hφ
  · exact (aestronglyMeasurable_const.mul (aestronglyMeasurable_const.add hβ)).mul hφ

private theorem equationTest_norm {β φ : ℂ → ℂ} (i : Fin 2) (z : ℂ) :
    ‖equationTest β φ i z‖ ≤ (1 + ‖β z‖) * ‖φ z‖ := by
  unfold equationTest
  split
  · rw [norm_mul]
    gcongr
    simpa using norm_sub_le (1 : ℂ) (β z)
  · rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
    gcongr
    simpa using norm_add_le (1 : ℂ) (β z)

private theorem equationTest_memLp {V : Set ℂ} {β φ : ℂ → ℂ} {k : ℝ}
    (hβ : AEStronglyMeasurable β (planeArea.restrict V))
    (hb : ∀ᵐ z ∂planeArea.restrict V, ‖β z‖ ≤ k)
    (hφ : MemLp φ 2 (planeArea.restrict V)) (i : Fin 2) :
    MemLp (equationTest β φ i) 2 (planeArea.restrict V) := by
  refine MemLp.of_le_mul (c := 1 + k) hφ (equationTest_measurable hβ hφ.aestronglyMeasurable i) ?_
  filter_upwards [hb] with z hz
  exact (equationTest_norm i z).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

private theorem equationTest_sub_norm (β β' φ : ℂ → ℂ) (i : Fin 2) (z : ℂ) :
    ‖equationTest β φ i z - equationTest β' φ i z‖ = ‖β z - β' z‖ * ‖φ z‖ := by
  unfold equationTest
  split
  · rw [← sub_mul]
    have e : 1 - β z - (1 - β' z) = -(β z - β' z) := by ring
    rw [e, norm_mul, norm_neg]
  · rw [← sub_mul, ← mul_sub]
    have e : 1 + β z - (1 + β' z) = β z - β' z := by ring
    rw [e, norm_mul, norm_mul, Complex.norm_I, one_mul]

private theorem equationPairing {V : Set ℂ} (d t : GradientL2 ℂ (Fin 2) V)
    (β φ : ℂ → ℂ)
    (ht : ∀ i, (t i : ℂ → ℂ) =ᵐ[planeArea.restrict V] equationTest β φ i) :
    gradientPairing d t =
      (2 : ℂ) * QcSpec.planeTestPairing V
        (fun z => wirtingerBar (d 0 z) (d 1 z) - β z * wirtingerZ (d 0 z) (d 1 z)) φ := by
  have hi (i : Fin 2) :
      Integrable (fun z => d i z * equationTest β φ i z) (planeArea.restrict V) :=
    ((Lp.memLp (d i)).integrable_mul (Lp.memLp (t i))).congr
      ((EventuallyEq.rfl : (d i : ℂ → ℂ) =ᵐ[planeArea.restrict V] d i).mul (ht i))
  unfold gradientPairing
  rw [Fin.sum_univ_two]
  unfold QcSpec.planeTestPairing
  have hI (i : Fin 2) :
      (∫ z in V, d i z * t i z ∂planeArea) =
        ∫ z in V, d i z * equationTest β φ i z ∂planeArea :=
    integral_congr_ae (EventuallyEq.rfl.mul (ht i))
  rw [hI 0, hI 1, ← integral_add (hi 0) (hi 1), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp [equationTest, wirtingerZ, wirtingerBar]
  ring

private theorem equationTestGradient_tendsto {V : Set ℂ} {βj : ℕ → ℂ → ℂ} {β φ : ℂ → ℂ}
    {t : ℕ → GradientL2 ℂ (Fin 2) V} {s : GradientL2 ℂ (Fin 2) V}
    (ht : ∀ n i, (t n i : ℂ → ℂ) =ᵐ[planeArea.restrict V] equationTest (βj n) φ i)
    (hs : ∀ i, (s i : ℂ → ℂ) =ᵐ[planeArea.restrict V] equationTest β φ i)
    (hφ : ∃ B : ℝ, 0 ≤ B ∧ ∀ z, ‖φ z‖ ≤ B)
    (h : Tendsto (fun n => eLpNorm (βj n - β) 2 (planeArea.restrict V)) atTop (𝓝 0)) :
    Tendsto (fun n => ‖t n - s‖) atTop (𝓝 0) := by
  obtain ⟨B, hB, hφ⟩ := hφ
  have hnorm (i : Fin 2) :
      Tendsto (fun n => ‖t n i - s i‖) atTop (𝓝 0) := by
    have hle (n : ℕ) : eLpNorm (t n i - s i : PlaneL2 ℂ V) 2 (planeArea.restrict V) ≤
        ENNReal.ofReal B * eLpNorm (βj n - β) 2 (planeArea.restrict V) := by
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable _)
      filter_upwards [Lp.coeFn_sub (t n i) (s i), ht n i, hs i] with z hd htz hsz
      rw [hd, Pi.sub_apply, htz, hsz, equationTest_sub_norm, Pi.sub_apply]
      exact (mul_le_mul_of_nonneg_left (hφ z) (norm_nonneg _)).trans_eq (mul_comm _ _)
    have h0 : Tendsto (fun n => eLpNorm (t n i - s i : PlaneL2 ℂ V) 2
        (planeArea.restrict V)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.ofReal_ne_top (r := B))))
        (fun _ => bot_le) hle
    simp only [Lp.norm_def]
    simpa only [Function.comp_def, ENNReal.toReal_zero] using (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp h0
  have hh := ((hnorm 0).pow 2).add ((hnorm 1).pow 2)
  simpa [PiLp.norm_eq_of_L2, Fin.sum_univ_two] using hh.sqrt

private theorem gradientPairing_sub_right {V : Set ℂ}
    (g t s : GradientL2 ℂ (Fin 2) V) :
    gradientPairing g (t - s) = gradientPairing g t - gradientPairing g s := by
  unfold gradientPairing
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold QcSpec.planeTestPairing
  have ht : Integrable (fun z => g i z * t i z) (planeArea.restrict V) :=
    (Lp.memLp (g i)).integrable_mul (Lp.memLp (t i))
  have hs : Integrable (fun z => g i z * s i z) (planeArea.restrict V) :=
    (Lp.memLp (g i)).integrable_mul (Lp.memLp (s i))
  rw [← integral_sub ht hs]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (t i) (s i)] with z hz
  change g i z * (t i - s i : PlaneL2 ℂ V) z = _
  rw [hz, Pi.sub_apply, mul_sub]

theorem plane_weak_limit : plane_weak_limit_type := by
  intro V u v g C βj β k hvol hC huv hd hg hm hβ hb hβj heq
  let μ := planeArea.restrict (V : Set ℂ)
  letI : IsFiniteMeasure μ := ⟨by simpa [μ] using hvol⟩
  obtain ⟨d, hd', hweak, _⟩ := WeakTest.gradient_limit V coordinateDirection u v g C hC huv hd hg
  refine ⟨d 0, d 1, ⟨memLpOn_of_Lp v, memLpOn_of_Lp (d 0), memLpOn_of_Lp (d 1),
    hd' 0, hd' 1⟩, ?_⟩
  let R : ℂ → ℂ := fun z => wirtingerBar (d 0 z) (d 1 z) -
    β z * wirtingerZ (d 0 z) (d 1 z)
  have hβb := coefficient_bound_of_limit hb hβj
  have hβL : MemLp β 2 μ := MemLp.of_bound hβ k hβb
  have hz : MemLp (fun z => wirtingerZ (d 0 z) (d 1 z)) 2 μ := by
    simpa [wirtingerZ, div_eq_mul_inv, Pi.sub_apply] using
      (((Lp.memLp (d 0)).sub ((Lp.memLp (d 1)).const_mul Complex.I)).mul_const (2 : ℂ)⁻¹)
  have hbL : MemLp (fun z => wirtingerBar (d 0 z) (d 1 z)) 2 μ := by
    simpa [wirtingerBar, div_eq_mul_inv, Pi.add_apply] using
      (((Lp.memLp (d 0)).add ((Lp.memLp (d 1)).const_mul Complex.I)).mul_const (2 : ℂ)⁻¹)
  have hR : Integrable R μ := (hbL.integrable (by norm_num)).sub (hβL.integrable_mul hz)
  have hzero : R =ᵐ[μ] 0 := by
    have hRi : IntegrableOn R V planeArea := hR
    have hZi : IntegrableOn (0 : ℂ → ℂ) V planeArea := integrable_zero _ _ _
    apply Mollify.ae_eq_of_tests V.isOpen hRi.locallyIntegrableOn hZi.locallyIntegrableOn
    intro φ _
    let ψ : ℂ → ℂ := φ
    have hψ : MemLp ψ 2 μ := φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
    let t (n : ℕ) : GradientL2 ℂ (Fin 2) V :=
      toLp 2 (fun i => (equationTest_memLp (hm n) (hb n) hψ i).toLp (equationTest (βj n) ψ i))
    let s : GradientL2 ℂ (Fin 2) V :=
      toLp 2 (fun i => (equationTest_memLp hβ hβb hψ i).toLp (equationTest β ψ i))
    have ht (n : ℕ) (i : Fin 2) :
        (t n i : ℂ → ℂ) =ᵐ[μ] equationTest (βj n) ψ i :=
      MemLp.coeFn_toLp (equationTest_memLp (hm n) (hb n) hψ i)
    have hs (i : Fin 2) : (s i : ℂ → ℂ) =ᵐ[μ] equationTest β ψ i :=
      MemLp.coeFn_toLp (equationTest_memLp hβ hβb hψ i)
    have hψb : ∃ B : ℝ, 0 ≤ B ∧ ∀ z, ‖ψ z‖ ≤ B := by
      obtain ⟨B, hB⟩ := φ.continuous.norm.bounded_above_of_compact_support
        (φ.hasCompactSupport.comp_left norm_zero)
      exact ⟨max B 0, le_max_right _ _, fun z => (by simpa [Real.norm_of_nonneg (norm_nonneg _), ψ] using (hB z).trans (le_max_left B 0))⟩
    have htd := equationTestGradient_tendsto ht hs hψb
      (bounded_coefficients_L2 V βj β k hvol hm hβ hb hβj)
    have herror : Tendsto (fun n => gradientPairing (g n) (t n - s)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using htd.const_mul C) (fun _ => norm_nonneg _) ?_
      intro n
      exact (norm_gradientPairing_le (g n) (t n - s)).trans
        (mul_le_mul_of_nonneg_right (hg n) (norm_nonneg _))
    have hpair (n : ℕ) : gradientPairing (g n) (t n) = 0 := by
      rw [equationPairing (g n) (t n) (βj n) ψ (ht n)]
      have hin : QcSpec.planeTestPairing V
          (fun z => wirtingerBar (g n 0 z) (g n 1 z) -
            βj n z * wirtingerZ (g n 0 z) (g n 1 z)) ψ = 0 := by
        unfold QcSpec.planeTestPairing
        rw [← (integral_zero (G := ℂ) (μ := μ))]
        apply integral_congr_ae
        filter_upwards [heq n] with z h
        simp [h]
      rw [hin, mul_zero]
    have he : ∀ n, gradientPairing (g n) (t n - s) = -gradientPairing (g n) s := by
      intro n
      rw [gradientPairing_sub_right, hpair, zero_sub]
    simp_rw [he] at herror
    have hlim : gradientPairing d s = 0 := by
      simpa using tendsto_nhds_unique (hweak s).neg herror
    rw [equationPairing d s β ψ hs] at hlim
    simpa [R, ψ, QcSpec.planeTestPairing] using hlim
  exact hzero.mono fun z hz => sub_eq_zero.mp hz


private theorem L2_energy {V : Set ℂ} (u : PlaneL2 ℂ V) :
    ENNReal.ofReal (‖u‖ ^ 2) = ∫⁻ z in V, ENNReal.ofReal (‖u z‖ ^ 2) ∂planeArea := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num)
    (Lp.aestronglyMeasurable u)
  rw [Lp.norm_def, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u)]
  convert h using 1
  · norm_num [ENNReal.rpow_natCast]
  · congr 1
    funext z
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    norm_num [ENNReal.rpow_natCast]

private theorem gradient_energy {V : Set ℂ} (g : GradientL2 ℂ (Fin 2) V) :
    ENNReal.ofReal (‖g‖ ^ 2) =
      ∫⁻ z in V, ENNReal.ofReal (‖g 0 z‖ ^ 2 + ‖g 1 z‖ ^ 2) ∂planeArea := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  change ENNReal.ofReal (‖g 0‖ ^ 2 + ‖g 1‖ ^ 2) = _
  rw [ENNReal.ofReal_add (by positivity) (by positivity), L2_energy, L2_energy]
  simp_rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  exact (lintegral_add_left' (((Lp.aestronglyMeasurable (g 0)).norm.aemeasurable.pow_const 2).ennreal_ofReal) _).symm

private theorem weighted_energy {V : Set ℂ} {u g : GradientL2 ℂ (Fin 2) V} {a : ℂ → ℝ}
    (h : ∀ i, ∀ᵐ z ∂planeArea.restrict V, u i z = a z • g i z) :
    ENNReal.ofReal (‖u‖ ^ 2) =
      ∫⁻ z in V, ENNReal.ofReal (a z ^ 2 * (‖g 0 z‖ ^ 2 + ‖g 1 z‖ ^ 2)) ∂planeArea := by
  rw [gradient_energy]
  apply lintegral_congr_ae
  filter_upwards [h 0, h 1] with z h0 h1
  rw [h0, h1, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs, mul_add]

open D12Complex (SphereCoordinate sphereCoordinate)
open DiskSpec (S sphericalDist)
open QcSpec (sphereMapCoordinateDomain sphereMapIn)
open private coordinate_homeomorph coordinate_inv_continuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Mollify

private theorem sphere_uniform_limit_continuous
    {Hj : ℕ → S → S} {H : S → S} (hHj : ∀ n, Continuous (Hj n))
    (h : UniformSphereLimit Hj H) : Continuous H := by
  obtain ⟨m, ht, hm, _⟩ := YeChenII.sphericalMetric
  letI : MetricSpace S := m
  have hj (n : ℕ) :
      @Continuous S S (inferInstance : TopologicalSpace S) m.toUniformSpace.toTopologicalSpace
        (Hj n) := by rw [ht]; exact hHj n
  have hu : TendstoUniformly Hj H atTop := by
    apply Metric.tendstoUniformly_iff.2
    intro ε hε
    filter_upwards [h ε hε] with n hn x
    rw [dist_comm, hm]
    exact hn x
  have hc := hu.continuous (Eventually.of_forall hj).frequently
  rwa [ht] at hc

private theorem sphere_chart_domain_open {H : S → S} (hc : Continuous H)
    (c d : SphereCoordinate) : IsOpen (sphereMapCoordinateDomain univ H c d) := by
  exact ((coordinate_homeomorph c).2.1.inter isOpen_univ).inter
    ((coordinate_homeomorph d).1.preimage (hc.comp (coordinate_inv_continuous c)))

private theorem sphere_uniform_limit_chart
    {Hj : ℕ → S → S} {H : S → S} (hHj : ∀ n, Continuous (Hj n))
    (h : UniformSphereLimit Hj H) (c d : SphereCoordinate) {K : Set ℂ}
    (hK : IsCompact K) (hKD : K ⊆ sphereMapCoordinateDomain univ H c d) :
    (∀ᶠ n in atTop, K ⊆ sphereMapCoordinateDomain univ (Hj n) c d) ∧
    TendstoUniformlyOn (fun n => sphereMapIn (Hj n) c d) (sphereMapIn H c d) atTop K := by
  let F : ℂ → S := H ∘ (sphereCoordinate c).symm
  let L : Set S := F '' K
  have hL : IsCompact L :=
    hK.image ((sphere_uniform_limit_continuous hHj h).comp (coordinate_inv_continuous c))
  have hLs : L ⊆ (sphereCoordinate d).source := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hKD hz).2
  have hdOpen := (coordinate_homeomorph d).1
  have hdCont : ContinuousOn (sphereCoordinate d) (sphereCoordinate d).source := by
    cases d
    · exact D12Complex.continuousOn_finiteCoordinate
    · exact D12Complex.continuousOn_infinityCoordinate
  obtain ⟨m, ht, hm, hcompact⟩ := YeChenII.sphericalMetric
  letI : MetricSpace S := m
  letI : TopologicalSpace S := m.toUniformSpace.toTopologicalSpace
  letI : @CompactSpace S m.toUniformSpace.toTopologicalSpace := hcompact
  have hL' : @IsCompact S m.toUniformSpace.toTopologicalSpace L := by rw [ht]; exact hL
  have hOpen' : @IsOpen S m.toUniformSpace.toTopologicalSpace (sphereCoordinate d).source := by
    rw [ht]
    exact hdOpen
  obtain ⟨δ, hδ, hδs⟩ := hL'.exists_cthickening_subset_open hOpen' hLs
  let M : Set S := Metric.cthickening δ L
  have hM : @IsCompact S m.toUniformSpace.toTopologicalSpace M :=
    Metric.isClosed_cthickening.isCompact
  have hLM : L ⊆ M := Metric.self_subset_cthickening L
  have hMcont : @ContinuousOn S ℂ m.toUniformSpace.toTopologicalSpace _ (sphereCoordinate d) M := by
    apply ContinuousOn.mono ?_ hδs
    change @ContinuousOn S ℂ m.toUniformSpace.toTopologicalSpace _ _ _
    rw [ht]
    exact hdCont
  have hzM : ∀ᶠ n in atTop, ∀ z ∈ K, Hj n ((sphereCoordinate c).symm z) ∈ M := by
    filter_upwards [h δ hδ] with n hn z hz
    apply Metric.mem_cthickening_of_dist_le _ (F z) _ _ (mem_image_of_mem F hz)
    rw [hm]
    exact (hn _).le
  constructor
  · filter_upwards [hzM] with n hn z hz
    exact ⟨(hKD hz).1, hδs (hn z hz)⟩
  · apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    obtain ⟨η, hη, hηε⟩ := Metric.uniformContinuousOn_iff.1
      (hM.uniformContinuousOn_of_continuous hMcont) ε hε
    filter_upwards [hzM, h η hη] with n hn hn' z hz
    apply hηε (F z) (hLM (mem_image_of_mem F hz)) _ (hn z hz)
    rw [dist_comm, hm]
    exact hn' _


open DiskSpec (sphericalArea sphericalDensity sphereFinite)
open CoefficientSpec (sphereCoefficientIn beltramiPullValue)

private theorem coordinate_target_univ (c : SphereCoordinate) :
    (sphereCoordinate c).target = univ := by cases c <;> rfl

private theorem density_pos (z : ℂ) : 0 < sphericalDensity z := by
  unfold sphericalDensity
  exact inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))

private theorem density_continuous : Continuous sphericalDensity := by
  unfold sphericalDensity
  exact (continuous_const.add (continuous_norm.pow 2)).inv₀ (fun z => (add_pos_of_pos_of_nonneg (show (0 : ℝ) < 1 from one_pos) (sq_nonneg ‖z‖)).ne')

private theorem sphere_chart_quasiMeasurePreserving (c : SphereCoordinate) :
    QuasiMeasurePreserving (sphereCoordinate c).symm planeArea sphericalArea := by
  have hm := (coordinate_inv_continuous c).measurable
  refine ⟨hm, Measure.AbsolutelyContinuous.mk fun A hA hnull => ?_⟩
  let B := (sphereCoordinate c).symm ⁻¹' A
  have hB : MeasurableSet B := hm hA
  have hBt : B ⊆ (GermSpec.chart (M := .sphere) c).target := by
    change B ⊆ (sphereCoordinate c).target
    rw [coordinate_target_univ]
    exact subset_univ _
  have hnull' : sphericalArea ((sphereCoordinate c).symm '' B) = 0 :=
    measure_mono_null (image_preimage_subset _ _) hnull
  have hformula := (Change.chart_area (M := .sphere) c B hB hBt).2
    (fun _ => (1 : ℝ≥0∞)) measurable_const
  change (∫⁻ x in (sphereCoordinate c).symm '' B, (1 : ℝ≥0∞) ∂sphericalArea) =
    ∫⁻ z in B, ENNReal.ofReal (sphericalDensity z ^ 2) * 1 ∂planeArea at hformula
  simp only [lintegral_const, one_mul, mul_one, Measure.restrict_apply_univ, hnull'] at hformula
  let ρ := fun z => ENNReal.ofReal (sphericalDensity z ^ 2)
  have hρ : Measurable ρ := (density_continuous.pow 2).measurable.ennreal_ofReal
  have hac : planeArea ≪ planeArea.withDensity ρ :=
    withDensity_absolutelyContinuous' hρ.aemeasurable
      (Eventually.of_forall fun z => ENNReal.ofReal_ne_zero_iff.mpr (by
        exact pow_pos (density_pos z) 2))
  rw [Measure.map_apply hm hA]
  apply hac
  rw [withDensity_apply _ hB]
  exact hformula.symm

private def coefficientPhase (c : SphereCoordinate) (z : ℂ) : ℂ :=
  match c with
  | .finite => 1
  | .reciprocal => star (-(z ^ 2)⁻¹) / (-(z ^ 2)⁻¹)

private theorem coefficientPhase_measurable (c : SphereCoordinate) :
    Measurable (coefficientPhase c) := by
  cases c
  · exact measurable_const
  · change Measurable (fun z : ℂ => star (-(z ^ 2)⁻¹) / (-(z ^ 2)⁻¹))
    fun_prop

private theorem norm_coefficientPhase_le (c : SphereCoordinate) (z : ℂ) :
    ‖coefficientPhase c z‖ ≤ 1 := by
  cases c
  · simp [coefficientPhase]
  · simp only [coefficientPhase, norm_div, norm_star]
    exact div_self_le_one _

private theorem sphereCoefficientIn_eq (c : SphereCoordinate) (β : S → ℂ) (z : ℂ) :
    sphereCoefficientIn c β z = β ((sphereCoordinate c).symm z) * coefficientPhase c z := by
  cases c
  · simp [sphereCoefficientIn, coefficientPhase]
    rfl
  · by_cases hz : z = 0
    · subst z
      simp [sphereCoefficientIn, coefficientPhase, beltramiPullValue]
    · change β (sphereFinite z⁻¹) * coefficientPhase .reciprocal z =
        β (D12Complex.infinityParametrization z) * coefficientPhase .reciprocal z
      rw [D12Complex.infinityParametrization_ne_zero _ hz]

private theorem sphereCoefficientIn_measurable (c : SphereCoordinate) {β : S → ℂ}
    (hβ : Measurable β) : Measurable (sphereCoefficientIn c β) := by
  simp_rw [show sphereCoefficientIn c β =
    fun z => β ((sphereCoordinate c).symm z) * coefficientPhase c z from
    funext (sphereCoefficientIn_eq c β)]
  exact (hβ.comp (coordinate_inv_continuous c).measurable).mul (coefficientPhase_measurable c)

private theorem sphereCoefficientIn_bound (c : SphereCoordinate) {β : S → ℂ} {k : ℝ}
    (hβ : ∀ᵐ x ∂sphericalArea, ‖β x‖ ≤ k) :
    ∀ᵐ z ∂planeArea, ‖sphereCoefficientIn c β z‖ ≤ k := by
  filter_upwards [(sphere_chart_quasiMeasurePreserving c).ae hβ] with z hz
  rw [sphereCoefficientIn_eq, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_coefficientPhase_le c z)).trans hz

private theorem sphereCoefficientIn_tendstoInMeasure
    {βj : ℕ → S → ℂ} {β : S → ℂ} (hm : ∀ n, Measurable (βj n))
    (h : TendstoInMeasure sphericalArea βj atTop β) (c : SphereCoordinate)
    {V : Set ℂ} (hV : planeArea V < ⊤) :
    TendstoInMeasure (planeArea.restrict V) (fun n => sphereCoefficientIn c (βj n))
      atTop (sphereCoefficientIn c β) := by
  letI : IsFiniteMeasure (planeArea.restrict V) := ⟨by simpa using hV⟩
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => (sphereCoefficientIn_measurable c (hm n)).aestronglyMeasurable)).2
  intro ns hns
  obtain ⟨ms, hms, ha⟩ := (h.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms, hms, ?_⟩
  filter_upwards [((sphere_chart_quasiMeasurePreserving c).ae ha).filter_mono ae_restrict_le]
    with z hz
  simp only [sphereCoefficientIn_eq]
  exact hz.mul_const _


open QcSpec (PlaneLocallyL2 PlaneTest planePartial planeTestPairing)

private theorem weakPartial_unique {U : Set ℂ} {e : ℂ} {u f g : ℂ → ℂ}
    (hf : HasWeakPartial U e u f) (hg : HasWeakPartial U e u g) :
    f =ᵐ[planeArea.restrict U] g := by
  apply Mollify.ae_eq_of_tests hf.1 hf.2.2.1 hg.2.2.1
  intro φ hφ
  rw [hf.2.2.2 φ hφ, hg.2.2.2 φ hφ]

private theorem weakPartial_congr_right {U : Set ℂ} {e : ℂ} {u f g : ℂ → ℂ}
    (hf : HasWeakPartial U e u f) (hfg : f =ᵐ[planeArea.restrict U] g) :
    HasWeakPartial U e u g := by
  refine ⟨hf.1, hf.2.1, hf.2.2.1.congr hfg, fun φ hφ => ?_⟩
  rw [← hf.2.2.2 φ hφ]
  exact integral_congr_ae (hfg.symm.mul EventuallyEq.rfl)

private theorem locallyL2_congr {U : Set ℂ} {u v : ℂ → ℂ}
    (h : PlaneLocallyL2 U u) (he : u =ᵐ[planeArea.restrict U] v) :
    PlaneLocallyL2 U v :=
  fun K hK hKU => (h K hK hKU).ae_eq (he.filter_mono (ae_mono (Measure.restrict_mono hKU le_rfl)))

private theorem w12_on_exhaustion
    {V : ℕ → Set ℂ} {u : ℂ → ℂ} {dx dy : ℕ → ℂ → ℂ}
    (ho : ∀ n, IsOpen (V n)) (hmono : Monotone V)
    (hh : ∀ n, HasW12Derivatives (V n) u (dx n) (dy n)) :
    ∃ x y, HasW12Derivatives (⋃ n, V n) u x y ∧
      ∀ n, x =ᵐ[planeArea.restrict (V n)] dx n ∧ y =ᵐ[planeArea.restrict (V n)] dy n := by
  classical
  let U := ⋃ n, V n
  have hVo (n : ℕ) : V n ⊆ U := subset_iUnion V n
  have hU : IsOpen U := isOpen_iUnion ho
  have hcomp {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) : ∃ n, K ⊆ V n :=
    hK.elim_directed_cover V ho hKU hmono.directed_le
  let glue (f : ℕ → ℂ → ℂ) (z : ℂ) : ℂ :=
    if hz : ∃ n, z ∈ V n then f (Nat.find hz) z else 0
  have hglue {f : ℕ → ℂ → ℂ} {e : ℂ} (h : ∀ n, HasWeakPartial (V n) e u (f n))
      (n : ℕ) : glue f =ᵐ[planeArea.restrict (V n)] f n := by
    have hcons (m : ℕ) : ∀ᵐ z ∂planeArea, z ∈ V m → m ≤ n → f m z = f n z := by
      by_cases hmn : m ≤ n
      · have hmn' := weakPartial_unique (h m) (WeakTest.weakPartial_mono (h n) (ho m) (hmono hmn))
        exact (ae_imp_of_ae_restrict hmn').mono (fun _ hz hm _ => hz hm)
      · exact Eventually.of_forall (fun _ _ hm => (hmn hm).elim)
    apply (ae_restrict_iff' (ho n).measurableSet).2
    filter_upwards [ae_all_iff.2 hcons] with z hz hzn
    have hex : ∃ m, z ∈ V m := ⟨n, hzn⟩
    simpa [glue, hex] using hz (Nat.find hex) (Nat.find_spec hex) (Nat.find_min' hex hzn)
  have hloc {f : ℕ → ℂ → ℂ} {e : ℂ} (h : ∀ n, HasWeakPartial (V n) e u (f n))
      (hf : ∀ n, PlaneLocallyL2 (V n) (f n)) : PlaneLocallyL2 U (glue f) := by
    intro K hK hKU
    obtain ⟨n, hn⟩ := hcomp hK hKU
    exact (locallyL2_congr (hf n) (hglue h n).symm) K hK hn
  have hglob {f : ℕ → ℂ → ℂ} {e : ℂ} (h : ∀ n, HasWeakPartial (V n) e u (f n)) :
      HasWeakPartial U e u (glue f) := by
    refine ⟨hU, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨n, hn⟩ := mem_iUnion.1 hx
      obtain ⟨s, hs, hi⟩ := (h n).2.1 x hn
      exact ⟨s, nhdsWithin_le_nhds ((ho n).nhdsWithin_eq hn ▸ hs), hi⟩
    · intro x hx
      obtain ⟨n, hn⟩ := mem_iUnion.1 hx
      obtain ⟨s, hs, hi⟩ := (weakPartial_congr_right (h n) (hglue h n).symm).2.2.1 x hn
      exact ⟨s, nhdsWithin_le_nhds ((ho n).nhdsWithin_eq hn ▸ hs), hi⟩
    · intro φ hφ
      obtain ⟨n, hn⟩ := hcomp φ.hasCompactSupport hφ
      have hder : tsupport (planePartial e φ) ⊆ V n :=
        (tsupport_fderiv_apply_subset ℝ e).trans hn
      have hp (v ψ : ℂ → ℂ) (hψ : tsupport ψ ⊆ V n) :
          planeTestPairing U v ψ = planeTestPairing (V n) v ψ := by
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet (hVo n)
        intro z hz
        rw [image_eq_zero_of_notMem_tsupport (f := ψ) (fun hz' => hz.2 (hψ hz')), mul_zero]
      rw [hp _ _ hn, hp _ _ hder]
      exact (weakPartial_congr_right (h n) (hglue h n).symm).2.2.2 φ hn
  have hx (n : ℕ) := (hh n).2.2.2.1
  have hy (n : ℕ) := (hh n).2.2.2.2
  refine ⟨glue dx, glue dy, ⟨?_, hloc hx (fun n => (hh n).2.1),
    hloc hy (fun n => (hh n).2.2.1), hglob hx, hglob hy⟩, fun n => ⟨hglue hx n, hglue hy n⟩⟩
  intro K hK hKU
  obtain ⟨n, hn⟩ := hcomp hK hKU
  exact (hh n).1 K hK hn

private theorem planeWeakBeltrami_on_exhaustion
    {V : ℕ → Set ℂ} {u β : ℂ → ℂ} (ho : ∀ n, IsOpen (V n)) (hmono : Monotone V)
    (hw : ∀ n, PlaneWeakBeltrami (V n) β u) : PlaneWeakBeltrami (⋃ n, V n) β u := by
  choose dx dy hh he using hw
  obtain ⟨x, y, h, hagree⟩ := w12_on_exhaustion ho hmono hh
  refine ⟨x, y, h, (ae_restrict_iUnion_iff V _).2 fun n => ?_⟩
  filter_upwards [(hagree n).1, (hagree n).2, he n] with z hxz hyz hez
  rwa [hxz, hyz]

private theorem locallyL2_of_continuousOn {U : Set ℂ} {u : ℂ → ℂ} (h : ContinuousOn u U) :
    PlaneLocallyL2 U u := by
  intro K hK hKU
  have hc := h.mono hKU
  have htop : planeArea K < ⊤ := hK.measure_lt_top (μ := volume)
  letI : IsFiniteMeasure (planeArea.restrict K) := ⟨by simpa using htop⟩
  obtain ⟨B, hB⟩ := hK.bddAbove_image hc.norm
  exact MemLp.of_bound (hc.aestronglyMeasurable hK.measurableSet) B
    ((ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun z hz => hB ⟨z, hz, rfl⟩))

private theorem eLpNorm_tendsto_of_uniformOn {V K : Set ℂ} {u : ℕ → ℂ → ℂ} {v : ℂ → ℂ}
    (hV : MeasurableSet V) (hVK : V ⊆ K) (hVt : planeArea V < ⊤)
    (hu : ∀ n, ContinuousOn (u n) K) (hv : ContinuousOn v K)
    (huv : TendstoUniformlyOn u v atTop K) :
    Tendsto (fun n => eLpNorm (u n - v) 2 (planeArea.restrict V)) atTop (𝓝 0) := by
  let μ := planeArea.restrict V
  let A (n : ℕ) := ⨆ z : V, edist (v z) (u n z)
  have hA : Tendsto A atTop (𝓝 0) := by
    apply ENNReal.tendsto_atTop_zero.2
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((EMetric.tendstoUniformlyOn_iff.1 huv) ε hε)
    exact ⟨N, fun n hn => iSup_le fun z => (hN n hn z (hVK z.2)).le⟩
  let M := μ univ ^ ((2 : ℝ≥0∞).toReal)⁻¹
  have hMt : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (by simpa [μ] using hVt.ne)
  have hMA : Tendsto (fun n => M * A n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hA (Or.inr hMt)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hMA (fun _ => bot_le) ?_
  intro n
  have hm : AEStronglyMeasurable (u n - v) μ :=
    ((hu n).mono hVK).aestronglyMeasurable hV |>.sub ((hv.mono hVK).aestronglyMeasurable hV)
  have hbound : ∀ᵐ z ∂μ, ‖(u n - v) z‖ₑ ≤ A n := by
    apply (ae_restrict_iff' hV).2
    filter_upwards with z hz
    rw [Pi.sub_apply, ← edist_eq_enorm_sub, edist_comm]
    exact le_iSup (fun w : V => edist (v w) (u n w)) ⟨z, hz⟩
  simpa [M, mul_comm] using eLpNorm_le_of_ae_enorm_bound hm hbound (p := (2 : ℝ≥0∞))

private theorem gradient_norm_le_of_metric_energy
    {V : Set ℂ} {g : GradientL2 ℂ (Fin 2) V} {a : ℂ → ℝ} {δ : ℝ} {E : ℝ≥0∞}
    (hV : MeasurableSet V) (hδ : 0 < δ) (ha : ∀ z ∈ V, δ ≤ a z) (hE : E < ⊤)
    (he : (∫⁻ z in V, ENNReal.ofReal (a z ^ 2 * (‖g 0 z‖ ^ 2 + ‖g 1 z‖ ^ 2)) ∂planeArea) ≤ E) :
    ‖g‖ ≤ Real.sqrt E.toReal / δ := by
  have hb : ENNReal.ofReal ((δ * ‖g‖) ^ 2) ≤ E := by
    have hconst : ∀ i, ∀ᵐ z ∂planeArea.restrict V, (δ • g) i z = δ • g i z := by
      intro i
      exact Lp.coeFn_smul δ (g i)
    have heng := weighted_energy (u := δ • g) (g := g) hconst
    rw [norm_smul, Real.norm_of_nonneg hδ.le] at heng
    rw [heng]
    refine le_trans (lintegral_mono_ae ?_) he
    apply (ae_restrict_iff' hV).2
    filter_upwards with z hz
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hδ.le (ha z hz) _) (by positivity)
  apply (le_div_iff₀ hδ).2
  rw [mul_comm]
  exact (Real.le_sqrt (by positivity) ENNReal.toReal_nonneg).2
    ((ENNReal.ofReal_le_iff_le_toReal hE.ne).1 hb)


open private weakPartial_congr_left from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.WeakTest

private theorem w12_mono {U V : Set ℂ} {u x y : ℂ → ℂ}
    (h : HasW12Derivatives U u x y) (hV : IsOpen V) (hVU : V ⊆ U) :
    HasW12Derivatives V u x y :=
  ⟨fun K hK hKV => h.1 K hK (hKV.trans hVU),
    fun K hK hKV => h.2.1 K hK (hKV.trans hVU),
    fun K hK hKV => h.2.2.1 K hK (hKV.trans hVU),
    WeakTest.weakPartial_mono h.2.2.2.1 hV hVU,
    WeakTest.weakPartial_mono h.2.2.2.2 hV hVU⟩

private theorem weakBeltrami_congr_left {V : Set ℂ} {u v β : ℂ → ℂ}
    (h : PlaneWeakBeltrami V β u) (he : u =ᵐ[planeArea.restrict V] v) :
    PlaneWeakBeltrami V β v := by
  obtain ⟨x, y, h, eq⟩ := h
  exact ⟨x, y, ⟨locallyL2_congr h.1 he, h.2.1, h.2.2.1,
    weakPartial_congr_left h.2.2.2.1 he, weakPartial_congr_left h.2.2.2.2 he⟩, eq⟩

private structure LocalGradientData (V : Opens ℂ) (u : ℕ → ℂ → ℂ) (v : ℂ → ℂ)
    (x y : ℕ → ℂ → ℂ) (C : ℝ) where
  uL : ℕ → PlaneL2 ℂ V
  vL : PlaneL2 ℂ V
  g : ℕ → GradientL2 ℂ (Fin 2) V
  v_eq : (vL : ℂ → ℂ) =ᵐ[planeArea.restrict V] v
  x_eq : ∀ n, (g n 0 : ℂ → ℂ) =ᵐ[planeArea.restrict V] x n
  y_eq : ∀ n, (g n 1 : ℂ → ℂ) =ᵐ[planeArea.restrict V] y n
  conv : Tendsto uL atTop (𝓝 vL)
  weakPartial : ∀ n i, HasWeakPartial V (coordinateDirection i) (uL n) (g n i)
  bound : ∀ n, ‖g n‖ ≤ C

private theorem local_gradient_data_of_energy
    (V : Opens ℂ) {U : ℕ → Set ℂ} {u : ℕ → ℂ → ℂ} {v : ℂ → ℂ}
    {x y : ℕ → ℂ → ℂ}
    {a : ℕ → ℂ → ℝ} {δ : ℝ} {E : ℝ≥0∞}
    (hK : IsCompact (closure (V : Set ℂ))) (hKU : ∀ n, closure (V : Set ℂ) ⊆ U n)
    (hu : ∀ n, ContinuousOn (u n) (closure (V : Set ℂ)))
    (hv : ContinuousOn v (closure (V : Set ℂ)))
    (huv : TendstoUniformlyOn u v atTop (closure (V : Set ℂ)))
    (hw : ∀ n, HasW12Derivatives (U n) (u n) (x n) (y n))
    (hδ : 0 < δ) (ha : ∀ n z, z ∈ (V : Set ℂ) → δ ≤ a n z)
    (hE : E < ⊤)
    (he : ∀ n, (∫⁻ z in V, ENNReal.ofReal
        (a n z ^ 2 * (‖x n z‖ ^ 2 + ‖y n z‖ ^ 2)) ∂planeArea) ≤ E) :
    Nonempty (LocalGradientData V u v x y (Real.sqrt E.toReal / δ)) := by
  let μ := planeArea.restrict (V : Set ℂ)
  have hVs : MeasurableSet (V : Set ℂ) := V.isOpen.measurableSet
  have hVfin : planeArea (V : Set ℂ) < ⊤ :=
    (measure_mono subset_closure).trans_lt (hK.measure_lt_top (μ := volume))
  have hμ : μ ≤ planeArea.restrict (closure (V : Set ℂ)) :=
    Measure.restrict_mono subset_closure le_rfl
  let w (n : ℕ) (i : Fin 2) : ℂ → ℂ := ![x n, y n] i
  have hwL (n : ℕ) (i : Fin 2) : MemLp (w n i) 2 μ := by
    fin_cases i
    · exact ((hw n).2.1 _ hK (hKU n)).mono_measure hμ
    · exact ((hw n).2.2.1 _ hK (hKU n)).mono_measure hμ
  let g (n : ℕ) : GradientL2 ℂ (Fin 2) V := toLp 2 (fun i => (hwL n i).toLp (w n i))
  have hg (n : ℕ) (i : Fin 2) : (g n i : ℂ → ℂ) =ᵐ[μ] w n i :=
    MemLp.coeFn_toLp (hwL n i)
  have hC (n : ℕ) : ‖g n‖ ≤ Real.sqrt E.toReal / δ := by
    refine gradient_norm_le_of_metric_energy hVs hδ (ha n) hE ?_
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (he n)
    filter_upwards [hg n 0, hg n 1] with z h0 h1
    rw [h0, h1]
    rfl
  have huL (n : ℕ) : MemLp (u n) 2 μ :=
    (locallyL2_of_continuousOn (hu n) _ hK Subset.rfl).mono_measure hμ
  have hvL : MemLp v 2 μ := (locallyL2_of_continuousOn hv _ hK Subset.rfl).mono_measure hμ
  let uL (n : ℕ) := (huL n).toLp (u n)
  let vL := hvL.toLp v
  have huvL : Tendsto uL atTop (𝓝 vL) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Lp.dist_def, uL, vL,
      eLpNorm_congr_ae ((MemLp.coeFn_toLp (huL _)).sub (MemLp.coeFn_toLp hvL))]
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (eLpNorm_tendsto_of_uniformOn hVs subset_closure hVfin hu hv huv)
  refine ⟨⟨uL, vL, g, MemLp.coeFn_toLp hvL, fun n => hg n 0,
    fun n => hg n 1, huvL, ?_, hC⟩⟩
  intro n i
  apply weakPartial_congr_right ?_ (hg n i).symm
  apply weakPartial_congr_left ?_ (MemLp.coeFn_toLp (huL n)).symm
  have hn := w12_mono (hw n) V.isOpen (subset_closure.trans (hKU n))
  fin_cases i
  · exact hn.2.2.2.1
  · exact hn.2.2.2.2

private theorem planeWeakBeltrami_of_local_energy
    (V : Opens ℂ) {U : ℕ → Set ℂ} {u : ℕ → ℂ → ℂ} {v : ℂ → ℂ}
    {x y : ℕ → ℂ → ℂ} {βj : ℕ → ℂ → ℂ} {β : ℂ → ℂ} {k : ℝ}
    {a : ℕ → ℂ → ℝ} {δ : ℝ} {E : ℝ≥0∞}
    (hK : IsCompact (closure (V : Set ℂ))) (hKU : ∀ n, closure (V : Set ℂ) ⊆ U n)
    (hu : ∀ n, ContinuousOn (u n) (closure (V : Set ℂ)))
    (hv : ContinuousOn v (closure (V : Set ℂ)))
    (huv : TendstoUniformlyOn u v atTop (closure (V : Set ℂ)))
    (hw : ∀ n, HasW12Derivatives (U n) (u n) (x n) (y n))
    (hδ : 0 < δ) (ha : ∀ n z, z ∈ (V : Set ℂ) → δ ≤ a n z)
    (hE : E < ⊤)
    (he : ∀ n, (∫⁻ z in V, ENNReal.ofReal
        (a n z ^ 2 * (‖x n z‖ ^ 2 + ‖y n z‖ ^ 2)) ∂planeArea) ≤ E)
    (hm : ∀ n, AEStronglyMeasurable (βj n) (planeArea.restrict V))
    (hβ : AEStronglyMeasurable β (planeArea.restrict V))
    (hbound : ∀ n, ∀ᵐ z ∂planeArea.restrict V, ‖βj n z‖ ≤ k)
    (hc : TendstoInMeasure (planeArea.restrict V) βj atTop β)
    (hEq : ∀ n, ∀ᵐ z ∂planeArea.restrict V,
      wirtingerBar (x n z) (y n z) = βj n z * wirtingerZ (x n z) (y n z)) :
    PlaneWeakBeltrami V β v := by
  obtain ⟨D⟩ := local_gradient_data_of_energy V hK hKU hu hv huv hw hδ ha hE he
  have hVfin : planeArea (V : Set ℂ) < ⊤ :=
    (measure_mono subset_closure).trans_lt (hK.measure_lt_top (μ := volume))
  refine weakBeltrami_congr_left
    (plane_weak_limit V D.uL D.vL D.g (Real.sqrt E.toReal / δ) βj β k hVfin
      (by positivity) D.conv D.weakPartial D.bound hm hβ hbound hc ?_) D.v_eq
  intro n
  filter_upwards [D.x_eq n, D.y_eq n, hEq n] with z h0 h1 hz
  rwa [h0, h1]

open QcSpec (sphericalDirichletEnergyFrom)
open DiskSpec (sphereInfty)
open QcweakSpec (targetPartial)
open private fderiv_complex from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Qcweak
open private transition_metric from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private def chartEnergy (H : S → S) (dx dy : SphereCoordinate → SphereCoordinate → ℂ → ℂ)
    (c d : SphereCoordinate) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (sphericalDensity (sphereMapIn H c d z) ^ 2 *
    (‖dx c d z‖ ^ 2 + ‖dy c d z‖ ^ 2))

private theorem sphereMapIn_continuousOn (H : S → S) (hH : Continuous H)
    (c d : SphereCoordinate) : ContinuousOn (sphereMapIn H c d)
      (sphereMapCoordinateDomain univ H c d) := by
  have hd : ContinuousOn (sphereCoordinate d) (sphereCoordinate d).source := by
    cases d
    · exact D12Complex.continuousOn_finiteCoordinate
    · exact D12Complex.continuousOn_infinityCoordinate
  exact hd.comp (hH.comp (coordinate_inv_continuous c)).continuousOn (fun _ hz => hz.2)

private theorem chartEnergy_target_eq
    {H : S → S} {dx dy : SphereCoordinate → SphereCoordinate → ℂ → ℂ}
    (hH : Continuous H)
    (hw : ∀ c d, HasW12Derivatives (sphereMapCoordinateDomain univ H c d)
      (sphereMapIn H c d) (dx c d) (dy c d)) (c d e : SphereCoordinate) :
    chartEnergy H dx dy c d =ᵐ[planeArea.restrict
      (sphereMapCoordinateDomain univ H c d ∩ sphereMapCoordinateDomain univ H c e)]
      chartEnergy H dx dy c e := by
  let Ud := sphereMapCoordinateDomain univ H c d
  let Ue := sphereMapCoordinateDomain univ H c e
  let U := Ud ∩ Ue
  let D := (sphereCoordinate d).symm ⁻¹' (sphereCoordinate e).source
  let T := GermSpec.coordinateMap (M := .sphere) (N := .sphere) d e id
  have hU : IsOpen U := (sphere_chart_domain_open hH c d).inter (sphere_chart_domain_open hH c e)
  have hD : IsOpen D := (coordinate_homeomorph e).1.preimage (coordinate_inv_continuous d)
  have hmap : MapsTo (sphereMapIn H c d) U D := by
    intro z hz
    have hzd : H ((sphereCoordinate c).symm z) ∈ (sphereCoordinate d).source := hz.1.2
    have hze : H ((sphereCoordinate c).symm z) ∈ (sphereCoordinate e).source := hz.2.2
    change (sphereCoordinate d).symm ((sphereCoordinate d) (H ((sphereCoordinate c).symm z))) ∈ (sphereCoordinate e).source
    rwa [(sphereCoordinate d).left_inv hzd]
  have hT : DifferentiableOn ℂ T D := by
    intro z hz
    have hzt : z ∈ (sphereCoordinate d).target := by rw [coordinate_target_univ]; trivial
    have hg := D12Complex.sphereCoordinate_transition d e ((sphereCoordinate d).symm z)
      ((sphereCoordinate d).map_target hzt) hz
    rw [(sphereCoordinate d).right_inv hzt] at hg
    exact hg.differentiableAt.differentiableWithinAt
  have hT' : ContDiffOn ℝ ∞ T D := by
    intro z hz
    exact ((hT.analyticAt (hD.mem_nhds hz)).restrictScalars (𝕜 := ℝ)).contDiffAt.contDiffWithinAt
  have he : EqOn (T ∘ sphereMapIn H c d) (sphereMapIn H c e) U := by
    intro z hz
    have hzd : H ((sphereCoordinate c).symm z) ∈ (sphereCoordinate d).source := hz.1.2
    change (sphereCoordinate e) ((sphereCoordinate d).symm
      ((sphereCoordinate d) (H ((sphereCoordinate c).symm z)))) = _
    rw [(sphereCoordinate d).left_inv hzd]
    rfl
  have hae := he.eventuallyEq_of_mem (self_mem_ae_restrict (μ := planeArea) hU.measurableSet)
  have hchain := Qcweak.target_chain_rule hD hmap hT'
    ((sphereMapIn_continuousOn H hH c d).mono inter_subset_left)
    (w12_mono (hw c d) hU inter_subset_left)
  have hW := w12_mono (hw c e) hU inter_subset_right
  have hx := weakPartial_unique
    (weakPartial_congr_left hchain.2.2.2.1 hae) hW.2.2.2.1
  have hy := weakPartial_unique
    (weakPartial_congr_left hchain.2.2.2.2 hae) hW.2.2.2.2
  filter_upwards [self_mem_ae_restrict hU.measurableSet, hx, hy] with z hz hxz hyz
  have hzT := (hT _ (hmap hz)).differentiableAt (hD.mem_nhds (hmap hz))
  have hρ := transition_metric (M := .sphere)
    (c := d) (d := e) (x := H ((sphereCoordinate c).symm z)) hz.1.2 hz.2.2
  change ‖deriv T (sphereMapIn H c d z)‖ * sphericalDensity (sphereMapIn H c e z) =
    sphericalDensity (sphereMapIn H c d z) at hρ
  simp only [chartEnergy, ← hxz, ← hyz, targetPartial, fderiv_complex hzT, norm_mul]
  congr 1
  rw [← hρ]
  ring


private theorem open_exhaustion (U : Set ℂ) (hU : IsOpen U) :
    ∃ V : ℕ → Set ℂ, (∀ n, IsOpen (V n)) ∧ Monotone V ∧ (⋃ n, V n) = U ∧
      ∀ n, IsCompact (closure (V n)) ∧ closure (V n) ⊆ U := by
  letI : LocallyCompactSpace U := hU.locallyCompactSpace
  let K := CompactExhaustion.choice U
  let V (n : ℕ) : Set ℂ := Subtype.val '' interior (K n)
  refine ⟨V, fun n => hU.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior,
    fun m n hmn => image_mono (interior_mono (K.subset hmn)), ?_, ?_⟩
  · apply Subset.antisymm
    · exact iUnion_subset fun n => by rintro _ ⟨x, _, rfl⟩; exact x.property
    · intro x hx
      obtain ⟨n, hn⟩ := K.exists_mem ⟨x, hx⟩
      exact mem_iUnion.2 ⟨n + 1, ⟨⟨x, hx⟩, K.subset_interior_succ n hn, rfl⟩⟩
  · intro n
    have hK : IsCompact (Subtype.val '' K n : Set ℂ) := (K.isCompact n).image continuous_subtype_val
    have hcl : closure (V n) ⊆ Subtype.val '' K n :=
      closure_minimal (image_mono interior_subset) hK.isClosed
    exact ⟨hK.of_isClosed_subset isClosed_closure hcl,
      hcl.trans (by rintro _ ⟨x, _, rfl⟩; exact x.property)⟩

private theorem sphere_chart_density_bounds
    {Hj : ℕ → S → S} {H : S → S} (hHj : ∀ n, Continuous (Hj n))
    (h : UniformSphereLimit Hj H) (c d : SphereCoordinate) {K : Set ℂ}
    (hK : IsCompact K) (hKD : K ⊆ sphereMapCoordinateDomain univ H c d) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ z ∈ K, δ ≤ sphericalDensity (sphereMapIn (Hj n) c d z) := by
  have hc := sphere_uniform_limit_continuous hHj h
  have hu := (sphere_uniform_limit_chart hHj h c d hK hKD).2
  obtain ⟨M, hM⟩ := hK.bddAbove_image (((sphereMapIn_continuousOn H hc c d).mono hKD).norm)
  have hnorm : ∀ᶠ n in atTop, ∀ z ∈ K, ‖sphereMapIn (Hj n) c d z‖ ≤ max M 0 + 1 := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hu) 1 one_pos] with n hn z hz
    have hn' : ‖sphereMapIn (Hj n) c d z - sphereMapIn H c d z‖ < 1 := by
      simpa only [dist_eq_norm, norm_sub_rev] using hn z hz
    have hzM := (hM ⟨z, hz, rfl⟩).trans (le_max_left M 0)
    linarith [norm_sub_norm_le (sphereMapIn (Hj n) c d z) (sphereMapIn H c d z)]
  refine ⟨sphericalDensity (max M 0 + 1 : ℝ), density_pos _, ?_⟩
  filter_upwards [hnorm] with n hn z hz
  have hMR : 0 ≤ max M 0 + 1 := by positivity
  change (1 + ‖((max M 0 + 1 : ℝ) : ℂ)‖ ^ 2)⁻¹ ≤
    (1 + ‖sphereMapIn (Hj n) c d z‖ ^ 2)⁻¹
  rw [Complex.norm_real, Real.norm_of_nonneg hMR]
  apply inv_anti₀ (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))
  exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) (hn z hz) 2) 1

open QcSpec (SphereWeakBeltrami)

private theorem sphere_weak_limit_of_chart_energy
    {Hj : ℕ → S → S} {H : S → S}
    {dx dy : ℕ → SphereCoordinate → SphereCoordinate → ℂ → ℂ}
    {βj : ℕ → CoefficientSpec.SphereCoefficient Set.univ}
    {β : CoefficientSpec.SphereCoefficient Set.univ} {k : ℝ} {E : ℝ≥0∞}
    (hHj : ∀ n, Continuous (Hj n)) (h : UniformSphereLimit Hj H)
    (hE : E < ⊤)
    (hw : ∀ n c d, HasW12Derivatives (sphereMapCoordinateDomain univ (Hj n) c d)
      (sphereMapIn (Hj n) c d) (dx n c d) (dy n c d))
    (he : ∀ n c d, (∫⁻ z in sphereMapCoordinateDomain univ (Hj n) c d,
      chartEnergy (Hj n) (dx n) (dy n) c d z ∂planeArea) ≤ E)
    (hb : ∀ n, ∀ᵐ x ∂sphericalArea, ‖βj n x‖ ≤ k)
    (hβ : TendstoInMeasure sphericalArea (fun n x => βj n x) atTop (fun x => β x))
    (hEq : ∀ n c d, ∀ᵐ z ∂planeArea.restrict (sphereMapCoordinateDomain univ (Hj n) c d),
      wirtingerBar (dx n c d z) (dy n c d z) =
        sphereCoefficientIn c (βj n) z * wirtingerZ (dx n c d z) (dy n c d z)) :
    SphereWeakBeltrami univ β H := by
  have hc := sphere_uniform_limit_continuous hHj h
  refine ⟨isOpen_univ, hc.continuousOn, fun c d => ?_⟩
  let U := sphereMapCoordinateDomain univ H c d
  obtain ⟨V, hV, hmono, hVU, hcl⟩ := open_exhaustion U (sphere_chart_domain_open hc c d)
  change PlaneWeakBeltrami U _ _
  rw [← hVU]
  apply planeWeakBeltrami_on_exhaustion hV hmono
  intro m
  obtain ⟨hdom, hconv⟩ := sphere_uniform_limit_chart hHj h c d (hcl m).1 (hcl m).2
  obtain ⟨δ, hδ, hδn⟩ := sphere_chart_density_bounds hHj h c d (hcl m).1 (hcl m).2
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hdom.and hδn)
  let n (j : ℕ) := j + N
  have hNt : Tendsto n atTop atTop := tendsto_add_atTop_nat N
  have htail (j : ℕ) := hN (n j) (Nat.le_add_left _ _)
  let W : Opens ℂ := ⟨V m, hV m⟩
  have hfin : planeArea (V m) < ⊤ :=
    (measure_mono subset_closure).trans_lt ((hcl m).1.measure_lt_top (μ := volume))
  have hmj (j : ℕ) : Measurable (βj j : S → ℂ) := (βj j).measurable
  have hβm : Measurable (β : S → ℂ) := β.measurable
  have hβ' := sphereCoefficientIn_tendstoInMeasure hmj hβ c hfin
  apply planeWeakBeltrami_of_local_energy W (U := fun j => sphereMapCoordinateDomain
    univ (Hj (n j)) c d) (u := fun j => sphereMapIn (Hj (n j)) c d)
    (x := fun j => dx (n j) c d) (y := fun j => dy (n j) c d)
    (a := fun j z => sphericalDensity (sphereMapIn (Hj (n j)) c d z))
    (βj := fun j => sphereCoefficientIn c (βj (n j))) (k := k)
    (hcl m).1 (fun j => (htail j).1)
    (fun j => (sphereMapIn_continuousOn _ (hHj _) c d).mono (htail j).1)
    ((sphereMapIn_continuousOn _ hc c d).mono (hcl m).2) (fun ent hent => hNt.eventually (hconv ent hent))
    (fun j => hw (n j) c d) hδ (fun j z hz => (htail j).2 z (subset_closure hz)) hE
  · intro j
    exact (lintegral_mono_set (subset_closure.trans (htail j).1)).trans (he (n j) c d)
  · intro j
    exact (sphereCoefficientIn_measurable c (hmj _)).aestronglyMeasurable
  · exact (sphereCoefficientIn_measurable c hβm).aestronglyMeasurable
  · intro j
    exact (sphereCoefficientIn_bound c (hb (n j))).filter_mono ae_restrict_le
  · exact hβ'.comp hNt
  · intro j
    exact (hEq (n j) c d).filter_mono (ae_mono
      (Measure.restrict_mono (subset_closure.trans (htail j).1) le_rfl))


private theorem sphereMapCoordinateDomain_eq (H : S → S) (c d : SphereCoordinate) :
    sphereMapCoordinateDomain univ H c d =
      (H ∘ (sphereCoordinate c).symm) ⁻¹' (sphereCoordinate d).source := by
  simp [sphereMapCoordinateDomain, QcSpec.sourceCoordinateDomain, coordinate_target_univ]

private def selectedEnergy (H : S → S) (dx dy : SphereCoordinate → SphereCoordinate → ℂ → ℂ)
    (c : SphereCoordinate) (z : ℂ) : ℝ≥0∞ := by
  classical
  exact chartEnergy H dx dy c
    (if H ((sphereCoordinate c).symm z) = sphereInfty then .reciprocal else .finite) z

private theorem chartEnergy_eq_selected
    {H : S → S} {dx dy : SphereCoordinate → SphereCoordinate → ℂ → ℂ}
    (hH : Continuous H)
    (hw : ∀ c d, HasW12Derivatives (sphereMapCoordinateDomain univ H c d)
      (sphereMapIn H c d) (dx c d) (dy c d)) (c d : SphereCoordinate) :
    chartEnergy H dx dy c d =ᵐ[planeArea.restrict (sphereMapCoordinateDomain univ H c d)]
      selectedEnergy H dx dy c := by
  classical
  let Ud := sphereMapCoordinateDomain univ H c d
  have ho := sphere_chart_domain_open hH c d
  have he0 := ae_imp_of_ae_restrict (chartEnergy_target_eq hH hw c d .finite)
  have he1 := ae_imp_of_ae_restrict (chartEnergy_target_eq hH hw c d .reciprocal)
  apply (ae_restrict_iff' ho.measurableSet).2
  filter_upwards [he0, he1] with z hz0 hz1 hz
  unfold selectedEnergy
  by_cases hp : H ((sphereCoordinate c).symm z) = sphereInfty
  · rw [if_pos hp]
    exact hz1 ⟨hz, by
      rw [sphereMapCoordinateDomain_eq]
      simpa only [Set.mem_preimage, Function.comp_apply, hp] using
        (show sphereInfty ∈ (sphereCoordinate .reciprocal).source from OnePoint.infty_ne_coe 0)⟩
  · rw [if_neg hp]
    exact hz0 ⟨hz, by
      rw [sphereMapCoordinateDomain_eq]
      exact hp⟩

private theorem sphericalDirichletEnergyFrom_eq_selected
    (H : S → S) (dx dy : SphereCoordinate → SphereCoordinate → ℂ → ℂ) :
    sphericalDirichletEnergyFrom H dx dy = ∫⁻ z, selectedEnergy H dx dy .finite z ∂planeArea :=
  rfl

private theorem finiteSource_chartEnergy_le
    {H : S → S} {dx dy : SphereCoordinate → SphereCoordinate → ℂ → ℂ}
    (hH : Continuous H)
    (hw : ∀ c d, HasW12Derivatives (sphereMapCoordinateDomain univ H c d)
      (sphereMapIn H c d) (dx c d) (dy c d)) (d : SphereCoordinate) :
    (∫⁻ z in sphereMapCoordinateDomain univ H .finite d,
      chartEnergy H dx dy .finite d z ∂planeArea) ≤ sphericalDirichletEnergyFrom H dx dy := by
  rw [sphericalDirichletEnergyFrom_eq_selected, lintegral_congr_ae (chartEnergy_eq_selected hH hw .finite d)]
  exact lintegral_mono' Measure.restrict_le_self le_rfl


open private homeChart homeChart_equiv from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open QcweakSpec (ConformalPlaneCoordinate sourcePartial)
open private conformal_smooth from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Qcweak

private def sourceTransition (c e : SphereCoordinate) : OpenPartialHomeomorph ℂ ℂ :=
  ((homeChart (M := .sphere) c).symm).trans (homeChart (M := .sphere) e)

private theorem homeChart_eq (c : SphereCoordinate) :
    (homeChart (M := .sphere) c).toPartialEquiv = sphereCoordinate c :=
  homeChart_equiv (M := .sphere) c

private theorem sourceTransition_source (c e : SphereCoordinate) :
    (sourceTransition c e).source =
      (sphereCoordinate c).target ∩ (sphereCoordinate c).symm ⁻¹' (sphereCoordinate e).source := by
  simp only [sourceTransition, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source]
  change (homeChart (M := .sphere) c).toPartialEquiv.target ∩
    (homeChart (M := .sphere) c).toPartialEquiv.symm ⁻¹'
      (homeChart (M := .sphere) e).toPartialEquiv.source = _
  simp only [homeChart_eq]

private theorem sourceTransition_symm (c e : SphereCoordinate) :
    (sourceTransition c e).symm = sourceTransition e c := by
  simp [sourceTransition, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]

private theorem sourceTransition_apply (c e : SphereCoordinate) (z : ℂ) :
    sourceTransition c e z = (sphereCoordinate e) ((sphereCoordinate c).symm z) := by
  change (homeChart (M := .sphere) e).toPartialEquiv
    ((homeChart (M := .sphere) c).toPartialEquiv.symm z) = _
  simp only [homeChart_eq]

private theorem sourceTransition_conformal (c e : SphereCoordinate) :
    ConformalPlaneCoordinate (sourceTransition c e) := by
  have hd (a b : SphereCoordinate) :
      DifferentiableOn ℂ (sourceTransition a b) (sourceTransition a b).source := by
    intro z hz
    rw [sourceTransition_source] at hz
    have hg := D12Complex.sphereCoordinate_transition a b ((sphereCoordinate a).symm z)
      ((sphereCoordinate a).map_target hz.1) hz.2
    rw [(sphereCoordinate a).right_inv hz.1] at hg
    rw [show (sourceTransition a b : ℂ → ℂ) = _ from funext (sourceTransition_apply a b)]
    exact hg.differentiableAt.differentiableWithinAt
  exact ⟨hd c e, (sourceTransition_symm c e).symm ▸ hd e c⟩

private theorem sourceTransition_preserves_target_value (H : S → S)
    (c e d : SphereCoordinate) {z : ℂ} (hz : z ∈ (sourceTransition c e).source) :
    sphereMapIn H e d (sourceTransition c e z) = sphereMapIn H c d z := by
  rw [sourceTransition_source] at hz
  simp only [sphereMapIn, Function.comp_apply, sourceTransition_apply,
    (sphereCoordinate e).left_inv hz.2]

private theorem sourceTransition_restrict_target (H : S → S) (hH : Continuous H)
    (c e d : SphereCoordinate) :
    ((sourceTransition c e).restrOpen (sphereMapCoordinateDomain univ H c d)
        (sphere_chart_domain_open hH c d)).target =
      (sourceTransition c e).target ∩ sphereMapCoordinateDomain univ H e d := by
  let T := sourceTransition c e
  let D := sphereMapCoordinateDomain univ H c d
  change T.target ∩ T.symm ⁻¹' D = _
  ext z
  simp only [mem_inter_iff, mem_preimage, D, T, sphereMapCoordinateDomain_eq, Function.comp_apply]
  constructor
  · rintro ⟨hz, hDz⟩
    refine ⟨hz, ?_⟩
    have hz' : z ∈ (sourceTransition e c).source := by
      rw [← sourceTransition_symm, OpenPartialHomeomorph.symm_source]
      exact hz
    rw [sourceTransition_source] at hz'
    simpa only [mem_preimage, Function.comp_apply, sourceTransition_symm, sourceTransition_apply,
      (sphereCoordinate c).left_inv hz'.2] using hDz
  · rintro ⟨hz, hEz⟩
    refine ⟨hz, ?_⟩
    have hz' : z ∈ (sourceTransition e c).source := by
      rw [← sourceTransition_symm, OpenPartialHomeomorph.symm_source]
      exact hz
    rw [sourceTransition_source] at hz'
    simpa only [mem_preimage, Function.comp_apply, sourceTransition_symm, sourceTransition_apply,
      (sphereCoordinate c).left_inv hz'.2] using hEz


private theorem restrict_compl_zero_inter (U : Set ℂ) :
    planeArea.restrict (({0}ᶜ : Set ℂ) ∩ U) = planeArea.restrict U := by
  apply Measure.restrict_congr_set
  have h : ∀ᵐ z ∂planeArea, z ∉ ({0} : Set ℂ) := by
    change ∀ᵐ z ∂(volume : Measure ℂ), z ∉ ({0} : Set ℂ)
    simp [ae_iff]
  filter_upwards [h] with z hz
  simp [hz]

private theorem reciprocalSource_chartEnergy_eq
    {H : S → S} {dx dy : SphereCoordinate → SphereCoordinate → ℂ → ℂ}
    (hH : Continuous H)
    (hw : ∀ c d, HasW12Derivatives (sphereMapCoordinateDomain univ H c d)
      (sphereMapIn H c d) (dx c d) (dy c d)) (d : SphereCoordinate) :
    (∫⁻ z in sphereMapCoordinateDomain univ H .reciprocal d,
      chartEnergy H dx dy .reciprocal d z ∂planeArea) =
    ∫⁻ z in sphereMapCoordinateDomain univ H .finite d,
      chartEnergy H dx dy .finite d z ∂planeArea := by
  let T₀ := sourceTransition .reciprocal .finite
  let Ur := sphereMapCoordinateDomain univ H .reciprocal d
  let Uf := sphereMapCoordinateDomain univ H .finite d
  let T := T₀.restrOpen Ur (sphere_chart_domain_open hH .reciprocal d)
  have hTs : T.source = ({0}ᶜ : Set ℂ) ∩ Ur := by
    rw [OpenPartialHomeomorph.restrOpen_source, sourceTransition_source]
    exact congrArg (fun s => s ∩ Ur) D12Complex.sphere_chart_overlap.2
  have hTt : T.target = ({0}ᶜ : Set ℂ) ∩ Uf := by
    rw [sourceTransition_restrict_target H hH]
    have ht : T₀.target = ({0}ᶜ : Set ℂ) := by
      rw [← OpenPartialHomeomorph.symm_source, sourceTransition_symm, sourceTransition_source]
      exact D12Complex.sphere_chart_overlap.1
    rw [ht]
  have hcon : ConformalPlaneCoordinate T := by
    have hcon₀ := sourceTransition_conformal .reciprocal .finite
    refine ⟨hcon₀.1.mono inter_subset_left, ?_⟩
    exact hcon₀.2.mono inter_subset_left
  have hfr := Qcweak.source_chain_rule T.symm (conformal_smooth
    ⟨hcon.2, T.symm_symm.symm ▸ hcon.1⟩)
    (w12_mono (hw .finite d) T.open_target (by change T.target ⊆ Uf; rw [hTt]; exact inter_subset_right))
  have hr := w12_mono (hw .reciprocal d) T.open_source (hTs ▸ inter_subset_right)
  have hmap :
      EqOn (sphereMapIn H .finite d ∘ T) (sphereMapIn H .reciprocal d) T.source := by
    intro z hz
    exact sourceTransition_preserves_target_value H .reciprocal .finite d hz.1
  have hAE := hmap.eventuallyEq_of_mem
    (self_mem_ae_restrict (μ := planeArea) T.open_source.measurableSet)
  have hx := weakPartial_unique (weakPartial_congr_left hfr.2.2.2.1 hAE) hr.2.2.2.1
  have hy := weakPartial_unique (weakPartial_congr_left hfr.2.2.2.2 hAE) hr.2.2.2.2
  let ρ (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (sphericalDensity (sphereMapIn H .finite d z) ^ 2)
  have henergy := Qcweak.conformal_source_energy T (dx .finite d) (dy .finite d) ρ hcon
  have hleft : (∫⁻ z in T.target, ρ z *
      ENNReal.ofReal (‖dx .finite d z‖ ^ 2 + ‖dy .finite d z‖ ^ 2) ∂planeArea) =
      ∫⁻ z in T.target, chartEnergy H dx dy .finite d z ∂planeArea := by
    unfold ρ chartEnergy
    simp_rw [ENNReal.ofReal_mul (sq_nonneg (sphericalDensity _))]
  have hright : (∫⁻ z in T.source, ρ (T z) * ENNReal.ofReal
      (‖sourcePartial T.symm (dx .finite d) (dy .finite d) 1 z‖ ^ 2 +
        ‖sourcePartial T.symm (dx .finite d) (dy .finite d) Complex.I z‖ ^ 2) ∂planeArea) =
      ∫⁻ z in T.source, chartEnergy H dx dy .reciprocal d z ∂planeArea := by
    apply lintegral_congr_ae
    filter_upwards [hx, hy, self_mem_ae_restrict T.open_source.measurableSet] with z hzx hzy hz
    rw [hzx, hzy, ← ENNReal.ofReal_mul (sq_nonneg (sphericalDensity _))]
    have hzmap := hmap hz
    change sphereMapIn H .finite d (T z) = sphereMapIn H .reciprocal d z at hzmap
    simp only [chartEnergy, hzmap]
  rw [hleft, hright, hTs, hTt, restrict_compl_zero_inter, restrict_compl_zero_inter] at henergy
  exact henergy.symm

private theorem sphere_chartEnergy_le
    {H : S → S} {dx dy : SphereCoordinate → SphereCoordinate → ℂ → ℂ}
    (hH : Continuous H)
    (hw : ∀ c d, HasW12Derivatives (sphereMapCoordinateDomain univ H c d)
      (sphereMapIn H c d) (dx c d) (dy c d)) (c d : SphereCoordinate) :
    (∫⁻ z in sphereMapCoordinateDomain univ H c d,
      chartEnergy H dx dy c d z ∂planeArea) ≤ sphericalDirichletEnergyFrom H dx dy := by
  cases c
  · exact finiteSource_chartEnergy_le hH hw d
  · rw [reciprocalSource_chartEnergy_eq hH hw d]
    exact finiteSource_chartEnergy_le hH hw d


private def cutGradient {V B : Set ℂ} (hB : MeasurableSet B)
    (g : GradientL2 ℂ (Fin 2) V) : GradientL2 ℂ (Fin 2) V :=
  toLp 2 (fun i => ((Lp.memLp (g i)).indicator hB.nullMeasurableSet).toLp (B.indicator (g i : ℂ → ℂ)))

private theorem cutGradient_ae {V B : Set ℂ} (hB : MeasurableSet B)
    (g : GradientL2 ℂ (Fin 2) V) (i : Fin 2) :
    (cutGradient hB g i : ℂ → ℂ) =ᵐ[planeArea.restrict V] B.indicator (g i : ℂ → ℂ) :=
  MemLp.coeFn_toLp ((Lp.memLp (g i)).indicator hB.nullMeasurableSet)

private theorem cutGradient_pairing {V B : Set ℂ} (hB : MeasurableSet B)
    (g t : GradientL2 ℂ (Fin 2) V) :
    gradientPairing (cutGradient hB g) t = gradientPairing g (cutGradient hB t) := by
  unfold gradientPairing planeTestPairing
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards [cutGradient_ae hB g i, cutGradient_ae hB t i] with z hgz htz
  rw [hgz, htz]
  by_cases hz : z ∈ B
  · simp [hz]
  · simp [hz]

private theorem cutGradient_energy {V B : Set ℂ} (hB : MeasurableSet B) (hBV : B ⊆ V)
    (g : GradientL2 ℂ (Fin 2) V) {x y : ℂ → ℂ}
    (hx : (g 0 : ℂ → ℂ) =ᵐ[planeArea.restrict V] x)
    (hy : (g 1 : ℂ → ℂ) =ᵐ[planeArea.restrict V] y) :
    ENNReal.ofReal (‖cutGradient hB g‖ ^ 2) =
      ∫⁻ z in B, ENNReal.ofReal (‖x z‖ ^ 2 + ‖y z‖ ^ 2) ∂planeArea := by
  rw [gradient_energy]
  calc
    _ = ∫⁻ z in V, B.indicator (fun z => ENNReal.ofReal (‖x z‖ ^ 2 + ‖y z‖ ^ 2)) z
        ∂planeArea := by
      apply lintegral_congr_ae
      filter_upwards [cutGradient_ae hB g 0, cutGradient_ae hB g 1, hx, hy] with z ha hb hxz hyz
      rw [ha, hb]
      by_cases hz : z ∈ B
      · simp [hz, hxz, hyz]
      · simp [hz]
    _ = _ := by rw [lintegral_indicator hB, Measure.restrict_restrict hB, inter_eq_left.mpr hBV]

open scoped InnerProductSpace
open private gradientPairing_comm conjGradient norm_conjGradient from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.WeakTest

private theorem norm_le_liminf_of_gradientPairing
    {V : Set ℂ} {g : ℕ → GradientL2 ℂ (Fin 2) V} {d : GradientL2 ℂ (Fin 2) V}
    {C : ℝ} (hC : ∀ᶠ n in atTop, ‖g n‖ ≤ C)
    (hw : ∀ t, Tendsto (fun n => gradientPairing (g n) t) atTop (𝓝 (gradientPairing d t))) :
    ‖d‖ ≤ liminf (fun n => ‖g n‖) atTop := by
  have hC' : ∀ᶠ n in atTop, ‖conjGradient (g n)‖ ≤ C := by
    simpa only [norm_conjGradient] using hC
  have h := WeakTest.norm_le_liminf_of_inner (𝕜 := ℂ) (v := conjGradient d) hC'
    (fun t => by simpa only [inner_conjGradient] using hw t)
  simpa only [norm_conjGradient] using h

private theorem energy_eventually_ge_of_weak
    {V : Set ℂ} {g : ℕ → GradientL2 ℂ (Fin 2) V} {d : GradientL2 ℂ (Fin 2) V}
    {E : ℝ≥0∞} (hE : E < ⊤) (hC : ∀ n, ENNReal.ofReal (‖g n‖ ^ 2) ≤ E)
    (hw : ∀ t, Tendsto (fun n => gradientPairing (g n) t) atTop (𝓝 (gradientPairing d t)))
    (r : ℝ≥0∞) (hr : r < ENNReal.ofReal (‖d‖ ^ 2)) :
    ∀ᶠ n in atTop, r ≤ ENNReal.ofReal (‖g n‖ ^ 2) := by
  have rfin : r ≠ ⊤ := (hr.trans ENNReal.ofReal_lt_top).ne
  have hg (n : ℕ) : ‖g n‖ ≤ Real.sqrt E.toReal :=
    (Real.le_sqrt (norm_nonneg _) ENNReal.toReal_nonneg).2
      ((ENNReal.ofReal_le_iff_le_toReal hE.ne).1 (hC n))
  have hlim := norm_le_liminf_of_gradientPairing (Eventually.of_forall hg) hw
  have hr' : Real.sqrt r.toReal < ‖d‖ := by
    apply (Real.sqrt_lt ENNReal.toReal_nonneg (norm_nonneg _)).2
    exact (ENNReal.toReal_lt_toReal rfin ENNReal.ofReal_ne_top).2 hr |>.trans_eq
      (ENNReal.toReal_ofReal (sq_nonneg _))
  filter_upwards [eventually_lt_of_lt_liminf (hr'.trans_le hlim)
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => norm_nonneg (g n)))]
    with n hn
  rw [← ENNReal.ofReal_toReal rfin]
  exact ENNReal.ofReal_le_ofReal ((Real.sqrt_le_left (norm_nonneg _)).1 hn.le)


private theorem density_tendstoUniformlyOn {K : Set ℂ} {u : ℕ → ℂ → ℂ} {v : ℂ → ℂ}
    (hK : IsCompact K) (hv : ContinuousOn v K) (h : TendstoUniformlyOn u v atTop K) :
    TendstoUniformlyOn (fun n z => sphericalDensity (u n z))
      (fun z => sphericalDensity (v z)) atTop K := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hv
  let L := Metric.closedBall (0 : ℂ) (B + 1)
  have hvL (z : ℂ) (hz : z ∈ K) : v z ∈ L := by
    change dist (v z) 0 ≤ B + 1
    rw [dist_zero_right]
    linarith [hB z hz]
  have huL : ∀ᶠ n in atTop, ∀ z ∈ K, u n z ∈ L := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.1 h) 1 one_pos] with n hn z hz
    change dist (u n z) 0 ≤ B + 1
    have hh := dist_triangle (u n z) (v z) 0
    rw [dist_zero_right, dist_comm (u n z) (v z), dist_zero_right] at hh
    rw [dist_zero_right]
    linarith [hn z hz, hB z hz]
  have hc : UniformContinuousOn sphericalDensity L :=
    (isCompact_closedBall 0 _).uniformContinuousOn_of_continuous density_continuous.continuousOn
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := Metric.uniformContinuousOn_iff.1 hc ε hε
  filter_upwards [huL, (Metric.tendstoUniformlyOn_iff.1 h) δ hδ] with n hn hn' z hz
  exact hδε _ (hvL z hz) _ (hn z hz) (hn' z hz)

private theorem shift_eventually {P : ℕ → Prop} {N : ℕ}
    (h : ∀ᶠ n in atTop, P (n + N)) : ∀ᶠ n in atTop, P n := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨M + N, fun n hn => ?_⟩
  have hN : N ≤ n := (Nat.le_add_left _ _).trans hn
  have hmn : M ≤ n - N := by omega
  simpa [Nat.sub_add_cancel hN] using hM (n - N) hmn

private theorem sphere_chart_local_limit
    {Hj : ℕ → S → S} {H : S → S}
    {dx dy : ℕ → SphereCoordinate → SphereCoordinate → ℂ → ℂ}
    {E : ℝ≥0∞}
    (hHj : ∀ n, Continuous (Hj n)) (h : UniformSphereLimit Hj H)
    (hE : E < ⊤)
    (hw : ∀ n c d, HasW12Derivatives (sphereMapCoordinateDomain univ (Hj n) c d)
      (sphereMapIn (Hj n) c d) (dx n c d) (dy n c d))
    (he : ∀ n c d, (∫⁻ z in sphereMapCoordinateDomain univ (Hj n) c d,
      chartEnergy (Hj n) (dx n) (dy n) c d z ∂planeArea) ≤ E)
    (c d : SphereCoordinate) (V : Opens ℂ)
    (hK : IsCompact (closure (V : Set ℂ)))
    (hKD : closure (V : Set ℂ) ⊆ sphereMapCoordinateDomain univ H c d) :
    ∃ x y, HasW12Derivatives V (sphereMapIn H c d) x y ∧
      ∀ B : Set ℂ, MeasurableSet B → B ⊆ (V : Set ℂ) →
        ∀ r : ℝ≥0∞, r < (∫⁻ z in B, ENNReal.ofReal
          (sphericalDensity (sphereMapIn H c d z) ^ 2 * (‖x z‖ ^ 2 + ‖y z‖ ^ 2)) ∂planeArea) →
          ∀ᶠ n in atTop, r ≤ ∫⁻ z in B, chartEnergy (Hj n) (dx n) (dy n) c d z ∂planeArea := by
  have hc := sphere_uniform_limit_continuous hHj h
  obtain ⟨hdom, hconv⟩ := sphere_uniform_limit_chart hHj h c d hK hKD
  obtain ⟨δ, hδ, hδn⟩ := sphere_chart_density_bounds hHj h c d hK hKD
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hdom.and hδn)
  let n (j : ℕ) := j + N
  have hNt : Tendsto n atTop atTop := tendsto_add_atTop_nat N
  have htail (j : ℕ) := hN (n j) (Nat.le_add_left _ _)
  let a (j : ℕ) (z : ℂ) := sphericalDensity (sphereMapIn (Hj (n j)) c d z)
  let b (z : ℂ) := sphericalDensity (sphereMapIn H c d z)
  have hcu (j : ℕ) : ContinuousOn (sphereMapIn (Hj (n j)) c d) (closure (V : Set ℂ)) :=
    (sphereMapIn_continuousOn _ (hHj _) c d).mono (htail j).1
  have hcv : ContinuousOn (sphereMapIn H c d) (closure (V : Set ℂ)) :=
    (sphereMapIn_continuousOn _ hc c d).mono hKD
  have hcn : TendstoUniformlyOn (fun j => sphereMapIn (Hj (n j)) c d) (sphereMapIn H c d)
      atTop (closure (V : Set ℂ)) := fun ent hent => hNt.eventually (hconv ent hent)
  obtain ⟨D⟩ := local_gradient_data_of_energy V (a := a) hK
    (fun j => (htail j).1) hcu hcv hcn (fun j => hw (n j) c d)
    hδ (fun j z hz => (htail j).2 z (subset_closure hz)) hE
    (fun j => (lintegral_mono_set (subset_closure.trans (htail j).1)).trans (he (n j) c d))
  obtain ⟨g, hg, hweak, _⟩ := WeakTest.gradient_limit V coordinateDirection D.uL D.vL D.g _
    (by positivity) D.conv D.weakPartial D.bound
  refine ⟨g 0, g 1, ⟨locallyL2_congr (memLpOn_of_Lp D.vL) D.v_eq, memLpOn_of_Lp (g 0),
    memLpOn_of_Lp (g 1), weakPartial_congr_left (hg 0) D.v_eq,
    weakPartial_congr_left (hg 1) D.v_eq⟩, ?_⟩
  obtain ⟨f, t, hf, ht, hwf, _⟩ := WeakTest.weighted_gradient_limit (V : Set ℂ)
    (closure (V : Set ℂ)) D.g g _ a b V.isOpen.measurableSet subset_closure hK
    (fun j => density_continuous.comp_continuousOn (hcu j))
    (density_continuous.comp_continuousOn hcv)
    (density_tendstoUniformlyOn hK hcv hcn) D.bound hweak
  intro B hB hBV r hr
  have hefn (j : ℕ) :
      ENNReal.ofReal (‖cutGradient hB (f j)‖ ^ 2) =
        ∫⁻ z in B, chartEnergy (Hj (n j)) (dx (n j)) (dy (n j)) c d z ∂planeArea := by
    have hfx : (f j 0 : ℂ → ℂ) =ᵐ[planeArea.restrict V] fun z => a j z • dx (n j) c d z := by
      filter_upwards [hf j 0, D.x_eq j] with z h1 h2
      rw [h1, h2]
    have hfy : (f j 1 : ℂ → ℂ) =ᵐ[planeArea.restrict V] fun z => a j z • dy (n j) c d z := by
      filter_upwards [hf j 1, D.y_eq j] with z h1 h2
      rw [h1, h2]
    rw [cutGradient_energy hB hBV (f j) hfx hfy]
    simp only [chartEnergy, a, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_add]
  have het : ENNReal.ofReal (‖cutGradient hB t‖ ^ 2) =
      ∫⁻ z in B, ENNReal.ofReal
        (b z ^ 2 * (‖g 0 z‖ ^ 2 + ‖g 1 z‖ ^ 2)) ∂planeArea := by
    rw [cutGradient_energy hB hBV t (ht 0) (ht 1)]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_add]
  have hfb (j : ℕ) : ENNReal.ofReal (‖cutGradient hB (f j)‖ ^ 2) ≤ E := by
    rw [hefn]
    exact (lintegral_mono_set (hBV.trans (subset_closure.trans (htail j).1))).trans (he (n j) c d)
  have hweakB (s : GradientL2 ℂ (Fin 2) V) :
      Tendsto (fun j => gradientPairing (cutGradient hB (f j)) s) atTop
        (𝓝 (gradientPairing (cutGradient hB t) s)) := by
    simpa only [cutGradient_pairing] using hwf (cutGradient hB s)
  apply shift_eventually (N := N)
  simpa only [n, hefn] using energy_eventually_ge_of_weak hE hfb hweakB r
    (het.symm ▸ hr)


private theorem add_le_of_eventual_lower_bounds
    {a b E : ℝ≥0∞} {F G : ℕ → ℝ≥0∞}
    (ha : ∀ r < a, ∀ᶠ n in atTop, r ≤ F n)
    (hb : ∀ r < b, ∀ᶠ n in atTop, r ≤ G n)
    (hE : ∀ᶠ n in atTop, F n + G n ≤ E) : a + b ≤ E := by
  have hs (x : ℝ≥0∞) : (⨆ r : {r : ℝ≥0∞ // r = 0 ∨ r < x}, (r : ℝ≥0∞)) = x := by
    apply le_antisymm (iSup_le fun r => r.2.elim (fun hz => by rw [hz]; exact bot_le) le_of_lt)
    apply le_of_forall_lt
    intro r hr
    obtain ⟨t, hrt, htx⟩ := exists_between hr
    exact hrt.trans_le (le_iSup (fun s : {s : ℝ≥0∞ // s = 0 ∨ s < x} => (s : ℝ≥0∞)) ⟨t, Or.inr htx⟩)
  letI : Nonempty {r : ℝ≥0∞ // r = 0 ∨ r < a} := ⟨⟨0, Or.inl rfl⟩⟩
  letI : Nonempty {r : ℝ≥0∞ // r = 0 ∨ r < b} := ⟨⟨0, Or.inl rfl⟩⟩
  rw [← hs a, ← hs b]
  apply ENNReal.iSup_add_iSup_le
  intro r s
  have hra : ∀ᶠ n in atTop, (r : ℝ≥0∞) ≤ F n :=
    r.2.elim (fun hz => Eventually.of_forall fun _ => by rw [hz]; exact bot_le) (ha r)
  have hrb : ∀ᶠ n in atTop, (s : ℝ≥0∞) ≤ G n :=
    s.2.elim (fun hz => Eventually.of_forall fun _ => by rw [hz]; exact bot_le) (hb s)
  obtain ⟨n, hn, hm, he⟩ := (hra.and (hrb.and hE)).exists
  exact (add_le_add hn hm).trans he

private theorem sphere_limit_derivatives
    {Hj : ℕ → S → S} {H : S → S}
    {dx dy : ℕ → SphereCoordinate → SphereCoordinate → ℂ → ℂ}
    {E : ℝ≥0∞}
    (hHj : ∀ n, Continuous (Hj n)) (h : UniformSphereLimit Hj H)
    (hE : E < ⊤)
    (hw : ∀ n c d, HasW12Derivatives (sphereMapCoordinateDomain univ (Hj n) c d)
      (sphereMapIn (Hj n) c d) (dx n c d) (dy n c d))
    (he : ∀ n c d, (∫⁻ z in sphereMapCoordinateDomain univ (Hj n) c d,
      chartEnergy (Hj n) (dx n) (dy n) c d z ∂planeArea) ≤ E) :
    ∀ c d, ∃ x y, HasW12Derivatives (sphereMapCoordinateDomain univ H c d)
      (sphereMapIn H c d) x y := by
  intro c d
  have hc := sphere_uniform_limit_continuous hHj h
  obtain ⟨V, ho, hm, heq, hcl⟩ := open_exhaustion _ (sphere_chart_domain_open hc c d)
  have hel (n : ℕ) : ∃ x y, HasW12Derivatives (V n) (sphereMapIn H c d) x y := by
    obtain ⟨x, y, hw', _⟩ := sphere_chart_local_limit hHj h hE hw he c d
      ⟨V n, ho n⟩ (hcl n).1 (hcl n).2
    exact ⟨x, y, hw'⟩
  choose x y hxy using hel
  obtain ⟨x', y', hw', _⟩ := w12_on_exhaustion ho hm hxy
  rw [heq] at hw'
  exact ⟨x', y', hw'⟩

private theorem sphere_limit_energy_bound
    {Hj : ℕ → S → S} {H : S → S}
    {dx dy : ℕ → SphereCoordinate → SphereCoordinate → ℂ → ℂ}
    {x y : SphereCoordinate → SphereCoordinate → ℂ → ℂ} {E : ℝ≥0∞}
    (hHj : ∀ n, Continuous (Hj n)) (h : UniformSphereLimit Hj H)
    (hE : E < ⊤)
    (hw : ∀ n c d, HasW12Derivatives (sphereMapCoordinateDomain univ (Hj n) c d)
      (sphereMapIn (Hj n) c d) (dx n c d) (dy n c d))
    (he : ∀ n, sphericalDirichletEnergyFrom (Hj n) (dx n) (dy n) ≤ E)
    (hxy : ∀ c d, HasW12Derivatives (sphereMapCoordinateDomain univ H c d)
      (sphereMapIn H c d) (x c d) (y c d)) :
    sphericalDirichletEnergyFrom H x y ≤ E := by
  have hc := sphere_uniform_limit_continuous hHj h
  let U (d : SphereCoordinate) := sphereMapCoordinateDomain univ H .finite d
  have hU (d : SphereCoordinate) : IsOpen (U d) := sphere_chart_domain_open hc .finite d
  choose V hV hmono hiU hK using fun d => open_exhaustion (U d) (hU d)
  let A (m : ℕ) := V .finite m
  let B (m : ℕ) := V .reciprocal m \ U .finite
  have hVm (d : SphereCoordinate) (m : ℕ) : V d m ⊆ U d :=
    subset_closure.trans (hK d m).2
  have hAB (m : ℕ) : Disjoint (A m) (B m) :=
    disjoint_left.2 fun _ ha hb => hb.2 (hVm .finite m ha)
  have hAm (m : ℕ) : MeasurableSet (A m) := (hV .finite m).measurableSet
  have hBm (m : ℕ) : MeasurableSet (B m) :=
    (hV .reciprocal m).measurableSet.diff (hU .finite).measurableSet
  have hmonoAB : Monotone (fun m => A m ∪ B m) :=
    fun _ _ hmn => union_subset_union (hmono .finite hmn)
      (sdiff_subset_sdiff (hmono .reciprocal hmn) Subset.rfl)
  have hcover : (⋃ m, A m ∪ B m) = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hz : z ∈ U .finite
    · obtain ⟨m, hz⟩ := mem_iUnion.1 ((hiU .finite).symm ▸ hz)
      exact mem_iUnion.2 ⟨m, Or.inl hz⟩
    · have hz' : H (sphereFinite z) = sphereInfty := by
        by_contra hn
        exact hz (by rw [show U .finite = _ from sphereMapCoordinateDomain_eq H .finite .finite]; exact hn)
      have hzB : z ∈ U .reciprocal := by
        rw [show U .reciprocal = _ from sphereMapCoordinateDomain_eq H .finite .reciprocal]
        change H (sphereFinite z) ∈ (sphereCoordinate .reciprocal).source
        rw [hz']
        exact OnePoint.infty_ne_coe 0
      obtain ⟨m, hm⟩ := mem_iUnion.1 ((hiU .reciprocal).symm ▸ hzB)
      exact mem_iUnion.2 ⟨m, Or.inr ⟨hm, hz⟩⟩
  rw [sphericalDirichletEnergyFrom_eq_selected, ← Measure.restrict_univ (μ := planeArea),
    ← hcover, setLIntegral_iUnion_of_directed _ hmonoAB.directed_le]
  apply iSup_le
  intro m
  rw [lintegral_union (hBm m) (hAB m)]
  let W : SphereCoordinate → Set ℂ
    | .finite => A m
    | .reciprocal => B m
  have hWV (d : SphereCoordinate) : W d ⊆ V d m := by cases d <;> simp [W, A, B]
  have hMW (d : SphereCoordinate) : MeasurableSet (W d) := by
    cases d
    · exact hAm m
    · exact hBm m
  let L (d : SphereCoordinate) :=
    ∫⁻ z in W d, selectedEnergy H x y .finite z ∂planeArea
  let Lj (d : SphereCoordinate) (n : ℕ) :=
    ∫⁻ z in W d, chartEnergy (Hj n) (dx n) (dy n) .finite d z ∂planeArea
  change L .finite + L .reciprocal ≤ E
  have hchart (n : ℕ) (c d : SphereCoordinate) :
      (∫⁻ z in sphereMapCoordinateDomain univ (Hj n) c d,
        chartEnergy (Hj n) (dx n) (dy n) c d z ∂planeArea) ≤ E :=
    (sphere_chartEnergy_le (hHj n) (hw n) c d).trans (he n)
  have hlower (d : SphereCoordinate) (r : ℝ≥0∞) (hr : r < L d) :
      ∀ᶠ n in atTop, r ≤ Lj d n := by
    let O : Opens ℂ := ⟨V d m, hV d m⟩
    obtain ⟨x', y', hw', hlow⟩ := sphere_chart_local_limit hHj h hE hw hchart
      .finite d O (hK d m).1 (hK d m).2
    have hres := w12_mono (hxy .finite d) O.isOpen (hVm d m)
    have hx' := weakPartial_unique hres.2.2.2.1 hw'.2.2.2.1
    have hy' := weakPartial_unique hres.2.2.2.2 hw'.2.2.2.2
    have heq : L d = ∫⁻ z in W d, ENNReal.ofReal
        (sphericalDensity (sphereMapIn H .finite d z) ^ 2 * (‖x' z‖ ^ 2 + ‖y' z‖ ^ 2)) ∂planeArea := by
      apply lintegral_congr_ae
      have hμ := ae_mono (Measure.restrict_mono (hWV d) (le_refl planeArea))
      have hsel := (chartEnergy_eq_selected hc hxy .finite d).symm.filter_mono
        (ae_mono (Measure.restrict_mono ((hWV d).trans (hVm d m)) le_rfl))
      filter_upwards [hsel, hx'.filter_mono hμ, hy'.filter_mono hμ] with z hz hzx hzy
      simpa [chartEnergy, hzx, hzy] using hz
    exact hlow (W d) (hMW d) (hWV d) r (heq ▸ hr)
  apply add_le_of_eventual_lower_bounds (hlower .finite) (hlower .reciprocal)
  have hdom (d : SphereCoordinate) : ∀ᶠ n in atTop, W d ⊆ sphereMapCoordinateDomain univ (Hj n) .finite d :=
    (sphere_uniform_limit_chart hHj h .finite d (hK d m).1 (hK d m).2).1.mono
      fun _ hn => (hWV d).trans (subset_closure.trans hn)
  filter_upwards [hdom .finite, hdom .reciprocal] with n hn₀ hn₁
  have hl (d : SphereCoordinate) (hn : W d ⊆ sphereMapCoordinateDomain univ (Hj n) .finite d) :
      Lj d n = ∫⁻ z in W d, selectedEnergy (Hj n) (dx n) (dy n) .finite z ∂planeArea :=
    lintegral_congr_ae ((chartEnergy_eq_selected (hHj n) (hw n) .finite d).filter_mono
      (ae_mono (Measure.restrict_mono hn le_rfl)))
  rw [hl .finite hn₀, hl .reciprocal hn₁, ← lintegral_union (hBm m) (hAB m)]
  exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans
    ((sphericalDirichletEnergyFrom_eq_selected _ _ _).symm ▸ he n)

open QcSpec (HasSphereDirichletEnergy)

theorem sphere_energy_limit : sphere_energy_limit_type := by
  intro Hj H Ej E hE hHj he h
  have hc (n : ℕ) := (hHj n).1
  choose dx dy hw hi using fun n => (hHj n).2
  have he' (n : ℕ) : sphericalDirichletEnergyFrom (Hj n) (dx n) (dy n) ≤ E := hi n ▸ he n
  have hchart (n : ℕ) (c d : SphereCoordinate) :
      (∫⁻ z in sphereMapCoordinateDomain univ (Hj n) c d,
        chartEnergy (Hj n) (dx n) (dy n) c d z ∂planeArea) ≤ E :=
    (sphere_chartEnergy_le (hc n) (hw n) c d).trans (he' n)
  choose x y hxy using sphere_limit_derivatives hc h hE hw hchart
  exact ⟨sphericalDirichletEnergyFrom H x y, sphere_limit_energy_bound hc h hE hw he' hxy,
    sphere_uniform_limit_continuous hc h, x, y, hxy, rfl⟩

theorem sphere_weak_limit : sphere_weak_limit_type := by
  intro Hj H Ej E βj β k hE hHj he h _ hb hβ heq
  refine ⟨?_, sphere_energy_limit Hj H Ej E hE hHj he h⟩
  have hc (n : ℕ) := (hHj n).1
  choose dx dy hw hi using fun n => (hHj n).2
  have he' (n : ℕ) : sphericalDirichletEnergyFrom (Hj n) (dx n) (dy n) ≤ E := hi n ▸ he n
  have hchart (n : ℕ) (c d : SphereCoordinate) :
      (∫⁻ z in sphereMapCoordinateDomain univ (Hj n) c d,
        chartEnergy (Hj n) (dx n) (dy n) c d z ∂planeArea) ≤ E :=
    (sphere_chartEnergy_le (hc n) (hw n) c d).trans (he' n)
  apply sphere_weak_limit_of_chart_energy hc h hE hw hchart hb hβ
  intro n c d
  obtain ⟨x, y, hxy, eq⟩ := (heq n).2.2 c d
  have hx := weakPartial_unique (hw n c d).2.2.2.1 hxy.2.2.2.1
  have hy := weakPartial_unique (hw n c d).2.2.2.2 hxy.2.2.2.2
  filter_upwards [hx, hy, eq] with z hxz hyz hz
  rwa [hxz, hyz]

end YeChenII.QcPass
