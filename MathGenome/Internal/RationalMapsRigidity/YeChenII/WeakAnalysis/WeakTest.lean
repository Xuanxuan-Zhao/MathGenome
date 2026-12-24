import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.WeakTest
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Mollify
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Extend

open Filter MeasureTheory Set TopologicalSpace WithLp
open scoped ENNReal Topology ContDiff InnerProductSpace

noncomputable section

namespace YeChenII.WeakTest

open DiskSpec QcSpec WeakTestSpec

variable {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι]

private instance : IsLocallyFiniteMeasure planeArea :=
  inferInstanceAs (IsLocallyFiniteMeasure (volume : Measure ℂ))

private theorem ae_testL2 {U : Opens ℂ} (φ : PlaneTest U 𝕜) :
    testL2 φ =ᵐ[planeArea.restrict U] φ :=
  MemLp.coeFn_toLp _

private def testLinear (U : Opens ℂ) : PlaneTest U 𝕜 →ₗ[𝕜] PlaneL2 𝕜 U where
  toFun := testL2
  map_add' φ ψ := by
    apply Lp.ext
    filter_upwards [ae_testL2 (φ + ψ), ae_testL2 φ, ae_testL2 ψ,
      Lp.coeFn_add (testL2 φ) (testL2 ψ)] with z hz hφ hψ hadd
    rw [hz, hadd, Pi.add_apply, hφ, hψ]
    rfl
  map_smul' c φ := by
    apply Lp.ext
    filter_upwards [ae_testL2 (c • φ), ae_testL2 φ,
      Lp.coeFn_smul c (testL2 φ)] with z hz hφ hsmul
    rw [RingHom.id_apply, hz, hsmul, Pi.smul_apply, hφ]
    rfl

private theorem dense_testLinear (U : Opens ℂ) :
    DenseRange (testLinear (𝕜 := 𝕜) U) := by
  intro f
  rw [EMetric.mem_closure_iff]
  intro ε hε
  obtain ⟨φ, hφ⟩ := Mollify.dense_plane_tests U (Lp.memLp f) ε hε
  refine ⟨testL2 φ, ⟨φ, rfl⟩, ?_⟩
  rwa [Lp.edist_def, eLpNorm_congr_ae (EventuallyEq.rfl.sub (ae_testL2 φ))]

private def vectorTestLinear (U : Opens ℂ) :
    (ι → PlaneTest U 𝕜) →ₗ[𝕜] GradientL2 𝕜 ι U where
  toFun := vectorTestL2
  map_add' φ ψ := by
    apply PiLp.ext
    intro i
    exact (testLinear U).map_add (φ i) (ψ i)
  map_smul' c φ := by
    apply PiLp.ext
    intro i
    exact (testLinear U).map_smul c (φ i)

private theorem dense_vectorTestLinear (U : Opens ℂ) :
    DenseRange (vectorTestLinear (𝕜 := 𝕜) (ι := ι) U) := by
  have h := DenseRange.piMap (fun _ : ι => dense_testLinear (𝕜 := 𝕜) U)
  have hs : Function.Surjective (toLp 2 : (ι → PlaneL2 𝕜 U) → GradientL2 𝕜 ι U) :=
    fun x => ⟨ofLp x, rfl⟩
  exact hs.denseRange.comp h (PiLp.continuous_toLp 2 _)

private def conjL2 {U : Set ℂ} (f : PlaneL2 𝕜 U) : PlaneL2 𝕜 U :=
  (RCLike.conjCLE (K := 𝕜)).toContinuousLinearMap.compLp f

private theorem ae_conjL2 {U : Set ℂ} (f : PlaneL2 𝕜 U) :
    ∀ᵐ z ∂(planeArea.restrict U), conjL2 f z = star (f z) :=
  (RCLike.conjCLE (K := 𝕜)).toContinuousLinearMap.coeFn_compLp f

@[simp] private theorem norm_conjL2 {U : Set ℂ} (f : PlaneL2 𝕜 U) :
    ‖conjL2 f‖ = ‖f‖ := by
  simp only [Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [ae_conjL2 f] with z hz
  rw [hz]
  exact RCLike.norm_conj (f z)

@[simp] private theorem conjL2_conjL2 {U : Set ℂ} (f : PlaneL2 𝕜 U) :
    conjL2 (conjL2 f) = f := by
  apply Lp.ext
  filter_upwards [ae_conjL2 f, ae_conjL2 (conjL2 f)] with z h₁ h₂
  rw [h₂, h₁, star_star]

private theorem inner_conjL2 {U : Set ℂ} (f t : PlaneL2 𝕜 U) :
    ⟪conjL2 f, t⟫_𝕜 = planeTestPairing U f t := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ae_conjL2 f] with z hz
  rw [RCLike.inner_apply', hz]
  change star (star (f z)) * t z = f z * t z
  rw [star_star]

private def conjGradient {U : Set ℂ} (g : GradientL2 𝕜 ι U) : GradientL2 𝕜 ι U :=
  toLp 2 (fun i => conjL2 (g i))

@[simp] private theorem norm_conjGradient {U : Set ℂ} (g : GradientL2 𝕜 ι U) :
    ‖conjGradient g‖ = ‖g‖ := by
  simp [PiLp.norm_eq_of_L2, conjGradient]

@[simp] private theorem conjGradient_conjGradient {U : Set ℂ} (g : GradientL2 𝕜 ι U) :
    conjGradient (conjGradient g) = g := by
  apply PiLp.ext
  intro i
  exact conjL2_conjL2 (g i)

private theorem inner_conjGradient {U : Set ℂ} (g t : GradientL2 𝕜 ι U) :
    ⟪conjGradient g, t⟫_𝕜 = gradientPairing g t := by
  simp [PiLp.inner_apply, conjGradient, gradientPairing, inner_conjL2]

private def derivTest {U : Opens ℂ} (e : ℂ) :
    PlaneTest U 𝕜 →L[𝕜] PlaneTest U 𝕜 :=
  TestFunction.lineDerivCLM 𝕜 e

private theorem derivTest_coe {U : Opens ℂ} (e : ℂ) (φ : PlaneTest U 𝕜) :
    ⇑(derivTest e φ) = planePartial e φ := by
  funext z
  exact TestFunction.lineDerivCLM_eq_fderivCLM

private def distDeriv (U : Opens ℂ) (e : ℂ) (u : ℂ → 𝕜) :
    PlaneTest U 𝕜 →ₗ[𝕜] 𝕜 :=
  -((TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul 𝕜 𝕜)
    (planeArea.restrict U) u).comp (derivTest e)).toLinearMap

private theorem distDeriv_apply {U : Opens ℂ} {u : ℂ → 𝕜}
    (hu : LocallyIntegrableOn u U planeArea) (e : ℂ) (φ : PlaneTest U 𝕜) :
    distDeriv U e u φ = -planeTestPairing U u (planePartial e φ) := by
  change -TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul 𝕜 𝕜)
    (planeArea.restrict U) u (derivTest e φ) = _
  rw [TestFunction.integralAgainstBilinCLM_eq_integral (hu.mono_measure Measure.restrict_le_self)]
  simp only [planeTestPairing, derivTest_coe]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun z => mul_comm (planePartial e φ z) (u z))

private theorem locIntegrable_L2 {U : Set ℂ} (f : PlaneL2 𝕜 U) :
    LocallyIntegrableOn f U planeArea :=
  locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp f).locallyIntegrable (by norm_num))

private theorem weakPartial_of_testL2 {U : Opens ℂ} {u : ℂ → 𝕜} {g : PlaneL2 𝕜 U}
    (hu : LocallyIntegrableOn u U planeArea) (e : ℂ)
    (h : ∀ φ : PlaneTest U 𝕜, planeTestPairing U g (testL2 φ) = distDeriv U e u φ) :
    HasWeakPartial U e u g := by
  refine ⟨U.isOpen, hu, locIntegrable_L2 g, ?_⟩
  intro φ hφ
  let ψ : PlaneTest U 𝕜 := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
  have he : planeTestPairing U g (testL2 ψ) = planeTestPairing U g φ :=
    integral_congr_ae ((EventuallyEq.rfl : (g : ℂ → 𝕜) =ᵐ[planeArea.restrict U] g).mul
      (ae_testL2 ψ))
  rw [← he, h, distDeriv_apply hu]
  rfl

private theorem bounded_riesz {X H : Type*} [AddCommGroup X] [Module 𝕜 X]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (embed : X →ₗ[𝕜] H) (hd : DenseRange embed) (F : X →ₗ[𝕜] 𝕜)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ φ, ‖F φ‖ ≤ C * ‖embed φ‖) :
    ∃ w : H, ‖w‖ ≤ C ∧ ∀ φ, ⟪w, embed φ⟫_𝕜 = F φ := by
  let L := F.extendOfNorm embed
  refine ⟨(InnerProductSpace.toDual 𝕜 H).symm L, ?_, ?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.opNorm_extendOfNorm_le hd hC hb
  · intro φ
    rw [InnerProductSpace.toDual_symm_apply]
    exact LinearMap.extendOfNorm_eq hd ⟨C, hb⟩ φ

theorem bounded_vector_test : WeakTestSpec.bounded_vector_test := by
  classical
  intro 𝕜 ι _ _ U e u C hC hu hb
  let F : (ι → PlaneTest U 𝕜) →ₗ[𝕜] 𝕜 :=
    ∑ i, (distDeriv U (e i) u).comp (LinearMap.proj i)
  have hF (φ : ι → PlaneTest U 𝕜) : F φ =
      -(∑ i, planeTestPairing U u (planePartial (e i) (φ i))) := by
    simp [F, distDeriv_apply hu, Finset.sum_neg_distrib]
  obtain ⟨w, hw, h⟩ := bounded_riesz (vectorTestLinear U) (dense_vectorTestLinear U) F hC
    (fun φ => by
      change ‖F φ‖ ≤ C * ‖vectorTestL2 φ‖
      rw [hF, norm_neg]
      exact hb φ)
  let g := conjGradient w
  refine ⟨g, ?_, by simpa [g] using hw⟩
  intro i
  apply weakPartial_of_testL2 hu (e i)
  intro φ
  have hi := h (Pi.single i φ)
  change ⟪w, vectorTestL2 (Pi.single i φ)⟫_𝕜 = F (Pi.single i φ) at hi
  rw [← conjGradient_conjGradient w, inner_conjGradient] at hi
  have hz : testL2 (0 : PlaneTest U 𝕜) = 0 := (testLinear U).map_zero
  have hs : gradientPairing g (vectorTestL2 (Pi.single i φ)) =
      planeTestPairing U (g i) (testL2 φ) := by
    unfold gradientPairing
    refine Finset.sum_eq_single i ?_ (by simp)
      |>.trans (by simp [vectorTestL2])
    intro j _ hj
    change planeTestPairing U (g j) (testL2 ((Pi.single i φ : ι → PlaneTest U 𝕜) j)) = 0
    rw [Pi.single_eq_of_ne hj, hz, ← inner_conjL2, inner_zero_right]
  change gradientPairing g (vectorTestL2 (Pi.single i φ)) = _ at hi
  rw [hs] at hi
  rw [hi]
  simp [F, Pi.single_apply, apply_ite]


theorem bounded_test : WeakTestSpec.bounded_test := by
  intro 𝕜 _ U e u C hC hu hb
  have h (φ : Unit → PlaneTest U 𝕜) :
      ‖∑ i : Unit, planeTestPairing U u (planePartial e (φ i))‖ ≤ C * ‖vectorTestL2 φ‖ := by
    simpa [vectorTestL2, PiLp.norm_eq_of_L2, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
      using hb (φ ())
  obtain ⟨g, hg, hgC⟩ := bounded_vector_test U (fun _ : Unit => e) u C hC hu h
  exact ⟨g (), hg (), (PiLp.norm_apply_le g ()).trans hgC⟩

private theorem tendsto_inner_of_dense {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (J : X → H) (hJ : DenseRange J)
    {f : ℕ → H} {v : H} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, ‖f n‖ ≤ C) (hv : ‖v‖ ≤ C)
    (h : ∀ x, Tendsto (fun n => ⟪f n, J x⟫_𝕜) atTop (𝓝 ⟪v, J x⟫_𝕜)) (t : H) :
    Tendsto (fun n => ⟪f n, t⟫_𝕜) atTop (𝓝 ⟪v, t⟫_𝕜) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc : 0 < 3 * (C + 1) := by positivity
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp (hJ t) (ε / (3 * (C + 1)))
    (div_pos hε hc)
  have hclose (w : H) (hw : ‖w‖ ≤ C) :
      dist ⟪w, t⟫_𝕜 ⟪w, J x⟫_𝕜 < ε / 3 := by
    rw [dist_eq_norm, ← inner_sub_right]
    calc
      ‖⟪w, t - J x⟫_𝕜‖ ≤ ‖w‖ * ‖t - J x‖ := norm_inner_le_norm _ _
      _ ≤ (C + 1) * ‖t - J x‖ := by gcongr; linarith
      _ < (C + 1) * (ε / (3 * (C + 1))) := by
        gcongr
        exact (dist_eq_norm t (J x)) ▸ hx
      _ = ε / 3 := by field_simp
  filter_upwards [Metric.tendsto_nhds.mp (h x) (ε / 3) (by positivity)] with n hn
  have htri := dist_triangle4 ⟪f n, t⟫_𝕜 ⟪f n, J x⟫_𝕜 ⟪v, J x⟫_𝕜 ⟪v, t⟫_𝕜
  have h₁ := hclose (f n) (hf n)
  have h₂ := hclose v hv
  rw [dist_comm] at h₂
  linarith

/-- Testing weak convergence against the limit gives lower semicontinuity of the norm. -/
theorem norm_le_liminf_of_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {f : ℕ → H} {v : H}
    {C : ℝ} (hC : ∀ᶠ n in atTop, ‖f n‖ ≤ C)
    (h : ∀ t, Tendsto (fun n => ⟪f n, t⟫_𝕜) atTop (𝓝 ⟪v, t⟫_𝕜)) :
    ‖v‖ ≤ liminf (fun n => ‖f n‖) atTop := by
  have ht : Tendsto (fun n => ‖⟪f n, v⟫_𝕜‖) atTop (𝓝 (‖v‖ * ‖v‖)) := by
    simpa [pow_two] using (h v).norm
  have hcob := isCoboundedUnder_ge_of_eventually_le atTop hC
  by_cases hv : ‖v‖ = 0
  · rw [hv]
    exact le_liminf_of_le hcob (Eventually.of_forall fun n => norm_nonneg (f n))
  have hp : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
  have ht' : Tendsto (fun n => ‖⟪f n, v⟫_𝕜‖ / ‖v‖) atTop (𝓝 ‖v‖) := by
    simpa [hv] using ht.div_const ‖v‖
  rw [← ht'.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n =>
    (div_le_iff₀ hp).2 (norm_inner_le_norm _ _)) ht'.isBoundedUnder_ge hcob

private theorem norm_gradientPairing_le {U : Set ℂ} (g t : GradientL2 𝕜 ι U) :
    ‖gradientPairing g t‖ ≤ ‖g‖ * ‖t‖ := by
  rw [← inner_conjGradient, ← norm_conjGradient g]
  exact norm_inner_le_norm _ _

private theorem weakPartial_test_pair {U : Opens ℂ} {e : ℂ} {u g : ℂ → 𝕜}
    (h : HasWeakPartial U e u g) (φ : PlaneTest U 𝕜) :
    planeTestPairing U g φ = -planeTestPairing U u (planePartial e φ) := by
  let ψ : PlaneTest (⊤ : Opens ℂ) 𝕜 :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans le_top⟩
  exact h.2.2.2 ψ φ.tsupport_subset

private theorem gradientPairing_test {U : Opens ℂ} {e : ι → ℂ} {u : ℂ → 𝕜}
    {g : GradientL2 𝕜 ι U} (h : ∀ i, HasWeakPartial U (e i) u (g i))
    (φ : ι → PlaneTest U 𝕜) :
    gradientPairing g (vectorTestL2 φ) =
      -(∑ i, planeTestPairing U u (planePartial (e i) (φ i))) := by
  classical
  unfold gradientPairing
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← weakPartial_test_pair (h i)]
  exact integral_congr_ae (EventuallyEq.rfl.mul (ae_testL2 (φ i)))

private theorem planeTestPairing_comm {U : Set ℂ} (f t : ℂ → 𝕜) :
    planeTestPairing U f t = planeTestPairing U t f :=
  integral_congr_ae (Eventually.of_forall fun z => mul_comm (f z) (t z))

private theorem tendsto_deriv_pairing {U : Opens ℂ} {u : ℕ → PlaneL2 𝕜 U}
    {v : PlaneL2 𝕜 U} (hu : Tendsto u atTop (𝓝 v)) (e : ℂ) (φ : PlaneTest U 𝕜) :
    Tendsto (fun n => planeTestPairing U (u n) (planePartial e φ)) atTop
      (𝓝 (planeTestPairing U v (planePartial e φ))) := by
  let t := testL2 (derivTest e φ)
  have ht (w : PlaneL2 𝕜 U) : ⟪conjL2 t, w⟫_𝕜 = planeTestPairing U w (planePartial e φ) := by
    rw [inner_conjL2, planeTestPairing_comm]
    apply integral_congr_ae
    exact EventuallyEq.rfl.mul (ae_testL2 (derivTest e φ))
  simpa only [ht] using tendsto_const_nhds.inner hu (𝕜 := 𝕜) (x := conjL2 t)

theorem gradient_limit : WeakTestSpec.gradient_limit := by
  classical
  intro 𝕜 ι _ _ V e u v g C hC hu hg hb
  have htest (φ : ι → PlaneTest V 𝕜) :
      Tendsto (fun n => gradientPairing (g n) (vectorTestL2 φ)) atTop
        (𝓝 (-(∑ i, planeTestPairing V v (planePartial (e i) (φ i))))) := by
    simpa only [gradientPairing_test (hg _)] using
      (tendsto_finsetSum Finset.univ fun i _ => tendsto_deriv_pairing hu (e i) (φ i)).neg
  have hb' (φ : ι → PlaneTest V 𝕜) :
      ‖∑ i, planeTestPairing V v (planePartial (e i) (φ i))‖ ≤ C * ‖vectorTestL2 φ‖ := by
    rw [← norm_neg]
    exact le_of_tendsto' (htest φ).norm fun n =>
      (norm_gradientPairing_le (g n) _).trans (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _))
  obtain ⟨d, hd, hdC⟩ := bounded_vector_test V e v C hC (locIntegrable_L2 v) hb'
  have hw : ∀ t : GradientL2 𝕜 ι V,
      Tendsto (fun n => ⟪conjGradient (g n), t⟫_𝕜) atTop (𝓝 ⟪conjGradient d, t⟫_𝕜) := by
    apply tendsto_inner_of_dense (vectorTestLinear V) (dense_vectorTestLinear V) hC
      (fun n => by simpa using hb n) (by simpa using hdC)
    intro φ
    change Tendsto (fun n => ⟪conjGradient (g n), vectorTestL2 φ⟫_𝕜) atTop
      (𝓝 ⟪conjGradient d, vectorTestL2 φ⟫_𝕜)
    simpa only [inner_conjGradient, gradientPairing_test hd] using htest φ
  exact ⟨d, hd, by simpa only [inner_conjGradient] using hw,
    by simpa only [norm_conjGradient] using norm_le_liminf_of_inner (Eventually.of_forall fun n => by simpa using hb n) hw⟩

/-- A weak derivative on a larger open set restricts to any open subdomain. -/
theorem weakPartial_mono {U V : Set ℂ} {e : ℂ} {u g : ℂ → 𝕜}
    (h : HasWeakPartial U e u g) (hV : IsOpen V) (hVU : V ⊆ U) :
    HasWeakPartial V e u g := by
  refine ⟨hV, h.2.1.mono_set hVU, h.2.2.1.mono_set hVU, ?_⟩
  intro φ hφ
  have hder : tsupport (planePartial e φ) ⊆ V :=
    (tsupport_fderiv_apply_subset ℝ e).trans hφ
  have heq (f ψ : ℂ → 𝕜) (hψ : tsupport ψ ⊆ V) :
      planeTestPairing U f ψ = planeTestPairing V f ψ := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero h.1.measurableSet hVU
    intro z hz
    have hz0 := image_eq_zero_of_notMem_tsupport (f := ψ) (fun hz' => hz.2 (hψ hz'))
    rw [hz0, mul_zero]
  rw [← heq g φ hφ, ← heq u (planePartial e φ) hder]
  exact h.2.2.2 φ (hφ.trans hVU)

private theorem weakPartial_congr_left {U : Set ℂ} {e : ℂ} {u v g : ℂ → 𝕜}
    (h : HasWeakPartial U e u g) (hu : u =ᵐ[planeArea.restrict U] v) :
    HasWeakPartial U e v g := by
  refine ⟨h.1, h.2.1.congr hu, h.2.2.1, ?_⟩
  intro φ hφ
  rw [h.2.2.2 φ hφ]
  congr 1
  exact integral_congr_ae (hu.mul (EventuallyEq.rfl))

theorem local_gradient_limit : WeakTestSpec.local_gradient_limit := by
  intro 𝕜 ι _ _ U V e u v g C hK hKU hu hv ht hC hg hb
  have hμ : planeArea.restrict V ≤ planeArea.restrict (closure (V : Set ℂ)) :=
    Measure.restrict_mono subset_closure le_rfl
  have huV (n : ℕ) : MemLp (u n) 2 (planeArea.restrict V) :=
    (hu n _ hK hKU).mono_measure hμ
  have hvV : MemLp v 2 (planeArea.restrict V) := (hv _ hK hKU).mono_measure hμ
  let uL (n : ℕ) := (huV n).toLp (u n)
  let vL := hvV.toLp v
  have he : Tendsto (fun n => eLpNorm (u n - v) 2 (planeArea.restrict V)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ht _ hK hKU)
      (fun _ => zero_le) (fun _ => eLpNorm_mono_measure _ hμ)
  have htL : Tendsto uL atTop (𝓝 vL) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Lp.dist_def, uL, vL,
      eLpNorm_congr_ae ((MemLp.coeFn_toLp (huV _)).sub (MemLp.coeFn_toLp hvV))]
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he
  obtain ⟨d, hd, hw, hl⟩ := gradient_limit V e uL vL g C hC htL
    (fun n i => weakPartial_congr_left (hg n i) (MemLp.coeFn_toLp (huV n)).symm) hb
  exact ⟨d, fun i => weakPartial_congr_left (hd i) (MemLp.coeFn_toLp hvV), hw, hl⟩


private theorem weight_memLp {V K : Set ℂ} (hV : MeasurableSet V) (hVK : V ⊆ K)
    (hK : IsCompact K) {a : ℂ → ℝ} (ha : ContinuousOn a K) (f : PlaneL2 𝕜 V) :
    MemLp (fun z => a z • f z) 2 (planeArea.restrict V) := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn ha
  have haV := (ha.aestronglyMeasurable hK.isClosed.measurableSet (μ := planeArea)).mono_measure
    (Measure.restrict_mono hVK le_rfl)
  apply (Lp.memLp f).of_le_mul (c := B) (haV.smul (Lp.aestronglyMeasurable f))
  filter_upwards [ae_restrict_mem hV (μ := planeArea)] with z hz
  change ‖a z • f z‖ ≤ B * ‖f z‖
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hB z (hVK hz)) (norm_nonneg _)

private def weightL2 {V K : Set ℂ} (hV : MeasurableSet V) (hVK : V ⊆ K) (hK : IsCompact K)
    {a : ℂ → ℝ} (ha : ContinuousOn a K) (f : PlaneL2 𝕜 V) : PlaneL2 𝕜 V :=
  (weight_memLp hV hVK hK ha f).toLp _

private theorem ae_weightL2 {V K : Set ℂ} (hV : MeasurableSet V) (hVK : V ⊆ K)
    (hK : IsCompact K) {a : ℂ → ℝ} (ha : ContinuousOn a K) (f : PlaneL2 𝕜 V) :
    ∀ᵐ z ∂(planeArea.restrict V), weightL2 hV hVK hK ha f z = a z • f z :=
  (weight_memLp hV hVK hK ha f).coeFn_toLp

private def weightGradient {V K : Set ℂ} (hV : MeasurableSet V) (hVK : V ⊆ K)
    (hK : IsCompact K) {a : ℂ → ℝ} (ha : ContinuousOn a K)
    (g : GradientL2 𝕜 ι V) : GradientL2 𝕜 ι V :=
  toLp 2 (fun i => weightL2 hV hVK hK ha (g i))

private theorem norm_L2_le_of_ae {K : Set ℂ} {g t : PlaneL2 𝕜 K} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ᵐ z ∂(planeArea.restrict K), ‖g z‖ ≤ B * ‖t z‖) :
    ‖g‖ ≤ B * ‖t‖ := by
  rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal hB, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top t))
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable g) h 2)

private theorem norm_gradient_le_of_ae {K : Set ℂ} {g t : GradientL2 𝕜 ι K} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i, ∀ᵐ z ∂(planeArea.restrict K), ‖g i z‖ ≤ B * ‖t i z‖) :
    ‖g‖ ≤ B * ‖t‖ := by
  calc
    ‖g‖ ≤ ‖B • t‖ := by
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro i _
      change ‖g i‖ ^ 2 ≤ ‖B • t i‖ ^ 2
      rw [norm_smul, Real.norm_of_nonneg hB]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_L2_le_of_ae hB (h i)) _
    _ = B * ‖t‖ := by rw [norm_smul, Real.norm_of_nonneg hB]

private theorem norm_weightGradient_sub_le {V K : Set ℂ} (hV : MeasurableSet V)
    (hVK : V ⊆ K) (hK : IsCompact K)
    {a b : ℂ → ℝ} (ha : ContinuousOn a K) (hb : ContinuousOn b K)
    (g : GradientL2 𝕜 ι V) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ z ∈ K, ‖a z - b z‖ ≤ B) :
    ‖weightGradient hV hVK hK ha g - weightGradient hV hVK hK hb g‖ ≤ B * ‖g‖ := by
  apply norm_gradient_le_of_ae hB
  intro i
  change ∀ᵐ z ∂(planeArea.restrict V),
    ‖(weightL2 hV hVK hK ha (g i) - weightL2 hV hVK hK hb (g i)) z‖ ≤ B * ‖g i z‖
  filter_upwards [Lp.coeFn_sub (weightL2 hV hVK hK ha (g i)) (weightL2 hV hVK hK hb (g i)),
    ae_weightL2 hV hVK hK ha (g i), ae_weightL2 hV hVK hK hb (g i),
    ae_restrict_mem hV (μ := planeArea)] with z hz h₁ h₂ hmem
  rw [hz, Pi.sub_apply, h₁, h₂, ← sub_smul, norm_smul]
  exact mul_le_mul_of_nonneg_right (h z (hVK hmem)) (norm_nonneg _)

private theorem gradientPairing_weight {V K : Set ℂ} (hV : MeasurableSet V)
    (hVK : V ⊆ K) (hK : IsCompact K)
    {a : ℂ → ℝ} (ha : ContinuousOn a K) (g t : GradientL2 𝕜 ι V) :
    gradientPairing (weightGradient hV hVK hK ha g) t = gradientPairing g (weightGradient hV hVK hK ha t) := by
  classical
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards [ae_weightL2 hV hVK hK ha (g i), ae_weightL2 hV hVK hK ha (t i)] with z h₁ h₂
  change weightL2 hV hVK hK ha (g i) z * t i z = g i z * weightL2 hV hVK hK ha (t i) z
  rw [h₁, h₂, smul_mul_assoc, mul_smul_comm]

private theorem gradientPairing_comm {K : Set ℂ} (g t : GradientL2 𝕜 ι K) :
    gradientPairing g t = gradientPairing t g := by
  exact Finset.sum_congr rfl fun _ _ => planeTestPairing_comm _ _

private theorem gradientPairing_sub_left {K : Set ℂ} (g h t : GradientL2 𝕜 ι K) :
    gradientPairing (g - h) t = gradientPairing g t - gradientPairing h t := by
  rw [gradientPairing_comm (g - h), ← inner_conjGradient, inner_sub_right,
    inner_conjGradient, inner_conjGradient, gradientPairing_comm t g, gradientPairing_comm t h]

theorem weighted_gradient_limit : WeakTestSpec.weighted_gradient_limit := by
  intro 𝕜 ι _ _ V K g d C a b hV hVK hK ha hb huni hC hweak
  let h (n : ℕ) := weightGradient hV hVK hK (ha n) (g n)
  let k := weightGradient hV hVK hK hb d
  let bg (n : ℕ) := weightGradient hV hVK hK hb (g n)
  have hc : 0 ≤ C := (norm_nonneg (g 0)).trans (hC 0)
  have hdiff : Tendsto (fun n => ‖h n - bg n‖) atTop (𝓝 0) := by
    rw [tendsto_order]
    constructor
    · intro r hr
      exact Eventually.of_forall fun n => hr.trans_le (norm_nonneg _)
    · intro r hr
      have hd : 0 < r / (C + 1) := div_pos hr (by positivity)
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp huni _ hd] with n hn
      have hle : ‖h n - bg n‖ ≤ r / (C + 1) * ‖g n‖ :=
        norm_weightGradient_sub_le hV hVK hK (ha n) hb (g n) hd.le (fun z hz => by
          simpa only [dist_comm (b z), dist_eq_norm] using (hn z hz).le)
      calc
        ‖h n - bg n‖ ≤ r / (C + 1) * ‖g n‖ := hle
        _ ≤ r / (C + 1) * C := mul_le_mul_of_nonneg_left (hC n) hd.le
        _ < r / (C + 1) * (C + 1) := mul_lt_mul_of_pos_left (by linarith) hd
        _ = r := div_mul_cancel₀ _ (by positivity)
  have hwt (t : GradientL2 𝕜 ι V) :
      Tendsto (fun n => gradientPairing (h n) t) atTop (𝓝 (gradientPairing k t)) := by
    have hm : Tendsto (fun n => gradientPairing (bg n) t) atTop (𝓝 (gradientPairing k t)) := by
      simpa only [bg, k, gradientPairing_weight] using hweak (weightGradient hV hVK hK hb t)
    have he : Tendsto (fun n => gradientPairing (h n - bg n) t) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [zero_mul] using hdiff.mul_const ‖t‖)
      · exact fun _ => norm_nonneg _
      · exact fun n => norm_gradientPairing_le (h n - bg n) t
    convert he.add hm using 1
    · ext n
      rw [gradientPairing_sub_left, sub_add_cancel]
    · rw [zero_add]
  refine ⟨h, k, fun n i => ae_weightL2 hV hVK hK (ha n) (g n i),
    fun i => ae_weightL2 hV hVK hK hb (d i), hwt, ?_⟩
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hb
  have hnorm : ∀ᶠ n in atTop, ‖conjGradient (h n)‖ ≤ (max B 0 + 1) * C := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp huni 1 zero_lt_one] with n hn
    rw [norm_conjGradient]
    refine (norm_gradient_le_of_ae (by positivity : 0 ≤ max B 0 + 1) ?_).trans
      (mul_le_mul_of_nonneg_left (hC n) (by positivity))
    intro i
    filter_upwards [ae_weightL2 hV hVK hK (ha n) (g n i),
      ae_restrict_mem hV (μ := planeArea)] with z hz hmem
    change ‖weightL2 hV hVK hK (ha n) (g n i) z‖ ≤ _
    rw [hz, norm_smul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hdist : ‖a n z - b z‖ < 1 := by
      simpa only [dist_comm (b z), dist_eq_norm] using hn z (hVK hmem)
    calc
      ‖a n z‖ ≤ ‖a n z - b z‖ + ‖b z‖ := norm_le_norm_sub_add _ _
      _ ≤ max B 0 + 1 := by linarith [hB z (hVK hmem), le_max_left B 0]
  have hwInner (t : GradientL2 𝕜 ι V) :
      Tendsto (fun n => ⟪conjGradient (h n), t⟫_𝕜) atTop (𝓝 ⟪conjGradient k, t⟫_𝕜) := by
    simpa only [inner_conjGradient] using hwt t
  simpa only [norm_conjGradient] using norm_le_liminf_of_inner hnorm hwInner

end YeChenII.WeakTest
