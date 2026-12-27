import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.SingularProjection
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.WaveClosed
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D03_02

noncomputable section
namespace JointAnalysis.AN11
open P102.U4 TopologicalSpace Set MeasureTheory
open scoped Topology FourierTransform ContDiff
variable {d : ℕ} {Ω : Opens (Space d)}

private theorem cutoffAt {V : Opens (Space d)} {x : Space d} (hx : x ∈ V) :
    ∃ χ : TestSpace ℂ V, ∃ W : Opens (Space d), x ∈ W ∧ W ≤ V ∧ ∀ y ∈ W, χ y = 1 := by
  obtain ⟨a, _, W, hw, hs, ha⟩ := cutoff d V ⟨{x}, isCompact_singleton⟩
    (singleton_subset_iff.mpr hx)
  refine ⟨TestFunction.postcompCLM Complex.ofRealCLM a, W, hw (mem_singleton x), hs, ?_⟩
  intro y hy
  change (a y : ℂ) = 1
  rw [ha y hy, Complex.ofReal_one]

private theorem moments {F : Space d → ℂ} (hc : Continuous F)
    (hr : RapidDecayOn F univ) (n : ℕ) :
    Integrable (fun ξ => ‖ξ‖ ^ n * ‖F ξ‖) := by
  have bound (k : ℕ) : ∃ C : ℝ, ∀ ξ, ‖ξ‖ ^ k * ‖F ξ‖ ≤ C := by
    obtain ⟨C,h⟩ := hr k
    refine ⟨C, fun ξ => ?_⟩
    have he := h ξ (mem_univ _)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm] at he
    exact le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg ξ) (le_add_of_nonneg_left zero_le_one) k)
      (norm_nonneg _)) he
  obtain ⟨A,ha⟩ := bound 0
  obtain ⟨B,hb⟩ := bound (n + (volume : Measure (Space d)).integrablePower)
  exact integrable_of_le_of_pow_mul_le (C₁ := A) (by simpa using ha) hb hc.aestronglyMeasurable

private theorem inverseSmooth (w : DistributionSpace ℂ (Expected.Ambient d))
    (h : IsCompact (relativeSupport w)) (hr : RapidDecayOn (compactFourier w h) univ) :
    ∃ f : Space d → ℂ, ContDiff ℝ ∞ f ∧
      ∀ φ : WholeTests d ℂ, w φ = ∫ y, f y * φ y := by
  let F := compactFourier w h
  have hc : Continuous F := (compactFrequency w h).1.continuous
  have hi : Integrable F := integrable_norm_iff hc.aestronglyMeasurable |>.mp
    (by simpa using moments hc hr 0)
  have hd : ContDiff ℝ ∞ (𝓕 F) := Real.contDiff_fourier fun n _ => moments hc hr n
  refine ⟨𝓕⁻ F, ?_, fun φ => ?_⟩
  · rw [show 𝓕⁻ F = fun x => 𝓕 F (-x) from funext fun _ => Real.fourierInv_eq_fourier_neg _ _]
    exact hd.comp contDiff_id.neg
  let ψ := testToSchwartzCLM d ℂ φ
  have he := (fourierInterchange w h (𝓕⁻ ψ)).2
  rw [FourierTransform.fourier_fourierInv_eq, SchwartzMap.fourierInv_coe] at he
  exact ((compactExtension_spec w h).1 φ).symm.trans
    (he.trans (P102.U3.FourierInversion.integral_check_mul F (ψ : Space d → ℂ)
      hi ψ.integrable).symm)

private theorem regularIntegral {V : Opens (Space d)} (f : SmoothCoefficient ℂ V)
    (φ : TestSpace ℂ V) :
    regularDistribution V f.val φ = ∫ y, f.val y * φ y := by
  rw [regular_pairing d ℂ V f.val
    (f.property.continuousOn.locallyIntegrableOn V.isOpen.measurableSet)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  simp only [φ.zero_on_compl hy, Pi.zero_apply, mul_zero]

private theorem commonRegion (u : DistributionSpace ℂ Ω) {x : Space d} (hx : x ∈ Ω)
    (hn : x ∉ Prod.fst '' wavefrontSet u) :
    ∃ V : Opens (Space d), x ∈ V ∧ V ≤ Ω ∧
      Disjoint ((V : Set (Space d)) ×ˢ Metric.sphere 0 1) (wavefrontSet u) := by
  let D := {q : Space d × Space d // q.1 ∈ Ω ∧ q.2 ≠ 0}
  obtain ⟨G,hG,he⟩ := isOpen_induced_iff.mp (wavefrontSet_isClosed u).isOpen_compl
  have sub : ({x} : Set (Space d)) ×ˢ Metric.sphere 0 1 ⊆ G := by
    rintro ⟨y,v⟩ ⟨hy,hv⟩
    change y = x at hy
    subst y
    have hv' : v ≠ 0 := by
      change v ∈ Metric.sphere (0 : Space d) 1 at hv
      rintro rfl
      simp at hv
    change (⟨(x,v),hx,hv'⟩ : D) ∈ Subtype.val ⁻¹' G
    rw [he]
    exact fun hw => hn ⟨(x,v),hw,rfl⟩
  obtain ⟨U,T,ho,_,hu,ht,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere _ _) hG sub
  refine ⟨⟨U ∩ Ω,ho.inter Ω.isOpen⟩, ⟨hu (mem_singleton x),hx⟩, inter_subset_right,
    disjoint_left.mpr ?_⟩
  intro p hp hw
  have hm : (⟨p,hw.1,hw.2.1⟩ : D) ∈ Subtype.val ⁻¹' G :=
    hsub ⟨hp.1.1,ht hp.2⟩
  rw [he] at hm
  exact hm hw

private theorem allDecay (u : DistributionSpace ℂ Ω) (a : TestSpace ℂ Ω)
    (hd : Disjoint (tsupport a ×ˢ Metric.sphere 0 1) (wavefrontSet u)) :
    RapidDecayOn (localizedFourier u a) univ := by
  intro N
  obtain ⟨C,hC⟩ := wavefrontCutoffDecay u _ _ a.hasCompactSupport a.tsupport_subset
    Metric.isClosed_sphere (Subset.rfl) hd a Subset.rfl N
  refine ⟨max C ‖localizedFourier u a 0‖, fun ξ _ => ?_⟩
  by_cases hz : ξ = 0
  · simp [hz]
  have ht := norm_pos_iff.mpr hz
  refine (hC ξ ⟨‖ξ‖⁻¹ • ξ, ?_, ‖ξ‖, ht, (smul_inv_smul₀ ht.ne' ξ).symm⟩).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ ht.ne']

private def extendTest {V : Opens (Space d)} (h : V ≤ Ω) (a : TestSpace ℂ V) :
    TestSpace ℂ Ω := ⟨a,a.contDiff,a.hasCompactSupport,a.tsupport_subset.trans h⟩

private theorem extend_eq {V : Opens (Space d)} (h : V ≤ Ω) (a : TestSpace ℂ V) :
    zeroExtension ℂ h a = extendTest h a := by
  ext x
  exact (zeroExtensionProperties d ℂ V Ω h a).1 x

private theorem smoothDecay (u : DistributionSpace ℂ Ω) {V : Opens (Space d)}
    (h : V ≤ Ω) (f : SmoothCoefficient ℂ V)
    (he : restrictDistribution h u = regularDistribution V f.val)
    (a : TestSpace ℂ V) :
    RapidDecayOn (localizedFourier u (extendTest h a)) {0}ᶜ := by
  let b := coefficientTestProduct f a
  let c : WholeTests d ℂ := ⟨b, b.contDiff, b.hasCompactSupport, subset_univ _⟩
  let ψ := 𝓕 (testToSchwartzCLM d ℂ c)
  have eq (ξ : Space d) : localizedFourier u (extendTest h a) ξ = ψ ξ := by
    let e := Expected.planeWaveValue (WithLp.toLp 2 (fun j => (ξ j : ℂ)))
    let t := coefficientTestProduct (Ω := V)
      ⟨e.val, e.property.1.mono (subset_univ _)⟩ a
    have ht : restrictDistribution h u t = u (extendTest h t) :=
      congrArg u (extend_eq h t)
    change u (extendTest h t) = 𝓕 (c : Space d → ℂ) ξ
    rw [← ht]
    rw [he, regularIntegral, Real.fourier_eq']
    apply integral_congr_ae
    filter_upwards with x
    have hw : e.val x = Complex.exp (↑(-2 * Real.pi * inner ℝ x ξ : ℝ) * Complex.I) := by
      rw [real_inner_comm]
      unfold e Expected.planeWaveValue
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial]
      push_cast
      ring_nf
    rw [smul_eq_mul, ← hw]
    exact mul_left_comm (f.val x) (e.val x) (a x)
  intro N
  refine ⟨2 ^ N * (Finset.Iic (N,0)).sup
    (fun m => SchwartzMap.seminorm ℂ m.1 m.2) ψ, fun ξ _ => ?_⟩
  rw [eq, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  simpa using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ)
    (m := (N,0)) (le_refl N) (le_refl 0) ψ ξ

theorem singularProjection (u : DistributionSpace ℂ Ω) :
    Prod.fst '' wavefrontSet u = singularSupport u := by
  ext x
  constructor
  · rintro ⟨⟨x,ξ⟩, hw, rfl⟩
    refine ⟨hw.1, ?_⟩
    rintro ⟨V,h,hx,f,he⟩
    obtain ⟨a,W,hxW,_,ha⟩ := cutoffAt hx
    refine hw.2.2 ⟨extendTest h a, ?_, {0}ᶜ, ?_, hw.2.1, smoothDecay u h f he a⟩
    · exact (W.isOpen.eventually_mem hxW).mono ha
    · exact ⟨isClosed_singleton.isOpen_compl, fun h0 => h0 rfl,
        fun v hv t ht => smul_ne_zero ht.ne' hv⟩
  · rintro ⟨hx,hs⟩
    by_contra hn
    obtain ⟨V,hxV,h,hdis⟩ := commonRegion u hx hn
    obtain ⟨a,W,hxW,hw,ha⟩ := cutoffAt hxV
    let χ := extendTest h a
    have hr := allDecay u χ (hdis.mono_left (Set.prod_mono a.tsupport_subset Subset.rfl))
    obtain ⟨hc,he⟩ := localizedFourier_spec u χ
    rw [he] at hr
    obtain ⟨f,hf,hrep⟩ := inverseSmooth _ hc hr
    apply hs
    refine ⟨W,hw.trans h,hxW,⟨f,hf.contDiffOn⟩,?_⟩
    apply ContinuousLinearMap.ext
    intro φ
    let b : WholeTests d ℂ := ⟨φ,φ.contDiff,φ.hasCompactSupport,subset_univ _⟩
    rw [regularIntegral]
    refine Eq.trans ?_ (hrep b)
    unfold localize
    rw [(localize_spec u χ).2]
    change u (zeroExtension ℂ (hw.trans h) φ) = _
    rw [extend_eq]
    congr 1
    ext y
    change φ y = φ y * a y
    by_cases hy : y ∈ W
    · rw [ha y hy, mul_one]
    · simp only [φ.zero_on_compl hy, Pi.zero_apply, zero_mul]

end JointAnalysis.AN11
