import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.ProjectionComponent
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.SmoothPush
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C05_TOP_DEGREE

noncomputable section
open MeasureTheory TopologicalSpace Filter Set Metric
open scoped Topology ContDiff ENNReal Distributions BoundedContinuousFunction
namespace A056.ProjectionComponent
open SmoothPush
variable {N m : ℕ} {k : ℤ}

abbrev Scalar (N : ℕ) := 𝓓((⊤ : Opens (E N)), ℝ)

def weight (φ : Scalar N) (α : AmbientTest N k) : AmbientTest N k :=
  ⟨fun x => φ x • α x, φ.contDiff.smul α.contDiff, φ.hasCompactSupport.smul_right,
    subset_univ _⟩

private lemma opBound {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (A : V →L[ℝ] W) (L : ℝ) :
    ∃ C : ℝ, ∀ v, ‖v‖ ≤ L → ‖A v‖ ≤ C :=
  ⟨‖A‖ * L, fun v h => (A.le_opNorm v).trans (mul_le_mul_of_nonneg_left h (norm_nonneg A))⟩

lemma productBoundD {i j : ℤ} (e : i+1 = j) (hi : 0 ≤ i)
    (φ : Scalar N) (L : ℝ) (hL : ∀ x, ‖fderiv ℝ φ x‖ ≤ L) :
    ∃ C : ℝ, ∀ (β : AmbientTest N i), (∀ x, ‖β x‖ ≤ 1) → ∀ x,
    let D := (Eq.mp (congrArg (fun r => AmbientTest N i →L[ℝ] AmbientTest N r) e)
      (formD ⊤ i))
    ‖D (weight φ β) x - φ x • D β x‖ ≤ C := by
  subst j
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hi
  let A : (E N →L[ℝ] Covector N n) →L[ℝ] Covector N (↑n+1) := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := n) ℝ (E N) ℝ
  obtain ⟨C,hC⟩ := opBound (V := E N →L[ℝ] Covector N n) (W := Covector N (↑n+1)) A L
  refine ⟨C, fun β hb x => ?_⟩
  change ‖formD ⊤ (↑n) (weight φ β) x - φ x • formD ⊤ (↑n) β x‖ ≤ _
  erw [formD_apply, formD_apply]
  change ‖A (fderiv ℝ (fun y => φ y • β y) x) - φ x • A (fderiv ℝ β x)‖ ≤ _
  rw [fderiv_fun_smul (φ.contDiff.differentiable (by simp) x)
    (β.contDiff.differentiable (by simp) x),map_add,map_smul,add_sub_cancel_left]
  apply hC
  rw [ContinuousLinearMap.norm_smulRight_apply]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hb x)).trans (hL x)

lemma weighted {T : AmbientCurrent N k} (ht : CompactNormal T) (hk : 1 ≤ k)
    (φ : Scalar N) : ∃ S : AmbientCurrent N k, CompactNormal S ∧
      ∀ α, S α = T (weight φ α) := by
  let B : AmbientTest N k →ₗ[ℝ] ℝ :=
    { toFun := fun α => T (weight φ α)
      map_add' := by
        intro α β
        rw [← map_add]
        congr 1
        ext1 x
        exact smul_add _ _ _
      map_smul' := by
        intro c α
        change T _ = c • T _
        rw [← map_smul]
        congr 1
        ext1 x
        exact smul_comm (φ x) c (α x) }
  obtain ⟨M,hM⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  have aux {r : ℤ} (α : AmbientTest N r) {C : ℝ} (ha : ∀ x, ‖α x‖ ≤ C)
      (x : E N) : ‖weight φ α x‖ ≤ M * C := by
    change ‖φ x • α x‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul (hM x) (ha x) (norm_nonneg _) ((norm_nonneg _).trans (hM x))
  have hc : Continuous B := by
    apply continuousPair B (M * (currentMass T).toReal)
    intro α
    rw [mul_right_comm]
    exact estimate ht.2.1 _ (fun x _ => aux α (fun y => (supMap N k α).norm_coe_le_norm y) x)
  let S : AmbientCurrent N k := ⟨B,hc⟩
  refine ⟨S,⟨ht.1.of_isClosed_subset (closedSupport S) ?_,?_,?_⟩,fun _ => rfl⟩
  · intro x hx
    refine ⟨hx.1,fun V hv h => hx.2 V hv (fun α ha => h (weight φ α) ?_)⟩
    exact (tsupport_smul_subset_right φ α).trans ha
  · exact massFinite (M * 1 * (currentMass T).toReal) fun α ha =>
      estimate ht.2.1 (weight φ α) (fun x _ => aux α ha x)
  obtain ⟨L,hL⟩ := φ.hasCompactSupport.fderiv (𝕜 := ℝ) |>.exists_bound_of_continuous
    (φ.contDiff.continuous_fderiv (by simp))
  obtain ⟨C,hC⟩ := productBoundD (sub_add_cancel k 1) (by omega) φ L hL
  apply massFinite (M * 1 * (currentMass (currentBoundary T)).toReal + C * (currentMass T).toReal)
  intro β hb
  have h₁ := estimate ht.2.2 (weight φ β) (fun x _ => aux β hb x)
  have h₂ := estimate ht.2.1 (boundaryD ⊤ k (weight φ β) - weight φ (boundaryD ⊤ k β))
    (C := C) (fun x _ => hC β hb x)
  rw [map_sub] at h₂
  change ‖T (boundaryD ⊤ k (weight φ β))‖ ≤ _ at h₁
  change ‖T (weight φ (boundaryD ⊤ k β))‖ ≤ _
  exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add h₁ h₂)

lemma bumps {s : Set (E m)} (hs : IsCompact s) :
    ∃ (K : Set (E m)) (f : ℕ → Scalar m), IsCompact K ∧
      (∀ n, Function.support (f n) ⊆ K) ∧ (∀ n x, ‖f n x‖ ≤ 1) ∧
      ∀ x, ∀ᶠ n in atTop, f n x = s.indicator (fun _ => (1 : ℝ)) x := by
  obtain ⟨K,hK,hsub,_⟩ := exists_compact_between hs isOpen_univ (subset_univ _)
  obtain ⟨u,_,hu,ht⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one : (0 : ℝ) < 1)
  have H (n : ℕ) : ∃ f : Scalar m,
      Function.support f = thickening (u n) s ∩ interior K ∧
      (∀ x, ‖f x‖ ≤ 1) ∧ ∀ x ∈ s, f x = 1 := by
    obtain ⟨g,hg,hr,he,h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
      (isOpen_thickening.inter isOpen_interior) hs.isClosed
      (subset_inter (self_subset_thickening (hu n).1 s) hsub)
    have hc := HasCompactSupport.of_support_subset_isCompact hK
      (show Function.support g ⊆ K by rw [he]; exact inter_subset_right.trans interior_subset)
    refine ⟨⟨g,hg,hc,subset_univ _⟩,he,fun x => ?_,fun x hx => (h1 x).mp hx⟩
    have h := hr (mem_range_self (f := g) x)
    exact (Real.norm_of_nonneg h.1).le.trans h.2
  choose f he hb h1 using H
  refine ⟨K,f,hK,fun n => ?_,hb,fun x => ?_⟩
  · rw [he]; exact inter_subset_right.trans interior_subset
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
    exact Eventually.of_forall (fun n => h1 n x hx)
  rw [indicator_of_notMem hx]
  obtain ⟨ε,hε,hxε⟩ : ∃ ε, 0 < ε ∧ x ∉ thickening ε s := by
    rw [← hs.isClosed.closure_eq, closure_eq_iInter_thickening s] at hx
    simpa using hx
  filter_upwards [(tendsto_order.1 ht).2 _ hε] with n hn
  rw [← Function.notMem_support, he]
  exact fun h => hxε (thickening_mono hn.le s h.1)

lemma limit {X : Type} [MeasurableSpace X] {μ : Measure X} {g : X → ℝ}
    (hg : Integrable g μ) {p : X → E m} (hp : Measurable p)
    {s : Set (E m)} (hs : MeasurableSet s) (f : ℕ → Scalar m)
    (hb : ∀ n x, ‖f n x‖ ≤ 1)
    (hl : ∀ x, ∀ᶠ n in atTop, f n x = s.indicator (fun _ => (1 : ℝ)) x) :
    Tendsto (fun n => ∫ x, f n (p x) * g x ∂μ) atTop (𝓝 (∫ x in p ⁻¹' s, g x ∂μ)) := by
  rw [← integral_indicator (hp hs)]
  apply tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
    (fun n => (((f n).continuous.measurable.comp hp).aestronglyMeasurable.mul
      hg.aestronglyMeasurable)) hg.norm
  · intro n
    filter_upwards with x
    rw [Pi.mul_apply, Function.comp_apply,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb n _)
  filter_upwards with x
  apply tendsto_const_nhds.congr'
  filter_upwards [hl (p x)] with n hn
  by_cases h : p x ∈ s <;> simp [hn,indicator, h]

lemma nullTest {X : Type} [MeasurableSpace X] {μ : Measure X} {g : X → ℝ}
    (hg : Integrable g μ) {p : X → E m} (hp : Measurable p)
    {s : Set (E m)} (hs : IsCompact s) (hz : volume s = 0)
    (u : E m → ℝ) (hu : ∀ K, IsCompact K → IntegrableOn u K volume)
    (he : ∀ f : Scalar m, (∫ x, f (p x) * g x ∂μ) = ∫ y, f y * u y) :
    ∫ x in p ⁻¹' s, g x ∂μ = 0 := by
  obtain ⟨K,f,hK,hsub,hb,hl⟩ := bumps hs
  have H := limit hg hp hs.measurableSet f hb hl
  have H' := limit ((hu K hK).integrable_indicator hK.measurableSet)
    (measurable_id (α := E m)) hs.measurableSet f hb hl
  change Tendsto (fun n => ∫ y, f n y * K.indicator u y) atTop
    (𝓝 (∫ y in s, K.indicator u y)) at H'
  rw [setIntegral_measure_zero _ hz] at H'
  refine tendsto_nhds_unique H (H'.congr ?_)
  intro n
  rw [he]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ K
  · rw [indicator_of_mem hy]
  rw [show f n y = 0 from not_not.mp (fun h => hy (hsub n h)), zero_mul, zero_mul]

abbrev X (N : ℕ) := ↥(⊤ : Opens (E N))

lemma detect {μ : Measure (X N)} {g : X N → ℝ} (hg : Integrable g μ)
    (he : ∀ φ : Scalar N, (∫ x, φ x.val * g x ∂μ) = 0) : ∀ᵐ x ∂μ, g x = 0 := by
  have : SigmaCompactSpace (X N) := (isClosed_univ (X := E N)).sigmaCompactSpace
  apply ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero hg
  intro s hs
  have h := hs.image (continuous_subtype_val (p := fun x : E N => x ∈ (⊤ : Opens (E N))))
  obtain ⟨_,f,_,_,hb,hl⟩ := bumps h
  have H := limit hg measurable_subtype_coe h.measurableSet f hb hl
  rw [Set.preimage_image_eq _ Subtype.val_injective] at H
  exact tendsto_nhds_unique H (tendsto_const_nhds.congr (fun n => (he (f n)).symm))

lemma localMass {T : AmbientCurrent N k} (ht : currentMass T < ⊤) :
    HasLocallyFiniteMass T := by
  intro V _ _
  refine lt_of_le_of_lt ?_ ht
  exact iSup_le fun α => iSup_le fun _ => iSup_le fun h =>
    le_iSup_of_le α (le_iSup_of_le (subset_univ _) (le_iSup_of_le h le_rfl))

lemma projectionTest {T : AmbientCurrent N m} (ht : CompactNormal T) (hm : 1 ≤ m)
    {μ : Measure (X N)} (τ : X N → ExteriorVector N m)
    (hr : ∀ α : AmbientTest N m, T α = ∫ x, τ x (α x) ∂μ)
    (p : E N →L[ℝ] E m) (a : Covector m m)
    (hg : Integrable (fun x => τ x (exteriorPullback p m a)) μ)
    {s : Set (E m)} (hs : IsCompact s) (hz : volume s = 0) (φ : Scalar N) :
    (∫ x in (fun x : X N => p x.val) ⁻¹' s, φ x.val * τ x (exteriorPullback p m a) ∂μ) = 0 := by
  obtain ⟨S,hS,eS⟩ := weighted ht (by omega) φ
  obtain ⟨χ,hχ,hc,_,h1,_⟩ := pullback_cutoff (U := ⊤) (↑m)
    (α := fun _ => 0) (hS.1.union φ.hasCompactSupport) (subset_univ _)
    p.contDiff.contDiffOn (fun _ _ => contDiffAt_const)
  have hcut : IsPushCutoff S p χ :=
    ⟨hχ,hc,fun x hx => h1 x (Or.inl hx),fun _ _ => p.contDiff.contDiffAt⟩
  obtain ⟨R,hR,hN⟩ := push hS hcut
  obtain ⟨u,hu,eu⟩ := TopDegree.density R ⟨localMass hN.2.1,localMass hN.2.2⟩
  obtain ⟨C,hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  apply nullTest (g := fun x => φ x.val * τ x (exteriorPullback p m a))
    (hg.bdd_mul (φ.continuous.comp continuous_subtype_val).aestronglyMeasurable
      (Eventually.of_forall (fun x => hC x.val)))
    (p.continuous.comp continuous_subtype_val).measurable hs hz
    (fun y => standardOrientation m a * u y)
    (fun K hK => (hu.1 K hK (subset_univ _)).const_mul _)
  intro f
  trans R (TopDegree.test a f)
  · rw [hR.2,smoothPushPairing,eS,hr]
    apply integral_congr_ae
    filter_upwards with x
    change _ = τ x (φ x.val • cutoffPullback p χ (TopDegree.test a f) x.val)
    rw [cutoffPullback_apply hcut,formPullback,p.fderiv,TopDegree.test_apply]
    by_cases hx : φ x.val = 0
    · simp [hx]
    rw [(h1 _ (Or.inr (subset_tsupport φ hx))).eq_of_nhds,one_smul,map_smul,
      map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    simp only [Function.comp_apply]
    ring
  rw [eu]
  change (∫ y in (univ : Set (E m)), _) = _
  rw [setIntegral_univ]
  simp only [TopDegree.test_apply,map_smul,smul_eq_mul,mul_assoc]

theorem null : ProjectionComponentSpec.null := by
  intro N m hm T ht ν hν τ hτ hu hr p a Z hZ hz
  let b := exteriorPullback p m a
  let g := fun x => τ x b
  let P : X N → E m := fun x => p x.val
  have hp : Continuous P := p.continuous.comp continuous_subtype_val
  have hA := hp.measurable hZ
  have hfin : IsFiniteMeasure ν.variation := by
    obtain ⟨_,he,hM⟩ := CurrentMeasure.representation T (localMass ht.2.1)
    have e : currentMass T = ν.variation univ := by
      rw [currentMass,hM,he ν hν]
      rfl
    exact ⟨e ▸ ht.2.1⟩
  have hreg : ν.variation.InnerRegular := hν.1.2.2.2
  have hgm : Measurable g := by
    letI := borel (ExteriorVector N m)
    have : BorelSpace (ExteriorVector N m) := ⟨rfl⟩
    exact (ContinuousLinearMap.apply ℝ ℝ b).continuous.measurable.comp hτ
  have hg : Integrable g ν.variation := by
    refine (integrable_const ‖b‖).mono' hgm.aestronglyMeasurable ?_
    filter_upwards [hu] with x hx
    rw [massNorm_eq_norm] at hx
    exact ((τ x).le_opNorm b).trans (by rw [hx,one_mul])
  have hbad : MeasurableSet {x | g x ≠ 0} :=
    (measurableSet_eq_fun hgm measurable_const).compl
  have hzero : ν.variation ({x | g x ≠ 0} ∩ P ⁻¹' Z) = 0 := by
    by_contra h
    obtain ⟨K,hsub,hK,hpos⟩ := (hbad.inter hA).exists_lt_isCompact_of_ne_top
      (measure_ne_top ν.variation _) (pos_of_ne_zero h)
    have hc := hK.image hp
    have hn : volume (P '' K) = 0 :=
      measure_mono_null (image_subset_iff.mpr (fun x hx => (hsub hx).2)) hz
    have he : ∀ᵐ x ∂ν.variation.restrict (P ⁻¹' (P '' K)), g x = 0 :=
      detect hg.integrableOn (projectionTest ht hm τ hr p a hg hc hn)
    rw [ae_iff, Measure.restrict_apply hbad] at he
    have hs : K ⊆ {x | g x ≠ 0} ∩ P ⁻¹' (P '' K) :=
      fun x hx => ⟨(hsub hx).1,mem_image_of_mem P hx⟩
    exact hpos.ne' (measure_mono_null hs he)
  change (∀ᵐ x ∂ν.variation.restrict (P ⁻¹' Z), g x = 0) ∧
    (ν.variation.withDensityᵥ g).variation (P ⁻¹' Z) = 0
  constructor
  · rw [ae_iff, Measure.restrict_apply hbad]
    exact hzero
  rw [Measure.variation_withDensityᵥ hg,withDensity_apply_eq_zero hgm.enorm]
  simpa only [ne_eq,enorm_eq_zero] using hzero

end A056.ProjectionComponent
