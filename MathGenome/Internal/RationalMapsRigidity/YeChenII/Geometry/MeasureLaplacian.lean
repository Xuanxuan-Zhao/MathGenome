import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.MeasureLaplacian
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Change
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch13.HarmonicFoundation
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch14.SubharmonicDefinition
import MathGenome.Internal.LinearPDE.P201.Potential.SubharmonicComparison
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

open Set MeasureTheory Function Filter
open scoped ENNReal ContDiff Topology

noncomputable section

namespace YeChenII

open DiskSpec (unitDisk planeArea)
open GermSpec (Holomorphic degree)
open ChangeSpec (fiberMultiplicity)
open MeasureLaplacianSpec
open private fiberMultiplicity_injOn fiberMultiplicity_partition from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Change

private theorem countingPullback_of_local_inj {U : Set ℂ} {f : ℂ → S}
    (hU : MeasurableSet U) (hf : ContinuousOn f U)
    (hl : ∀ x ∈ U, ∃ W : Set ℂ, IsOpen W ∧ x ∈ W ∧ InjOn f W)
    (ν : Measure S) :
    ∃ μ : Measure ℂ, ∀ A : Set ℂ, MeasurableSet A →
      Measurable (fiberMultiplicity (A ∩ U) f) ∧
        μ A = ∫⁻ y, fiberMultiplicity (A ∩ U) f y ∂ν := by
  classical
  let V (x : U) := (hl x x.property).choose
  have hV (x : U) : IsOpen (V x) ∧ x.val ∈ V x ∧ InjOn f (V x) :=
    (hl x x.property).choose_spec
  obtain ⟨I, hI, hVI⟩ := TopologicalSpace.isOpen_iUnion_countable V fun x => (hV x).1
  let W : ℕ → Set ℂ := enumerateCountable (hI.image V) ∅
  have hW (n : ℕ) : IsOpen (W n) ∧ InjOn f (W n) := by
    rcases mem_insert_iff.mp (range_enumerateCountable_subset (hI.image V) ∅ ⟨n, rfl⟩) with h | h
    · change W n = ∅ at h
      rw [h]
      exact ⟨isOpen_empty, injOn_empty _⟩
    · obtain ⟨x, _, hx⟩ := h
      change V x = W n at hx
      rw [← hx]
      exact ⟨(hV x).1, (hV x).2.2⟩
  have hcover : U ⊆ ⋃ n, W n := by
    intro x hx
    have hmem : x ∈ ⋃ i, V i := mem_iUnion.mpr ⟨⟨x, hx⟩, (hV ⟨x, hx⟩).2.1⟩
    rw [← hVI, mem_iUnion] at hmem
    obtain ⟨i, hi⟩ := hmem
    obtain ⟨hiI, hxi⟩ := mem_iUnion.mp hi
    obtain ⟨n, hn⟩ := subset_range_enumerate (hI.image V) ∅ ⟨i, hiI, rfl⟩
    refine mem_iUnion.mpr ⟨n, ?_⟩
    change x ∈ enumerateCountable (hI.image V) ∅ n
    rwa [hn]
  let p := disjointed (fun i => U ∩ W i)
  have hp : (⋃ i, p i) = U := by
    rw [iUnion_disjointed, ← inter_iUnion, inter_eq_self_of_subset_left hcover]
  have hpU (i : ℕ) : p i ⊆ U := (disjointed_le _ i).trans inter_subset_left
  have hpM (i : ℕ) : MeasurableSet (p i) :=
    MeasurableSet.disjointed (fun i => hU.inter (hW i).1.measurableSet) _
  have hpI (i : ℕ) : InjOn f (p i) :=
    (hW i).2.mono ((disjointed_le _ i).trans inter_subset_right)
  let μi (i : ℕ) : Measure ℂ :=
    Measure.map Subtype.val (ν.comap ((p i).domRestrict f))
  have hμi (i : ℕ) (A : Set ℂ) (hA : MeasurableSet A) :
      μi i A = ν (f '' (A ∩ p i)) := by
    have he := (hf.mono (hpU i)).measurableEmbedding (hpM i) (hpI i)
    change Measure.map Subtype.val (ν.comap ((p i).domRestrict f)) A = _
    rw [(MeasurableEmbedding.subtype_coe (hpM i)).map_apply, he.comap_apply]
    have h : (p i).domRestrict f '' (Subtype.val ⁻¹' A) = f '' (A ∩ p i) := by
      rw [show (p i).domRestrict f = f ∘ Subtype.val from rfl,
        image_comp, image_preimage_eq_inter_range, Subtype.range_coe]
    rw [h]
  refine ⟨Measure.sum μi, fun A hA => ?_⟩
  let q (i : ℕ) := A ∩ p i
  have hq : (⋃ i, q i) = A ∩ U := by rw [← inter_iUnion, hp]
  have hdisj : Pairwise (Disjoint on q) := by
    intro i j hij
    exact (disjoint_disjointed (fun i => U ∩ W i) hij).mono inter_subset_right inter_subset_right
  have hi (i : ℕ) : InjOn f (q i) := (hpI i).mono inter_subset_right
  have hm (i : ℕ) : MeasurableSet (f '' q i) :=
    (hA.inter (hpM i)).image_of_continuousOn_injOn
      (hf.mono (inter_subset_right.trans (hpU i))) (hi i)
  have hsum : fiberMultiplicity (A ∩ U) f =
      fun y => ∑' i, (f '' q i).indicator (fun _ => (1 : ℝ≥0∞)) y :=
    funext (fiberMultiplicity_partition q hq hdisj hi)
  rw [hsum]
  have hm' (i : ℕ) : Measurable ((f '' q i).indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator (hm i)
  refine ⟨Measurable.tsum hm', ?_⟩
  rw [Measure.sum_apply _ hA, lintegral_tsum (fun i => (hm' i).aemeasurable)]
  apply tsum_congr
  intro i
  rw [hμi i A hA]
  exact (lintegral_indicator_one (μ := ν) (hm i)).symm

private theorem has_biholomorphic_neighborhood {φ : ℂ → S} {z : ℂ}
    (hφ : Holomorphic (M := .plane) (N := .sphere) unitDisk φ)
    (hz : z ∈ unitDisk) (hd : degree (M := .plane) (N := .sphere) φ z = 1) :
    ∃ (W : Set ℂ) (V : Set S) (g : S → ℂ),
      z ∈ W ∧ W ⊆ unitDisk ∧ IsOpen W ∧ IsOpen V ∧
      ContinuousOn φ W ∧ ContinuousOn g V ∧
      MapsTo φ W V ∧ MapsTo g V W ∧ LeftInvOn g φ W ∧ RightInvOn g φ V := by
  obtain ⟨W, V, g, hzW, _, hWD, hφW, hgV, hf, hg, hl, hr⟩ :=
    Germs.local_inverse hφ hz hd
  have hoW := (Germs.holomorphic_iff (M := .plane) (N := .sphere) W φ).mp hφW
  have hoV := (Germs.holomorphic_iff (M := .sphere) (N := .plane) V g).mp hgV
  exact ⟨W, V, g, hzW, hWD, hoW.1, hoV.1,
    fun x hx => (hoW.2 x hx).1.continuousWithinAt,
    fun x hx => (hoV.2 x hx).1.continuousWithinAt, hf, hg, hl, hr⟩

theorem countingPullback : countingPullback_type := by
  intro φ hφ hd ν
  have h := (Germs.holomorphic_iff (M := .plane) (N := .sphere) unitDisk φ).mp hφ
  apply countingPullback_of_local_inj h.1.measurableSet
    (fun x hx => (h.2 x hx).1.continuousWithinAt) _ ν
  intro x hx
  obtain ⟨W, _, g, hxW, _, hW, _, _, _, _, _, hl, _⟩ :=
    has_biholomorphic_neighborhood hφ hx (hd x hx)
  exact ⟨W, hW, hxW, hl.injOn⟩

private theorem countingPullback_apply_of_injOn {φ : ℂ → S} {ν : Measure S} {μ : Measure ℂ}
    (hμ : IsCountingPullback φ ν μ) {A : Set ℂ} (hA : MeasurableSet A)
    (hAD : A ⊆ unitDisk) (hφ : ContinuousOn φ A) (hi : InjOn φ A) :
    μ A = ν (φ '' A) := by
  rw [(hμ A hA).2, inter_eq_self_of_subset_left hAD]
  simp_rw [fiberMultiplicity_injOn hi]
  exact lintegral_indicator_one (μ := ν) (hA.image_of_continuousOn_injOn hφ hi)

private theorem countingPullback_finite_on_compact {U : Set S} {φ : ℂ → S}
    {ν : Measure S} {μ : Measure ℂ} (hμ : IsCountingPullback φ ν μ)
    (hν : ∀ K ⊆ U, IsCompact K → ν K < ⊤)
    (hφ : Holomorphic (M := .plane) (N := .sphere) unitDisk φ)
    (hφU : MapsTo φ unitDisk U)
    (hd : ∀ z ∈ unitDisk, degree (M := .plane) (N := .sphere) φ z = 1)
    {K : Set ℂ} (hKD : K ⊆ unitDisk) (hK : IsCompact K) : μ K < ⊤ := by
  apply hK.measure_lt_top_of_nhdsWithin
  intro x hx
  obtain ⟨W, _, _, hxW, hWD, hW, _, hf, _, _, _, hl, _⟩ :=
    has_biholomorphic_neighborhood hφ (hKD hx) (hd x (hKD hx))
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hW x hxW
  have hsub' : Metric.closedBall x (r / 2) ⊆ W :=
    (Metric.closedBall_subset_ball (by linarith)).trans hsub
  have hC := isCompact_closedBall x (r / 2)
  refine ⟨_, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x (by positivity : 0 < r / 2)), ?_⟩
  rw [countingPullback_apply_of_injOn hμ hC.measurableSet (hsub'.trans hWD)
    (hf.mono hsub') (hl.injOn.mono hsub')]
  exact hν _ (image_subset_iff.mpr (hφU.mono_left (hsub'.trans hWD)))
    (hC.image_of_continuousOn (hf.mono hsub'))

private theorem countingPullback_integral_on_injOn {φ : ℂ → S} {ν : Measure S} {μ : Measure ℂ}
    (hμ : IsCountingPullback φ ν μ) {W : Set ℂ} (hW : MeasurableSet W)
    (hWD : W ⊆ unitDisk) (hf : ContinuousOn φ W) (hi : InjOn φ W) (a : S → ℝ) :
    (∫ x in W, a (φ x) ∂μ) = ∫ y in φ '' W, a y ∂ν := by
  let F := W.domRestrict φ
  have he : MeasurableEmbedding F := hf.measurableEmbedding hW hi
  let μW := μ.comap (Subtype.val : W → ℂ)
  have hmap : μW.map F = ν.restrict (φ '' W) := by
    ext T hT
    have hiT : Subtype.val '' (F ⁻¹' T) = W ∩ φ ⁻¹' T := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.property, hy⟩
      · rintro ⟨hx, hfx⟩
        exact ⟨⟨x, hx⟩, hfx, rfl⟩
    have hpre : MeasurableSet (W ∩ φ ⁻¹' T) :=
      hiT ▸ (MeasurableEmbedding.subtype_coe hW).measurableSet_image.mpr (he.measurable hT)
    rw [he.map_apply]
    change (μ.comap (Subtype.val : W → ℂ)) (F ⁻¹' T) = _
    rw [(MeasurableEmbedding.subtype_coe hW).comap_apply]
    rw [hiT, countingPullback_apply_of_injOn hμ hpre (inter_subset_left.trans hWD)
      (hf.mono inter_subset_left) (hi.mono inter_subset_left), Measure.restrict_apply hT,
      image_inter_preimage, inter_comm]
  rw [← hmap, he.integral_map]
  exact (integral_subtype_comap (μ := μ) hW (fun x => a (φ x))).symm


open D12Complex (SphereCoordinate sphereCoordinate coordinateLaplacian BiholomorphicPair)
open GreenSpec (sphereChartRegion)
open EnergySpec (sphereChartTest)
open private coordinate_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem exists_coordinate_inverse {U : Set S} {φ : ℂ → S} {z : ℂ}
    (hφ : Holomorphic (M := .plane) (N := .sphere) unitDisk φ)
    (hU : MapsTo φ unitDisk U)
    (hz : z ∈ unitDisk) (hd : degree (M := .plane) (N := .sphere) φ z = 1) :
    ∃ (c : SphereCoordinate) (W T : Set ℂ) (G : ℂ → ℂ),
      z ∈ W ∧ W ⊆ unitDisk ∧ MapsTo φ W (sphereCoordinate c).source ∧
      T ⊆ sphereChartRegion c U ∧ BiholomorphicPair W T (sphereCoordinate c ∘ φ) G := by
  obtain ⟨W₀, V, g, hzW, _, hWD, hf, hg, hmap, hgmap, hl, hr⟩ :=
    Germs.local_inverse hφ hz hd
  let c := GermSpec.chosenChart .sphere (φ z)
  let e := sphereCoordinate c
  let W := W₀ ∩ φ ⁻¹' e.source
  let T := sphereChartRegion c V
  let G := g ∘ e.symm
  have hf' : D12Complex.HolomorphicOn W (e ∘ φ) := by
    change D12Complex.HolomorphicOn W (GermSpec.coordinateMap (M := .plane) (N := .sphere) () c φ)
    simpa [GermSpec.chart, W, e] using
      (coordinate_holomorphic hf () c)
  have hg' : D12Complex.HolomorphicOn T G := by
    change D12Complex.HolomorphicOn T (GermSpec.coordinateMap (M := .sphere) (N := .plane) c () g)
    simpa [T, e, sphereChartRegion, GermSpec.chart]
      using (coordinate_holomorphic hg c ())
  have hTc : T ⊆ e.target := inter_subset_left
  refine ⟨c, W, T, G, ⟨hzW, Germs.chart_valid .sphere (φ z)⟩,
    inter_subset_left.trans hWD, inter_subset_right, ?_, hf', hg', ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨hx.1, by
      have hi := hr hx.2
      change e.symm x ∈ U
      rw [← hi]
      exact hU (hWD (hgmap hx.2))⟩
  · intro x hx
    exact ⟨e.map_source hx.2, by
      change e.symm (e (φ x)) ∈ V
      rw [e.left_inv hx.2]
      exact hmap hx.1⟩
  · intro x hx
    exact ⟨hgmap hx.2, by
      change φ (g (e.symm x)) ∈ e.source
      rw [hr hx.2]
      exact e.map_target (hTc hx)⟩
  · intro x hx
    change g (e.symm (e (φ x))) = x
    rw [e.left_inv hx.2, hl hx.1]
  · intro x hx
    change e (φ (g (e.symm x))) = x
    rw [hr hx.2, e.right_inv (hTc hx)]

private theorem extend_inverse_test {W T : Set ℂ} {F G : ℂ → ℂ}
    (hFG : BiholomorphicPair W T F G) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ W) :
    ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (T.indicator (ψ ∘ G)) ∧
      HasCompactSupport (T.indicator (ψ ∘ G)) ∧ tsupport (T.indicator (ψ ∘ G)) ⊆ T := by
  let a := T.indicator (ψ ∘ G)
  have hK : IsCompact (F '' tsupport ψ) :=
    hc.image_of_continuousOn (fun x hx => (hFG.1.2 x (hs hx)).continuousAt.continuousWithinAt)
  have hsub : tsupport a ⊆ F '' tsupport ψ := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    have hxT : x ∈ T := by
      by_contra hn
      exact hx (indicator_of_notMem hn _)
    refine ⟨G x, subset_tsupport ψ ?_, hFG.2.2.2.2.2 hxT⟩
    change T.indicator (ψ ∘ G) x ≠ 0 at hx
    rwa [indicator_of_mem hxT] at hx
  have ha : tsupport a ⊆ T := hsub.trans (image_subset_iff.mpr (hFG.2.2.1.mono_left hs))
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, hK.of_isClosed_subset (isClosed_tsupport _) hsub, ha⟩
  intro x
  by_cases hx : x ∈ T
  · have hG : AnalyticAt ℂ G x :=
      (show DifferentiableOn ℂ G T from fun z hz =>
        (hFG.2.1.2 z hz).differentiableWithinAt).analyticAt (hFG.2.1.1.mem_nhds hx)
    apply (hψ.contDiffAt.comp x (hG.contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq
    filter_upwards [hFG.2.1.1.mem_nhds hx] with y hy
    exact indicator_of_mem hy _
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have hn : x ∉ tsupport a := fun hx' => hx (ha hx')
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hn] with y hy
    exact image_eq_zero_of_notMem_tsupport hy


open D12Complex.HarmonicFoundation (coordinateLaplacian_comp_holomorphic coordinateLaplacian_eq_laplacian)
open scoped Laplacian

private theorem coordinateLaplacian_congr {a b : ℂ → ℝ} {x : ℂ}
    (ha : ContDiffAt ℝ 2 a x) (he : a =ᶠ[𝓝 x] b) :
    coordinateLaplacian a x = coordinateLaplacian b x := by
  rw [coordinateLaplacian_eq_laplacian _ _ ha,
    coordinateLaplacian_eq_laplacian _ _ (ha.congr_of_eventuallyEq he.symm)]
  exact (InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds

private theorem coordinateLaplacian_eq_zero_off_support {a : ℂ → ℝ} {x : ℂ}
    (hx : x ∉ tsupport a) : coordinateLaplacian a x = 0 := by
  have he : (fun _ : ℂ => (0 : ℝ)) =ᶠ[𝓝 x] a := by
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
    exact (image_eq_zero_of_notMem_tsupport hy).symm
  rw [← coordinateLaplacian_congr contDiffAt_const he]
  simp [D12Complex.coordinateLaplacian, D12Complex.partialX, D12Complex.partialY]

private theorem pullback_test_in_chart {U : Set S} {u : S → ℝ} {ν : Measure S}
    {μ : Measure ℂ} {φ : ℂ → S} (hu : HasSpherePositiveLaplacianOn U u ν)
    (hμ : IsCountingPullback φ ν μ) {c : SphereCoordinate} {W T : Set ℂ} {G : ℂ → ℂ}
    (hWD : W ⊆ unitDisk) (hsrc : MapsTo φ W (sphereCoordinate c).source)
    (hT : T ⊆ sphereChartRegion c U) (hφ : ContinuousOn φ W)
    (hFG : BiholomorphicPair W T (sphereCoordinate c ∘ φ) G)
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ W) :
    (∫ x in unitDisk, u (φ x) * coordinateLaplacian ψ x ∂planeArea) / (2 * Real.pi) =
      ∫ x, ψ x ∂μ := by
  let e := sphereCoordinate c
  let F := e ∘ φ
  let a := T.indicator (ψ ∘ G)
  let b := sphereChartTest c a
  obtain ⟨ha, haK, haT⟩ := extend_inverse_test hFG hψ hc hs
  have hFa : EqOn (a ∘ F) ψ W := by
    intro x hx
    change T.indicator (ψ ∘ G) (F x) = ψ x
    rw [indicator_of_mem (hFG.2.2.1 hx), comp_apply, hFG.2.2.2.2.1 hx]
  have hFW : F '' W = T := by
    refine subset_antisymm (image_subset_iff.mpr hFG.2.2.1) ?_
    intro y hy
    exact ⟨G y, hFG.2.2.2.1 hy, hFG.2.2.2.2.2 hy⟩
  have hV := hu.2.2 c a ha haK (haT.trans hT)
  have hleft : (∫ x in unitDisk, u (φ x) * coordinateLaplacian ψ x ∂planeArea) =
      ∫ y in sphereChartRegion c U, u (e.symm y) * coordinateLaplacian a y ∂planeArea := by
    have hzero : ∀ x ∉ W, u (φ x) * coordinateLaplacian ψ x = 0 :=
      fun x hx => mul_eq_zero.mpr (Or.inr (coordinateLaplacian_eq_zero_off_support (fun h => hx (hs h))))
    have hleftW : (∫ x in unitDisk, u (φ x) * coordinateLaplacian ψ x ∂planeArea) =
        ∫ x in W, u (φ x) * coordinateLaplacian ψ x ∂planeArea := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
        hzero x (fun hxW => hx (hWD hxW))), setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    have hrightT : (∫ y in sphereChartRegion c U, u (e.symm y) * coordinateLaplacian a y ∂planeArea) =
        ∫ y in T, u (e.symm y) * coordinateLaplacian a y ∂planeArea := by
      have hz : ∀ y ∉ T, u (e.symm y) * coordinateLaplacian a y = 0 :=
        fun y hy => mul_eq_zero.mpr (Or.inr (coordinateLaplacian_eq_zero_off_support (fun h => hy (haT h))))
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy =>
        hz y (fun hyT => hy (hT hyT))), setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    rw [hleftW, hrightT, ← hFW]
    have hFD (x : ℂ) (hx : x ∈ W) : DifferentiableAt ℝ F x :=
      (hFG.1.2 x hx).restrictScalars ℝ
    rw [(Change.plane_change F W (fderiv ℝ F) hFG.1.1.measurableSet hFG.2.2.2.2.1.injOn
      (fun x hx => (hFD x hx).hasFDerivAt.hasFDerivWithinAt)).2.2]
    apply setIntegral_congr_fun hFG.1.1.measurableSet
    intro x hx
    have hchain := coordinateLaplacian_comp_holomorphic T W a F hFG.2.1.1
      (ha.of_le (by decide : (2 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω))).contDiffOn hFG.1 hFG.2.2.1 x hx
    have hcong := coordinateLaplacian_congr (hψ.contDiffAt.of_le (by decide : (2 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)))
      ((hFa.eventuallyEq_of_mem (hFG.1.1.mem_nhds hx)).symm)
    simp only [smul_eq_mul]
    rw [hcong, hchain, Change.abs_det_complex F x (hFG.1.2 x hx)]
    change u (φ x) * (‖deriv F x‖ ^ 2 * coordinateLaplacian a (F x)) =
      ‖deriv F x‖ ^ 2 * (u (e.symm (F x)) * coordinateLaplacian a (F x))
    rw [show e.symm (F x) = φ x from e.left_inv (hsrc hx)]
    ring
  have hbzero : ∀ y ∉ φ '' W, b y = 0 := by
    intro y hy
    by_cases hys : y ∈ e.source
    · change e.source.indicator (a ∘ e) y = 0
      rw [indicator_of_mem hys, comp_apply]
      apply image_eq_zero_of_notMem_tsupport
      intro hysup
      obtain ⟨x, hx, heq⟩ := hFW.symm ▸ haT hysup
      exact hy ⟨x, hx, e.injOn (hsrc hx) hys heq⟩
    · exact indicator_of_notMem hys _
  have hright : (∫ y, b y ∂ν) = ∫ x, ψ x ∂μ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := φ '' W) hbzero,
      ← countingPullback_integral_on_injOn hμ hFG.1.1.measurableSet hWD hφ
        (fun x hx y hy he => hFG.2.2.2.2.1.injOn hx hy (congrArg e he)) b,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := W) (fun x hx =>
        image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)))]
    apply setIntegral_congr_fun hFG.1.1.measurableSet
    intro x hx
    exact (indicator_of_mem (hsrc hx) _).trans (hFa hx)
  exact (congrArg (fun r : ℝ => r / (2 * Real.pi)) hleft).trans (hV.trans hright)


private theorem continuous_coordinateLaplacian {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) : Continuous (coordinateLaplacian ψ) := by
  have he : coordinateLaplacian ψ = Δ ψ :=
    funext fun x => coordinateLaplacian_eq_laplacian _ _ hψ.contDiffAt
  rw [he, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  have hp := hψ.continuous_iteratedFDeriv (m := 2) (by decide)
  fun_prop

private theorem integrable_of_continuousOn_compact_support {a : ℂ → ℝ} {K : Set ℂ}
    {μ : Measure ℂ} (hK : IsCompact K) (hμ : μ K < ⊤) (ha : ContinuousOn a K)
    (hz : ∀ x ∉ K, a x = 0) : Integrable a μ := by
  have : IsFiniteMeasure (μ.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hμ⟩
  have h := ha.integrableOn_compact (μ := μ.restrict K) hK
  rw [IntegrableOn, Measure.restrict_restrict hK.measurableSet, inter_self] at h
  exact (integrableOn_iff_integrable_of_support_subset
    (show Function.support a ⊆ K from fun x hx => by by_contra hn; exact hx (hz x hn))).mp h

open scoped Manifold in
private theorem plane_laplacian_of_local_tests {D : Set ℂ} {v : ℂ → ℝ} {μ : Measure ℂ}
    (hD : IsOpen D) (hv : ContinuousOn v D)
    (hμ : ∀ K ⊆ D, IsCompact K → μ K < ⊤)
    (hlocal : ∀ x ∈ D, ∃ W ⊆ D, IsOpen W ∧ x ∈ W ∧
      ∀ ψ : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) ψ → HasCompactSupport ψ → tsupport ψ ⊆ W →
        (∫ y in D, v y * coordinateLaplacian ψ y ∂planeArea) / (2 * Real.pi) =
          ∫ y, ψ y ∂μ) :
    HasPlanePositiveLaplacianOn D v μ := by
  classical
  refine ⟨hD, hμ, fun ψ hψ hc hs => ?_⟩
  choose W hWD hWo hWx htest using fun x : D => hlocal x x.property
  have hcover : tsupport ψ ⊆ ⋃ x : D, W x := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hs hx⟩, hWx ⟨x, hs hx⟩⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, ℂ))
    (isClosed_tsupport ψ) W hWo hcover
  let indices := (ρ.locallyFinite.finite_nonempty_inter_compact hc).toFinset
  let a (i : D) : ℂ → ℝ := fun y => ρ i y * ψ y
  have ha (i : D) : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (a i) :=
    (contMDiff_iff_contDiff.mp (ρ i).contMDiff).mul hψ
  have hsa (i : D) : tsupport (a i) ⊆ tsupport ψ := tsupport_mul_subset_right
  have hca (i : D) : HasCompactSupport (a i) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (hsa i)
  have hwa (i : D) : tsupport (a i) ⊆ W i := tsupport_mul_subset_left.trans (hρ i)
  have heq : ψ = fun y => ∑ i ∈ indices, a i y := by
    ext y
    by_cases hy : y ∈ tsupport ψ
    · have he : ∑ᶠ i, ρ i y = ∑ i ∈ indices, ρ i y := by
        apply finsum_eq_sum_of_support_subset
        intro i hi
        exact Set.Finite.mem_toFinset _ |>.mpr ⟨y, hi, hy⟩
      simp only [a, ← Finset.sum_mul]
      rw [← he, ρ.sum_eq_one hy, one_mul]
    · simp [a, image_eq_zero_of_notMem_tsupport hy]
  have hΔ (y : ℂ) : coordinateLaplacian ψ y = ∑ i ∈ indices, coordinateLaplacian (a i) y := by
    rw [heq]
    clear heq
    induction indices using Finset.induction_on with
    | empty => simp [D12Complex.coordinateLaplacian, D12Complex.partialX, D12Complex.partialY]
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have h₂ (i : D) : ContDiff ℝ 2 (a i) := (ha i).of_le (by decide)
      have hsum : ContDiff ℝ 2 (fun y => ∑ i ∈ s, a i y) :=
        ContDiff.sum fun j _ => h₂ j
      have hcomp := (h₂ i).contDiffAt.laplacian_add (x := y) hsum.contDiffAt
      change coordinateLaplacian (a i + fun y => ∑ i ∈ s, a i y) y = _
      have hadd : ContDiff ℝ 2 (a i + fun y => ∑ i ∈ s, a i y) := (h₂ i).add hsum
      rw [coordinateLaplacian_eq_laplacian _ _ hadd.contDiffAt,
        hcomp, ← coordinateLaplacian_eq_laplacian _ _ (h₂ i).contDiffAt,
        ← coordinateLaplacian_eq_laplacian _ _ hsum.contDiffAt, ih]
  have hiμ (i : D) : Integrable (a i) μ :=
    integrable_of_continuousOn_compact_support (hca i)
      (hμ _ ((hwa i).trans (hWD i)) (hca i)) (ha i).continuous.continuousOn
      (fun _ => image_eq_zero_of_notMem_tsupport)
  have hiA (i : D) : IntegrableOn (fun y => v y * coordinateLaplacian (a i) y) D planeArea := by
    set K := tsupport (a i)
    have hK : IsCompact K := hca i
    refine (integrable_of_continuousOn_compact_support hK (hK.measure_lt_top (μ := (volume : Measure ℂ)))
      ((hv.mono ((hwa i).trans (hWD i))).mul
        (continuous_coordinateLaplacian ((ha i).of_le (by decide))).continuousOn)
      (fun y hy => mul_eq_zero.mpr (Or.inr (coordinateLaplacian_eq_zero_off_support hy)))).integrableOn
  simp_rw [hΔ, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hiA i), Finset.sum_div]
  simp_rw [fun i => htest i (a i) (ha i) (hca i) (hwa i)]
  conv_rhs => rw [heq, integral_finsetSum _ (fun i _ => hiμ i)]

private theorem pullback_hasPlanePositiveLaplacian {U : Set S} {u : S → ℝ}
    {ν : Measure S} {φ : ℂ → S} {μ : Measure ℂ}
    (huc : ContinuousOn u U) (hu : HasSpherePositiveLaplacianOn U u ν)
    (hφ : Holomorphic (M := .plane) (N := .sphere) unitDisk φ)
    (hU : MapsTo φ unitDisk U)
    (hd : ∀ z ∈ unitDisk, degree (M := .plane) (N := .sphere) φ z = 1)
    (hμ : IsCountingPullback φ ν μ) :
    HasPlanePositiveLaplacianOn unitDisk (u ∘ φ) μ := by
  have hf := (Germs.holomorphic_iff (M := .plane) (N := .sphere) unitDisk φ).mp hφ
  have hfc : ContinuousOn φ unitDisk := fun z hz => (hf.2 z hz).1.continuousWithinAt
  refine plane_laplacian_of_local_tests hf.1 (huc.comp hfc hU)
    (fun _ hKD hK => countingPullback_finite_on_compact hμ hu.2.1 hφ hU hd hKD hK) ?_
  intro z hz
  obtain ⟨c, W, T, G, hzW, hWD, hsrc, hT, hFG⟩ := exists_coordinate_inverse hφ hU hz (hd z hz)
  exact ⟨W, hWD, hFG.1.1, hzW,
    fun _ hψ hc hs => pullback_test_in_chart hu hμ hWD hsrc hT (hfc.mono hWD) hFG hψ hc hs⟩


open scoped Convolution
open ContinuousLinearMap (lsmul)
open D12Complex (partialX partialY)
open private partialX_eq partialY_eq from MathGenome.Internal.ComplexAnalysis.D12Complex.Ch01.RealComplexDifferential

private theorem convolution_coordinateLaplacian {f g : ℂ → ℝ}
    (hf : LocallyIntegrable f volume) (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g)
    (x : ℂ) :
    coordinateLaplacian (f ⋆[lsmul ℝ ℝ, volume] g) x =
      ∫ y, f y * coordinateLaplacian g (x - y) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  have hdir {k : ℂ → ℝ} (hk : ContDiff ℝ 1 k) (hkc : HasCompactSupport k) (e : ℂ) :
      (fun z => fderiv ℝ (f ⋆[L, volume] k) z e) =
        f ⋆[L, volume] (fun z => fderiv ℝ k z e) := by
    funext z
    rw [(hkc.hasFDerivAt_convolution_right L hf hk z).fderiv]
    exact MeasureTheory.convolution_precompR_apply L hf (hkc.fderiv ℝ)
      (hk.continuous_fderiv (by decide)) z e
  have hdk (e : ℂ) : ContDiff ℝ 1 (fun z => fderiv ℝ g z e) :=
    (hg.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const
  have hck (e : ℂ) : HasCompactSupport (fun z => fderiv ℝ g z e) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ e)
  have hdiff (e : ℂ) :
      (fun z => fderiv ℝ (fun w => fderiv ℝ (f ⋆[L, volume] g) w e) z e) =
        f ⋆[L, volume] (fun z => fderiv ℝ (fun w => fderiv ℝ g w e) z e) := by
    rw [hdir (hg.of_le (by decide)) hc e, hdir (hdk e) (hck e) e]
  have hpart {k : ℂ → ℝ} (hk : ContDiff ℝ 2 k) :
      coordinateLaplacian k = fun z =>
        fderiv ℝ (fun w => fderiv ℝ k w 1) z 1 +
          fderiv ℝ (fun w => fderiv ℝ k w Complex.I) z Complex.I := by
    have hx : partialX k = (fun w => fderiv ℝ k w 1) := funext fun z =>
      partialX_eq _ _ (hk.differentiable (by decide) z)
    have hy : partialY k = (fun w => fderiv ℝ k w Complex.I) := funext fun z =>
      partialY_eq _ _ (hk.differentiable (by decide) z)
    funext z
    rw [D12Complex.coordinateLaplacian, hx, hy, partialX_eq, partialY_eq]
    all_goals exact ((hk.fderiv_right (m := 1) (by decide)).clm_apply
      contDiff_const).differentiable (by decide) z
  have hconv : ContDiff ℝ 2 (f ⋆[L, volume] g) := hc.contDiff_convolution_right L hf hg
  rw [hpart hconv, hpart hg]
  change (fun z => fderiv ℝ (fun w => fderiv ℝ (f ⋆[L, volume] g) w 1) z 1) x +
    (fun z => fderiv ℝ (fun w => fderiv ℝ (f ⋆[L, volume] g) w Complex.I) z Complex.I) x = _
  rw [hdiff 1, hdiff Complex.I]
  have hh (e : ℂ) : Integrable (fun y =>
      f y * fderiv ℝ (fun w => fderiv ℝ g w e) (x - y) e) := by
    have hcomp : HasCompactSupport (fun z => fderiv ℝ (fun w => fderiv ℝ g w e) z e) :=
      (hck e).of_isClosed_subset
      (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ e)
    exact hcomp.convolutionExists_right L hf
      (((hdk e).continuous_fderiv (by decide)).clm_apply continuous_const) x
  simp only [MeasureTheory.convolution_def]
  change (∫ y, f y * fderiv ℝ (fun w => fderiv ℝ g w 1) (x - y) 1) +
    (∫ y, f y * fderiv ℝ (fun w => fderiv ℝ g w Complex.I) (x - y) Complex.I) = _
  simp_rw [mul_add]
  exact (integral_add (hh 1) (hh Complex.I)).symm

private theorem smooth_maximum_on_closedBall {a : ℂ} {R M : ℝ} {w : ℂ → ℝ}
    (hw : ContinuousOn w (Metric.closedBall a R)) (hs : ContDiffOn ℝ 2 w (Metric.ball a R))
    (hΔ : ∀ x ∈ Metric.ball a R, 0 ≤ coordinateLaplacian w x)
    (hb : ∀ x ∈ Metric.sphere a R, w x ≤ M) :
    ∀ x ∈ Metric.closedBall a R, w x ≤ M := by
  let e := Complex.orthonormalBasisOneI.repr
  let Ω : P201Specs.Domain 2 := ⟨Metric.ball (e a) R, Metric.isOpen_ball⟩
  have he (s : Set ℂ) : e '' s = e.symm ⁻¹' s := e.toEquiv.image_eq_preimage_symm s
  have hball : e '' Metric.ball a R = (Ω : Set _) := by
    rw [he]
    ext y
    simp [Ω, Metric.mem_ball]
  have hclosed : e.symm ⁻¹' Metric.closedBall a R = Metric.closedBall (e a) R := by
    ext y
    simp [Metric.mem_closedBall]
  let v := w ∘ e.symm
  have hvs : ContDiffOn ℝ 2 v Ω := by
    rw [← hball, he]
    exact hs.comp e.symm.toContinuousLinearEquiv.contDiff.contDiffOn (mapsTo_preimage _ _)
  have hvc : ContinuousOn v (Metric.closedBall (e a) R) := by
    rw [← hclosed]
    exact hw.comp e.symm.continuous.continuousOn (mapsTo_preimage _ _)
  have hvl : ∀ y ∈ Ω, 0 ≤ P201Specs.laplacian v y := by
    intro y hy
    change y ∈ (Ω : Set _) at hy
    rw [← hball] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have ha := (hs x hx).contDiffAt (Metric.isOpen_ball.mem_nhds hx)
    have hex : e x ∈ Metric.ball (e a) R := by simpa [Metric.mem_ball, e.dist_map] using hx
    rw [P201.MeanValues.laplacian_bridge v (e x)
      ((hvs _ hex).contDiffAt (Metric.isOpen_ball.mem_nhds hex))]
    have hi := e.symm.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right w
      uniqueDiffOn_univ (mem_univ (e.symm (e x))) 2
    simp only [preimage_univ, iteratedFDerivWithin_univ] at hi
    change iteratedFDeriv ℝ 2 v (e x) =
      (iteratedFDeriv ℝ 2 w (e.symm (e x))).compContinuousLinearMap
        (fun _ => e.symm.toContinuousLinearEquiv.toContinuousLinearMap) at hi
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis v
        (Complex.orthonormalBasisOneI.map e)]
    have hw' := hΔ x hx
    rw [coordinateLaplacian_eq_laplacian _ _ ha,
      InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis w
        Complex.orthonormalBasisOneI] at hw'
    have hevec (z : ℂ) : (fun j : Fin 2 => e.symm (![e z, e z] j)) = ![z, z] := by
      funext j
      fin_cases j <;> simp
    simpa only [hi, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      OrthonormalBasis.map_apply, LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
      Function.comp_apply, hevec] using hw'
  have hvsub := (P201.SubharmonicMaximum.smooth_subharmonic_criterion
    (by decide : 2 ≤ 2) Ω v hvs).mpr hvl
  have hmax := P201.SubharmonicComparison.boundary_maximum (by decide : 2 ≤ 2) Ω (fun y => (v y : EReal)) M
    Metric.isBounded_ball hvsub
  intro x hx
  by_cases hxb : x ∈ Metric.ball a R
  · have hxe : e x ∈ (Ω : Set _) := hball ▸ (mem_image_of_mem e hxb : e x ∈ e '' Metric.ball a R)
    apply EReal.coe_le_coe_iff.mp
    have h := hmax ?_ (e x) hxe
    · simpa [v] using h
    · intro y hy
      change y ∈ frontier (Metric.ball (e a) R) at hy
      have hclosure := frontier_subset_closure hy
      have hy := Metric.frontier_ball_subset_sphere hy
      have hyc := Metric.sphere_subset_closedBall hy
      have hf : 𝓝[Metric.ball (e a) R] y ≤ 𝓝[Metric.closedBall (e a) R] y :=
        nhdsWithin_mono _ Metric.ball_subset_closedBall
      have : NeBot (𝓝[Metric.ball (e a) R] y) := mem_closure_iff_nhdsWithin_neBot.mp
        hclosure
      change Filter.limsup (fun y => (v y : EReal)) (𝓝[Metric.ball (e a) R] y) ≤ _
      have ht : Tendsto (fun t => (v t : EReal)) (𝓝[Metric.ball (e a) R] y) (𝓝 (v y : EReal)) :=
        continuous_coe_real_ereal.continuousAt.tendsto.comp ((hvc y hyc).mono_left hf)
      rw [ht.limsup_eq]
      apply EReal.coe_le_coe_iff.mpr
      apply hb
      rw [Metric.mem_sphere, ← e.dist_map, e.apply_symm_apply]
      exact Metric.mem_sphere.mp hy
  · exact hb x (Metric.mem_sphere.mpr (le_antisymm hx (le_of_not_gt hxb)))


private theorem positiveLaplacian_mollify {D K : Set ℂ} {v : ℂ → ℝ} {μ : Measure ℂ}
    (hΔ : HasPlanePositiveLaplacianOn D v μ) (hKD : K ⊆ D)
    (hf : LocallyIntegrable (K.indicator v) volume)
    (b : ContDiffBump (0 : ℂ)) {x : ℂ} (hball : Metric.closedBall x b.rOut ⊆ K) :
    0 ≤ coordinateLaplacian ((K.indicator v) ⋆[lsmul ℝ ℝ, volume] b.normed volume) x := by
  let g := b.normed (volume : Measure ℂ)
  let F := fun y : ℂ => x - y
  let ψ := g ∘ F
  have hF : D12Complex.HolomorphicOn univ F :=
    ⟨isOpen_univ, fun y _ => by fun_prop⟩
  have hψ : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) ψ :=
    b.contDiff_normed.comp (contDiff_const.sub contDiff_id)
  have hs : tsupport ψ ⊆ Metric.closedBall x b.rOut := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro y hy
    have hy' : x - y ∈ Function.support g := hy
    rw [b.support_normed_eq] at hy'
    exact Metric.mem_closedBall.mpr (by
      have h := Metric.mem_ball.mp hy'
      rw [dist_zero_right, ← dist_eq_norm] at h
      simpa [dist_comm] using h.le)
  have hc : HasCompactSupport ψ :=
    (isCompact_closedBall x b.rOut).of_isClosed_subset (isClosed_tsupport _) hs
  have he : ∀ y, coordinateLaplacian ψ y = coordinateLaplacian g (x - y) := by
    intro y
    have h := coordinateLaplacian_comp_holomorphic univ univ g F isOpen_univ
      (b.contDiff_normed (n := 2)).contDiffOn hF (mapsTo_univ _ _) y (mem_univ _)
    change coordinateLaplacian ψ y = _
    rw [h]
    simp [F, deriv_const_sub_id]
  rw [convolution_coordinateLaplacian hf (b.contDiff_normed (n := 2)) b.hasCompactSupport_normed]
  change 0 ≤ ∫ y, K.indicator v y * coordinateLaplacian g (x - y)
  simp_rw [← he]
  have hk : (∫ y, K.indicator v y * coordinateLaplacian ψ y) =
      ∫ y in D, v y * coordinateLaplacian ψ y ∂planeArea := by
    have hzero : ∀ y ∉ K, v y * coordinateLaplacian ψ y = 0 := fun y hy =>
      mul_eq_zero.mpr (Or.inr (coordinateLaplacian_eq_zero_off_support
        (fun ht => hy (hball (hs ht)))))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy =>
      hzero y (fun hyK => hy (hKD hyK)))]
    congr 1
    funext y
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy, zero_mul, hzero y hy]
  rw [hk]
  have h := hΔ.2.2 ψ hψ hc (hs.trans (hball.trans hKD))
  have hi : 0 ≤ ∫ y, ψ y ∂μ := integral_nonneg (fun y => b.nonneg_normed (F y))
  rw [← h, div_nonneg_iff] at hi
  exact hi.elim And.left (fun h' => False.elim ((not_le_of_gt (by positivity : 0 < 2 * Real.pi)) h'.2))

private theorem subharmonic_of_positiveLaplacian {D : Set ℂ} {v : ℂ → ℝ} {μ : Measure ℂ}
    (hv : ContinuousOn v D) (hΔ : HasPlanePositiveLaplacianOn D v μ) :
    D12Complex.SubharmonicOn D v := by
  apply D12Complex.SubharmonicDefinition.harmonicComparisonOn_subharmonicOn
  refine ⟨hΔ.1, hv, ?_⟩
  intro a R _hR hRD h hh hhH hb z hz
  apply le_of_forall_pos_le_add
  intro ε hε
  let A := Metric.closedBall a R
  have hA : IsCompact A := isCompact_closedBall a R
  obtain ⟨δ, hδ, hKD⟩ := hA.exists_cthickening_subset_open hΔ.1 hRD
  let K := Metric.cthickening δ A
  have hK : IsCompact K := hA.cthickening
  have hvK := hv.mono hKD
  let f := K.indicator v
  have hfK : ContinuousOn f K :=
    hvK.congr (fun x hx => indicator_of_mem hx _)
  have hf : Integrable f volume :=
    integrable_of_continuousOn_compact_support hK hK.measure_lt_top hfK
      (fun x hx => indicator_of_notMem hx _)
  obtain ⟨η, hη, huη⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hvK) (ε / 2) (by positivity)
  let r := min δ η
  have hr : 0 < r := lt_min hδ hη
  let b : ContDiffBump (0 : ℂ) := ⟨r / 2, r, by positivity, by linarith⟩
  let q := f ⋆[lsmul ℝ ℝ, volume] b.normed volume
  have hq : ContDiff ℝ 2 q :=
    b.hasCompactSupport_normed.contDiff_convolution_right _ hf.locallyIntegrable b.contDiff_normed
  have hAb (x : ℂ) (hx : x ∈ A) : Metric.closedBall x b.rOut ⊆ K := fun y hy =>
    Metric.mem_cthickening_of_dist_le y x δ A hx
      ((Metric.mem_closedBall.mp hy).trans (min_le_left δ η))
  have hqΔ (x : ℂ) (hx : x ∈ A) : 0 ≤ coordinateLaplacian q x :=
    positiveLaplacian_mollify hΔ hKD hf.locallyIntegrable b (hAb x hx)
  have hqv (x : ℂ) (hx : x ∈ A) : dist (q x) (v x) ≤ ε / 2 := by
    have hxK := Metric.self_subset_cthickening (δ := δ) A hx
    have he : q = b.normed volume ⋆[lsmul ℝ ℝ, volume] f :=
      (MeasureTheory.convolution_symm (lsmul ℝ ℝ) (by ext; simp)).symm
    rw [he, show v x = f x from (indicator_of_mem hxK _).symm]
    apply b.dist_normed_convolution_le hf.aestronglyMeasurable
    intro y hy
    have hyK := hAb x hx (Metric.ball_subset_closedBall hy)
    rw [show f y = v y from indicator_of_mem hyK _, show f x = v x from indicator_of_mem hxK _]
    exact (huη y hyK x hxK ((Metric.mem_ball.mp hy).trans_le (min_le_right δ η))).le
  have hqb : ∀ x ∈ Metric.sphere a R, (q - h) x ≤ ε / 2 := by
    intro x hx
    have hd := hqv x (Metric.sphere_subset_closedBall hx)
    rw [Real.dist_eq, abs_le] at hd
    have hb' := hb x hx
    change q x - h x ≤ ε / 2
    linarith [hd.2]
  have hnonneg : ∀ x ∈ Metric.ball a R, 0 ≤ coordinateLaplacian (q - h) x := by
    intro x hx
    have hhat := (hhH.2.1 x hx).contDiffAt (Metric.isOpen_ball.mem_nhds hx)
    have hqsub : ContDiffAt ℝ 2 (q - h) x := hq.contDiffAt.sub hhat
    rw [coordinateLaplacian_eq_laplacian _ _ hqsub,
      hq.contDiffAt.laplacian_sub hhat, ← coordinateLaplacian_eq_laplacian _ _ hq.contDiffAt,
      ← coordinateLaplacian_eq_laplacian _ _ hhat, hhH.2.2 x hx, sub_zero]
    exact hqΔ x (Metric.ball_subset_closedBall hx)
  have hle := smooth_maximum_on_closedBall (hq.continuous.continuousOn.sub hh)
    (hq.contDiffOn.sub hhH.2.1) hnonneg hqb z hz
  have hdist := hqv z hz
  rw [Real.dist_eq, abs_le] at hdist
  change q z - h z ≤ ε / 2 at hle
  linarith [hdist.1]

theorem pullback_positiveLaplacian : pullback_positiveLaplacian_type := by
  intro U u ν φ huc hu hφ hmap hd
  obtain ⟨μ, hμ⟩ := countingPullback φ hφ hd ν
  have hΔ := pullback_hasPlanePositiveLaplacian huc hu hφ hmap hd hμ
  have hf := (Germs.holomorphic_iff (M := .plane) (N := .sphere) unitDisk φ).mp hφ
  have hφc : ContinuousOn φ unitDisk := fun z hz => (hf.2 z hz).1.continuousWithinAt
  exact ⟨μ, hμ, hΔ, subharmonic_of_positiveLaplacian (huc.comp hφc hmap) hΔ⟩

end YeChenII
