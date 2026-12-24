import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Deform
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.QcIntegration
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Field
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Mobius
import Batteries.Tactic.OpenPrivate
import Mathlib.Geometry.Manifold.PartitionOfUnity
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch05.UnivalentHolomorphicInverse

open Set Filter MeasureTheory Function
open scoped Topology ContDiff Matrix
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII

open Germs
open DeformSpec QcIntegrationSpec QcSpec QcweakSpec TransitionSpec
open DiskSpec (S sphereFinite sphereInfty sphericalArea planeArea)
open CoefficientSpec (SphereCoefficient sphereBeltramiPull sphereCoefficientIn
  beltramiPullValue planeBeltramiPull planeSphereBeltramiPull)
open GermSpec (Model Holomorphic degree criticalPoints ComponentwiseNonconstant)
open private holomorphic_homeomorph_eq_id from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.QcIntegration
open private sphere_chart_quasiMeasurePreserving sphereCoefficientIn_eq
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.QcPass
open private smooth_hasW12Derivatives from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Smooth
open private chart_domain_open from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Smooth
open private holomorphic_id holomorphic_restrict coordinate_holomorphic homeChart
  homeChart_equiv from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem coefficient_in_chart_congr {U : Set S} (hU : IsOpen U)
    {β β' : S → ℂ} (he : β =ᵐ[sphericalArea.restrict U] β')
    (c : SphereCoordinate) {V : Set ℂ} (hV : IsOpen V)
    (hVU : V ⊆ sourceCoordinateDomain U c) :
    sphereCoefficientIn c β =ᵐ[planeArea.restrict V] sphereCoefficientIn c β' := by
  have h := (sphere_chart_quasiMeasurePreserving c).ae
    ((ae_restrict_iff' hU.measurableSet).1 he)
  filter_upwards [h.filter_mono (ae_restrict_le (μ := planeArea) (s := V)),
      ae_restrict_mem hV.measurableSet (μ := planeArea)] with z hz hzV
  change CoefficientSpec.sphereCoefficientIn c β z = CoefficientSpec.sphereCoefficientIn c β' z
  rw [sphereCoefficientIn_eq, sphereCoefficientIn_eq, hz (hVU hzV).2]

private theorem weak_eq_congr_coefficient {U : Set ℂ} {β β' u : ℂ → ℂ}
    (h : PlaneWeakBeltrami U β u) (he : β =ᵐ[planeArea.restrict U] β') :
    PlaneWeakBeltrami U β' u := by
  obtain ⟨x, y, hd, hEq⟩ := h
  exact ⟨x, y, hd, by filter_upwards [he, hEq] with z hz hez; rwa [← hz]⟩

private theorem identity_zero_weak :
    SphereWeakBeltrami univ (restrictCoefficient (0 : SphereCoefficient univ) univ)
      (id : S → S) := by
  refine ⟨isOpen_univ, continuous_id.continuousOn, fun c d => ?_⟩
  let U := sphereMapCoordinateDomain univ id c d
  let g := sphereMapIn id c d
  have hU : IsOpen U := chart_domain_open continuous_id c d
  have hg (z : ℂ) (hz : z ∈ U) : DifferentiableAt ℂ g z := by
    have hx := (sphereCoordinate c).map_target hz.1.1
    have hy := hz.2
    have h := ((holomorphic_iff (M := .sphere) (N := .sphere) univ id).mp
      (holomorphic_id (M := .sphere))).2 _ (mem_univ _) |>.2 c d hx hy
    have h' : DifferentiableAt ℂ g ((sphereCoordinate c) ((sphereCoordinate c).symm z)) := h.differentiableAt
    rwa [(sphereCoordinate c).right_inv hz.1.1] at h'
  have hdiff : DifferentiableOn ℂ g U := fun z hz => (hg z hz).differentiableWithinAt
  have hreg : ContDiffOn ℝ ∞ g U := (hdiff.contDiffOn hU).restrict_scalars ℝ
  have hβ : (⇑(restrictCoefficient (0 : SphereCoefficient univ) univ) : S → ℂ) =ᵐ[sphericalArea.restrict univ] (fun _ => 0) :=
    (AEEqFun.coeFn_mk _ _).trans AEEqFun.coeFn_zero
  refine ⟨planePartial 1 g, planePartial Complex.I g, smooth_hasW12Derivatives hU hreg, ?_⟩
  filter_upwards [coefficient_in_chart_congr isOpen_univ hβ c hU inter_subset_left,
    ae_restrict_mem hU.measurableSet (μ := planeArea)] with z hzβ hz
  have hz' := (hg z hz).hasDerivAt
  have hD := hz'.hasFDerivAt.restrictScalars ℝ
  have hzβ' : CoefficientSpec.sphereCoefficientIn c (restrictCoefficient (0 : SphereCoefficient univ) univ) z =
      CoefficientSpec.sphereCoefficientIn c (fun _ => 0) z := hzβ
  rw [hzβ']
  cases c <;>
    simp [CoefficientSpec.sphereCoefficientIn, CoefficientSpec.beltramiPullValue, QcSpec.planePartial, hD.fderiv,
      QcSpec.wirtingerBar, mul_comm] <;> rw [← mul_assoc, Complex.I_mul_I] <;> ring

theorem normalized_zero_beltrami : normalized_zero_beltrami_type := by
  intro p H hH
  have hβ : ∀ᵐ x ∂sphericalArea, ‖(0 : SphereCoefficient univ) x‖ ≤ (0 : ℝ) := by
    simpa only [Measure.restrict_univ] using
      (AEEqFun.coeFn_zero (α := S) (β := ℂ) (μ := sphericalArea.restrict univ)).mono
        (fun x hx => by simp [hx])
  have hh := normalized_beltrami_sphere_transition 0 p p 0 H (by norm_num)
    hβ hH univ id identity_zero_weak
  rw [image_univ, H.surjective.range_eq, id_comp] at hh
  have hi := holomorphic_homeomorph_eq_id H.symm hh p hH.1.1 (fun i => by
    exact H.symm_apply_eq.mpr (hH.1.2.2 i).symm)
  funext x
  simpa using (congrFun hi (H x)).symm

open private chart_open chart_continuous chart_inverse_continuous chart_inverse_open_preimage
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

/-- The local power form counts fibers in every sufficiently small open
neighborhood of the marked point. -/
private theorem local_fiber_count {f : S → S}
    (hf : Holomorphic (M := .sphere) (N := .sphere) univ f)
    (hn : ComponentwiseNonconstant univ f) (x : S) :
    ∃ W : Set S, IsOpen W ∧ x ∈ W ∧ ∀ O : Set S, IsOpen O → x ∈ O → O ⊆ W →
      ∀ᶠ y in 𝓝[≠] (f x), {p ∈ O | f p = y}.ncard =
        degree (M := .sphere) (N := .sphere) f x := by
  let c := GermSpec.chosenChart .sphere x
  let d := GermSpec.chosenChart .sphere (f x)
  let C := GermSpec.chart c
  let D := GermSpec.chart d
  have hx : x ∈ C.source := chart_valid .sphere x
  have hy : f x ∈ D.source := chart_valid .sphere (f x)
  obtain ⟨r, B, φ, ψ, hr, he, hxB, hB, hp, hφ, hpow, _, hcount, _⟩ :=
    power_normal_form c d hf hn (mem_univ x) hx hy
  let W := C.source ∩ C ⁻¹' B
  have hW : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    exact fun z hz => inter_mem ((chart_open c).mem_nhds hz.1)
      (chart_continuous c hz.1 (hp.1.1.mem_nhds hz.2))
  refine ⟨W, hW, ⟨hx, hxB⟩, ?_⟩
  intro O hO hxO hOW
  have hpre : ∀ᶠ w in 𝓝 (0 : ℂ), C.symm (ψ w) ∈ O := by
    have hψ : ContinuousAt ψ 0 :=
      (hp.2.1.2 _ (Metric.mem_ball_self hr)).continuousAt
    have hval : ψ 0 = C x := hφ ▸ hp.2.2.2.2.1 hxB
    have hC : ContinuousAt C.symm (ψ 0) := by
      rw [hval]
      exact chart_inverse_continuous c (C.map_source hx)
    have hmem : C.symm (ψ 0) ∈ O := by rwa [hval, C.left_inv hx]
    exact (hC.comp hψ) (hO.mem_nhds hmem)
  obtain ⟨δ, hδ, hδO⟩ := Metric.mem_nhds_iff.mp hpre
  let e := degree (M := .sphere) (N := .sphere) f x
  have hnear : ∀ᶠ y in 𝓝 (f x),
      y ∈ D.source ∧ D y ∈ Metric.ball (D (f x)) (min r δ ^ e) :=
    (show ∀ᶠ y in 𝓝 (f x), y ∈ D.source from (chart_open (M := .sphere) d).mem_nhds hy).and
      (chart_continuous d hy (Metric.ball_mem_nhds _ (pow_pos (lt_min hr hδ) _)))
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with y hy' hyne
  have hw : D y ∈ Metric.ball (D (f x)) (r ^ e) :=
    Metric.ball_subset_ball (pow_le_pow_left₀ (by positivity) (min_le_left _ _) _) hy'.2
  have hneq : D y ≠ D (f x) := fun h => hyne (D.injOn hy'.1 hy h)
  have himage : C '' {p ∈ O | f p = y} =
      {z ∈ B | GermSpec.coordinateMap c d f z = D y} := by
    ext z
    constructor
    · rintro ⟨p, ⟨hpO, hpy⟩, rfl⟩
      exact ⟨(hOW hpO).2, by
        change D (f (C.symm (C p))) = D y
        rw [C.left_inv (hOW hpO).1, hpy]⟩
    · rintro ⟨hzB, hzy⟩
      have hzT := (hB hzB).1
      have hφsmall : φ z ∈ Metric.ball 0 δ := by
        have hh : ‖φ z‖ ^ e < min r δ ^ e := by
          rw [← norm_pow, ← hpow z hzB, hzy]
          exact by simpa only [dist_eq_norm] using Metric.mem_ball.mp hy'.2
        have hlt : ‖φ z‖ < min r δ := by
          by_contra! hnle
          exact hh.not_ge (pow_le_pow_left₀ (by positivity) hnle _)
        exact Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hlt.trans_le (min_le_right r δ))
      have hzO : C.symm z ∈ O := by
        have hh := hδO hφsmall
        change C.symm (ψ (φ z)) ∈ O at hh
        rwa [hp.2.2.2.2.1 hzB] at hh
      refine ⟨C.symm z, ⟨hzO, D.injOn (hB hzB).2.2 hy'.1 hzy⟩, C.right_inv hzT⟩
  rw [← (C.injOn.mono (fun p hp => (hOW hp.1).1)).ncard_image, himage]
  exact (hcount _ hw hneq).2

private theorem local_degree_conjugacy {f g : S → S} (H : S ≃ₜ S)
    (hf : Holomorphic (M := .sphere) (N := .sphere) univ f)
    (hg : Holomorphic (M := .sphere) (N := .sphere) univ g)
    (hnf : ComponentwiseNonconstant univ f) (hng : ComponentwiseNonconstant univ g)
    (hfg : g = H ∘ f ∘ H.symm) (x : S) :
    degree (M := .sphere) (N := .sphere) g (H x) =
      degree (M := .sphere) (N := .sphere) f x := by
  obtain ⟨W, hW, hxW, hcount⟩ := local_fiber_count hf hnf x
  obtain ⟨V, hV, hxV, hcount'⟩ := local_fiber_count hg hng (H x)
  let O := W ∩ H ⁻¹' V
  have hO : IsOpen O := hW.inter (hV.preimage H.continuous)
  have hxO : x ∈ O := ⟨hxW, hxV⟩
  have htgt : g (H x) = H (f x) := by simp [hfg]
  have ht : Tendsto H (𝓝[≠] (f x)) (𝓝[≠] (g (H x))) := by
    rw [htgt]
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (H.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    exact Filter.Eventually.mono self_mem_nhdsWithin fun y hy h => hy (H.injective h)
  obtain ⟨y, h₁, h₂⟩ := ((hcount O hO hxO inter_subset_left).and
    (ht.eventually (hcount' (H '' O) (H.isOpenMap _ hO) (mem_image_of_mem _ hxO)
      (image_subset_iff.mpr inter_subset_right)))).exists
  have hset : H '' {p ∈ O | f p = y} = {p ∈ H '' O | g p = H y} := by
    ext p
    constructor
    · rintro ⟨z, ⟨hz, hfz⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hz, by simp [hfg, hfz]⟩
    · rintro ⟨⟨z, hz, rfl⟩, he⟩
      exact ⟨z, ⟨hz, H.injective (by simpa [hfg] using he)⟩, rfl⟩
  rw [← h₂, ← h₁, ← hset, ncard_image_of_injective _ H.injective]


open private ae_sphericalArea_of_ae_finite from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Weak

private theorem sphere_translation (a : ℂ) :
    ∃ T : S → S, DiskSpec.SphereUnivalentOn univ T ∧ Function.Bijective T ∧
      T sphereInfty = sphereInfty ∧ ∀ z, T (sphereFinite z) = sphereFinite (z + a) := by
  let M : D12Complex.Mobius.Coefficients := !![1, a; 0, 1]
  let T := D12Complex.Mobius.mobiusMap M
  have hM : D12Complex.Mobius.Regular M := by
    simp [D12Complex.Mobius.Regular, Matrix.det_fin_two, M]
  have h := D12Complex.Mobius.mobiusMap_inverse M hM
  refine ⟨T, ⟨D12Complex.Mobius.mobiusMap_holomorphic M hM, h.1.injective.injOn⟩,
    ⟨h.1.injective, h.2.surjective⟩, ?_, ?_⟩
  · exact (D12Complex.Mobius.mobiusMap_infty M).2 (by simp [M])
  · intro z
    simpa [M] using D12Complex.Mobius.mobiusMap_finite M z (by simp [M])

private theorem translation_invariant {T : S → S} {a : ℂ} {β : SphereCoefficient univ}
    (hT : ∀ z, T (sphereFinite z) = sphereFinite (z + a))
    (hper : ∀ᵐ z ∂planeArea, β (sphereFinite (z + a)) = β (sphereFinite z)) :
    sphereBeltramiPull T β =ᵐ[sphericalArea.restrict univ] β := by
  classical
  suffices h : sphereBeltramiPull T β =ᵐ[sphericalArea] β by
    simpa only [Measure.restrict_univ] using h
  apply ae_sphericalArea_of_ae_finite
  have hder : deriv (DiskSpec.finiteChart ∘ (T ∘ sphereFinite)) =
      (fun _ => (1 : ℂ)) := by
    have he : DiskSpec.finiteChart ∘ (T ∘ sphereFinite) = fun z => z + a := by
      funext z
      change DiskSpec.finiteChart (T (sphereFinite z)) = _
      rw [hT]
      rfl
    rw [he]
    funext z
    exact ((hasDerivAt_id z).add_const a).deriv
  filter_upwards [hper] with z hz
  change β (T (sphereFinite z)) *
    CoefficientSpec.planeSphereBeltramiFactor (T ∘ sphereFinite) z = β (sphereFinite z)
  rw [CoefficientSpec.planeSphereBeltramiFactor]
  change β (T (sphereFinite z)) * (if T (sphereFinite z) = sphereInfty then 0 else
    CoefficientSpec.beltramiPullValue (deriv (DiskSpec.finiteChart ∘ (T ∘ sphereFinite)) z) 1) = _
  have hn : sphereFinite (z + a) ≠ sphereInfty := OnePoint.coe_ne_infty _
  rw [hT, ite_eq_right hn, hder]
  simpa [CoefficientSpec.beltramiPullValue] using hz

open private weakPartial_unique weakPartial_congr_right locallyL2_congr w12_mono
  weakBeltrami_congr_left from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.QcPass
open private locallyIntegrable_of_l2 pair_restrict compact_memLp from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Qcweak

private theorem weak_eq_mono {U V : Set ℂ} {β u : ℂ → ℂ}
    (h : PlaneWeakBeltrami U β u) (hV : IsOpen V) (hVU : V ⊆ U) :
    PlaneWeakBeltrami V β u := by
  obtain ⟨x, y, hd, he⟩ := h
  exact ⟨x, y, w12_mono hd hV hVU,
    he.filter_mono (ae_mono (Measure.restrict_mono hVU le_rfl))⟩

private theorem locallyL2_union {U V : Set ℂ} {u : ℂ → ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hu : PlaneLocallyL2 U u)
    (hv : PlaneLocallyL2 V u) : PlaneLocallyL2 (U ∪ V) u := by
  intro K hK hsub
  obtain ⟨K₁, K₂, hc₁, hc₂, hs₁, hs₂, rfl⟩ :=
    hK.binary_compact_cover hU hV hsub
  exact (memLp_add_measure.2 ⟨hu _ hc₁ hs₁, hv _ hc₂ hs₂⟩).mono_measure
    (Measure.restrict_union_le _ _)

private theorem split_test {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (φ : PlaneTest ⊤ ℂ) (hφ : tsupport (φ : ℂ → ℂ) ⊆ U ∪ V) :
    ∃ φ₁ φ₂ : PlaneTest ⊤ ℂ, tsupport (φ₁ : ℂ → ℂ) ⊆ U ∧
      tsupport (φ₂ : ℂ → ℂ) ⊆ V ∧
      (φ : ℂ → ℂ) = (φ₁ : ℂ → ℂ) + (φ₂ : ℂ → ℂ) := by
  let K := tsupport (φ : ℂ → ℂ)
  have hc : IsClosed (K \ V) := isClosed_closure.sdiff hV
  have hsub : K \ V ⊆ U := fun _ hx => (hφ hx.1).resolve_right hx.2
  obtain ⟨O, hO, hKO, hOU⟩ := normal_exists_closure_subset hc hU hsub
  obtain ⟨W, hW, hKW, hWO⟩ := normal_exists_closure_subset hc hO hKO
  obtain ⟨χ, hχ, _, hsχ, heχ⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) hO isClosed_closure hWO
  let f : ℂ → ℂ := fun z => (χ z : ℂ) * φ z
  let g : ℂ → ℂ := fun z => (1 - (χ z : ℂ)) * φ z
  have hs : support f ⊆ O := fun z hz => by
    rw [← hsχ]
    exact mem_support.2 fun h => (mem_support.1 hz) (by simp [f, h])
  have hs₁ : tsupport f ⊆ U := (closure_mono hs).trans hOU
  have hfK : tsupport f ⊆ K := closure_mono (fun z hz => mem_support.2 fun h =>
    (mem_support.1 hz) (by simp [f, h]))
  have hgK : tsupport g ⊆ K := closure_mono (fun z hz => mem_support.2 fun h =>
    (mem_support.1 hz) (by simp [g, h]))
  have hgW : tsupport g ⊆ Wᶜ := by
    apply closure_minimal _ hW.isClosed_compl
    intro z hz hzw
    have he := (heχ z).1 (subset_closure hzw)
    exact (mem_support.1 hz) (by simp [g, he])
  have hs₂ : tsupport g ⊆ V := by
    intro z hz
    by_contra hn
    exact hgW hz (hKW ⟨hgK hz, hn⟩)
  have hcχ : ContDiff ℝ ∞ (fun z => (χ z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hχ
  let φ₁ : PlaneTest ⊤ ℂ :=
    ⟨f, hcχ.mul φ.contDiff, φ.hasCompactSupport.of_isClosed_subset isClosed_closure hfK,
      subset_univ _⟩
  let φ₂ : PlaneTest ⊤ ℂ :=
    ⟨g, (contDiff_const.sub hcχ).mul φ.contDiff,
      φ.hasCompactSupport.of_isClosed_subset isClosed_closure hgK, subset_univ _⟩
  refine ⟨φ₁, φ₂, hs₁, hs₂, ?_⟩
  funext z
  change φ z = f z + g z
  simp only [f, g]
  ring

private theorem glue_weak_partial {U V : Set ℂ} {e : ℂ} {u d : ℂ → ℂ}
    (hu : HasWeakPartial U e u d) (hv : HasWeakPartial V e u d)
    (hu₂ : PlaneLocallyL2 (U ∪ V) u) (hd₂ : PlaneLocallyL2 (U ∪ V) d) :
    HasWeakPartial (U ∪ V) e u d := by
  have hUV := hu.1.union hv.1
  refine ⟨hUV, locallyIntegrable_of_l2 hUV hu₂, locallyIntegrable_of_l2 hUV hd₂, ?_⟩
  intro φ hφ
  obtain ⟨φ₁, φ₂, h₁, h₂, he⟩ := split_test hu.1 hv.1 φ hφ
  have htest {O : Set ℂ} (ho : O ⊆ U ∪ V) (hh : HasWeakPartial O e u d)
      (ψ : PlaneTest ⊤ ℂ) (hψ : tsupport (ψ : ℂ → ℂ) ⊆ O) :
      QcSpec.planeTestPairing (U ∪ V) d ψ = -QcSpec.planeTestPairing (U ∪ V) u (QcSpec.planePartial e ψ) := by
    have hs := (subset_tsupport (planePartial e ψ)).trans
      (tsupport_fderiv_apply_subset ℝ e)
    rw [pair_restrict (subset_tsupport _) (hψ.trans ho), pair_restrict hs (hψ.trans ho)]
    have ht := hh.2.2.2 ψ hψ
    rw [pair_restrict (subset_tsupport _) hψ, pair_restrict hs hψ] at ht
    exact ht
  have hi {a b : ℂ → ℂ} (ha : PlaneLocallyL2 (U ∪ V) a) (hb : Continuous b)
      (hk : HasCompactSupport b) (hbU : tsupport b ⊆ U ∪ V) :
      Integrable (fun z => a z * b z) (planeArea.restrict (U ∪ V)) := by
    have hK := (ha _ hk hbU).integrable_mul (compact_memLp hk hb.continuousOn 2)
    have hmono : support (fun z => a z * b z) ⊆ tsupport b :=
      fun z hz => subset_tsupport _ (mem_support.2 fun hz0 => (mem_support.1 hz) (by simp [hz0]))
    exact ((integrableOn_iff_integrable_of_support_subset hmono).1 hK).mono_measure
      (Measure.restrict_le_self)
  have hder (ψ : PlaneTest ⊤ ℂ) : Continuous (planePartial e ψ) :=
    (ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hds (ψ : PlaneTest ⊤ ℂ) : tsupport (planePartial e ψ) ⊆ tsupport (ψ : ℂ → ℂ) :=
    tsupport_fderiv_apply_subset ℝ e
  have hpart : QcSpec.planePartial e φ = QcSpec.planePartial e φ₁ + QcSpec.planePartial e φ₂ := by
    unfold QcSpec.planePartial
    rw [he]
    funext z
    rw [fderiv_add (φ₁.contDiff.differentiable (by simp)).differentiableAt
      (φ₂.contDiff.differentiable (by simp)).differentiableAt, add_apply]
    all_goals simp
  unfold QcSpec.planeTestPairing at htest ⊢
  rw [hpart, he]
  simp only [Pi.add_apply, mul_add]
  rw [integral_add (hi hd₂ φ₁.continuous φ₁.hasCompactSupport (h₁.trans subset_union_left))
      (hi hd₂ φ₂.continuous φ₂.hasCompactSupport (h₂.trans subset_union_right)),
    integral_add (hi hu₂ (hder φ₁) (φ₁.hasCompactSupport.of_isClosed_subset isClosed_closure (hds φ₁))
      ((hds φ₁).trans (h₁.trans subset_union_left)))
      (hi hu₂ (hder φ₂) (φ₂.hasCompactSupport.of_isClosed_subset isClosed_closure (hds φ₂))
      ((hds φ₂).trans (h₂.trans subset_union_right))),
    htest subset_union_left hu φ₁ h₁, htest subset_union_right hv φ₂ h₂, neg_add]

private theorem weak_eq_union {U V : Set ℂ} {u β : ℂ → ℂ}
    (hu : PlaneWeakBeltrami U β u) (hv : PlaneWeakBeltrami V β u) :
    PlaneWeakBeltrami (U ∪ V) β u := by
  classical
  obtain ⟨xu, yu, hu, heu⟩ := hu
  obtain ⟨xv, yv, hv, hev⟩ := hv
  have hU := hu.2.2.2.1.1
  have hV := hv.2.2.2.1.1
  let x := U.piecewise xu xv
  let y := U.piecewise yu yv
  have hglue {e : ℂ} {du dv : ℂ → ℂ}
      (hdu : HasWeakPartial U e u du) (hdv : HasWeakPartial V e u dv) :
      U.piecewise du dv =ᵐ[planeArea.restrict U] du ∧
      U.piecewise du dv =ᵐ[planeArea.restrict V] dv := by
    have h := weakPartial_unique
      (WeakTest.weakPartial_mono hdu (hU.inter hV) inter_subset_left)
      (WeakTest.weakPartial_mono hdv (hU.inter hV) inter_subset_right)
    refine ⟨(ae_restrict_mem hU.measurableSet).mono (fun z hz => piecewise_eq_of_mem _ _ _ hz), ?_⟩
    have h' : ∀ᵐ z ∂planeArea, z ∈ U ∩ V → du z = dv z :=
      (ae_restrict_iff' (hU.inter hV).measurableSet).1 h
    filter_upwards [Filter.Eventually.filter_mono (ae_restrict_le (μ := planeArea) (s := V)) h', ae_restrict_mem hV.measurableSet] with z hz hzV
    by_cases hzU : z ∈ U
    · rw [piecewise_eq_of_mem _ _ _ hzU, hz ⟨hzU, hzV⟩]
    · exact piecewise_eq_of_notMem _ _ _ hzU
  have hx := hglue hu.2.2.2.1 hv.2.2.2.1
  have hy := hglue hu.2.2.2.2 hv.2.2.2.2
  have hu₂ := locallyL2_union hU hV hu.1 hv.1
  have hx₂ := locallyL2_union hU hV (locallyL2_congr hu.2.1 hx.1.symm)
    (locallyL2_congr hv.2.1 hx.2.symm)
  have hy₂ := locallyL2_union hU hV (locallyL2_congr hu.2.2.1 hy.1.symm)
    (locallyL2_congr hv.2.2.1 hy.2.symm)
  refine ⟨x, y, ⟨hu₂, hx₂, hy₂,
    glue_weak_partial (weakPartial_congr_right hu.2.2.2.1 hx.1.symm)
      (weakPartial_congr_right hv.2.2.2.1 hx.2.symm) hu₂ hx₂,
    glue_weak_partial (weakPartial_congr_right hu.2.2.2.2 hy.1.symm)
      (weakPartial_congr_right hv.2.2.2.2 hy.2.symm) hu₂ hy₂⟩, ?_⟩
  exact (ae_restrict_union_iff _ _ _).2 ⟨by
    filter_upwards [heu, hx.1, hy.1] with z he hzx hzy
    dsimp only [x, y]
    rwa [hzx, hzy], by
    filter_upwards [hev, hx.2, hy.2] with z he hzx hzy
    dsimp only [x, y]
    rwa [hzx, hzy]⟩


open private holomorphic_of_charts from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open CoefficientLawsSpec (coefficientPull)

private theorem inverse_coordinate_target (c : SphereCoordinate) :
    (sphereCoordinate c).target = univ := by cases c <;> rfl

private theorem inverse_coordinate_holomorphic (c : SphereCoordinate) :
    Holomorphic (M := .plane) (N := .sphere) univ (sphereCoordinate c).symm := by
  apply holomorphic_of_charts isOpen_univ
  intro z _
  have hz : z ∈ (sphereCoordinate c).target := by rw [inverse_coordinate_target]; trivial
  refine ⟨chart_inverse_continuous (M := .sphere) c hz, (), c, mem_univ _, (sphereCoordinate c).map_target hz, ?_⟩
  refine ⟨univ, mem_univ _, isOpen_univ, fun w _ => ?_⟩
  have h : GermSpec.coordinateMap (M := .plane) (N := .sphere) () c
      (sphereCoordinate c).symm = id := by
    funext p
    exact (sphereCoordinate c).right_inv (by rw [inverse_coordinate_target]; trivial)
  rw [h]
  exact differentiableAt_id

private theorem inverse_coordinate_inj (c : SphereCoordinate) :
    Function.Injective (sphereCoordinate c).symm := by
  intro z w h
  apply (sphereCoordinate c).symm.injOn ?_ ?_ h <;>
    change _ ∈ (sphereCoordinate c).target <;> rw [inverse_coordinate_target] <;> trivial

private theorem pull_inverse_coordinate (c : SphereCoordinate) (β : S → ℂ) :
    CoefficientSpec.planeSphereBeltramiPull (sphereCoordinate c).symm β =
      CoefficientSpec.sphereCoefficientIn c β := by
  funext z
  cases c with
  | finite =>
    change β (sphereFinite z) * CoefficientSpec.planeSphereBeltramiFactor sphereFinite z = β (sphereFinite z)
    unfold CoefficientSpec.planeSphereBeltramiFactor
    have hn : sphereFinite z ≠ sphereInfty := OnePoint.coe_ne_infty _
    rw [ite_eq_right hn]
    have he : DiskSpec.finiteChart ∘ sphereFinite = id := rfl
    rw [he, deriv_id]
    simp [CoefficientSpec.beltramiPullValue]
  | reciprocal =>
    change β (D12Complex.infinityParametrization z) *
      CoefficientSpec.planeSphereBeltramiFactor D12Complex.infinityParametrization z =
      CoefficientSpec.beltramiPullValue (-(z ^ 2)⁻¹) (β (sphereFinite z⁻¹))
    by_cases hz : z = 0
    · subst z
      simp [CoefficientSpec.planeSphereBeltramiFactor, CoefficientSpec.beltramiPullValue,
        D12Complex.infinityParametrization]
    · have hne : D12Complex.infinityParametrization z ≠ sphereInfty := by
        rw [D12Complex.infinityParametrization_ne_zero _ hz]
        exact OnePoint.coe_ne_infty _
      have hcomp : DiskSpec.finiteChart ∘ D12Complex.infinityParametrization =
          (fun w : ℂ => w⁻¹) := by
        funext w
        by_cases hw : w = 0
        · subst w
          change DiskSpec.finiteChart (D12Complex.infinityParametrization 0) = _
          simp [D12Complex.infinityParametrization]
          rfl
        · change DiskSpec.finiteChart (D12Complex.infinityParametrization w) = w⁻¹
          rw [D12Complex.infinityParametrization_ne_zero _ hw]
          rfl
      rw [CoefficientSpec.planeSphereBeltramiFactor, ite_eq_right hne, hcomp, deriv_inv,
        D12Complex.infinityParametrization_ne_zero _ hz]
      simp [CoefficientSpec.beltramiPullValue]

private theorem nonconstant_plane_source_of_inj {N : Model} {U : Set ℂ}
    {f : ℂ → N.Point} (hU : IsOpen U) (hi : InjOn f U) :
    ComponentwiseNonconstant U f := by
  intro x hx he
  have ho : IsOpen (connectedComponentIn U x) := hU.connectedComponentIn
  have h₀ := (ho.mem_nhds (mem_connectedComponentIn hx) :
    connectedComponentIn U x ∈ 𝓝 x)
  have h₁ : ∀ᶠ y in 𝓝[≠] x, y ∈ connectedComponentIn U x := nhdsWithin_le_nhds h₀
  obtain ⟨y, hy, hny⟩ := (h₁.and self_mem_nhdsWithin).exists
  exact hny (hi (connectedComponentIn_subset U x hy) hx (he hy))

private theorem conformal_weak_precomp {V W : Set ℂ} {T u β : ℂ → ℂ}
    (hT : Holomorphic (M := .plane) (N := .plane) V T)
    (hi : InjOn T V) (hm : MapsTo T V W) (h : PlaneWeakBeltrami W β u) :
    PlaneWeakBeltrami V (planeBeltramiPull T β) (u ∘ T) := by
  let E := hi.toPartialEquiv T V
  have hn := nonconstant_plane_source_of_inj (N := .plane) hT.1 hi
  have hop : IsOpenMap (V.domRestrict T) := by
    intro A hA
    obtain ⟨B, hB, rfl⟩ := isOpen_induced_iff.mp hA
    have he : (V.domRestrict T) '' (Subtype.val ⁻¹' B) = T '' (V ∩ B) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, ⟨z.property, hz⟩, rfl⟩
      · rintro ⟨z, ⟨hzV, hzB⟩, rfl⟩
        exact ⟨⟨z, hzV⟩, hzB, rfl⟩
    rw [he]
    exact open_image hT hn (hT.1.inter hB) inter_subset_left
  let A := OpenPartialHomeomorph.ofContinuousOpenRestrict E
    (fun z hz => (hT.2 z hz).continuousAt.continuousWithinAt) hop hT.1
  have hnz (z : ℂ) (hz : z ∈ V) : deriv T z ≠ 0 := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hT.1 z hz
    exact D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero _ _
      ⟨⟨z, Metric.mem_ball_self hr⟩, Metric.isOpen_ball, (convex_ball _ _).isPreconnected⟩
      ⟨Metric.isOpen_ball, fun w hw => hT.2 w (hball hw)⟩ (hi.mono hball)
      z (Metric.mem_ball_self hr)
  have hc : ConformalPlaneCoordinate A := by
    refine ⟨fun z hz => (hT.2 z hz).differentiableWithinAt, fun w hw => ?_⟩
    have hz := A.map_target hw
    exact (A.hasDerivAt_symm hw (hnz _ hz) ((hT.2 _ hz).hasDerivAt)).differentiableAt.differentiableWithinAt
  have hA : A.target ⊆ W := image_subset_iff.mpr hm
  exact (Qcweak.conformal_source_equation A hc).mp (weak_eq_mono h A.open_target hA)

private theorem plane_sphere_pull_congr {V : Set ℂ} {Y Z : ℂ → S} {β : S → ℂ}
    (hV : IsOpen V) (h : EqOn Y Z V) :
    EqOn (planeSphereBeltramiPull Y β) (planeSphereBeltramiPull Z β) V := by
  intro z hz
  have he : DiskSpec.finiteChart ∘ Y =ᶠ[𝓝 z] DiskSpec.finiteChart ∘ Z :=
    (show ∀ᶠ w in 𝓝 z, w ∈ V from hV.mem_nhds hz).mono
      fun w hw => congrArg DiskSpec.finiteChart (h hw)
  simp only [CoefficientSpec.planeSphereBeltramiPull, CoefficientSpec.planeSphereBeltramiFactor,
    h hz, he.deriv_eq]
  rw [h hz]


open private in_some_chart from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Transition

theorem beltrami_in_local_coordinate : beltrami_in_local_coordinate_type := by
  intro U V β H Y hH hY hm
  have hYo := (holomorphic_iff (M := .plane) (N := .sphere) V Y).1 hY.1
  have hYc : ContinuousOn Y V := fun z hz => (hYo.2 z hz).1.continuousWithinAt
  have hHY : ContinuousOn (H ∘ Y) V := hH.2.1.comp hYc hm
  refine ⟨hYo.1, hHY, fun d => ?_⟩
  let B := V ∩ (H ∘ Y) ⁻¹' (sphereCoordinate d).source
  have hB : IsOpen B := hHY.isOpen_inter_preimage hYo.1 (chart_open (M := .sphere) d)
  let Vb (b : SphereCoordinate) := B ∩ Y ⁻¹' (sphereCoordinate b).source
  have hb (b : SphereCoordinate) : IsOpen (Vb b) :=
    (hYc.mono inter_subset_left).isOpen_inter_preimage hB (chart_open (M := .sphere) b)
  have hw (b : SphereCoordinate) :
      PlaneWeakBeltrami (Vb b) (planeSphereBeltramiPull Y β)
        (sphereCoordinate d ∘ (H ∘ Y)) := by
    let T := GermSpec.coordinateMap (M := .plane) (N := .sphere) () b Y
    have hT : Holomorphic (M := .plane) (N := .plane) (Vb b) T := by
      apply holomorphic_restrict (M := .plane) (N := .plane)
        (coordinate_holomorphic (M := .plane) (N := .sphere) hY.1 () b) (hb b)
      exact fun z hz => ⟨mem_univ _, hz.1.1, hz.2⟩
    have hi : InjOn T (Vb b) := fun z hz w hw h =>
      hY.2 hz.1.1 hw.1.1 ((sphereCoordinate b).injOn hz.2 hw.2 h)
    have hleft (z : ℂ) (hz : z ∈ Vb b) : (sphereCoordinate b).symm (T z) = Y z :=
      (sphereCoordinate b).left_inv hz.2
    have hmap : MapsTo T (Vb b) (sphereMapCoordinateDomain U H b d) := by
      intro z hz
      refine ⟨⟨(sphereCoordinate b).map_source hz.2, ?_⟩, ?_⟩
      · change (sphereCoordinate b).symm (T z) ∈ U
        rw [hleft z hz]
        exact hm hz.1.1
      · change H ((sphereCoordinate b).symm (T z)) ∈ (sphereCoordinate d).source
        rw [hleft z hz]
        exact hz.1.2
    have hW := conformal_weak_precomp hT hi hmap (hH.2.2 b d)
    have hpull := coefficientPull_comp (M := .plane) (N := .plane) (P := .sphere)
      (g := (sphereCoordinate b).symm) (β : S → ℂ) hT
      (nonconstant_plane_source_of_inj (N := .plane) (hb b) hi)
      (inverse_coordinate_holomorphic b) (mapsTo_univ _ _)
    rw [coefficientPull_coordinates.2.1, coefficientPull_coordinates.1,
      coefficientPull_coordinates.2.1, pull_inverse_coordinate] at hpull
    have hre : planeSphereBeltramiPull (((sphereCoordinate b).symm : ℂ → S) ∘ T) β
        =ᵐ[planeArea.restrict (Vb b)] planeSphereBeltramiPull Y β :=
      (ae_restrict_mem (hb b).measurableSet).mono
        (fun z hz => plane_sphere_pull_congr (hb b) hleft hz)
    refine weakBeltrami_congr_left (weak_eq_congr_coefficient hW (hpull.symm.trans hre)) ?_
    exact (ae_restrict_mem (hb b).measurableSet).mono fun z hz => by
      change sphereCoordinate d (H ((sphereCoordinate b).symm (T z))) = sphereCoordinate d (H (Y z))
      rw [hleft z hz]
  have hcover : Vb .finite ∪ Vb .reciprocal = B := by
    refine subset_antisymm (union_subset inter_subset_left inter_subset_left) ?_
    intro z hz
    obtain ⟨b, hzb⟩ := in_some_chart (Y z)
    cases b
    · exact Or.inl ⟨hz, hzb⟩
    · exact Or.inr ⟨hz, hzb⟩
  simpa only [hcover] using weak_eq_union (hw .finite) (hw .reciprocal)

theorem invariant_beltrami_conjugate_on : invariant_beltrami_conjugate_on_type := by
  intro k p q β H U f hk hβ hH hf hinv
  change DiskSpec.SphereHolomorphicOn (H '' U) ((H ∘ f) ∘ H.symm)
  apply normalized_beltrami_sphere_transition k p q β H hk hβ hH U (H ∘ f)
  have hfo := (holomorphic_iff (M := .sphere) (N := .sphere) U f).1 hf.1
  have hfc : ContinuousOn f U := fun z hz => (hfo.2 z hz).1.continuousWithinAt
  refine ⟨hfo.1, H.continuous.comp_continuousOn hfc, fun c d => ?_⟩
  let V := sourceCoordinateDomain U c
  let Y := f ∘ (sphereCoordinate c).symm
  have hV : IsOpen V := chart_inverse_open_preimage (M := .sphere) c hfo.1
  have hc : Holomorphic (M := .plane) (N := .sphere) V (sphereCoordinate c).symm :=
    holomorphic_restrict (inverse_coordinate_holomorphic c) hV (subset_univ _)
  have hY : DiskSpec.PlaneSphereUnivalentOn V Y := by
    refine ⟨holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere) hc hf.1
      (fun z hz => hz.2), ?_⟩
    exact fun z hz w hw h => inverse_coordinate_inj c (hf.2 hz.2 hw.2 h)
  have hp := beltrami_in_local_coordinate hH.2.2 hY (mapsTo_univ _ _)
  let B := sphereMapCoordinateDomain U (H ∘ f) c d
  have hB : IsOpen B :=
    (hp.2.1.isOpen_inter_preimage hV (chart_open (M := .sphere) d))
  have hpull := coefficientPull_comp (M := .plane) (N := .sphere) (P := .sphere)
    (β : S → ℂ) hc (nonconstant_plane_source_of_inj (N := .sphere) hV
      (inverse_coordinate_inj c).injOn) hf.1 (fun z hz => hz.2)
  rw [coefficientPull_coordinates.2.1, coefficientPull_coordinates.2.1,
    coefficientPull_coordinates.2.2, pull_inverse_coordinate] at hpull
  have hr : (restrictCoefficient β U : S → ℂ) =ᵐ[sphericalArea.restrict U] β :=
    AEEqFun.coeFn_mk _ _
  have he := coefficient_in_chart_congr hfo.1 (hinv.trans hr.symm) c hV Subset.rfl
  exact weak_eq_congr_coefficient (hp.2.2 d)
    ((hpull.trans he).filter_mono (ae_mono (Measure.restrict_mono
      (show B ⊆ V from inter_subset_left) le_rfl)))


private theorem rat_componentwise_nonconstant {d : ℕ} (f : RatdefsSpec.Rat d) :
    ComponentwiseNonconstant univ f.val :=
  fun x _ h => rat_nonconstant f
    ⟨f.val x, funext fun y => h (by simp [connectedComponentIn_univ])⟩

private theorem local_degree_pos {f : S → S}
    (hf : Holomorphic (M := .sphere) (N := .sphere) univ f)
    (hn : ComponentwiseNonconstant univ f) (x : S) :
    0 < degree (M := .sphere) (N := .sphere) f x := by
  obtain ⟨r, W, φ, ψ, hr, he, _⟩ :=
    power_normal_form (GermSpec.chosenChart .sphere x) (GermSpec.chosenChart .sphere (f x))
      hf hn (mem_univ x) (chart_valid .sphere x) (chart_valid .sphere (f x))
  exact he

private theorem degree_le_one_of_local_inj {f : S → S}
    (hf : Holomorphic (M := .sphere) (N := .sphere) univ f)
    (hn : ComponentwiseNonconstant univ f) {V : Set S} (hV : IsOpen V)
    (hi : InjOn f V) {x : S} (hx : x ∈ V) :
    degree (M := .sphere) (N := .sphere) f x ≤ 1 := by
  obtain ⟨W, hW, hxW, h⟩ := local_fiber_count hf hn x
  obtain ⟨y, hcount⟩ := (h (V ∩ W) (hV.inter hW) ⟨hx, hxW⟩ inter_subset_right).exists
  have hs : {z ∈ V ∩ W | f z = y}.Subsingleton := by
    intro z hz w hw
    exact hi hz.1.1 hw.1.1 (hz.2.trans hw.2.symm)
  rw [← hcount]
  exact (ncard_le_one hs.finite).2 hs

private theorem regular_set_open {f : S → S}
    (hf : Holomorphic (M := .sphere) (N := .sphere) univ f)
    (hn : ComponentwiseNonconstant univ f) :
    IsOpen (univ \ criticalPoints (M := .sphere) (N := .sphere) univ f) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hle : degree (M := .sphere) (N := .sphere) f x ≤ 1 :=
    Nat.le_of_not_gt (fun h => hx.2 ⟨mem_univ x, h⟩)
  have he := Nat.le_antisymm hle (local_degree_pos hf hn x)
  obtain ⟨W, V, g, hxW, _, _, hhol, _, _, _, hi, _⟩ :=
    local_inverse hf (mem_univ x) he
  refine mem_of_superset ((holomorphic_iff (M := .sphere) (N := .sphere) W f).1 hhol |>.1.mem_nhds hxW) ?_
  intro y hy
  exact ⟨mem_univ y, fun hc =>
    (Nat.not_lt_of_ge (degree_le_one_of_local_inj hf hn
      ((holomorphic_iff (M := .sphere) (N := .sphere) W f).1 hhol).1 hi.injOn hy)) hc.2⟩

private theorem holomorphic_of_local_sphere {U : Set S} {f : S → S} (hU : IsOpen U)
    (h : ∀ x ∈ U, ∃ W : Set S, x ∈ W ∧ DiskSpec.SphereHolomorphicOn W f) :
    DiskSpec.SphereHolomorphicOn U f := by
  apply (holomorphic_iff (M := .sphere) (N := .sphere) U f).2
  exact ⟨hU, fun x hx => by
    obtain ⟨W, hxW, hw⟩ := h x hx
    exact ((holomorphic_iff (M := .sphere) (N := .sphere) W f).1 hw).2 x hxW⟩

theorem invariant_beltrami_rational_conjugate : invariant_beltrami_rational_conjugate_type := by
  classical
  intro d f k p q β H hk hβ hH hinv
  let C := criticalPoints (M := .sphere) (N := .sphere) univ f.val
  let R := univ \ C
  let F := H ∘ f.val ∘ H.symm
  have hf := rat_holomorphic f
  have hnf := rat_componentwise_nonconstant f
  have hR : IsOpen R := regular_set_open hf hnf
  have hreg : DiskSpec.SphereHolomorphicOn (H '' R) F := by
    apply holomorphic_of_local_sphere (H.isOpenMap _ hR)
    rintro y ⟨x, hx, rfl⟩
    have he : degree (M := .sphere) (N := .sphere) f.val x = 1 :=
      Nat.le_antisymm (Nat.le_of_not_gt fun h => hx.2 ⟨mem_univ x, h⟩)
        (local_degree_pos hf hnf x)
    obtain ⟨W, _, _, hxW, _, _, hW, _, _, _, hinj, _⟩ :=
      local_inverse (M := .sphere) (N := .sphere) hf (mem_univ x) he
    exact ⟨H '' W, mem_image_of_mem _ hxW, invariant_beltrami_conjugate_on
      hk hβ hH ⟨hW, hinj.injOn⟩
      (hinv.filter_mono (ae_mono (Measure.restrict_mono (subset_univ _) le_rfl)))⟩
  have hFc : Continuous F := H.continuous.comp
    (((holomorphic_iff (M := .sphere) (N := .sphere) univ f.val).1 hf).2 |> fun h =>
      continuous_iff_continuousAt.2 (fun x => (h x (mem_univ x)).1) |>.comp H.symm.continuous)
  have hF : DiskSpec.SphereHolomorphicOn univ F := by
    apply holomorphic_of_local_sphere isOpen_univ
    intro y _
    let x := H.symm y
    have he : H x = y := H.apply_symm_apply y
    by_cases hx : x ∈ C
    · obtain ⟨W, hW, hWC⟩ := isDiscrete_iff_forall_mem_exists_isOpen.1
        (discrete_critical (M := .sphere) (N := .sphere) hf hnf).1 x hx
      have hxW : x ∈ W := ((show x ∈ W ∩ C by rw [hWC]; exact mem_singleton x)).1
      have hy : y ∈ H '' W := ⟨x, hxW, he⟩
      refine ⟨H '' W, hy, removable (M := .sphere) (N := .sphere)
        (H.isOpenMap _ hW) hy ?_ hFc.continuousAt⟩
      apply holomorphic_restrict (M := .sphere) (N := .sphere) hreg ((H.isOpenMap _ hW).sdiff isClosed_singleton)
      rintro w ⟨⟨z, hz, rfl⟩, hne⟩
      refine ⟨z, ⟨mem_univ z, fun hzC => hne ?_⟩, rfl⟩
      have hz' : z ∈ W ∩ C := ⟨hz, hzC⟩
      rw [hWC] at hz'
      exact (congrArg H (mem_singleton_iff.mp hz')).trans he
    · exact ⟨H '' R, ⟨x, ⟨mem_univ _, hx⟩, he⟩, hreg⟩
  have hnc : ¬ ∃ c, F = fun _ => c := by
    rintro ⟨c, hc⟩
    apply rat_nonconstant f
    exact ⟨H.symm c, funext fun x => by simpa [F] using congrArg H.symm (congrFun hc (H x))⟩
  obtain ⟨e, g, hg⟩ := (rational_iff F).2 ⟨hF, hnc⟩
  have hdeg (x : S) : DegreeDefsSpec.localDegree g.val (H x) =
      DegreeDefsSpec.localDegree f.val x :=
    local_degree_conjugacy H hf (rat_holomorphic g) hnf (rat_componentwise_nonconstant g) hg x
  let y := f.val (H.symm sphereInfty)
  obtain ⟨A, hA, hsumA⟩ := rat_fiber_total f y
  obtain ⟨B, hB, hsumB⟩ := rat_fiber_total g (H y)
  have hmap : A.map H.toEquiv.toEmbedding = B := by
    ext z
    rw [hB, Finset.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [hg, F] using congrArg H ((hA x).1 hx)
    · intro hz
      refine ⟨H.symm z, (hA _).2 ?_, H.apply_symm_apply z⟩
      exact H.injective (by simpa [hg, F] using hz)
  have he : e = d := by
    rw [← hsumB, ← hsumA, ← hmap, Finset.sum_map]
    exact Finset.sum_congr rfl fun x _ => hdeg x
  subst e
  exact ⟨hreg, g, hg, hdeg⟩

open D12Complex.Mobius in
theorem beltrami_conjugates_period : beltrami_conjugates_period_type := by
  intro k p q β H a hk hβ hH hInf ha hper
  obtain ⟨T, hT, hTb, hTi, hTf⟩ := sphere_translation a
  let G := H ∘ T ∘ H.symm
  have hGh := invariant_beltrami_conjugate_on hk hβ hH hT (translation_invariant hTf hper)
  rw [image_univ, H.surjective.range_eq] at hGh
  have hGb : Function.Bijective G := H.bijective.comp (hTb.comp H.symm.bijective)
  have hGc : ¬ ∃ c, G = fun _ => c := by
    rintro ⟨c, hc⟩
    exact (OnePoint.coe_ne_infty (0 : ℂ)) (hGb.1
      ((congrFun hc (sphereFinite 0)).trans (congrFun hc sphereInfty).symm))
  obtain ⟨e, g, hg⟩ := (rational_iff G).2 ⟨hGh, hGc⟩
  have he := (rat_bijective_iff g).1 (hg.symm ▸ hGb)
  subst e
  obtain ⟨M, hM, hGM⟩ := (degree_one_iff_mobius G).1 ⟨g, hg⟩
  have hi : H.symm sphereInfty = sphereInfty := H.symm_apply_eq.mpr hInf.symm
  have hGi : G sphereInfty = sphereInfty := by simp [G, hi, hTi, hInf]
  obtain ⟨m, b, _, hAf⟩ := (mobiusMap_fixInfinity M hM).1 (hGM ▸ hGi)
  have hfinite (z : ℂ) : G (sphereFinite z) = sphereFinite (m * z + b) := by
    rw [hGM]
    exact hAf z
  have hfree {s : S} (hs : s ≠ sphereInfty) : G s ≠ s := by
    intro hfix
    have ht : T (H.symm s) = H.symm s := H.injective (hfix.trans (H.apply_symm_apply s).symm)
    generalize hw : H.symm s = w at ht
    induction w using OnePoint.rec with
    | infty => exact hs (H.symm_apply_eq.mp hw |>.trans hInf)
    | coe z => exact ha (add_left_cancel (OnePoint.coe_injective (by
        change T (sphereFinite z) = sphereFinite z at ht
        rw [hTf] at ht
        exact ht) |>.trans (add_zero z).symm))
  have hm : m = 1 := by
    by_contra hn
    let z := b / (1 - m)
    have hh : m * z + b = z := by
      dsimp [z]
      field_simp [sub_ne_zero.mpr (Ne.symm hn)]
      ring
    exact hfree (OnePoint.coe_ne_infty z) ((hfinite z).trans (congrArg sphereFinite hh))
  have hb : b ≠ 0 := by
    intro h
    exact hfree (s := sphereFinite 0) (OnePoint.coe_ne_infty (0 : ℂ))
      (by simpa [h] using hfinite 0)
  refine ⟨b, hb, fun z => ?_⟩
  have hn : H (sphereFinite z) ≠ sphereInfty := fun he =>
    OnePoint.coe_ne_infty z (H.injective (he.trans hInf.symm))
  have hchart : sphereFinite (DiskSpec.finiteChart (H (sphereFinite z))) = H (sphereFinite z) :=
    DiskSpec.finiteChart.left_inv hn
  have hh := hfinite (DiskSpec.finiteChart (H (sphereFinite z)))
  rw [hchart, hm, one_mul] at hh
  simpa [G, hTf] using hh

end YeChenII
