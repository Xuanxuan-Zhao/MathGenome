import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClChain
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClSection
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Qcweak
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Weyl
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Maps
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Field
import Batteries.Tactic.OpenPrivate

open MeasureTheory Set Filter TopologicalSpace Function
open D12Complex (SphereCoordinate sphereCoordinate)
open scoped Topology ContDiff

noncomputable section

namespace YeChenII

open ClChainSpec
open QcSpec QcweakSpec CoefficientSpec
open DiskSpec (planeArea)

local instance : IsLocallyFiniteMeasure DiskSpec.planeArea :=
  inferInstanceAs (IsLocallyFiniteMeasure (volume : Measure ℂ))

open private pair_restrict dbar_holomorphic_mul conformal_deriv_ne_zero from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Qcweak
open private coordinate_target coordinate_open coordinate_inverse_continuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClSection

private theorem support_dbar (φ : ℂ → ℂ) : support (planeDbar φ) ⊆ tsupport φ := by
  intro z hz
  by_contra hn
  exact hz (by simp [planeDbar, planePartial, wirtingerBar, fderiv_of_notMem_tsupport ℝ hn])

private theorem weakDbar_mono {U V : Set ℂ} {X ν : ℂ → ℂ}
    (h : HasWeakDbar U X ν) (hV : IsOpen V) (hVU : V ⊆ U) : HasWeakDbar V X ν := by
  refine ⟨hV, h.2.1.mono_set hVU, h.2.2.1.mono_set hVU, ?_⟩
  intro φ hφ
  rw [pair_restrict (subset_tsupport _ |>.trans hφ) (Subset.rfl : V ⊆ V),
    ← pair_restrict (subset_tsupport _ |>.trans hφ) hVU,
    pair_restrict ((support_dbar _).trans hφ) (Subset.rfl : V ⊆ V),
    ← pair_restrict ((support_dbar _).trans hφ) hVU]
  exact h.2.2.2 φ (hφ.trans hVU)

private theorem weakDbar_congr {U : Set ℂ} {X Y μ ν : ℂ → ℂ}
    (h : HasWeakDbar U X μ) (hXY : X =ᵐ[planeArea.restrict U] Y)
    (hμν : μ =ᵐ[planeArea.restrict U] ν) : HasWeakDbar U Y ν := by
  refine ⟨h.1, h.2.1.congr hXY, h.2.2.1.congr hμν, ?_⟩
  intro φ hφ
  unfold planeTestPairing
  rw [← integral_congr_ae (hμν.mono fun z hz => congrArg (· * φ z) hz),
    ← integral_congr_ae (hXY.mono fun z hz => congrArg (· * planeDbar φ z) hz)]
  exact h.2.2.2 φ hφ

private theorem locallyIntegrable_mul {U : Set ℂ} {X a : ℂ → ℂ} (hU : IsOpen U)
    (hX : LocallyIntegrableOn X U planeArea) (ha : ContinuousOn a U) :
    LocallyIntegrableOn (fun z => a z * X z) U planeArea :=
  hX.continuousOn_smul hU.isLocallyClosed ha

private theorem weakDbar_mul {U : Set ℂ} {X ν a : ℂ → ℂ}
    (h : HasWeakDbar U X ν) (ha : AnalyticOnNhd ℂ a U) :
    HasWeakDbar U (fun z => a z * X z) (fun z => a z * ν z) := by
  refine ⟨h.1, locallyIntegrable_mul h.1 h.2.1 ha.continuousOn,
    locallyIntegrable_mul h.1 h.2.2.1 ha.continuousOn, ?_⟩
  intro φ hφ
  let ψ : ℂ → ℂ := U.indicator (fun z => a z * φ z)
  have hs : support ψ ⊆ tsupport (φ : ℂ → ℂ) := by
    intro z hz
    by_contra hn
    exact hz (by simp [ψ, notMem_support.mp (fun h => hn (subset_tsupport _ h))])
  have ht : tsupport ψ ⊆ tsupport (φ : ℂ → ℂ) :=
    closure_minimal hs (isClosed_tsupport _)
  have he (z : ℂ) (hz : z ∈ U) : ψ =ᶠ[𝓝 z] fun w => a w * φ w :=
    (show ∀ᶠ w in 𝓝 z, w ∈ U from h.1.mem_nhds hz).mono fun _ hw => indicator_of_mem hw _
  have hd : ContDiff ℝ ∞ ψ := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U
    · exact (((ha z hz).contDiffAt.restrict_scalars ℝ).mul φ.contDiff.contDiffAt)
        |>.congr_of_eventuallyEq (he z hz)
    · have hn : z ∉ tsupport (φ : ℂ → ℂ) := fun hh => hz (hφ hh)
      have hn' : ∀ᶠ w in 𝓝 z, w ∈ (tsupport (φ : ℂ → ℂ))ᶜ :=
        (isClosed_tsupport (φ : ℂ → ℂ)).isOpen_compl.mem_nhds hn
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (hn'.mono fun w hw => notMem_support.mp (fun hh => hw (hs hh)))
  let test : PlaneTest (⊤ : Opens ℂ) ℂ :=
    ⟨ψ, hd, φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) ht, subset_univ _⟩
  have hh := h.2.2.2 test (ht.trans hφ)
  have hleft : planeTestPairing U (fun z => a z * ν z) φ = planeTestPairing U ν ψ := by
    apply setIntegral_congr_fun h.1.measurableSet
    intro z hz
    simp only [ψ, indicator_of_mem hz]
    ring
  have hright : planeTestPairing U (fun z => a z * X z) (planeDbar φ) =
      planeTestPairing U X (planeDbar ψ) := by
    apply setIntegral_congr_fun h.1.measurableSet
    intro z hz
    have hdψ : planeDbar ψ z = planeDbar (fun w => a w * φ w) z := by
      unfold planeDbar planePartial
      rw [(he z hz).fderiv_eq]
    simp only [hdψ, dbar_holomorphic_mul (ha z hz).differentiableAt
      (φ.contDiff.differentiable (by simp) z)]
    ring
  rw [hleft, hright]
  exact hh

private theorem weakDbar_sub {U : Set ℂ} {X Y μ ν : ℂ → ℂ}
    (hX : HasWeakDbar U X μ) (hY : HasWeakDbar U Y ν) :
    HasWeakDbar U (X - Y) (μ - ν) := by
  refine ⟨hX.1, hX.2.1.sub hY.2.1, hX.2.2.1.sub hY.2.2.1, ?_⟩
  intro φ hφ
  let K := tsupport (φ : ℂ → ℂ)
  have hK : IsCompact K := φ.hasCompactSupport
  have hD : Continuous (planeDbar φ) := by
    have hf := φ.contDiff.continuous_fderiv (n := ∞) (by simp)
    exact ((hf.clm_apply continuous_const).add
      (continuous_const.mul (hf.clm_apply continuous_const))).div_const _
  have pair_sub {u v p : ℂ → ℂ} (hu : LocallyIntegrableOn u U planeArea)
      (hv : LocallyIntegrableOn v U planeArea) (hp : Continuous p) (hs : support p ⊆ K) :
      planeTestPairing U (u - v) p = planeTestPairing U u p - planeTestPairing U v p := by
    rw [pair_restrict hs hφ, pair_restrict hs hφ, pair_restrict hs hφ]
    have hint {u : ℂ → ℂ} (hu : LocallyIntegrableOn u U planeArea) :
        IntegrableOn (fun z => u z * p z) K planeArea :=
      (hu.integrableOn_compact_subset hφ hK).mul_continuousOn_of_subset hp.continuousOn hK.measurableSet
        hK Subset.rfl
    simp only [Pi.sub_apply, sub_mul]
    exact integral_sub (hint hu) (hint hv)
  rw [pair_sub hX.2.2.1 hY.2.2.1 φ.continuous (subset_tsupport _),
    pair_sub hX.2.1 hY.2.1 hD (support_dbar _),
    hX.2.2.2 φ hφ, hY.2.2.2 φ hφ]
  ring

theorem conformal_vector_dbar : conformal_vector_dbar_type := Qcweak.vector_dbar

theorem infinitesimal_dbar : infinitesimal_dbar_type := by
  intro g X Y μ ν hg hX hY
  have ha := (hg.1.deriv g.open_source).analyticOnNhd g.open_source
  have hh := weakDbar_sub (weakDbar_mul (Qcweak.vector_dbar g hg hY) ha) (weakDbar_mul hX ha)
  refine weakDbar_congr hh ?_ ?_
  · filter_upwards [ae_restrict_mem g.open_source.measurableSet] with z hz
    simp only [Pi.sub_apply, CoefficientSpec.planeVectorPull, CoefficientSpec.vectorPullValue]
    rw [mul_div_cancel₀ _ (conformal_deriv_ne_zero hg hz)]
  · filter_upwards [ae_restrict_mem g.open_source.measurableSet] with z hz
    simp only [Pi.sub_apply, CoefficientSpec.planeBeltramiPull, CoefficientSpec.beltramiPullValue]
    have hn := conformal_deriv_ne_zero hg hz
    field_simp

open DiskSpec (S sphereFinite sphereInfty sphericalArea)
open GermSpec (Model Holomorphic ComponentwiseNonconstant criticalPoints)
open RatdefsSpec (Rat)
open private homeChart homeChart_equiv analytic_germ from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private chart_image_null_iff standard_conformal from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Null
open private rat_coefficient_context from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Field
open private smooth_test_identity from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Qcweak

private theorem chart_domain_analytic {f : S → S}
    (hf : DiskSpec.SphereHolomorphicOn univ f) (c d : SphereCoordinate) :
    AnalyticOnNhd ℂ (QcSpec.sphereMapIn f c d) (sphereMapCoordinateDomain univ f c d) := by
  intro z hz
  let p := (sphereCoordinate c).symm z
  have hp : p ∈ (sphereCoordinate c).source := (sphereCoordinate c).map_target (coordinate_target c z)
  have hfp : f p ∈ (sphereCoordinate d).source := hz.2
  have he := (sphereCoordinate c).right_inv (coordinate_target c z)
  have ha := ((D12Complex.sphereHolomorphicAt_iff_charts f p c d hp hfp).mp
    (hf.2 p (mem_univ p))).2
  rw [he] at ha
  exact analytic_germ.mp ha

private theorem chart_domain_open {f : S → S}
    (hf : DiskSpec.SphereHolomorphicOn univ f) (c d : SphereCoordinate) :
    IsOpen (sphereMapCoordinateDomain univ f c d) := by
  have hf' : Continuous f := continuousOn_univ.mp (D12Complex.sphereHolomorphicOn_continuousOn _ _ hf)
  have hc : sourceCoordinateDomain univ c = univ := eq_univ_of_forall fun z =>
    ⟨coordinate_target c z, mem_univ _⟩
  change IsOpen (sourceCoordinateDomain univ c ∩ (f ∘ (sphereCoordinate c).symm) ⁻¹'
    (sphereCoordinate d).source)
  rw [hc, univ_inter]
  exact (coordinate_open d).preimage (hf'.comp (coordinate_inverse_continuous c))

private theorem regular_coordinate {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : AnalyticOnNhd ℂ F U) {z : ℂ} (hz : z ∈ U) (hn : deriv F z ≠ 0) :
    ∃ g : OpenPartialHomeomorph ℂ ℂ, z ∈ g.source ∧ g.source ⊆ U ∧
      (g : ℂ → ℂ) = F ∧ ConformalPlaneCoordinate g := by
  have hD := (hF z hz).hasStrictDerivAt.hasStrictFDerivAt_equiv hn
  let e := hD.toOpenPartialHomeomorph F
  let W := U ∩ deriv F ⁻¹' ({0}ᶜ : Set ℂ)
  have hW : IsOpen W :=
    hF.deriv.continuousOn.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
  let g := e.restrOpen W hW
  have hs : g.source ⊆ U := fun _ hw => hw.2.1
  refine ⟨g, ⟨hD.mem_toOpenPartialHomeomorph_source, hz, hn⟩, hs, rfl, ?_, ?_⟩
  · exact fun w hw => (hF w (hs hw)).differentiableAt.differentiableWithinAt
  · intro w hw
    have ht := g.map_target hw
    exact (g.hasDerivAt_symm hw ht.2.2 (hF _ (hs ht)).differentiableAt.hasDerivAt).differentiableAt.differentiableWithinAt

private theorem section_chart_formula {f : S → S} (hf : DiskSpec.SphereHolomorphicOn univ f)
    (X : CoefficientSpec.SphereVectorField) (c d : SphereCoordinate) :
    EqOn (ClSectionSpec.sectionIn f c d (infinitesimalConjugacy f (vectorFieldSection X)))
      (fun z => CoefficientSpec.sphereVectorIn d X (QcSpec.sphereMapIn f c d z) -
        deriv (QcSpec.sphereMapIn f c d) z * CoefficientSpec.sphereVectorIn c X z)
      (sphereMapCoordinateDomain univ f c d) := by
  intro z hz
  let p := (sphereCoordinate c).symm z
  have hp := (sphereCoordinate c).map_target (coordinate_target c z)
  have hfp : f p ∈ (sphereCoordinate d).source := hz.2
  have hcz := (sphereCoordinate c).right_inv (coordinate_target c z)
  have h₁ := vectorFieldSection_in X d (sphereCoordinate d (f p))
  change ClSectionSpec.sectionValueIn id d (vectorFieldSection X) ((sphereCoordinate d).symm
    (sphereCoordinate d (f p))) = _ at h₁
  rw [(sphereCoordinate d).left_inv hfp] at h₁
  have h₂ : ClSectionSpec.sectionValueIn id c (vectorFieldSection X) p =
      CoefficientSpec.sphereVectorIn c X z := vectorFieldSection_in X c z
  change ClSectionSpec.sectionValueIn f d (infinitesimalConjugacy f (vectorFieldSection X)) p = _
  rw [infinitesimalConjugacy_in f hf _ p c d hp hfp, h₁, hcz, h₂]
  rfl

theorem section_dbar : section_dbar_type := by
  intro f hf X ν hν c d g hg hs he
  have ht : g.target ⊆ sourceCoordinateDomain univ d := fun z _ =>
    ⟨coordinate_target d z, mem_univ _⟩
  have hX := weakDbar_mono (hν.2 c) g.open_source
    (hs.trans (inter_subset_left : sphereMapCoordinateDomain univ f c d ⊆ _))
  have hY := weakDbar_mono (hν.2 d) g.open_target ht
  refine weakDbar_congr (infinitesimal_dbar g hg hX hY) ?_ EventuallyEq.rfl
  filter_upwards [ae_restrict_mem g.open_source.measurableSet] with z hz
  have hG : (g : ℂ → ℂ) =ᶠ[𝓝 z] QcSpec.sphereMapIn f c d :=
    (show ∀ᶠ w in 𝓝 z, w ∈ g.source from g.open_source.mem_nhds hz).mono fun _ hw => he hw
  rw [he hz, hG.deriv_eq]
  exact (section_chart_formula hf X c d (hs hz)).symm

private theorem section_chart_continuous {f : S → S} (hf : DiskSpec.SphereHolomorphicOn univ f)
    (X : CoefficientSpec.SphereVectorField)
    (hX : ∀ c, ContinuousOn (CoefficientSpec.sphereVectorIn c X)
      (sourceCoordinateDomain univ c)) (c d : SphereCoordinate) :
    ContinuousOn (ClSectionSpec.sectionIn f c d (infinitesimalConjugacy f (vectorFieldSection X)))
      (sphereMapCoordinateDomain univ f c d) := by
  let U := sphereMapCoordinateDomain univ f c d
  have hg := chart_domain_analytic hf c d
  refine ContinuousOn.congr ?_ (section_chart_formula hf X c d)
  exact ((hX d).comp hg.continuousOn (fun z _ => ⟨coordinate_target d _, mem_univ _⟩)).sub
    (hg.deriv.continuousOn.mul ((hX c).mono (inter_subset_left : U ⊆ _)))

private theorem chart_ae_iff (c : SphereCoordinate) (P : S → Prop) :
    (∀ᵐ z ∂planeArea, P ((sphereCoordinate c).symm z)) ↔
      ∀ᵐ p ∂sphericalArea.restrict (sphereCoordinate c).source, P p := by
  let e := homeChart (M := .sphere) c
  have heq : e.toPartialEquiv = sphereCoordinate c := homeChart_equiv (M := .sphere) c
  rw [← heq]
  change (∀ᵐ z ∂planeArea, P (e.symm z)) ↔ ∀ᵐ p ∂sphericalArea.restrict e.source, P p
  rw [ae_iff, ae_iff, Measure.restrict_apply' e.open_source.measurableSet]
  have he : {z | ¬ P (e.symm z)} = e '' ({p | ¬ P p} ∩ e.source) := by
    ext z
    have hz : z ∈ e.target := by
      rw [heq]
      exact coordinate_target c z
    constructor
    · exact fun hn => ⟨e.symm z, ⟨hn, e.map_target hz⟩, e.right_inv hz⟩
    · rintro ⟨p, hp, rfl⟩
      change ¬ P (e.symm (e p))
      rw [e.left_inv hp.2]
      exact hp.1
  rw [he]
  exact chart_image_null_iff e (fun _ h => standard_conformal (M := .sphere) c h) inter_subset_right

private theorem finite_pull_formula {f : S → S} (ν : S → ℂ) {z : ℂ}
    (hz : z ∈ sphereMapCoordinateDomain univ f .finite .finite) :
    sphereBeltramiPull f ν (sphereFinite z) =
      CoefficientSpec.planeBeltramiPull (QcSpec.sphereMapIn f .finite .finite)
        (CoefficientSpec.sphereCoefficientIn .finite ν) z := by
  have hz' : f (sphereFinite z) ∈ (sphereCoordinate .finite).source := hz.2
  have hn : f (sphereFinite z) ≠ sphereInfty := hz'
  have he := (sphereCoordinate .finite).left_inv hz'
  have he' : sphereFinite ((sphereCoordinate .finite) (f (sphereFinite z))) =
      f (sphereFinite z) := he
  change ν (f (sphereFinite z)) *
      CoefficientSpec.planeSphereBeltramiFactor (f ∘ sphereFinite) z = _
  simp only [CoefficientSpec.planeSphereBeltramiFactor, Function.comp_apply, ite_eq_right hn,
    CoefficientSpec.planeBeltramiPull, CoefficientSpec.sphereCoefficientIn]
  change _ = CoefficientSpec.beltramiPullValue
    (deriv (QcSpec.sphereMapIn f .finite .finite) z)
    (ν (sphereFinite ((sphereCoordinate .finite) (f (sphereFinite z)))))
  rw [he']
  unfold CoefficientSpec.beltramiPullValue
  simp only [one_mul]
  rfl

private theorem holomorphic_weak_zero {U : Set ℂ} {F : ℂ → ℂ} (hU : IsOpen U)
    (hF : AnalyticOnNhd ℂ F U) : HasWeakDbar U F 0 := by
  have hconst : HasWeakDbar U (fun _ => 1) 0 := by
    refine ⟨hU, locallyIntegrableOn_const _, locallyIntegrableOn_zero, ?_⟩
    intro φ hφ
    rw [pair_restrict (support_dbar _) hφ]
    let K := tsupport (φ : ℂ → ℂ)
    have hpartial (e : ℂ) : (∫ z in K, planePartial e φ z ∂planeArea) = 0 := by
      have h := smooth_test_identity (u := fun _ => (1 : ℂ)) φ rfl
        (fun _ _ => contDiffAt_const) e
      simpa [planePartial] using congrArg Neg.neg h.symm
    have hi (e : ℂ) : IntegrableOn (planePartial e φ) K planeArea :=
      ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn.integrableOn_compact
        φ.hasCompactSupport
    have he : (∫ z in K, planeDbar φ z ∂planeArea) = 0 := by
      unfold planeDbar wirtingerBar
      simp_rw [div_eq_mul_inv]
      rw [integral_mul_const, integral_add (hi 1) ((hi Complex.I).const_mul _),
        integral_const_mul, hpartial, hpartial]
      simp
    change (∫ z in U, (0 : ℂ) * φ z ∂planeArea) = -∫ z in K, 1 * planeDbar φ z ∂planeArea
    simp only [zero_mul, integral_zero, one_mul, he, neg_zero]
  have h := weakDbar_mul hconst hF
  refine weakDbar_congr h ?_ ?_
  · exact Eventually.of_forall fun z => mul_one (F z)
  · exact Eventually.of_forall fun z => mul_zero (F z)

private theorem weakDbar_unique {U : Set ℂ} {F μ ν : ℂ → ℂ}
    (hμ : HasWeakDbar U F μ) (hν : HasWeakDbar U F ν) :
    μ =ᵐ[planeArea.restrict U] ν :=
  Mollify.ae_eq_of_tests hμ.1 hμ.2.2.1 hν.2.2.1
    (fun φ hφ => (hμ.2.2.2 φ hφ).trans (hν.2.2.2 φ hφ).symm)


private theorem finite_local_criterion {f : S → S} (hf : DiskSpec.SphereHolomorphicOn univ f)
    (X : CoefficientSpec.SphereVectorField) (ν : CoefficientSpec.SphereCoefficient univ)
    (hν : HasSphereVectorDbar univ X ν)
    (g : OpenPartialHomeomorph ℂ ℂ) (hg : ConformalPlaneCoordinate g)
    (hs : g.source ⊆ sphereMapCoordinateDomain univ f .finite .finite)
    (he : (g : ℂ → ℂ) = QcSpec.sphereMapIn f .finite .finite) :
    HasWeakDbar g.source
        (ClSectionSpec.sectionIn f .finite .finite (infinitesimalConjugacy f (vectorFieldSection X))) 0 ↔
      ∀ᵐ z ∂planeArea.restrict g.source, sphereBeltramiPull f ν (sphereFinite z) = ν (sphereFinite z) := by
  have h := section_dbar f hf X ν hν .finite .finite g hg hs
    (fun z _ => congrFun he z)
  have hp (z : ℂ) (hz : z ∈ g.source) :
      sphereBeltramiPull f ν (sphereFinite z) = ν (sphereFinite z) ↔
        CoefficientSpec.sphereCoefficientIn .finite ν (g z) * star (deriv g z) -
          deriv g z * CoefficientSpec.sphereCoefficientIn .finite ν z = 0 := by
    rw [finite_pull_formula ν (hs hz), ← he]
    change (_ * (star (deriv g z) / deriv g z) = _) ↔ _
    rw [← mul_div_assoc, div_eq_iff (conformal_deriv_ne_zero hg hz), sub_eq_zero]
    rw [mul_comm (deriv g z)]
    rfl
  constructor
  · intro h0
    have hz := weakDbar_unique h h0
    filter_upwards [hz, ae_restrict_mem g.open_source.measurableSet] with z hz hzs
    exact (hp z hzs).mpr hz
  · intro h0
    refine weakDbar_congr h EventuallyEq.rfl ?_
    filter_upwards [h0, ae_restrict_mem g.open_source.measurableSet] with z hz hzs
    exact (hp z hzs).mp hz

private theorem chart_crit_iff {f : S → S}
    (hf : Holomorphic (M := .sphere) (N := .sphere) univ f)
    (hn : ComponentwiseNonconstant univ f) {p : S} {c d : SphereCoordinate}
    (hc : p ∈ (sphereCoordinate c).source) (hd : f p ∈ (sphereCoordinate d).source) :
    p ∈ criticalPoints (M := .sphere) (N := .sphere) univ f ↔
      deriv (QcSpec.sphereMapIn f c d) (sphereCoordinate c p) = 0 :=
  (Germs.derivative_order (M := .sphere) (N := .sphere) c d hf hn (mem_univ p) hc hd).2

private theorem section_chart_analytic_change {f : S → S}
    (hf : DiskSpec.SphereHolomorphicOn univ f) {Y : ClSectionSpec.SectionAlong f}
    {c d : SphereCoordinate} {p : S}
    (hc : p ∈ (sphereCoordinate c).source) (hd : f p ∈ (sphereCoordinate d).source)
    (hp : p ∈ (sphereCoordinate .finite).source)
    (hfp : f p ∈ (sphereCoordinate .finite).source)
    (hY : AnalyticAt ℂ (ClSectionSpec.sectionIn f .finite .finite Y)
      (sphereCoordinate .finite p)) :
    AnalyticAt ℂ (ClSectionSpec.sectionIn f c d Y) (sphereCoordinate c p) := by
  let a := sphereCoordinate c p
  let B := QcSpec.sphereMapIn id c .finite
  let C := QcSpec.sphereMapIn id .finite d
  let F := QcSpec.sphereMapIn f c .finite
  have hleft : (sphereCoordinate c).symm a = p := (sphereCoordinate c).left_inv hc
  have hB0 : B a = sphereCoordinate .finite p := by simp [B, a, QcSpec.sphereMapIn, hleft]
  have hF0 : F a = sphereCoordinate .finite (f p) := by simp [F, a, QcSpec.sphereMapIn, hleft]
  have hB : AnalyticAt ℂ B a := analytic_germ.mp (D12Complex.sphereCoordinate_transition c .finite p hc hp)
  have hC : AnalyticAt ℂ C (F a) := by
    rw [hF0]
    exact analytic_germ.mp (D12Complex.sphereCoordinate_transition .finite d (f p) hfp hd)
  have hF : AnalyticAt ℂ F a := analytic_germ.mp
    ((D12Complex.sphereHolomorphicAt_iff_charts f p c .finite hc hfp).mp
      (hf.2 p (mem_univ p))).2
  have hY' : AnalyticAt ℂ (ClSectionSpec.sectionIn f .finite .finite Y) (B a) := by rwa [hB0]
  have h := (hC.deriv.comp hF).mul (hY'.comp hB)
  apply h.congr
  have hcont := (coordinate_inverse_continuous c).continuousAt (x := a)
  have hfcont := (hf.2 p (mem_univ p)).1
  have hp' := (coordinate_open .finite).mem_nhds hp
  have hfp' := (coordinate_open .finite).mem_nhds hfp
  have hd' := (coordinate_open d).mem_nhds hd
  have hpNear : ∀ᶠ z in 𝓝 a, (sphereCoordinate c).symm z ∈ (sphereCoordinate .finite).source :=
    hcont (by simpa only [hleft] using hp')
  have hfc : ContinuousAt (f ∘ (sphereCoordinate c).symm) a := hfcont.comp_of_eq hcont hleft
  have hfpNear : ∀ᶠ z in 𝓝 a, f ((sphereCoordinate c).symm z) ∈ (sphereCoordinate .finite).source :=
    hfc (by simpa only [Function.comp_apply, hleft] using hfp')
  have hdNear : ∀ᶠ z in 𝓝 a, f ((sphereCoordinate c).symm z) ∈ (sphereCoordinate d).source :=
    hfc (by simpa only [Function.comp_apply, hleft] using hd')
  filter_upwards [hpNear, hfpNear, hdNear] with z hz hz' hz''
  have hinv := (sphereCoordinate .finite).left_inv hz
  change deriv C (F z) * ClSectionSpec.sectionValueIn f .finite Y
      ((sphereCoordinate .finite).symm (B z)) =
    ClSectionSpec.sectionValueIn f d Y ((sphereCoordinate c).symm z)
  rw [show (sphereCoordinate .finite).symm (B z) = (sphereCoordinate c).symm z from hinv]
  exact (sectionValueIn_change Y ((sphereCoordinate c).symm z) .finite d hz' hz'').symm


theorem section_holomorphic_iff_invariant : section_holomorphic_iff_invariant_type := by
  classical
  intro n f X ν hX hν
  obtain ⟨hf, hn⟩ := rat_coefficient_context f
  let Y := ClSectionSpec.infinitesimalConjugacy f.val (ClSectionSpec.vectorFieldSection X)
  let U := sphereMapCoordinateDomain univ f.val .finite .finite
  let F := QcSpec.sphereMapIn f.val .finite .finite
  let R := U ∩ deriv F ⁻¹' ({0}ᶜ : Set ℂ)
  let P : S → Prop := fun p => CoefficientSpec.sphereBeltramiPull f.val ν p = ν p
  have hU := chart_domain_open hf .finite .finite
  have hF := chart_domain_analytic hf .finite .finite
  have localData (z : R) : ∃ g : OpenPartialHomeomorph ℂ ℂ, (z : ℂ) ∈ g.source ∧
      g.source ⊆ U ∧ (g : ℂ → ℂ) = F ∧ ConformalPlaneCoordinate g :=
    regular_coordinate hU hF z.2.1 z.2.2
  choose g hgz hgs hgf hgc using localData
  have hcriterion (z : R) :
      HasWeakDbar (g z).source (ClSectionSpec.sectionIn f.val .finite .finite Y) 0 ↔
        ∀ᵐ w ∂planeArea.restrict (g z).source, P (sphereFinite w) :=
    finite_local_criterion hf X ν hν (g z) (hgc z) (hgs z) (hgf z)
  constructor
  · intro hY
    have hloc (z : R) : ∀ᵐ w ∂planeArea.restrict (g z).source, P (sphereFinite w) := by
      apply (hcriterion z).mp
      apply holomorphic_weak_zero (g z).open_source
      intro w hw
      have hp : sphereFinite w ∈ (sphereCoordinate .finite).source := OnePoint.coe_ne_infty _
      have hfp : f.val (sphereFinite w) ∈ (sphereCoordinate .finite).source := (hgs z hw).2
      exact hY (sphereFinite w) .finite .finite hp hfp
    obtain ⟨A, hA, hcover⟩ := (HereditarilyLindelofSpace.isLindelof R).elim_countable_subcover
      (fun z => (g z).source) (fun z => (g z).open_source)
      (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hgz ⟨z, hz⟩⟩)
    have hR := ae_restrict_of_ae_restrict_of_subset hcover
      ((ae_restrict_biUnion_iff _ hA _).mpr fun z _ => hloc z)
    have hbad : Rᶜ.Countable := by
      have hcrit := (Germs.discrete_critical hf hn).2
      have hpoles := (rat_fibers_finite f sphereInfty).countable
      refine ((hpoles.image (sphereCoordinate .finite)).union
        (hcrit.image (sphereCoordinate .finite))).mono ?_
      intro z hz
      have hp : sphereFinite z ∈ (sphereCoordinate .finite).source := OnePoint.coe_ne_infty _
      by_cases hfz : f.val (sphereFinite z) = sphereInfty
      · exact Or.inl ⟨sphereFinite z, hfz, rfl⟩
      · have hzU : z ∈ U := ⟨⟨coordinate_target .finite z, mem_univ _⟩, hfz⟩
        have hzero : deriv F z = 0 := by
          by_contra hne
          exact hz ⟨hzU, hne⟩
        exact Or.inr ⟨sphereFinite z,
          (chart_crit_iff (c := .finite) (d := .finite) hf hn hp hfz).mpr hzero, rfl⟩
    have hAE : ∀ᵐ w ∂planeArea, P (sphereFinite w) :=
      ae_of_ae_restrict_of_ae_restrict_compl R hR (by
        have hzero : planeArea Rᶜ = 0 := hbad.measure_zero volume
        rw [Measure.restrict_eq_zero.mpr hzero]
        simp)
    have hfinite := (chart_ae_iff .finite P).mp hAE
    have hglobal := ae_of_ae_restrict_of_ae_restrict_compl (sphereCoordinate .finite).source
      hfinite (by
        have hzero : sphericalArea (sphereCoordinate .finite).sourceᶜ = 0 := by
          change sphericalArea {sphereInfty}ᶜᶜ = 0
          rw [compl_compl]
          exact sphericalArea_infty
        rw [Measure.restrict_eq_zero.mpr hzero]
        simp)
    change ∀ᵐ p ∂DiskSpec.sphericalArea.restrict univ, P p
    rwa [Measure.restrict_univ]
  · intro hInv
    have hglobal : ∀ᵐ p ∂sphericalArea, P p := by
      change (∀ᵐ p ∂DiskSpec.sphericalArea.restrict univ, P p) at hInv
      rwa [Measure.restrict_univ] at hInv
    have hfinite := (chart_ae_iff .finite P).mpr (ae_restrict_of_ae hglobal)
    have hreg (z : R) : AnalyticAt ℂ (ClSectionSpec.sectionIn f.val .finite .finite Y) z := by
      have hw := (hcriterion z).mpr (ae_restrict_of_ae hfinite)
      have hc := (section_chart_continuous hf X hX .finite .finite).mono (hgs z)
      have hh := Weyl.holomorphic_of_continuous hw hc
      have hd : DifferentiableOn ℂ (ClSectionSpec.sectionIn f.val .finite .finite Y)
          (g z).source := fun w hw => (hh.2 w hw).differentiableWithinAt
      exact hd.analyticAt ((g z).open_source.mem_nhds (hgz z))
    intro p c d hc hd
    let a := sphereCoordinate c p
    let G := QcSpec.sphereMapIn f.val c d
    let V := sphereMapCoordinateDomain univ f.val c d
    have hpV : a ∈ V := by
      refine ⟨⟨coordinate_target c _, mem_univ _⟩, ?_⟩
      change f.val ((sphereCoordinate c).symm a) ∈ (sphereCoordinate d).source
      rwa [(sphereCoordinate c).left_inv hc]
    have hVo := chart_domain_open hf c d
    have hpcont := (section_chart_continuous hf X hX c d).continuousAt (hVo.mem_nhds hpV)
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ hpcont
    have horder := (Germs.derivative_order (M := .sphere) (N := .sphere) c d hf hn (mem_univ p) hc hd).1
    have hg := (chart_domain_analytic hf c d a hpV).deriv
    have hne : ∀ᶠ z in 𝓝[≠] a, deriv G z ≠ 0 :=
      hg.eventually_eq_zero_or_eventually_ne_zero.resolve_left
        (fun hz => ENat.natCast_ne_top _ (horder.symm.trans (analyticOrderAt_eq_top.mpr hz)))
    let B := (sphereCoordinate c) '' ({sphereInfty} ∪ {p | f.val p = sphereInfty})
    have hB : B.Finite := ((finite_singleton _).union (rat_fibers_finite f _)).image _
    have hb : ∀ᶠ z in 𝓝[≠] a, z ∉ B := by
      have hB' : IsClosed (B \ ({a} : Set ℂ)) := (hB.subset (sdiff_subset : B \ {a} ⊆ B)).isClosed
      have hh : ∀ᶠ z in 𝓝 a, z ∈ (B \ ({a} : Set ℂ))ᶜ :=
        hB'.isOpen_compl.mem_nhds (by simp)
      filter_upwards [nhdsWithin_le_nhds hh, self_mem_nhdsWithin] with z hz hz'
      exact fun hzB => hz ⟨hzB, hz'⟩
    filter_upwards [hne, hb, nhdsWithin_le_nhds (hVo.mem_nhds hpV)] with z hz hzB hzV
    let q := (sphereCoordinate c).symm z
    have hq : q ∈ (sphereCoordinate c).source := (sphereCoordinate c).map_target (coordinate_target c z)
    have hzq : sphereCoordinate c q = z := (sphereCoordinate c).right_inv (coordinate_target c z)
    have hfq : f.val q ∈ (sphereCoordinate d).source := hzV.2
    have hqf : q ∈ (sphereCoordinate .finite).source := fun he =>
      hzB ⟨q, Or.inl he, hzq⟩
    have hfqf : f.val q ∈ (sphereCoordinate .finite).source := fun he =>
      hzB ⟨q, Or.inr he, hzq⟩
    have hqR : sphereCoordinate .finite q ∈ R := by
      refine ⟨⟨⟨coordinate_target .finite _, mem_univ _⟩, ?_⟩, ?_⟩
      · change f.val ((sphereCoordinate .finite).symm (sphereCoordinate .finite q)) ∈ (sphereCoordinate .finite).source
        rwa [(sphereCoordinate .finite).left_inv hqf]
      · change deriv F (sphereCoordinate .finite q) ≠ 0
        intro hzero
        apply hz
        rw [← hzq]
        exact (chart_crit_iff hf hn hq hfq).mp ((chart_crit_iff hf hn hqf hfqf).mpr hzero)
    have h := section_chart_analytic_change hf hq hfq hqf hfqf (hreg ⟨_, hqR⟩)
    exact hzq ▸ h.differentiableAt

end YeChenII
