import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.Infinitesimal
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClChain

open MeasureTheory Set Filter
open D12Complex (SphereCoordinate sphereCoordinate)
open scoped Topology

namespace YeChenII

open QcSpec (HasSphereVectorDbar HasWeakDbar sourceCoordinateDomain)
open private chart_ae_iff weakDbar_mono weakDbar_congr holomorphic_weak_zero
  weakDbar_unique from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClChain
open private analytic_germ from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private coordinate_target coordinate_inverse_continuous coordinate_open from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClSection

private theorem weakDbar_vanishes_on_fatou {d : ℕ} (f : Rat d)
    (X : SphereVectorField) (ν : SphereCoefficient univ)
    (hν : HasSphereVectorDbar univ X ν)
    (hX : AnalyticOnNhd ℂ (sphereVectorIn .finite X)
      (sourceCoordinateDomain (DynSpec.fatouSet f) .finite)) :
    ∀ᵐ p ∂DiskSpec.sphericalArea.restrict (DynSpec.fatouSet f), ν p = 0 := by
  let F := DynSpec.fatouSet f
  let q := (sphereCoordinate .finite).symm
  have hF : IsOpen F := isOpen_sUnion fun _ h => h.1
  have hdomain : sourceCoordinateDomain F .finite = q ⁻¹' F := by
    ext z
    exact ⟨fun hz => hz.2, fun hz => ⟨coordinate_target .finite z, hz⟩⟩
  have hU : IsOpen (q ⁻¹' F) := hF.preimage (coordinate_inverse_continuous .finite)
  have hweak := weakDbar_mono (hν.2 .finite) hU
    (show q ⁻¹' F ⊆ sourceCoordinateDomain univ .finite from
      fun z _ => ⟨coordinate_target .finite z, mem_univ _⟩)
  rw [hdomain] at hX
  have hzero := weakDbar_unique hweak (holomorphic_weak_zero hU hX)
  have hplane : ∀ᵐ z ∂DiskSpec.planeArea, q z ∈ F → ν (q z) = 0 :=
    (ae_restrict_iff' hU.measurableSet).mp hzero
  have hfinite := (chart_ae_iff .finite (fun p => p ∈ F → ν p = 0)).mp hplane
  have hnull : DiskSpec.sphericalArea (sphereCoordinate .finite).sourceᶜ = 0 := by
    change sphericalArea ({DiskSpec.sphereInfty}ᶜᶜ) = 0
    rw [compl_compl]
    exact sphericalArea_infty
  have hwhole : ∀ᵐ p ∂DiskSpec.sphericalArea, p ∈ F → ν p = 0 :=
    ae_of_ae_restrict_of_ae_restrict_compl (sphereCoordinate .finite).source hfinite (by
      rw [Measure.restrict_eq_zero.mpr hnull]
      simp)
  exact (ae_restrict_iff' hF.measurableSet).mpr hwhole

private theorem zero_sphere_coefficient_in (c : SphereCoordinate) :
    CoefficientSpec.sphereCoefficientIn c (0 : SphereCoefficient univ) =ᵐ[planeArea] 0 := by
  let P : S → Prop := fun p => (0 : SphereCoefficient univ) p = 0
  have hP : ∀ᵐ p ∂DiskSpec.sphericalArea, P p := by
    have h := (AEEqFun.coeFn_zero (μ := DiskSpec.sphericalArea.restrict univ) :
      (⇑(0 : SphereCoefficient univ)) =ᵐ[DiskSpec.sphericalArea.restrict univ] (fun _ : S => (0 : ℂ)))
    change ∀ᵐ p ∂DiskSpec.sphericalArea.restrict univ, P p at h
    rwa [Measure.restrict_univ] at h
  have hchart := (chart_ae_iff c P).mpr (ae_restrict_of_ae hP)
  cases c with
  | finite => exact hchart
  | reciprocal =>
    have hne : ∀ᵐ z ∂DiskSpec.planeArea, z ≠ (0 : ℂ) :=
      (volume : Measure ℂ).ae_ne 0
    filter_upwards [hchart, hne] with z hz hn
    change P (D12Complex.infinityParametrization z) at hz
    rw [D12Complex.infinityParametrization_ne_zero z hn] at hz
    change (0 : SphereCoefficient univ) (DiskSpec.sphereFinite z⁻¹) = 0 at hz
    change CoefficientSpec.beltramiPullValue (- (z ^ 2)⁻¹)
      ((0 : SphereCoefficient univ) (DiskSpec.sphereFinite z⁻¹)) = 0
    simp [hz, CoefficientSpec.beltramiPullValue]

private theorem holomorphic_vector_of_zero_weakDbar (X : SphereVectorField)
    (hX : ∀ c, ContinuousOn (sphereVectorIn c X) (sourceCoordinateDomain univ c))
    (hν : HasSphereVectorDbar univ X 0) :
    vectorFieldSection X ∈ holomorphicVectorFields := by
  have hA (c : SphereCoordinate) : AnalyticOnNhd ℂ (sphereVectorIn c X)
      (sourceCoordinateDomain univ c) := by
    have hw : HasWeakDbar (sourceCoordinateDomain univ c) (sphereVectorIn c X) 0 :=
      weakDbar_congr (hν.2 c) (Filter.EventuallyEq.rfl)
        (ae_restrict_of_ae (zero_sphere_coefficient_in c))
    have hh := Weyl.holomorphic_of_continuous hw (hX c)
    have hd : DifferentiableOn ℂ (sphereVectorIn c X) (sourceCoordinateDomain univ c) :=
      fun z hz => (hh.2 z hz).differentiableWithinAt
    exact hd.analyticOnNhd hh.1
  intro p c e hp he
  change p ∈ (sphereCoordinate e).source at he
  let a := sphereCoordinate c p
  have ha : a ∈ sourceCoordinateDomain univ c := ⟨coordinate_target c a, mem_univ _⟩
  have hc : AnalyticAt ℂ (sectionIn id c c (vectorFieldSection X)) a :=
    (hA c a ha).congr (Eventually.of_forall fun z => (vectorFieldSection_in X c z).symm)
  have hleft : (sphereCoordinate c).symm a = p := (sphereCoordinate c).left_inv hp
  have ht : AnalyticAt ℂ (fun z => tangentChange c e ((sphereCoordinate c).symm z)) a := by
    have hchange : AnalyticAt ℂ (ClSectionSpec.sphereMapIn id c e) a :=
      analytic_germ.mp (D12Complex.sphereCoordinate_transition c e p hp he)
    apply hchange.deriv.congr
    exact Eventually.of_forall fun z => by
      change deriv (ClSectionSpec.sphereMapIn id c e) z =
        deriv (ClSectionSpec.sphereMapIn id c e) (sphereCoordinate c ((sphereCoordinate c).symm z))
      rw [(sphereCoordinate c).right_inv (coordinate_target c z)]
  refine (ht.mul hc).congr ?_
  have hneigh : ∀ᶠ z in 𝓝 a, (sphereCoordinate c).symm z ∈ (sphereCoordinate e).source := by
    exact (coordinate_inverse_continuous c).continuousAt
      (by simpa only [hleft] using (coordinate_open e).mem_nhds he)
  filter_upwards [hneigh] with z hz
  exact (sectionValueIn_change (vectorFieldSection X) ((sphereCoordinate c).symm z) c e
    ((sphereCoordinate c).map_target (coordinate_target c z)) hz).symm

theorem infinitesimalJuliaField : InfinitesimalSpec.infinitesimalJuliaField_type := by
  intro d hd f X ν δf hX hF hν hbounded hδ heq htransverse
  have hinv := (section_holomorphic_iff_invariant f X ν hX hν).mp (by rwa [heq])
  refine ⟨⟨hbounded, hinv, weakDbar_vanishes_on_fatou f X ν hν (hF .finite)⟩, ?_⟩
  rintro rfl
  apply htransverse
  exact ⟨vectorFieldSection X, holomorphic_vector_of_zero_weakDbar X hX hν, heq⟩

end YeChenII
