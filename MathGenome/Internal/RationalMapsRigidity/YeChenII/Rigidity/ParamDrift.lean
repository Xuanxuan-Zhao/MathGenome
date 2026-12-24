import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ParamDrift
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClMoments
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClPush
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClNojump
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter Function MeasureTheory
open D12Complex (SphereCoordinate sphereCoordinate)
open D12Complex.Mobius
open scoped ENNReal Topology

namespace YeChenII
namespace ParamDrift

open DiskSpec RatdefsSpec DegreeDefsSpec ClAnnulusdefsSpec ClRotationSpec
open ClQuadSpec ClJumpSpec
open GermSpec (Model Holomorphic coordinateMap)

open private finite_param reciprocal_param from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClQuadCalc
open private pull_coefficient sphereMap_coordinates_analytic coordinateQuadratic
  coordinateQuadratic_holomorphic open_sphereCoefficientDomain
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClPush

private theorem ofCharts_coefficient {V : Set S} (a : ℂ → ℂ) (b : ℂ)
    {x : S} (hx : x ∈ V) {z : ℂ} (he : x = sphereFinite z) :
    (sphereDifferentialOfCharts (k := 2) (U := V) a b).coefficient ⟨x, hx⟩ = a z :=
  (congrArg (fun y => OnePoint.elim y b a) he).trans rfl

/-- The reciprocal germ supplies the holomorphic value at infinity. -/
private theorem ofCharts_holomorphic {V : Set S} (hV : IsOpen V)
    {q h : ℂ → ℂ}
    (hq : AnalyticOnNhd ℂ q (sphereDifferentialDomain .finite V))
    (hh : AnalyticAt ℂ h 0)
    (he : h =ᶠ[𝓝[≠] (0 : ℂ)] fun t => q t⁻¹ / t ^ 4) :
    sphereQuadraticHolomorphic
      (sphereDifferentialOfCharts q (h 0) : SphereQuadraticDifferential V) := by
  classical
  let Q : SphereQuadraticDifferential V := sphereDifferentialOfCharts q (h 0)
  intro c
  have ho := open_sphereCoefficientDomain hV c
  refine ⟨ho, fun z hz => ?_⟩
  have hf (w : ℂ) (hw : w ∈ sphereDifferentialDomain .finite V) :
      ClQuadSpec.sphereDifferentialIn .finite Q w = q w := by
    have hw' : (↑w : S) ∈ V := hw
    simp [Q, ClQuadSpec.sphereDifferentialIn, ClQuadSpec.sphereDifferentialOfCharts,
      finite_param, hw', D12Complex.sphereFinite, OnePoint.elim]
    rfl
  have hr (w : ℂ) (hw : w ∈ sphereDifferentialDomain .reciprocal V) (hw0 : w ≠ 0) :
      sphereDifferentialIn .reciprocal Q w = q w⁻¹ / w ^ 4 := by
    have hp := D12Complex.infinityParametrization_ne_zero w hw0
    have hw' : (↑(w⁻¹) : S) ∈ V := by
      change (sphereCoordinate .reciprocal).symm w ∈ V at hw
      rwa [reciprocal_param, hp] at hw
    change ClQuadSpec.sphereDifferentialIn .reciprocal Q w = _
    rw [sphereQuadratic_reciprocal Q hw0]
    change ClQuadSpec.sphereDifferentialIn .finite Q w⁻¹ * deriv (fun v : ℂ => v⁻¹) w ^ 2 = _
    rw [hf _ hw', (hasDerivAt_inv hw0).deriv, neg_sq, inv_pow, ← pow_mul, div_eq_mul_inv]
  cases c
  · exact (hq z hz).differentiableAt.congr_of_eventuallyEq
      (Filter.Eventually.mono (ho.mem_nhds hz) fun w hw => hf w hw)
  · by_cases hz0 : z = 0
    · subst z
      have he' := eventually_nhdsWithin_iff.mp he
      apply hh.differentiableAt.congr_of_eventuallyEq
      filter_upwards [ho.mem_nhds hz, he'] with w hw hw'
      by_cases hw0 : w = 0
      · subst w
        have hwI : (OnePoint.infty : S) ∈ V := by
          change D12Complex.infinityParametrization 0 ∈ V at hw
          simpa [D12Complex.infinityParametrization_zero, D12Complex.sphereInfty] using hw
        simp [ClQuadSpec.sphereDifferentialIn,
          ClQuadSpec.sphereDifferentialOfCharts, reciprocal_param,
          D12Complex.infinityParametrization_zero, D12Complex.sphereInfty, OnePoint.elim, hwI]
        rfl
      · exact (hr w hw hw0).trans (hw' hw0).symm
    · have hz' : z⁻¹ ∈ sphereDifferentialDomain .finite V := by
        change D12Complex.sphereFinite z⁻¹ ∈ V
        rw [← D12Complex.infinityParametrization_ne_zero z hz0]
        exact hz
      have ha := ((hq _ hz').comp (analyticAt_inv hz0)).div
        (analyticAt_id.pow 4) (pow_ne_zero 4 hz0)
      apply ha.differentiableAt.congr_of_eventuallyEq
      filter_upwards [ho.mem_nhds hz, (isOpen_ne (x := (0 : ℂ))).mem_nhds hz0] with w hw hw0
      exact hr w hw hw0

private def extendByZero {D : Set S} (q : SphereQuadraticDifferential D) :
    SphereQuadraticDifferential (univ : Set S) := by
  classical
  exact ⟨fun x => if hx : x.val ∈ D then q.coefficient ⟨x.val, hx⟩ else 0⟩

@[simp] private theorem extendByZero_apply {D : Set S} (q : SphereQuadraticDifferential D)
    {x : S} (hx : x ∈ D) :
    (extendByZero q).coefficient ⟨x, mem_univ x⟩ = q.coefficient ⟨x, hx⟩ := by
  simp [extendByZero, hx]

private theorem extendByZero_restrict {D : Set S} (q : SphereQuadraticDifferential D) :
    ClQuadSpec.sphereDifferentialRestrict (extendByZero q) (subset_univ D) = q := by
  cases q with
  | mk a =>
    apply congrArg ClQuadSpec.SphereDifferential.mk
    funext x
    exact extendByZero_apply _ x.property

open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

open private finiteQuadraticMeasure_apply sphereQuadraticPull_in_charts
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClQuadCalc

/-- Change variables on the finite part of the Möbius coordinate. The pole
has zero planar area. -/
private theorem pull_mass_lt_top {D E : Set S} (hD : IsOpen D)
    {M : Coefficients} (hM : Regular M) (hmap : MapsTo (mobiusMap M) D E)
    {a h : ℂ → ℂ}
    (hmass : (∫⁻ z in sphereDifferentialDomain .finite E,
      ENNReal.ofReal ‖a z‖ ∂planeArea) < ∞) :
    sphereQuadraticMeasure
      (extendByZero (sphereQuadraticPull (U := D) (mobiusMap M)
        (sphereDifferentialOfCharts a (h 0) : SphereQuadraticDifferential E))) univ < ∞ := by
  classical
  let g := mobiusMap M
  let b := finiteChart ∘ g ∘ sphereFinite
  let P := {z : ℂ | g (sphereFinite z) ≠ sphereInfty}
  let A := sphereDifferentialDomain .finite D
  let V := A ∩ P
  let q₀ : SphereQuadraticDifferential E := sphereDifferentialOfCharts a (h 0)
  let q := sphereQuadraticPull (U := D) g q₀
  let Q := extendByZero q
  have hg := mobiusMap_holomorphic M hM
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg.2 x (mem_univ _)).1
  have hP : IsOpen P := (isOpen_ne (x := sphereInfty)).preimage
    (hgc.comp (OnePoint.continuous_coe : Continuous sphereFinite))
  have hA := open_sphereCoefficientDomain hD .finite
  have hV := hA.inter hP
  have hpnull : ∀ᵐ z ∂planeArea, z ∈ P := by
    have hi := (mobiusMap_bijective M hM).1.comp D12Complex.sphereFinite_injective
    exact (((countable_singleton sphereInfty).preimage hi).ae_notMem
      (volume : Measure ℂ)).mono fun z hz => hz
  have hb (z : ℂ) (hz : z ∈ P) : sphereFinite (b z) = g (sphereFinite z) :=
    finiteChart.left_inv hz
  have hbi : InjOn b V := by
    intro x hx y hy he
    apply D12Complex.sphereFinite_injective
    apply (mobiusMap_bijective M hM).1
    change g (sphereFinite x) = g (sphereFinite y)
    rw [← hb x hx.2, ← hb y hy.2, he]
  have hbd (z : ℂ) (hz : z ∈ V) : DifferentiableAt ℂ b z :=
    (sphereMap_coordinates_analytic hg (mem_univ (sphereFinite z))
      (c := .finite) (d := .finite) (OnePoint.coe_ne_infty z) hz.2).differentiableAt
  have hBE : b '' V ⊆ sphereDifferentialDomain .finite E := by
    rintro _ ⟨z, hz, rfl⟩
    change sphereFinite (b z) ∈ E
    rw [hb z hz.2]
    exact hmap hz.1
  have hchange := quadraticMeasure_chart_change b a V hV.measurableSet hbi hbd
  have hbm : AEMeasurable b (ClQuadSpec.quadraticMeasure V (ClQuadSpec.quadraticPull b a)) :=
    (ContinuousOn.aemeasurable (fun z hz => (hbd z hz).continuousAt.continuousWithinAt)
      hV.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)
  have hchange' := congrArg (fun μ : Measure ℂ => μ univ) hchange
  change Measure.map b (ClQuadSpec.quadraticMeasure V (ClQuadSpec.quadraticPull b a)) univ =
    ClQuadSpec.quadraticMeasure (b '' V) a univ at hchange'
  rw [Measure.map_apply_of_aemeasurable hbm MeasurableSet.univ, preimage_univ] at hchange'
  simp only [ClQuadSpec.quadraticMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at hchange'
  have hAV : A =ᵐ[planeArea] V := hpnull.mono fun z hz => propext ⟨fun ha => ⟨ha, hz⟩, And.left⟩
  change sphereQuadraticMeasure Q univ < ∞
  rw [finiteQuadraticMeasure_apply MeasurableSet.univ, preimage_univ, Measure.restrict_univ,
    ← lintegral_add_compl _ hA.measurableSet, setLIntegral_congr hAV]
  have hoff : (∫⁻ z in Aᶜ, (‖sphereDifferentialIn .finite Q z‖₊ : ℝ≥0∞) ∂planeArea) = 0 := by
    rw [← lintegral_zero]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hA.measurableSet.compl] with z hz
    have hz' : sphereFinite z ∉ D := hz
    simp [ClQuadSpec.sphereDifferentialIn, finite_param, Q, extendByZero, hz']
  rw [hoff, add_zero]
  calc
    _ = ∫⁻ z in V, (‖quadraticPull b a z‖₊ : ℝ≥0∞) ∂planeArea := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hV.measurableSet] with z hz
      have hzD : sphereFinite z ∈ D := hz.1
      have hzE : sphereFinite (b z) ∈ E := hBE (mem_image_of_mem b hz)
      have he : sphereDifferentialIn .finite Q z = sphereDifferentialIn .finite q z := by
        simp [ClQuadSpec.sphereDifferentialIn, finite_param, hzD, Q]
      have hc := sphereQuadraticPull_in_charts
        (holomorphic_restrict (M := .sphere) (N := .sphere) hg hD (subset_univ D)) q₀ .finite .finite z hz.1 hz.2
      rw [he, hc]
      change (‖sphereDifferentialIn .finite q₀ (b z) * deriv b z ^ 2‖₊ : ℝ≥0∞) = _
      have hea : sphereDifferentialIn .finite q₀ (b z) = a (b z) := by
        change ClQuadSpec.sphereDifferentialIn .finite q₀ (b z) = a (b z)
        have hzE' : (sphereCoordinate .finite).symm (b z) ∈ E := hzE
        rw [ClQuadSpec.sphereDifferentialIn, dite_eq_left hzE']
        simp only [one_pow, mul_one]
        exact ofCharts_coefficient a (h 0) hzE' rfl
      rw [hea]
      rfl
    _ = ∫⁻ z in b '' V, (‖a z‖₊ : ℝ≥0∞) ∂planeArea := hchange'
    _ ≤ ∫⁻ z in sphereDifferentialDomain .finite E, ENNReal.ofReal ‖a z‖ ∂planeArea :=
      lintegral_mono' (Measure.restrict_mono hBE le_rfl) (by intro z; simp [ofReal_norm])
    _ < ∞ := hmass

open private sphereFinite_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClJump
open private coordinate_inverse_continuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClSection

private theorem finite_map_image {M : Coefficients} (hM : Regular M)
    {F : ℂ → S} {A : Set ℂ}
    (hA : ∀ z ∈ A, mobiusMap M (F z) ≠ sphereInfty) :
    mobiusMap M ⁻¹' (sphereFinite '' ((finiteChart ∘ mobiusMap M ∘ F) '' A)) = F '' A := by
  ext x
  constructor
  · rintro ⟨z, ⟨w, hw, rfl⟩, hz⟩
    exact ⟨w, hw, (mobiusMap_bijective M hM).1 ((finiteChart.left_inv (hA w hw)).symm.trans hz)⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, mem_image_of_mem _ hw, finiteChart.left_inv (hA w hw)⟩

private theorem chartCoefficient_transport {M : Coefficients} (hM : Regular M)
    {V : Set S} {H : S → ℂ}
    (hH : Holomorphic (M := .sphere) (N := .plane) V H)
    {x : S} (hx : x ∈ V) (hfx : mobiusMap M x ≠ sphereInfty) :
    let c := sphereDifferentialChart x
    let T := coordinateMap (M := .sphere) (N := .sphere) c .finite (mobiusMap M)
    let z := sphereCoordinate c x
    let K := H ∘ mobiusMap (inverseCoefficients M) ∘ sphereFinite
    (deriv (H ∘ (sphereCoordinate c).symm) z / H x) ^ 2 =
      (deriv K (finiteChart (mobiusMap M x)) / K (finiteChart (mobiusMap M x))) ^ 2 *
        deriv T z ^ 2 := by
  dsimp only
  let c := sphereDifferentialChart x
  let z := sphereCoordinate c x
  let T := coordinateMap (M := .sphere) (N := .sphere) c .finite (mobiusMap M)
  let B := mobiusMap (inverseCoefficients M) ∘ sphereFinite
  let K := H ∘ B
  have hc : x ∈ (sphereCoordinate c).source := Germs.chart_valid .sphere x
  have hx0 : (sphereCoordinate c).symm z = x := (sphereCoordinate c).left_inv hc
  have hT : T z = finiteChart (mobiusMap M x) := congrArg (finiteChart ∘ mobiusMap M) hx0
  have hB (y : S) (hy : mobiusMap M y ≠ sphereInfty) :
      B (finiteChart (mobiusMap M y)) = y := by
    change mobiusMap (inverseCoefficients M) (finiteChart.symm (finiteChart (mobiusMap M y))) = y
    rw [finiteChart.left_inv hy, (mobiusMap_inverse M hM).1]
  have hBa : Holomorphic (M := .plane) (N := .sphere) univ B :=
    Germs.holomorphic_comp sphereFinite_holomorphic
      (mobiusMap_holomorphic _ (regular_inverseCoefficients M hM)) (mapsTo_univ _ _)
  have hBcont : Continuous B := continuous_iff_continuousAt.mpr fun w => (hBa.2 w trivial).1
  have hBopen : IsOpen (B ⁻¹' V) := hH.1.preimage hBcont
  have hKa := Germs.holomorphic_comp
    (holomorphic_restrict hBa hBopen (subset_univ _)) hH
    (show MapsTo B (B ⁻¹' V) V from fun _ hw => hw)
  have hKd : DifferentiableAt ℂ K (T z) := hKa.2 _ (by
    change B (T z) ∈ V
    rwa [hT, hB x hfx])
  have hg := mobiusMap_holomorphic M hM
  have hTd : DifferentiableAt ℂ T z :=
    (sphereMap_coordinates_analytic hg (mem_univ x) (d := .finite) hc hfx).differentiableAt
  have he : H ∘ (sphereCoordinate c).symm =ᶠ[𝓝 z] K ∘ T := by
    have hzfinite : (mobiusMap M ∘ (sphereCoordinate c).symm) z ≠ sphereInfty := by
      simpa only [Function.comp_apply, hx0] using hfx
    have hnear : ∀ᶠ w in 𝓝 z, mobiusMap M ((sphereCoordinate c).symm w) ≠ sphereInfty :=
      ((hg.2 x trivial).1.comp_of_eq (coordinate_inverse_continuous c).continuousAt hx0).eventually
        ((isOpen_ne (x := sphereInfty)).mem_nhds hzfinite)
    filter_upwards [hnear] with w hw
    exact congrArg H (hB _ hw).symm
  change (deriv (H ∘ (sphereCoordinate c).symm) z / H x) ^ 2 =
    (deriv K _ / K _) ^ 2 * deriv T z ^ 2
  rw [he.deriv_eq, deriv_comp z hKd hTd, hT, show K (finiteChart (mobiusMap M x)) = H x from
    congrArg H (hB x hfx)]
  ring

open private sphere_subset_annulus from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Annulus

/-- Pull the two Cauchy extensions back to a common collar on the sphere. -/
private theorem transported_jumps {d m : ℕ} {f : Rat d} {U : Set S} {r R s : ℝ}
    {φ : ℂ → S} {ψ : S → ℂ} {rot : ℂ}
    (ha : IsRotationAnnulusChart f U m r R φ ψ rot)
    (hs : IsAnnulusContourRadius f m φ r R s)
    {M : Coefficients} (hM : Regular M)
    (hm : ∀ j : Fin m, ∀ x ∈ annulusCycleDomain f φ r R j, mobiusMap M x ≠ sphereInfty)
    (hj : HasCauchyJump (jumpChart (m := m) f φ M) (jumpCoefficient f φ r R M) r R s)
    {E : Set S} (he : MapsTo (mobiusMap M) (annulusContourComplement (m := m) f φ s) E)
    (h : ℂ → ℂ) :
    HasAnnulusQuadraticJumps (m := m) f φ r R s
      (sphereQuadraticPull (U := annulusContourComplement (m := m) f φ s) (mobiusMap M)
        (sphereDifferentialOfCharts
          (cauchyContourSum (jumpChart (m := m) f φ M) (jumpCoefficient f φ r R M) s)
          (h 0) : SphereQuadraticDifferential E)) := by
  classical
  let F₀ := annulusCycleChart (m := m) f φ
  let F := jumpChart (m := m) f φ M
  let J := jumpCoefficient (m := m) f φ r R M
  let a₀ := cauchyContourSum F J s
  let G := annulusContourComplement (m := m) f φ s
  let g := mobiusMap M
  let q₀ : SphereQuadraticDifferential E := sphereDifferentialOfCharts a₀ (h 0)
  have hg := mobiusMap_holomorphic M hM
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg.2 x trivial).1
  have hgG := holomorphic_restrict (M := .sphere) (N := .sphere) hg (ClPush.contourComplement_open ha hs) (subset_univ G)
  have hcycle := annulusCycle_conformal ha
  intro j p hp
  obtain ⟨a, b, hra, has, hsb, hbR, ho, _, L, H, hL, hH, hLa, hHa, hLH, _, _⟩ := hj.2 j
  let W := sphereFinite '' (F j '' roundAnnulus a b)
  let V := g ⁻¹' W
  have hmem {u v : ℝ} (hru : r ≤ u) (hvR : v ≤ R) :
      g ⁻¹' (sphereFinite '' (F j '' roundAnnulus u v)) = F₀ j '' roundAnnulus u v :=
    finite_map_image hM fun w hw => hm j _ ⟨w, ⟨hru.trans_lt hw.1, hw.2.trans_le hvR⟩, rfl⟩
  have hVeq : V = F₀ j '' roundAnnulus a b := hmem hra.le hbR.le
  have hVU : V ⊆ annulusCycleDomain f φ r R j := by
    rw [hVeq]
    exact image_mono fun w hw => ⟨hra.trans hw.1, hw.2.trans hbR⟩
  have hpV : p ∈ V := by
    rw [hVeq]
    obtain ⟨w, hw, rfl⟩ := hp
    exact ⟨w, sphere_subset_annulus has hsb hw, rfl⟩
  have hW : IsOpen W := (OnePoint.isOpenEmbedding_coe :
    Topology.IsOpenEmbedding sphereFinite).isOpenMap _ ho
  have hWf : W ⊆ (sphereCoordinate .finite).source := by
    rintro _ ⟨z, _, rfl⟩
    exact OnePoint.coe_ne_infty z
  have hWmem {z : ℂ} (hz : z ∈ sphereDifferentialDomain .finite W) :
      z ∈ F j '' roundAnnulus a b := by
    obtain ⟨w, hw, heq⟩ := hz
    exact (D12Complex.sphereFinite_injective heq) ▸ hw
  have hV := hW.preimage hgc
  have hgV := holomorphic_restrict (M := .sphere) (N := .sphere) hg hV (subset_univ V)
  let qL : SphereQuadraticDifferential W := coordinateQuadratic .finite L
  let qR : SphereQuadraticDifferential W := coordinateQuadratic .finite H
  refine ⟨V, hVU, sphereQuadraticPull g qL, sphereQuadraticPull g qR, hpV, hV,
    ClPush.pull_holomorphic hgV (fun _ hx => hx) qL
      (coordinateQuadratic_holomorphic hW .finite hWf L (fun _ hz => hL _ (hWmem hz))),
    ClPush.pull_holomorphic hgV (fun _ hx => hx) qR
      (coordinateQuadratic_holomorphic hW .finite hWf H (fun _ hz => hH _ (hWmem hz))), ?_, ?_⟩
  · intro x hx
    have hxW : g x.val ∈ W := x.property
    have hfinite : g x.val ≠ sphereInfty := hWf hxW
    have hxw : g x.val = sphereFinite (finiteChart (g x.val)) := (finiteChart.left_inv hfinite).symm
    have hlocal :
        (x.val ∈ annulusCircleLeft (F₀ j) r s → finiteChart (g x.val) ∈ F j '' roundAnnulus a s) ∧
        (x.val ∈ annulusCircleRight (F₀ j) s R → finiteChart (g x.val) ∈ F j '' roundAnnulus s b) := by
      have hxs : x.val ∈ (F₀ j '' roundAnnulus a b) := by
        rw [← hVeq]
        exact x.property
      obtain ⟨w, hw, hwx⟩ := hxs
      have hwA : w ∈ roundAnnulus r R := ⟨hra.trans hw.1, hw.2.trans hbR⟩
      have hinj : InjOn (F₀ j) (roundAnnulus r R) :=
        (hcycle.2 j).2.2.2.2.2.1.1.injOn
      constructor
      · rintro ⟨v, hv, hvx⟩
        have hwv := hinj hwA ⟨hv.1, hv.2.trans hs.2.1⟩ (hwx.trans hvx.symm)
        exact ⟨w, ⟨hw.1, by simpa only [hwv] using hv.2⟩, congrArg (finiteChart ∘ g) hwx⟩
      · rintro ⟨v, hv, hvx⟩
        have hwv := hinj hwA ⟨hs.1.trans hv.1, hv.2⟩ (hwx.trans hvx.symm)
        exact ⟨w, ⟨by simpa only [hwv] using hv.1, hw.2⟩, congrArg (finiteChart ∘ g) hwx⟩
    constructor
    · intro hside
      rw [pull_coefficient hgV qL hxW, pull_coefficient hgG q₀ (he hx)]
      congr 1
      exact (ofCharts_coefficient L 0 hxW hxw).trans
        ((hLa (hlocal.1 hside)).trans (ofCharts_coefficient a₀ (h 0) (he hx) hxw).symm)
    · intro hside
      rw [pull_coefficient hgV qR hxW, pull_coefficient hgG q₀ (he hx)]
      congr 1
      exact (ofCharts_coefficient H 0 hxW hxw).trans
        ((hHa (hlocal.2 hside)).trans (ofCharts_coefficient a₀ (h 0) (he hx) hxw).symm)
  · intro x
    have hxW : g x.val ∈ W := x.property
    have hfinite : g x.val ≠ sphereInfty := hWf hxW
    have hxw : g x.val = sphereFinite (finiteChart (g x.val)) := (finiteChart.left_inv hfinite).symm
    have hzW : finiteChart (g x.val) ∈ F j '' roundAnnulus a b := hWmem (by
      change sphereFinite (finiteChart (g x.val)) ∈ W
      rwa [← hxw])
    rw [pull_coefficient hgV qL hxW, pull_coefficient hgV qR hxW, ← sub_mul]
    have hf : sphereDifferentialChart (g x.val) = .finite := by
      simp [ClQuadSpec.sphereDifferentialChart, hfinite]
    have hdiff : qL.coefficient ⟨g x.val, hxW⟩ - qR.coefficient ⟨g x.val, hxW⟩ =
        J j (finiteChart (g x.val)) := by
      have hl : qL.coefficient ⟨g x.val, hxW⟩ = L (finiteChart (g x.val)) :=
        ofCharts_coefficient L 0 hxW hxw
      have hr : qR.coefficient ⟨g x.val, hxW⟩ = H (finiteChart (g x.val)) :=
        ofCharts_coefficient H 0 hxW hxw
      rw [hl, hr]
      exact hLH _ hzW
    rw [hdiff, hf]
    exact (chartCoefficient_transport hM (hcycle.2 j).2.2.1 (hVU x.property) hfinite).symm

/-- Off the contours, the full fiber already belongs to the complement. -/
private theorem push_extendByZero {f : S → S} {D : Set S}
    (hpre : f ⁻¹' D ⊆ D) (q : SphereQuadraticDifferential D)
    (ff : ∀ y : (univ : Set S), {x : (univ : Set S) | f x.val = y.val}.Finite)
    (fd : ∀ y : D, {x : D | f x.val = y.val}.Finite) (y : D) :
    (sphereQuadraticPush f (extendByZero q) ff).coefficient ⟨y.val, mem_univ _⟩ =
      (sphereQuadraticPush f q fd).coefficient y := by
  classical
  simp only [sphereQuadraticPush, ClQuadSpec.sphereQuadraticPush]
  symm
  apply Finset.sum_bij (fun x _ => (⟨x.val, mem_univ x.val⟩ : (univ : Set S)))
  · intro x hx
    simpa using hx
  · intro x _ z _ he
    exact Subtype.ext (congrArg (fun x : (univ : Set S) => x.val) he)
  · intro x hx
    have hfx : f x.val = y.val := by simpa using hx
    have hxD := hpre (show f x.val ∈ D from hfx.symm ▸ y.property)
    refine ⟨⟨x.val, hxD⟩, ?_, Subtype.ext rfl⟩
    simpa using hfx
  · intro x _
    rw [extendByZero_apply q x.property]

open private stored_coefficient from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClQuadCalc
open private coefficientIn_congr from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClPush

private theorem side_subset_complement {d m : ℕ} {f : Rat d} {U : Set S} {r R s : ℝ}
    {φ : ℂ → S} {ψ : S → ℂ} {rot : ℂ}
    (ha : IsRotationAnnulusChart f U m r R φ ψ rot)
    (hs : IsAnnulusContourRadius f m φ r R s) (j : Fin m)
    {a b : ℝ} (hra : r ≤ a) (hbR : b ≤ R) (hab : b ≤ s ∨ s ≤ a) :
    annulusCycleChart f φ j '' roundAnnulus a b ⊆
      annulusContourComplement (m := m) f φ s := by
  have hcycle := annulusCycle_conformal ha
  rintro _ ⟨z, hz, rfl⟩ hcont
  obtain ⟨k, w, hw, he⟩ := mem_iUnion.mp hcont
  have hzA : z ∈ roundAnnulus r R := ⟨hra.trans_lt hz.1, hz.2.trans_le hbR⟩
  have hwA := sphere_subset_annulus hs.1 hs.2.1 hw
  by_cases hkj : k = j
  · subst k
    have hzw := (hcycle.2 j).2.2.2.2.2.1.1.injOn hwA hzA he
    have hn : ‖z‖ = s := by simpa [hzw, Metric.mem_sphere, dist_zero_right] using hw
    exact hab.elim (fun h => (hz.2.trans_le h).ne hn)
      (fun h => (h.trans_lt hz.1).ne hn.symm)
  · exact Set.disjoint_left.mp (hcycle.1 hkj)
      (show annulusCycleChart f φ k w ∈ annulusCycleDomain f φ r R k from ⟨w, hwA, rfl⟩)
      (by
        change ClAnnulusdefsSpec.annulusCycleChart f φ k w ∈ _
        rw [he]
        exact ⟨z, hzA, rfl⟩)

private theorem tendsto_side {D V A : Set S} {q : SphereQuadraticDifferential D}
    {Q : SphereQuadraticDifferential V} (hQ : sphereQuadraticHolomorphic Q)
    {p : S} (hp : p ∈ V) (hA : A ⊆ D)
    (hEq : ∀ x : V, ∀ (hx : x.val ∈ D), x.val ∈ A →
      Q.coefficient x = q.coefficient ⟨x.val, hx⟩) :
    let c := sphereDifferentialChart p
    Tendsto (sphereDifferentialIn c (extendByZero q))
      (𝓝[sphereDifferentialDomain c A] (sphereCoordinate c p))
      (𝓝 (Q.coefficient ⟨p, hp⟩)) := by
  dsimp only
  let c := sphereDifferentialChart p
  let z := sphereCoordinate c p
  have hs : (sphereCoordinate c).symm z = p :=
    (sphereCoordinate c).left_inv (Germs.chart_valid .sphere p)
  have hz : z ∈ sphereDifferentialDomain c V := by
    change (sphereCoordinate c).symm z ∈ V
    rwa [hs]
  have hcont := ((hQ c).2 z hz).continuousAt
  have hlim : Tendsto (sphereDifferentialIn c Q) (𝓝[sphereDifferentialDomain c A] z)
      (𝓝 (Q.coefficient ⟨p, hp⟩)) := by
    rw [← stored_coefficient Q ⟨p, hp⟩]
    exact hcont.continuousWithinAt
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin, (mem_nhdsWithin_of_mem_nhds ((hQ c).1.mem_nhds hz) :
        sphereDifferentialDomain c V ∈ 𝓝[sphereDifferentialDomain c A] z)] with w hw hwV
  exact coefficientIn_congr _ _ hwV (mem_univ _) ((hEq ⟨_, hwV⟩ (hA hw) hw).trans
    (extendByZero_apply q (hA hw)).symm)

private theorem jumps_obstruct_invariance {d m : ℕ} {f : Rat d} {U : Set S}
    {r R s : ℝ} {φ : ℂ → S} {ψ : S → ℂ} {rot : ℂ}
    (hd : 2 ≤ d) (ha : IsRotationAnnulusChart f U m r R φ ψ rot)
    (hs : IsAnnulusContourRadius f m φ r R s)
    (q : SphereQuadraticDifferential (annulusContourComplement (m := m) f φ s))
    (hq : sphereQuadraticHolomorphic q)
    (hj : HasAnnulusQuadraticJumps f φ r R s q)
    (hmass : sphereQuadraticMeasure (extendByZero q) univ < ∞)
    (hc : ∀ x, x.val ∈ criticalSet univ f.val → q.coefficient x = 0)
    (hsimple : ∀ x ∈ criticalSet univ f.val, localDegree f.val x = 2) : False := by
  let D := annulusContourComplement (m := m) f φ s
  let Q := extendByZero q
  have fibers {W : Set S} (y : W) : {x : W | f.val x.val = y.val}.Finite :=
    (rat_fibers_finite f y.val).preimage Subtype.val_injective.injOn
  have hinv := annulusQuadratic_aeInvariant ha hs Q fibers (by
    intro y hy hreg
    have hyD : y.val ∈ D := hy
    rw [show y = (⟨y.val, mem_univ _⟩ : (univ : Set S)) from Subtype.ext rfl,
      push_extendByZero (ClPush.preimage_contourComplement ha hs) q fibers fibers ⟨y.val, hyD⟩,
      extendByZero_apply q hyD]
    exact annulusQuadratic_push_eq ha hs hsimple q hq hj hc fibers ⟨y.val, hyD⟩ hreg)
  have hzero := annulusQuadratic_noJump hd ha hs Q fibers
    (by
      change sphereQuadraticHolomorphic (ClQuadSpec.sphereDifferentialRestrict
        (extendByZero q) (subset_univ D))
      rw [extendByZero_restrict]
      exact hq) hmass hinv
  let j : Fin m := ⟨0, ha.1.2.1⟩
  let w : ℂ := (s : ℂ)
  have hws : w ∈ Metric.sphere (0 : ℂ) s := by
    simp [w, Complex.norm_real,
      abs_of_nonneg (ha.2.1.trans hs.1.le)]
  let p := annulusCycleChart f φ j w
  have hp : p ∈ annulusCircle (annulusCycleChart f φ j) s := mem_image_of_mem _ hws
  obtain ⟨V, hVU, L, H, hpV, _, hL, hH, he, hjump⟩ := hj j p hp
  let c := sphereDifferentialChart p
  let z := sphereCoordinate c p
  have hcz : (sphereCoordinate c).symm z = p :=
    (sphereCoordinate c).left_inv (Germs.chart_valid .sphere p)
  have hl := tendsto_side hL hpV (side_subset_complement ha hs j le_rfl hs.2.1.le (Or.inl le_rfl))
    (fun x hx ha => (he x hx).1 ha)
  have hh := tendsto_side hH hpV (side_subset_complement ha hs j hs.1.le le_rfl (Or.inr le_rfl))
    (fun x hx ha => (he x hx).2 ha)
  have hsame := (hzero.2 j).2.2 c z (hcz.symm ▸ hp) _ _ hl hh
  have hnonzero := (annulusQuadratic_invariant ha j).2.1 ⟨p, hVU hpV⟩
  exact hnonzero ((hjump ⟨p, hpV⟩).symm.trans (sub_eq_zero.mpr hsame))

/-- The parameter-tangent functional in Claim 18.8 is nonzero. -/
theorem _root_.YeChenII.annulusRotationFunctional_nonzero : ParamDriftSpec.annulusRotationFunctional_nonzero_type := by
  classical
  intro d B t U m r R s φ ψ rot ha hs
  by_contra! hz
  let f := B.rat t
  have hd := B.degree_ge_two
  obtain ⟨M, hM, hcrit, hm, hj, _, hcv, h, hah, he, hmass⟩ :=
    annulusCauchyMoments hd ha hs hz
  let G := annulusContourComplement (m := m) f φ s
  let g := mobiusMap M
  let E := mobiusMap (inverseCoefficients M) ⁻¹' G
  let F := jumpChart (m := m) f φ M
  let J := jumpCoefficient (m := m) f φ r R M
  let C := ⋃ j, F j '' Metric.sphere (0 : ℂ) s
  let a := cauchyContourSum F J s
  have hg := mobiusMap_holomorphic M hM
  have hmap : MapsTo g G E := fun x hx => by
    change mobiusMap (inverseCoefficients M) (g x) ∈ G
    rwa [(mobiusMap_inverse M hM).1]
  have hG := ClPush.contourComplement_open ha hs
  have hE : IsOpen E := hG.preimage (continuous_iff_continuousAt.mpr fun x =>
    ((mobiusMap_holomorphic _ (regular_inverseCoefficients M hM)).2 x trivial).1)
  have hC : sphereDifferentialDomain .finite E = Cᶜ := by
    ext z
    change (mobiusMap (inverseCoefficients M) (sphereFinite z) ∈ G) ↔ z ∉ C
    have heq (j : Fin m) :
        mobiusMap (inverseCoefficients M) (sphereFinite z) ∈
            annulusCircle (annulusCycleChart f φ j) s ↔ z ∈ F j '' Metric.sphere (0 : ℂ) s := by
      change mobiusMap (inverseCoefficients M) (sphereFinite z) ∈
        (ClAnnulusdefsSpec.annulusCycleChart f φ j '' Metric.sphere (0 : ℂ) s) ↔ _
      rw [← finite_map_image hM (fun w hw => hm j _ (mem_image_of_mem _
        (sphere_subset_annulus hs.1 hs.2.1 hw)))]
      change mobiusMap M (mobiusMap (inverseCoefficients M) (sphereFinite z)) ∈
        (sphereFinite '' (F j '' Metric.sphere (0 : ℂ) s)) ↔ _
      rw [(mobiusMap_inverse M hM).2]
      exact ⟨fun ⟨w, hw, hwz⟩ => (D12Complex.sphereFinite_injective hwz) ▸ hw,
        fun hz => mem_image_of_mem _ hz⟩
    simp only [G, ClPushSpec.annulusContourComplement, mem_compl_iff, C, mem_iUnion]
    exact not_congr (exists_congr heq)
  let q₀ : SphereQuadraticDifferential E := sphereDifferentialOfCharts a (h 0)
  let q := sphereQuadraticPull (U := G) g q₀
  apply jumps_obstruct_invariance hd ha hs q
  · apply ClPush.pull_holomorphic (holomorphic_restrict (M := .sphere) (N := .sphere) hg hG (subset_univ G)) hmap
    exact ofCharts_holomorphic hE (hC.symm ▸ hj.1) hah he
  · exact transported_jumps ha hs hM hm hj hmap h
  · exact pull_mass_lt_top hG hM hmap (hC.symm ▸ hmass)
  · intro x hx
    rw [pull_coefficient (holomorphic_restrict (M := .sphere) (N := .sphere) hg hG (subset_univ G)) q₀ (hmap x.property)]
    have hf := hcrit x.val hx
    have heq : g x.val = sphereFinite (finiteChart (g x.val)) := (finiteChart.left_inv hf).symm
    have hz₀ := hcv x.val hx
    change OnePoint.elim (g x.val) (h 0) a * _ = 0
    rw [show OnePoint.elim (g x.val) (h 0) a = a (finiteChart (g x.val)) from
      congrArg (fun y => OnePoint.elim y (h 0) a) heq, show a (finiteChart (g x.val)) = 0 from hz₀,
      zero_mul]
  · intro x hx
    change x ∈ DegreeDefsSpec.criticalSet univ (ClBallSpec.ratOnBall
      B.degree_ge_two B.chart B.ball_subset_chart t).val at hx
    rw [← B.critical_exhaustive t] at hx
    obtain ⟨i, rfl⟩ := hx
    exact B.critical_simple t i

end ParamDrift
end YeChenII
