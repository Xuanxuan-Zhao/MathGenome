import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.EnMain
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.IndRegular
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.EnReduction
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.EnExpansion
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Four
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Field
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.IndRegular
open Set MeasureTheory Function

noncomputable section

namespace YeChenII

open DiskSpec (S sphereFinite planeArea sphericalArea)
open RatdefsSpec (Rat ratTopology ratIterate)
open CoefficientSpec (SphereCoefficient SphereCoefficientRegular sphereCoefficientIn
  planeBeltramiPull)
open ClHyperSpec (Hyperbolic)
open ClOntoSpec (HasContinuousNonvanishingRepresentative)
open GermSpec (Holomorphic)
open private homeChart homeChart_equiv from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private standard_conformal inverse_chart_holomorphic inverse_chart_nonconstant
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Null
open private standard_pull from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClWinding

local instance (d : ℕ) : TopologicalSpace (Rat d) := ratTopology d

private theorem exists_continuous_patch {U : Set S} {ν : SphereCoefficient U}
    {μ : SphereCoefficient univ} (hne : U.Nonempty) (hreg : SphereCoefficientRegular ν)
    (hμν : (μ : S → ℂ) =ᵐ[sphericalArea.restrict U] (ν : S → ℂ)) :
    ∃ V : Set S, IsOpen V ∧ V.Nonempty ∧ HasContinuousNonvanishingRepresentative μ V := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨V, g, u, hpV, hVU, hg, hν⟩ := hreg.2 p hp
  have hF : Holomorphic (M := .sphere) (N := .sphere) V (sphereFinite ∘ g) := hg.1
  have hV : IsOpen V := hg.1.1
  have hμ : (μ : S → ℂ) =ᵐ[sphericalArea.restrict V]
      CoefficientLawsSpec.coefficientPull (M := .sphere) (N := .sphere)
        (sphereFinite ∘ g) (fun _ => (u : ℂ)) := by
    rw [coefficientPull_coordinates.2.2]
    have hμνV : (μ : S → ℂ) =ᵐ[sphericalArea.restrict V] (ν : S → ℂ) :=
      ae_restrict_of_ae_restrict_of_subset hVU hμν
    exact hμνV.trans hν
  refine ⟨V, hV, ⟨p, hpV⟩, ?_⟩
  intro c
  let e := homeChart (M := .sphere) c
  let E := e.restrOpen V hV
  have ht : E.target = (D12Complex.sphereCoordinate c).target ∩
      (D12Complex.sphereCoordinate c).symm ⁻¹' V := by
    change (e.toPartialEquiv.restr V).target = _
    rw [PartialEquiv.restr_target, homeChart_equiv]
    rfl
  have hchart : Holomorphic (M := .plane) (N := .sphere) E.target E.symm :=
    inverse_chart_holomorphic E (fun x hx =>
      ⟨hx, (standard_conformal (M := .sphere) c (x := x) hx.1).2⟩)
  have hm : MapsTo E.symm E.target V := fun z hz => (E.map_target hz).2
  let G := g ∘ E.symm
  have hG : D12Complex.HolomorphicOn E.target G :=
    Germs.holomorphic_comp (N := .sphere) hchart
      (show Holomorphic (M := .sphere) (N := .plane) V g from hg.1) hm
  have hi : InjOn G E.target := hg.2.comp E.symm.injOn hm
  have hd : ∀ z ∈ E.target, deriv G z ≠ 0 := by
    intro z hz
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hG.1.mem_nhds hz)
    exact D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero
      (Metric.ball z r) G
      ⟨Metric.nonempty_ball.mpr hr, Metric.isOpen_ball, (convex_ball z r).isPreconnected⟩
      ⟨Metric.isOpen_ball, fun w hw => hG.2 w (hsub hw)⟩ (hi.mono hsub) z
      (Metric.mem_ball_self hr)
  have hdif : DifferentiableOn ℂ G E.target :=
    fun z hz => (hG.2 z hz).differentiableWithinAt
  have hc : ContinuousOn (deriv G) E.target :=
    (hdif.analyticOnNhd hG.1).deriv.continuousOn
  have hu : (u : ℂ) ≠ 0 := norm_ne_zero_iff.mp (u.property.trans_ne one_ne_zero)
  have hcomp := coefficientPull_comp (fun _ : S => (u : ℂ))
    hchart (inverse_chart_nonconstant E) hF hm
  have hcongr := coefficientPull_ae hchart (inverse_chart_nonconstant E) hV hm hμ
  have hpull : CoefficientLawsSpec.coefficientPull (M := .plane) (N := .sphere)
      ((sphereFinite ∘ g) ∘ E.symm) (fun _ => (u : ℂ)) =
      planeBeltramiPull G (fun _ => (u : ℂ)) := by
    rw [coefficientPull_coordinates.2.1]
    have hfin : DiskSpec.finiteChart ∘ ((sphereFinite ∘ g) ∘ E.symm) = G :=
      funext fun z => D12Complex.finiteCoordinate_sphereFinite (G z)
    funext z
    have hfinite : ((sphereFinite ∘ g) ∘ E.symm) z ≠ DiskSpec.sphereInfty :=
      OnePoint.coe_ne_infty _
    simp only [CoefficientSpec.planeSphereBeltramiPull, CoefficientSpec.planeSphereBeltramiFactor,
      hfinite, ite_false, hfin, CoefficientSpec.planeBeltramiPull,
      CoefficientSpec.beltramiPullValue, one_mul]
  change ∃ η, ContinuousOn η ((D12Complex.sphereCoordinate c).target ∩
    (D12Complex.sphereCoordinate c).symm ⁻¹' V) ∧
    (∀ z ∈ ((D12Complex.sphereCoordinate c).target ∩
      (D12Complex.sphereCoordinate c).symm ⁻¹' V), η z ≠ 0) ∧
    sphereCoefficientIn c μ =ᵐ[planeArea.restrict
      ((D12Complex.sphereCoordinate c).target ∩ (D12Complex.sphereCoordinate c).symm ⁻¹' V)] η
  rw [← ht]
  refine ⟨planeBeltramiPull G (fun _ => (u : ℂ)), ?_, ?_, ?_⟩
  · exact continuousOn_const.mul ((continuous_star.comp_continuousOn hc).div hc hd)
  · intro z hz
    exact mul_ne_zero hu (div_ne_zero (star_ne_zero.mpr (hd z hz)) (hd z hz))
  · rw [← standard_pull c]
    change CoefficientLawsSpec.coefficientPull (M := .plane) (N := .sphere) E.symm
      (μ : S → ℂ) =ᵐ[_] _
    exact hcongr.trans (hcomp.symm.trans (Filter.EventuallyEq.of_eq hpull))

private theorem normalized_ne_zero {μ : SphereCoefficient univ} (hμ : μ ≠ 0) :
    normalizeSphereCoefficient μ ≠ 0 := by
  intro h
  apply hμ
  apply AEEqFun.ext
  have hz : (⇑(0 : SphereCoefficient univ)) =ᵐ[sphericalArea.restrict univ]
      (fun _ : S => (0 : ℂ)) := AEEqFun.coeFn_zero
  have hn := (normalizeSphereCoefficient_ae μ).filter_mono (ae_restrict_le (s := univ))
  filter_upwards [hz, hn] with z hz hn
  have hzero : normalizeSphereCoefficient μ z = 0 := by
    rw [h]
    exact hz
  exact (hn.1.mp hzero).trans hz.symm

/-- Density and openness assuming regularity of nonzero normalized Julia fields. -/
theorem hyperbolic_open_and_dense_conditional
    (regularJuliaField : IndRegularSpec.regularJuliaField_type) :
    EnMainSpec.hyperbolic_open_and_dense_type := by
  classical
  intro d hd
  refine ⟨(hyperbolic_open_and_expanding d hd).1, dense_iff_inter_open.mpr ?_⟩
  intro U hU hne
  by_contra hempty
  have hno : ∀ f ∈ U, ¬ Hyperbolic f := fun f hf hh => hempty ⟨f, hf, hh⟩
  obtain ⟨f, _, hrelations, ν, hν, hνne⟩ := parameterReduction hd U hU hne hno
  let μ := normalizeSphereCoefficient ν
  have hμ := normalizeJuliaField hd f ν hν
  obtain ⟨W, η, hW, hη, hμη⟩ := regularJuliaField hd f μ hμ (normalized_ne_zero hνne)
  obtain ⟨V, hV, hVne, hrep⟩ := exists_continuous_patch hW hη hμη
  obtain ⟨_, _, _, B, _, _, _, _, _, _, _, _, _, _, _, _, hcard, horbits⟩ :=
    four hd f μ V hμ.1 hV hVne hrep
  obtain ⟨c, _, _, hc, _⟩ := rat_exists_two_critical hd f
  let orbit : Fin 5 → ↥B := fun i =>
    ⟨ratIterate f (i.val + 1) c, horbits c hc (i.val + 1) (Nat.succ_pos _)⟩
  have hinj : Injective orbit := by
    intro i j hij
    have heq := hrelations
      (a₁ := (⟨c, hc⟩, i.val + 1)) (a₂ := (⟨c, hc⟩, j.val + 1))
      (congrArg Subtype.val hij)
    exact Fin.ext (Nat.add_right_cancel (congrArg Prod.snd heq))
  have hle := Fintype.card_le_of_injective orbit hinj
  simp [hcard] at hle

end YeChenII

theorem _root_.«YeChenII».«hyperbolic_open_and_dense» : _root_.«YeChenII».«EnMainSpec».«hyperbolic_open_and_dense_type» :=
  @_root_.«YeChenII».«hyperbolic_open_and_dense_conditional» (@_root_.«YeChenII».«regularJuliaField»)
