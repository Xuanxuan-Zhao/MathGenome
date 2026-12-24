import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.IndRegular
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClForward
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Field
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Four
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Multiplier
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Quotient
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.IndRegular
noncomputable section

namespace YeChenII

open Set Filter MeasureTheory Function
open GermSpec (Model Holomorphic ComponentwiseNonconstant)
open ClOntoSpec (HasContinuousNonvanishingRepresentative)
open CoefficientLawsSpec CoefficientSpec
open D12Complex.Mobius

open private homeChart homeChart_equiv from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private standard_conformal inverse_chart_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Null
open private standard_pull angularModel_congr nonconstant_of_injOn injective_degree_one
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClWinding
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClFold
open private rat_nonconstant_component from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClQuadCalc

private theorem regular_field_patch {v : SphereCoefficient univ} {U : Set S}
    {ν : SphereCoefficient U} (hUn : U.Nonempty) (hreg : SphereCoefficientRegular ν)
    (heq : (v : S → ℂ) =ᵐ[sphericalArea.restrict U] (ν : S → ℂ)) :
    ∃ V : Set S, IsOpen V ∧ V.Nonempty ∧ HasContinuousNonvanishingRepresentative v V := by
  obtain ⟨x, hx⟩ := hUn
  obtain ⟨V, g, u, hxV, hVU, hg, hν⟩ := hreg.2 x hx
  have hgH : Holomorphic (M := .sphere) (N := .plane) V g := hg.1
  have hV := ((Germs.holomorphic_iff (M := .sphere) (N := .plane) V g).mp hgH).1
  have hp : (v : S → ℂ) =ᵐ[sphericalArea.restrict V]
      CoefficientLawsSpec.coefficientPull (M := .sphere) (N := .sphere) (sphereFinite ∘ g) (fun _ => (u : ℂ)) :=
    (heq.filter_mono (ae_mono (Measure.restrict_mono hVU le_rfl))).trans
      (by simpa only [coefficientPull_coordinates.2.2] using hν)
  refine ⟨V, hV, ⟨x, hxV⟩, fun c => ?_⟩
  let e := homeChart (M := .sphere) c
  let W := e.target ∩ e.symm ⁻¹' V
  have he : e.toPartialEquiv = D12Complex.sphereCoordinate c := homeChart_equiv (M := .sphere) c
  change ∃ q : ℂ → ℂ, ContinuousOn q ((D12Complex.sphereCoordinate c).target ∩
    (D12Complex.sphereCoordinate c).symm ⁻¹' V) ∧
    (∀ z ∈ (D12Complex.sphereCoordinate c).target ∩
      (D12Complex.sphereCoordinate c).symm ⁻¹' V, q z ≠ 0) ∧
    sphereCoefficientIn c v =ᵐ[planeArea.restrict ((D12Complex.sphereCoordinate c).target ∩
      (D12Complex.sphereCoordinate c).symm ⁻¹' V)] q
  rw [← he]
  change ∃ q : ℂ → ℂ, ContinuousOn q W ∧ (∀ z ∈ W, q z ≠ 0) ∧
    sphereCoefficientIn c v =ᵐ[planeArea.restrict W] q
  have hW := e.isOpen_inter_preimage_symm hV
  have hE : Holomorphic (M := .plane) (N := .sphere) W e.symm :=
    holomorphic_restrict (inverse_chart_holomorphic e (fun _ hz => standard_conformal (M := .sphere) c hz))
      hW inter_subset_left
  have hiE : InjOn e.symm W := e.symm.injOn.mono inter_subset_left
  have hnE := nonconstant_of_injOn hW (fun z : ℂ => not_isOpen_singleton z) hiE
  have hmE : MapsTo e.symm W V := fun _ hz => hz.2
  let l := g ∘ e.symm
  have hl : Holomorphic (M := .plane) (N := .plane) W l :=
    Germs.holomorphic_comp hE hgH hmE
  have hli : InjOn l W := hg.2.comp hiE hmE
  have hln := nonconstant_of_injOn hW (fun z : ℂ => not_isOpen_singleton z) hli
  have hD : ∀ z ∈ W, deriv l z ≠ 0 := by
    intro z hz
    have hdeg := injective_degree_one hl hln hli hz
    have hcrit := (Germs.derivative_order () () hl hln hz (mem_univ _) (mem_univ _)).2
    intro hzero
    have hc := hcrit.mpr hzero
    have hgt : 1 < GermSpec.degree (M := .plane) (N := .plane) l z := hc.2
    omega
  have hdiff : DifferentiableOn ℂ l W := fun z hz => (hl.2 z hz).differentiableWithinAt
  have hDc := (hdiff.analyticOnNhd hW).deriv.continuousOn
  let q := fun z => beltramiPullValue (deriv l z) (u : ℂ)
  refine ⟨q, ?_, ?_, ?_⟩
  · exact continuousOn_const.mul ((continuous_star.continuousOn.comp hDc (mapsTo_univ _ _)).div hDc hD)
  · intro z hz
    exact mul_ne_zero (by
      have hu : ‖(u : ℂ)‖ = 1 := u.property
      exact fun h => by simp [h] at hu) (div_ne_zero (star_ne_zero.mpr (hD z hz)) (hD z hz))
  rw [← standard_pull]
  have hgS : Holomorphic (M := .sphere) (N := .sphere) V (sphereFinite ∘ g) := hg.1
  refine (coefficientPull_ae hE hnE hV hmE hp).trans
    ((coefficientPull_comp (fun _ => (u : ℂ)) hE hnE hgS hmE).symm.trans ?_)
  apply Eventually.of_forall
  intro z
  rw [coefficientPull_coordinates.2.1]
  have hchart : finiteChart ∘ ((sphereFinite ∘ g) ∘ e.symm) = l :=
    funext fun z => D12Complex.finiteCoordinate_sphereFinite _
  simp [q, CoefficientSpec.planeSphereBeltramiPull, CoefficientSpec.planeSphereBeltramiFactor,
    CoefficientSpec.beltramiPullValue, hchart, Function.comp_apply, D12Complex.sphereFinite,
    D12Complex.sphereInfty]

private theorem movable_infinity (A : Finset S) :
    ∃ M : Coefficients, Regular M ∧ mobiusMap M sphereInfty ∉ A := by
  classical
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset A
  induction x using OnePoint.rec with
  | infty =>
      exact ⟨1, by simp [Regular], by rw [mobiusMap_one]; exact hx⟩
  | coe z =>
      let M : Coefficients := !![z, 1; 1, 0]
      have hM : Regular M := by simp [M, Regular, Matrix.det_fin_two]
      refine ⟨M, hM, ?_⟩
      have hc : M 1 0 ≠ 0 := by simp [M]
      rw [show sphereInfty = D12Complex.sphereInfty from rfl, (mobiusMap_infty M).1 hc]
      simpa [M, spherePair, D12Complex.sphereFinite] using hx

private theorem conjugate_rational {d : ℕ} (f : Rat d) (M : Coefficients) (hM : Regular M) :
    ∃ g : Rat d, Semiconj (mobiusMap M) g.val f.val := by
  obtain ⟨r, hr⟩ := (degree_one_iff_mobius (mobiusMap M)).mpr ⟨M, hM, rfl⟩
  obtain ⟨s, hs⟩ := (degree_one_iff_mobius (mobiusMap (inverseCoefficients M))).mpr
    ⟨inverseCoefficients M, regular_inverseCoefficients M hM, rfl⟩
  obtain ⟨t, ht⟩ := rat_comp f r
  obtain ⟨g, hg⟩ := rat_comp s t
  have hex : ∃ e : ℕ, e = d ∧
      ∃ g : Rat e, g.val = mobiusMap (inverseCoefficients M) ∘ f.val ∘ mobiusMap M :=
    ⟨_, by simp, g, by rw [hg, ht, hr, hs]⟩
  obtain ⟨e, he, g', h⟩ := hex
  subst e
  exact ⟨g', fun x => by rw [h]; exact (mobiusMap_inverse M hM).2 _⟩

private theorem conjugate_fatou_empty {d : ℕ} (hd : 2 ≤ d) {f g : Rat d}
    {m : S → S} (hm : Continuous m) (hb : Bijective m) (hc : Semiconj m g.val f.val)
    (honto : ∀ V : Set S, IsOpen V → V.Nonempty → (⋃ n : ℕ, ratIterate f n '' V) = univ) :
    DynSpec.fatouSet g = ∅ := by
  by_contra hne
  have hF : (DynSpec.fatouSet g).Nonempty := nonempty_iff_ne_empty.mpr hne
  have hpre : ∀ n : ℕ, (ratIterate g n) ⁻¹' DynSpec.fatouSet g = DynSpec.fatouSet g := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change (g.val^[n + 1]) ⁻¹' DynSpec.fatouSet g = _
      rw [iterate_succ']
      change (ratIterate g n) ⁻¹' (g.val ⁻¹' DynSpec.fatouSet g) = _
      rw [fatouSet_preimage g, ih]
  obtain ⟨y, hy⟩ := juliaSet_nonempty g hd
  have hopen : IsOpenMap m := by
    let e : S ≃ S := Equiv.ofBijective m hb
    exact (Continuous.homeoOfEquivCompactToT2 (f := e) hm).isOpenMap
  have h := honto (m '' DynSpec.fatouSet g) (hopen _ (fatouSet_open g)) (hF.image m)
  obtain ⟨n, z, ⟨x, hx, rfl⟩, hz⟩ := mem_iUnion.mp (show m y ∈ ⋃ n : ℕ,
    ratIterate f n '' (m '' DynSpec.fatouSet g) by rw [h]; exact mem_univ _)
  have hxy : ratIterate g n x = y := hb.1 ((hc.iterate_right n x).trans hz)
  exact hy (hxy ▸ (show ratIterate g n x ∈ DynSpec.fatouSet g by
    change x ∈ (ratIterate g n) ⁻¹' DynSpec.fatouSet g
    rwa [hpre]))

private theorem finite_branch_set (A : Finset S) (M : Coefficients) (hM : Regular M)
    (hInfty : mobiusMap M sphereInfty ∉ A) :
    ∃ B : Finset ℂ, B.card = A.card ∧
      ∀ x : S, x ∈ sphereFinite '' (B : Set ℂ) ↔ mobiusMap M x ∈ A := by
  classical
  let C := A.map (Equiv.ofBijective _ (mobiusMap_bijective _ (regular_inverseCoefficients M hM))).toEmbedding
  have hC (x : S) : x ∈ C ↔ mobiusMap M x ∈ A := by
    have hI := mobiusMap_inverse M hM
    simp only [C, Finset.mem_map, Equiv.toEmbedding_apply, Equiv.ofBijective_apply]
    exact ⟨fun ⟨y, hy, hey⟩ => by rw [← hey, hI.2]; exact hy,
      fun hx => ⟨mobiusMap M x, hx, hI.1 x⟩⟩
  let B := C.image finiteChart
  have hCfin (x : S) (hx : x ∈ C) : sphereFinite (finiteChart x) = x := by
    induction x using OnePoint.rec with
    | infty => exact (hInfty ((hC _).mp hx)).elim
    | coe z => exact congrArg sphereFinite (D12Complex.finiteCoordinate_sphereFinite z)
  refine ⟨B, ?_, fun x => ?_⟩
  · rw [Finset.card_image_of_injOn (fun x hx y hy hxy =>
      (hCfin x hx).symm.trans ((congrArg sphereFinite hxy).trans (hCfin y hy))),
      Finset.card_map]
  · rw [← hC]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      rwa [hCfin y hy]
    · intro hx
      exact ⟨finiteChart x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, hCfin x hx⟩

private theorem quartic_of_finset (B : Finset ℂ) (hB : B.card = 4) :
    ∃ s : ClCurveSpec.Roots, ClLiftSpec.quarticDifferential s = ClQratioSpec.branchQuadratic B := by
  classical
  let e := Fintype.equivFinOfCardEq (α := ↥B) (by simpa using hB)
  let s : ClCurveSpec.Roots := e.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hs : Finset.univ.map s = B := by
    ext z
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).property
    · intro hz
      exact ⟨e ⟨z, hz⟩, congrArg Subtype.val (e.symm_apply_apply ⟨z, hz⟩)⟩
  refine ⟨s, ?_⟩
  have hp (z : ℂ) : ClQratioSpec.branchPolynomial B z = ClCurveSpec.quartic s z := by
    unfold ClQratioSpec.branchPolynomial ClCurveSpec.quartic
    rw [← hs, Finset.prod_map]
  simp only [ClLiftSpec.quarticDifferential, ClQratioSpec.branchQuadratic, hp, one_div]

set_option maxHeartbeats 600000 in
private theorem pull_conjugate_field {d : ℕ} (hd : 2 ≤ d) {f g : Rat d}
    (M : Coefficients) (hM : Regular M) (hconj : Semiconj (mobiusMap M) g.val f.val)
    (hF : DynSpec.fatouSet g = ∅) {v : SphereCoefficient univ}
    (hv : NormalizedJuliaField hd f v) (hvne : v ≠ 0) :
    ∃ w : SphereCoefficient univ, NormalizedJuliaField hd g w ∧ w ≠ 0 ∧
      (w : S → ℂ) =ᵐ[sphericalArea.restrict univ]
        CoefficientLawsSpec.coefficientPull (M := .sphere) (N := .sphere) (mobiusMap M) v := by
  let m := mobiusMap M
  let mi := mobiusMap (inverseCoefficients M)
  have hm : Holomorphic (M := .sphere) (N := .sphere) univ m := mobiusMap_holomorphic M hM
  have hmi : Holomorphic (M := .sphere) (N := .sphere) univ mi :=
    mobiusMap_holomorphic _ (regular_inverseCoefficients M hM)
  have hnc {q : S → S} (hq : Injective q) : ComponentwiseNonconstant univ q := by
    intro x _ h
    obtain ⟨y, hy⟩ := exists_ne x
    exact hy (hq (h (by simp [connectedComponentIn_univ])))
  have hmn := hnc (mobiusMap_bijective M hM).1
  have hmin := hnc (mobiusMap_inverse M hM).2.injective
  have hmeas := coefficientPull_measurable hm
  let w : SphereCoefficient univ := weightedCoefficientPull m _ hmeas.1 hmeas.2 v
  have hw : (w : S → ℂ) =ᵐ[sphericalArea.restrict univ]
      CoefficientLawsSpec.coefficientPull (M := .sphere) (N := .sphere) m v :=
    coefficientClassPull_ae hmeas.1 hmeas.2 v v hm hmn isOpen_univ (mapsTo_univ _ _) EventuallyEq.rfl
  refine ⟨w, (normalizedJuliaField_iff hd g w).mpr ⟨?_, ?_, ?_⟩, ?_, hw⟩
  · have hQ := Null.pullback_area hm hmn sphereInfty
    simp only [piecewise_univ, Measure.restrict_univ] at hQ
    have hvn : ∀ᵐ x ∂sphericalArea, ‖v x‖ = 0 ∨ ‖v x‖ = 1 := by
      simpa only [CoefficientSpec.CoefficientNormalized, Measure.restrict_univ] using hv.2
    have hn := hQ.ae hvn
    have hnorm := (coefficientPull_norm (V := univ) v hm hmn isOpen_univ (mapsTo_univ _ _)).1
    change ∀ᵐ z ∂sphericalArea.restrict univ, ‖w z‖ = 0 ∨ ‖w z‖ = 1
    filter_upwards [hw, hnorm, ae_restrict_of_ae hn] with z hz hzn hzv
    rw [hz, hzn]
    exact hzv
  · have hi := hv.1.2.1
    change CoefficientSpec.sphereBeltramiPull f.val v =ᵐ[sphericalArea.restrict univ] (v : S → ℂ) at hi
    rw [← coefficientPull_coordinates.2.2] at hi
    change CoefficientSpec.sphereBeltramiPull g.val w =ᵐ[sphericalArea.restrict univ] (w : S → ℂ)
    rw [← coefficientPull_coordinates.2.2]
    have hfH : Holomorphic (M := .sphere) (N := .sphere) univ f.val := rat_holomorphic f
    have hgH : Holomorphic (M := .sphere) (N := .sphere) univ g.val := rat_holomorphic g
    refine (coefficientPull_ae hgH (rat_nonconstant_component g) isOpen_univ
      (mapsTo_univ _ _) hw).trans ?_
    refine (coefficientPull_comp v hgH (rat_nonconstant_component g) hm
      (mapsTo_univ _ _)).symm.trans ?_
    rw [show m ∘ g.val = f.val ∘ m from funext hconj]
    have hcomp := coefficientPull_comp v hm hmn hfH (mapsTo_univ _ _)
    have hpull := coefficientPull_ae (M := .sphere) (N := .sphere)
      hm hmn isOpen_univ (mapsTo_univ _ _) hi
    exact hcomp.trans (hpull.trans hw.symm)
  · simp [hF]
  · intro hzero
    have hz : (w : S → ℂ) =ᵐ[sphericalArea.restrict univ] (fun _ => 0) := by
      rw [hzero]
      exact AEEqFun.coeFn_zero
    have hp := coefficientPull_ae hmi hmin isOpen_univ (mapsTo_univ _ _) (hw.symm.trans hz)
    have hback := coefficientPull_inverse v hm hmi (mapsTo_univ _ _)
      (fun x _ => (mobiusMap_inverse M hM).2 x)
    apply hvne
    apply AEEqFun.ext
    exact (hback.symm.trans hp).trans (by
      have hz' : CoefficientLawsSpec.coefficientPull (M := .sphere) (N := .sphere) mi (fun _ => 0) =
          (fun _ => 0) := by
        rw [coefficientPull_coordinates.2.2]
        funext x
        exact zero_mul _
      rw [hz']
      exact AEEqFun.coeFn_zero.symm)

set_option maxHeartbeats 800000 in
theorem cl_forward_conditional :
    IndRegularSpec.regularJuliaField_type → ClForwardSpec.cl_forward_type := by
  classical
  intro regular d hd f v hv hvne
  let μ := normalizeSphereCoefficient v
  have hμ : NormalizedJuliaField hd f μ := normalizeJuliaField hd f v hv
  have hμne : μ ≠ 0 := by
    intro hz
    apply hvne
    apply AEEqFun.ext
    have hzero : (μ : S → ℂ) =ᵐ[sphericalArea.restrict univ] (fun _ => 0) := by
      rw [hz]
      exact AEEqFun.coeFn_zero
    refine EventuallyEq.trans ?_ AEEqFun.coeFn_zero.symm
    filter_upwards [ae_restrict_of_ae (normalizeSphereCoefficient_ae v), hzero] with z hnorm h0
    exact hnorm.1.mp h0
  obtain ⟨U, ν, hUn, hreg, hμν⟩ := regular hd f μ hμ hμne
  obtain ⟨V, hVo, hVn, hrep⟩ := regular_field_patch hUn hreg hμν
  obtain ⟨_, _, honto, A, k, hk, hAk, hmodel, _, _, _, _, _, _, _, _, hA, _⟩ :=
    four hd f μ V hμ.1 hVo hVn hrep
  obtain ⟨M, hM, hinfty⟩ := movable_infinity A
  obtain ⟨g, hconj⟩ := conjugate_rational f M hM
  have hm : Holomorphic (M := .sphere) (N := .sphere) univ (mobiusMap M) :=
    mobiusMap_holomorphic M hM
  have hmC : Continuous (mobiusMap M) :=
    continuous_iff_continuousAt.mpr fun x =>
      (((Germs.holomorphic_iff (M := .sphere) (N := .sphere) _ _).mp hm).2 x (mem_univ x)).1
  have hbij := mobiusMap_bijective M hM
  have hF := conjugate_fatou_empty hd hmC hbij hconj honto
  obtain ⟨w, hw, hwne, hwe⟩ := pull_conjugate_field hd M hM hconj hF hμ hμne
  obtain ⟨B, hBA, hB⟩ := finite_branch_set A M hM hinfty
  have hB4 := hBA.trans hA
  have hwind : MultiplierSpec.IsWindingSet B w := by
    intro x a R hR hax ha
    have haH : Holomorphic (M := .plane) (N := .sphere) (disk 0 R) a := ha.1
    have hab : PlaneSphereUnivalentOn (disk 0 R) (mobiusMap M ∘ a) :=
      ⟨Germs.holomorphic_comp haH hm (mapsTo_univ _ _), hbij.1.comp_injOn ha.2⟩
    obtain ⟨r, hr, hrR, hmod⟩ := hmodel (mobiusMap M x) (mobiusMap M ∘ a) R hR
      (congrArg (mobiusMap M) hax) hab
    have hna := nonconstant_of_injOn (Metric.isOpen_ball : IsOpen (disk 0 R))
      (fun z : ℂ => not_isOpen_singleton z) ha.2
    have he := (coefficientPull_ae haH hna isOpen_univ (mapsTo_univ _ _) hwe).trans
      (coefficientPull_comp μ haH hna hm (mapsTo_univ _ _)).symm
    have hincl : disk 0 r \ {0} ⊆ disk 0 R :=
      sdiff_subset.trans (Metric.ball_subset_ball hrR)
    have herr := he.filter_mono (ae_mono (Measure.restrict_mono hincl le_rfl))
    have hindex : k (mobiusMap M x) = if x ∈ sphereFinite '' (B : Set ℂ) then 1 else 0 := by
      by_cases hx : x ∈ sphereFinite '' (B : Set ℂ)
      · rw [ite_eq_left hx]
        exact (hAk _).mp ((hB _).mp hx)
      · rw [ite_eq_right hx]
        exact (hk _).resolve_right (fun h => hx ((hB _).mpr ((hAk _).mpr h)))
    exact ⟨r, hr, hrR, hindex ▸ angularModel_congr hmod herr⟩
  obtain ⟨W, ω, hWn, hωreg, hwω⟩ := regular hd g w hw hwne
  obtain ⟨Z, hZo, hZn, hZrep⟩ := regular_field_patch hWn hωreg hwω
  obtain ⟨a, H, _, _, hq, _, _, _, _, ha, _⟩ :=
    cl_multiplier hd g w Z B hw.1 hZo hZn hZrep hB4 hwind
  obtain ⟨s, hs⟩ := quartic_of_finset B hB4
  rw [ha, ← hs] at hq
  obtain ⟨T, F, o, Q, b, P, _⟩ := quartic_flexible_presentation s d hd g hq
  obtain ⟨P', _⟩ := flexible_presentation_change_coordinate g f M hM hconj P
  exact ⟨P'⟩

end YeChenII

theorem _root_.«YeChenII».«cl_forward» : _root_.«YeChenII».«ClForwardSpec».«cl_forward_type» :=
  @_root_.«YeChenII».«cl_forward_conditional» (@_root_.«YeChenII».«regularJuliaField»)
