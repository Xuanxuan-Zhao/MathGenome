import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClQuad
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Change
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Maps
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClQuadCalc
import Mathlib.Analysis.Complex.Liouville
import Batteries.Tactic.OpenPrivate

open D12Complex (SphereCoordinate sphereCoordinate)
open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology

noncomputable section

namespace YeChenII

open ClQuadCalcSpec
open YeChenII.Germs YeChenII.Change
open GermSpec (Model chart coordinateMap chosenChart Holomorphic ComponentwiseNonconstant)

theorem quadraticOrder_pull_chart : quadraticOrder_pull_chart_type := by
  intro g q z hg hd hq
  change meromorphicOrderAt (fun w => (q ∘ g) w * deriv g w ^ 2) z =
    meromorphicOrderAt q (g z)
  rw [show (fun w => (q ∘ g) w * deriv g w ^ 2) = deriv g ^ 2 * (q ∘ g) from
    funext fun w => mul_comm _ _]
  exact (meromorphicOrderAt_mul_of_ne_zero (hg.deriv.pow 2) (pow_ne_zero 2 hd)).trans
    (meromorphicOrderAt_comp_of_deriv_ne_zero hg hd)

theorem quadraticPush_chart_change : quadraticPush_chart_change_type := by
  intro ι I b s q t z ht hb hs
  simp only [ClQuadSpec.quadraticPull, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [deriv_comp z (hb i hi) ht, deriv_comp (t z) (hs i hi) (hb i hi)]
  simp only [Function.comp_apply]
  ring

theorem quadraticPull_inverse_branch : quadraticPull_inverse_branch_type := by
  intro f b q y hf hb h
  have hd := h.deriv_eq
  rw [deriv_comp y hf hb, deriv_id] at hd
  have hn : deriv f (b y) ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at hd
    exact zero_ne_one hd
  change q (b y) * deriv b y ^ 2 = q (b y) / deriv f (b y) ^ 2
  have hInv : deriv b y = (deriv f (b y))⁻¹ := by
    apply (mul_left_cancel₀ hn)
    rw [hd, mul_inv_cancel₀ hn]
  rw [hInv, inv_pow, div_eq_mul_inv]

theorem quadraticPull_order : quadraticPull_order_type := by
  intro g q z hg hnc hq _
  let e := planeLocalDegree g z
  have hfin : analyticOrderAt (fun w => g w - g z) z ≠ ⊤ :=
    mt eventuallyConst_iff_analyticOrderAt_sub_eq_top.mpr hnc
  have he : analyticOrderAt (fun w => g w - g z) z = (e : ℕ∞) :=
    (ENat.natCast_toNat hfin).symm
  have hpos : 0 < e :=
    ENat.toNat_pos ((hg.sub analyticAt_const).analyticOrderAt_ne_zero.mpr (sub_self _)) hfin
  have hsub : meromorphicOrderAt (fun w => g w - g z) z = ((e : ℤ) : WithTop ℤ) := by
    rw [(hg.fun_sub analyticAt_const).meromorphicOrderAt_eq, he]
    simp
  have hder : meromorphicOrderAt (deriv g) z = (((e : ℤ) - 1 : ℤ) : WithTop ℤ) := by
    have hd := meromorphicOrderAt_deriv_eq_sub_one (by exact_mod_cast hpos.ne' : ((e : ℤ) : ℂ) ≠ 0) hsub
    rwa [deriv_sub_const_fun] at hd
  change meromorphicOrderAt (fun w => (q ∘ g) w * deriv g w ^ 2) z =
    (e : WithTop ℤ) * meromorphicOrderAt q (g z) + 2 * (((e : ℤ) - 1 : ℤ) : WithTop ℤ)
  change meromorphicOrderAt ((q ∘ g) * deriv g ^ 2) z = _
  rw [meromorphicOrderAt_mul (hq.comp_analyticAt hg) (hg.deriv.meromorphicAt.pow 2),
    meromorphicOrderAt_pow hg.deriv.meromorphicAt, hder, hq.meromorphicOrderAt_comp hg hnc, he]
  simp [mul_comm]

private theorem finite_measurable : Measurable sphereFinite :=
  (OnePoint.continuous_coe : Continuous sphereFinite).measurable

theorem quadraticMeasure_chart_change : quadraticMeasure_chart_change_type := by
  intro g q U hU hInj hd
  have hgm : AEMeasurable g (planeArea.restrict U) :=
    ContinuousOn.aemeasurable (fun x hx => (hd x hx).continuousAt.continuousWithinAt) hU
  have hgm' : AEMeasurable g (quadraticMeasure U (quadraticPull g q)) :=
    hgm.mono_ac (withDensity_absolutelyContinuous _ _)
  ext A hA
  obtain ⟨_, hchange, _⟩ :=
    plane_change g U (fun x => fderiv ℝ g x) hU hInj
      (fun x hx => (hd x hx).restrictScalars ℝ |>.hasFDerivAt.hasFDerivWithinAt)
  rw [Measure.map_apply_of_aemeasurable hgm' hA]
  change ((planeArea.restrict U).withDensity fun z => (‖quadraticPull g q z‖₊ : ℝ≥0∞))
      (g ⁻¹' A) =
    ((planeArea.restrict (g '' U)).withDensity fun z => (‖q z‖₊ : ℝ≥0∞)) A
  have hpre : NullMeasurableSet (g ⁻¹' A) (planeArea.restrict U) :=
    hgm.nullMeasurableSet_preimage hA
  rw [withDensity_apply₀ _ hpre, withDensity_apply _ hA, ← lintegral_indicator hA]
  rw [hchange (A.indicator fun z => (‖q z‖₊ : ℝ≥0∞))]
  rw [← lintegral_indicator₀ hpre]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hU] with z hz
  by_cases hzA : g z ∈ A
  · simp [hzA, ClQuadSpec.quadraticPull, abs_det_complex g z (hd z hz),
      nnnorm_mul, nnnorm_pow, ENNReal.ofReal_pow (norm_nonneg _), mul_comm]
    rfl
  · simp [hzA, mem_preimage]

@[simp] private theorem stored_chart_finite (z : ℂ) :
    sphereDifferentialChart (sphereFinite z) = .finite := by
  have hz : sphereFinite z ≠ sphereInfty := OnePoint.coe_ne_infty z
  simp [sphereDifferentialChart, ClQuadSpec.sphereDifferentialChart, hz]

@[simp] private theorem stored_chart_infty :
    sphereDifferentialChart sphereInfty = .reciprocal := by
  simp [sphereDifferentialChart, ClQuadSpec.sphereDifferentialChart]

@[simp] private theorem finite_at (z : ℂ) :
    sphereCoordinate .finite (sphereFinite z) = z := rfl

@[simp] private theorem reciprocal_at_infty :
    sphereCoordinate .reciprocal sphereInfty = 0 := rfl

@[simp] private theorem finite_param (z : ℂ) :
    (sphereCoordinate .finite).symm z = sphereFinite z := rfl

@[simp] private theorem reciprocal_param (z : ℂ) :
    (sphereCoordinate .reciprocal).symm z = D12Complex.infinityParametrization z := rfl

theorem sphereQuadraticOrder_in_chart : sphereQuadraticOrder_in_chart_type := by
  intro U q x c hq hx
  obtain ⟨x, hxU⟩ := x
  change x ∈ (sphereCoordinate c).source at hx
  rcases D12Complex.sphere_eq_infty_or_finite x with h | ⟨z, h⟩
  · subst x
    cases c
    · exact False.elim (hx rfl)
    · change _ = quadraticOrderAt (sphereDifferentialIn (sphereDifferentialChart sphereInfty) q)
        (sphereCoordinate (sphereDifferentialChart sphereInfty) sphereInfty)
      rw [stored_chart_infty]
  · subst x
    change _ = quadraticOrderAt (sphereDifferentialIn (sphereDifferentialChart (sphereFinite z)) q)
      (sphereCoordinate (sphereDifferentialChart (sphereFinite z)) (sphereFinite z))
    rw [stored_chart_finite, finite_at]
    cases c
    · rfl
    · have hz : z ≠ 0 := fun he => hx (congrArg sphereFinite he)
      have hzi : z⁻¹ ≠ 0 := inv_ne_zero hz
      have hmero : MeromorphicAt (sphereDifferentialIn .finite q) z := hq.2 .finite z hxU
      change quadraticOrderAt (sphereDifferentialIn .reciprocal q) z⁻¹ =
        quadraticOrderAt (sphereDifferentialIn .finite q) z
      have hEq : sphereDifferentialIn .reciprocal q =ᶠ[𝓝[≠] z⁻¹]
          quadraticPull Inv.inv (sphereDifferentialIn .finite q) := by
        filter_upwards [nhdsWithin_le_nhds ((isOpen_ne (x := (0 : ℂ))).mem_nhds hzi)]
          with w hw
        exact sphereQuadratic_reciprocal q hw
      have hd : deriv (Inv.inv : ℂ → ℂ) z⁻¹ ≠ 0 := by
        change deriv (fun w : ℂ => w⁻¹) z⁻¹ ≠ 0
        rw [(hasDerivAt_inv hzi).deriv]
        exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hzi))
      have hOrd := quadraticOrder_pull_chart Inv.inv (sphereDifferentialIn .finite q) z⁻¹
        (analyticAt_id.inv hzi) hd (by simpa using hmero)
      change meromorphicOrderAt (quadraticPull Inv.inv (sphereDifferentialIn .finite q)) z⁻¹ =
        meromorphicOrderAt (sphereDifferentialIn .finite q) (z⁻¹)⁻¹ at hOrd
      change meromorphicOrderAt (sphereDifferentialIn .reciprocal q) z⁻¹ =
        meromorphicOrderAt (sphereDifferentialIn .finite q) z
      exact (meromorphicOrderAt_congr hEq).trans (by simpa only [inv_inv] using hOrd)

private theorem stored_coefficient {k : ℕ} {U : Set S}
    (q : SphereDifferential k U) (p : U) :
    sphereDifferentialIn (sphereDifferentialChart p.val) q
      (sphereCoordinate (sphereDifferentialChart p.val) p.val) = q.coefficient p := by
  classical
  obtain ⟨p,hp⟩ := p
  rcases D12Complex.sphere_eq_infty_or_finite p with h | ⟨z, h⟩
  · subst p
    change sphereDifferentialIn (sphereDifferentialChart sphereInfty) q
      (sphereCoordinate (sphereDifferentialChart sphereInfty) sphereInfty) = _
    rw [stored_chart_infty, reciprocal_at_infty]
    simp [sphereDifferentialIn, ClQuadSpec.sphereDifferentialIn,
      D12Complex.infinityParametrization_zero, hp]
  · subst p
    change sphereDifferentialIn (sphereDifferentialChart (sphereFinite z)) q
      (sphereCoordinate (sphereDifferentialChart (sphereFinite z)) (sphereFinite z)) = _
    rw [stored_chart_finite, finite_at]
    simp [sphereDifferentialIn, ClQuadSpec.sphereDifferentialIn, hp]

theorem sphereQuadraticMeasure_in_chart : sphereQuadraticMeasure_in_chart_type := by
  intro U q c hU
  have hm : Measurable D12Complex.infinityParametrization :=
    D12Complex.continuous_infinityParametrization.measurable
  have hD : MeasurableSet (sphereDifferentialDomain .reciprocal U) := hm hU
  cases c
  · change _ = (Measure.map sphereFinite _).restrict {sphereInfty}ᶜ
    rw [Measure.restrict_map finite_measurable (measurableSet_singleton _).compl]
    have hs : sphereFinite ⁻¹' ({sphereInfty}ᶜ : Set S) = univ :=
      eq_univ_of_forall fun z => OnePoint.coe_ne_infty z
    rw [hs, Measure.restrict_univ]
    rfl
  · let t : Set ℂ := sphereDifferentialDomain .reciprocal U \ {0}
    let a := sphereDifferentialIn .finite q
    let b := sphereDifferentialIn .reciprocal q
    have ht : MeasurableSet t := hD.diff (measurableSet_singleton _)
    have ht0 : ∀ z ∈ t, z ≠ 0 := fun _ hz => hz.2
    have hae : t =ᵐ[planeArea] sphereDifferentialDomain .reciprocal U := by
      filter_upwards [Measure.ae_ne (volume : Measure ℂ) (0 : ℂ)] with z hz
      exact propext (and_iff_left_of_imp fun _ => hz)
    have hq : quadraticMeasure (sphereDifferentialDomain .reciprocal U) b =
        quadraticMeasure t (quadraticPull Inv.inv a) := by
      change ((planeArea.restrict _).withDensity _) = ((planeArea.restrict _).withDensity _)
      rw [← Measure.restrict_congr_set hae]
      apply withDensity_congr_ae
      filter_upwards [ae_restrict_mem ht] with z hz
      exact congrArg (fun w : ℂ => (‖w‖₊ : ℝ≥0∞)) (sphereQuadratic_reciprocal q (ht0 z hz))
    have hinv : Measurable (Inv.inv : ℂ → ℂ) := measurable_inv
    have himage : Inv.inv '' t = sphereDifferentialDomain .finite U \ {0} := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨by
          change D12Complex.sphereFinite w⁻¹ ∈ U
          rw [← D12Complex.infinityParametrization_ne_zero w (ht0 w hw)]
          exact hw.1, inv_ne_zero (ht0 w hw)⟩
      · intro hz
        have hn : z ≠ 0 := hz.2
        refine ⟨z⁻¹, ⟨?_, inv_ne_zero hn⟩, inv_inv z⟩
        change D12Complex.infinityParametrization z⁻¹ ∈ U
        rw [D12Complex.infinityParametrization_ne_zero _ (inv_ne_zero hn), inv_inv]
        exact hz.1
    change Measure.map D12Complex.infinityParametrization
      (quadraticMeasure (sphereDifferentialDomain .reciprocal U) b) =
      (Measure.map sphereFinite (quadraticMeasure (sphereDifferentialDomain .finite U) a)).restrict
        {sphereFinite 0}ᶜ
    rw [hq, Measure.restrict_map finite_measurable (measurableSet_singleton _).compl]
    have hcomp : D12Complex.infinityParametrization =ᵐ[quadraticMeasure t (quadraticPull Inv.inv a)]
        sphereFinite ∘ Inv.inv := by
      apply Filter.EventuallyEq.filter_mono _ (withDensity_absolutelyContinuous _ _).ae_le
      filter_upwards [ae_restrict_mem ht] with z hz
      exact D12Complex.infinityParametrization_ne_zero z (ht0 z hz)
    rw [Measure.map_congr hcomp, ← Measure.map_map finite_measurable hinv,
      quadraticMeasure_chart_change Inv.inv a t ht inv_injective.injOn
        (fun z hz => differentiableAt_id.inv (ht0 z hz)), himage]
    have hpre : sphereFinite ⁻¹' ({sphereFinite 0}ᶜ : Set S) = ({0}ᶜ : Set ℂ) := by
      ext z
      exact not_congr D12Complex.sphereFinite_injective.eq_iff
    rw [hpre]
    congr 1
    change ((planeArea.restrict _).withDensity _) = ((_ : Measure ℂ).withDensity _).restrict _
    rw [restrict_withDensity (measurableSet_singleton _).compl,
      Measure.restrict_restrict (measurableSet_singleton _).compl, inter_comm]
    rfl

theorem sphereQuadraticContract_in_chart : sphereQuadraticContract_in_chart_type := by
  classical
  intro U q X c z
  unfold ClQuadSpec.quadraticContract
  by_cases hmem : (sphereCoordinate c).symm z ∈ U
  · simp only [ClQuadSpec.sphereDifferentialIn, dite_eq_left hmem, ClQuadSpec.sphereQuadraticContract]
    cases c
    · simp [CoefficientSpec.sphereVectorIn, sphereFinite, DiskSpec.sphereFinite,
        D12Complex.sphereFinite]
    · by_cases hz : z = 0
      · subst z
        simp [CoefficientSpec.sphereVectorIn, D12Complex.sphereInfty]
      · simp [CoefficientSpec.sphereVectorIn, hz, D12Complex.infinityParametrization_ne_zero z hz,
          D12Complex.sphereFinite]
        field_simp
  · simp [ClQuadSpec.sphereDifferentialIn, hmem]

theorem sphereQuadraticHolomorphic_zero : sphereQuadraticHolomorphic_zero_type := by
  intro q hq
  let a := sphereDifferentialIn .finite q
  let b := sphereDifferentialIn .reciprocal q
  have ha : Differentiable ℂ a := fun z => (hq .finite).2 z (mem_univ _)
  have hb : Differentiable ℂ b := fun z => (hq .reciprocal).2 z (mem_univ _)
  have hrel : ∀ z : ℂ, z ≠ 0 → a z = b z⁻¹ * (z⁻¹) ^ 4 := by
    intro z hz
    have h := sphereQuadratic_reciprocal q (inv_ne_zero hz)
    change b z⁻¹ = quadraticPull (fun w : ℂ => w⁻¹) a z⁻¹ at h
    unfold quadraticPull ClQuadSpec.quadraticPull at h
    rw [(hasDerivAt_inv (inv_ne_zero hz)).deriv] at h
    simp only [inv_inv] at h
    rw [h]
    field_simp
  have hinv : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝[≠] 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded'
  have hzero : Tendsto a (cocompact ℂ) (𝓝 0) := by
    have h := (hb.continuous.tendsto 0 |>.comp (hinv.mono_right nhdsWithin_le_nhds)).mul
      ((hinv.mono_right nhdsWithin_le_nhds).pow 4)
    refine (by simpa using h : Tendsto (fun z => b z⁻¹ * (z⁻¹)^4) (cocompact ℂ) (𝓝 0)).congr' ?_
    filter_upwards [hinv eventually_mem_nhdsWithin] with z hz
    exact (hrel z (by simpa using hz)).symm
  have ha0 := ha.eq_const_of_tendsto_cocompact hzero
  have hb0 : b = fun _ => 0 := by
    apply Continuous.ext_on (s := {0}ᶜ) (dense_compl_singleton (0 : ℂ)) hb.continuous continuous_const
    intro z hz
    have hz' : z ≠ 0 := hz
    simpa [b, a, ClQuadSpec.quadraticPull, ha0, Function.const] using sphereQuadratic_reciprocal q hz'
  intro p
  rw [← stored_coefficient q p]
  cases hc : sphereDifferentialChart p.val
  · exact congrFun ha0 _
  · exact congrFun hb0 _

open private coordinate_not_constant chart_inverse_continuous chart_open analytic_germ from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem finiteCoordinate_inv_reciprocal (p : S) :
    sphereCoordinate .finite p = (sphereCoordinate .reciprocal p)⁻¹ := by
  rcases D12Complex.sphere_eq_infty_or_finite p with h | ⟨z, h⟩
  · subst p
    exact inv_zero.symm
  · subst p
    change z = z⁻¹⁻¹
    simp

private theorem planeSphereQuadraticPull_in_chart {V : Set S}
    (F : ℂ → S) (q : SphereQuadraticDifferential V) (d : SphereCoordinate) (z : ℂ)
    (hd : F z ∈ (sphereCoordinate d).source)
    (hD : DifferentiableAt ℂ (sphereCoordinate d ∘ F) z) :
    planeSphereQuadraticPull F q z =
      quadraticPull (sphereCoordinate d ∘ F) (sphereDifferentialIn d q) z := by
  classical
  cases d
  · have hne : F z ≠ sphereInfty := hd
    simp only [planeSphereQuadraticPull, ClQuadSpec.planeSphereQuadraticPull,
      ClQuadSpec.sphereDifferentialChart, ite_eq_right hne]
  · rcases D12Complex.sphere_eq_infty_or_finite (F z) with h | ⟨w, h⟩
    · simp only [planeSphereQuadraticPull, ClQuadSpec.planeSphereQuadraticPull,
        ClQuadSpec.sphereDifferentialChart, ite_eq_left h]
    · let G := sphereCoordinate .reciprocal ∘ F
      have hne : F z ≠ sphereInfty := by rw [h]; exact OnePoint.coe_ne_infty w
      have hw : w ≠ 0 := fun he => hd (mem_singleton_iff.mpr (h.trans (congrArg sphereFinite he)))
      have hG : G z ≠ 0 := by
        change sphereCoordinate .reciprocal (F z) ≠ 0
        rw [h]
        exact inv_ne_zero hw
      have hcomp : (sphereCoordinate .finite ∘ F) = Inv.inv ∘ G :=
        funext fun u => finiteCoordinate_inv_reciprocal (F u)
      simp only [planeSphereQuadraticPull, ClQuadSpec.planeSphereQuadraticPull,
        ClQuadSpec.sphereDifferentialChart, ite_eq_right hne, hcomp]
      have hq := sphereQuadratic_reciprocal q hG
      change quadraticPull (Inv.inv ∘ G) (sphereDifferentialIn .finite q) z =
        quadraticPull G (sphereDifferentialIn .reciprocal q) z
      change sphereDifferentialIn .reciprocal q (G z) =
        sphereDifferentialIn .finite q (G z)⁻¹ * deriv (Inv.inv : ℂ → ℂ) (G z) ^ 2 at hq
      unfold quadraticPull ClQuadSpec.quadraticPull
      rw [deriv_comp z (show DifferentiableAt ℂ (Inv.inv : ℂ → ℂ) (G z) from differentiableAt_id.inv hG) hD, hq]
      simp only [Function.comp_apply]
      ring

private theorem sphereQuadraticPull_in_charts {U V : Set S} {f : S → S}
    (hf : SphereHolomorphicOn U f) (q : SphereQuadraticDifferential V)
    (c d : SphereCoordinate) (z : ℂ)
    (hz : (sphereCoordinate c).symm z ∈ U)
    (hd : f ((sphereCoordinate c).symm z) ∈ (sphereCoordinate d).source) :
    sphereDifferentialIn c (sphereQuadraticPull (U := U) f q) z =
      quadraticPull (coordinateMap (M := .sphere) (N := .sphere) c d f)
        (sphereDifferentialIn d q) z := by
  let F := (f ∘ (sphereCoordinate c).symm)
  have hcoord := ((holomorphic_iff (M := .sphere) (N := .sphere) U f).mp hf).2 _ hz
  have hzT : z ∈ (sphereCoordinate c).target := by cases c <;> trivial
  have hc := (sphereCoordinate c).map_target hzT
  have hD := (analytic_germ.mp (hcoord.2 c d hc hd)).differentiableAt
  change DifferentiableAt ℂ (sphereCoordinate d ∘ F) (sphereCoordinate c ((sphereCoordinate c).symm z)) at hD
  rw [(sphereCoordinate c).right_inv hzT] at hD
  have htarget := planeSphereQuadraticPull_in_chart F q d z hd hD
  change _ = quadraticPull (sphereCoordinate d ∘ F) (sphereDifferentialIn d q) z
  rw [← htarget]
  cases c
  · have H := stored_coefficient (sphereQuadraticPull (U := U) f q)
        ⟨sphereFinite z, hz⟩
    simpa only [stored_chart_finite, finite_at, sphereQuadraticPull, ClQuadSpec.sphereQuadraticPull,
      finite_param] using H
  · by_cases h0 : z = 0
    · subst z
      have H := stored_coefficient (sphereQuadraticPull (U := U) f q) ⟨sphereInfty, by simpa using hz⟩
      simpa only [stored_chart_infty, reciprocal_at_infty, sphereQuadraticPull,
        ClQuadSpec.sphereQuadraticPull] using H
    · let Fin := f ∘ sphereFinite
      have hFinz : (sphereCoordinate .finite).symm z⁻¹ ∈ U := by
        change D12Complex.sphereFinite z⁻¹ ∈ U
        rw [← D12Complex.infinityParametrization_ne_zero z h0]
        exact hz
      have hE : F =ᶠ[𝓝 z] Fin ∘ Inv.inv := by
        filter_upwards [(isOpen_ne (x := (0 : ℂ))).mem_nhds h0] with w hw
        exact congrArg f (D12Complex.infinityParametrization_ne_zero w hw)
      change ClQuadSpec.sphereDifferentialIn .reciprocal (sphereQuadraticPull f q) z = _
      rw [sphereQuadratic_reciprocal _ h0]
      have H := stored_coefficient (sphereQuadraticPull (U := U) f q)
        ⟨sphereFinite z⁻¹, hFinz⟩
      simp only [stored_chart_finite, finite_at, sphereQuadraticPull,
        ClQuadSpec.sphereQuadraticPull] at H
      let e := sphereDifferentialChart (F z)
      have he := chart_valid .sphere (F z)
      have hpoint : F z = Fin z⁻¹ := hE.self_of_nhds
      have hD' : DifferentiableAt ℂ (sphereCoordinate e ∘ Fin) z⁻¹ := by
        have H' := ((holomorphic_iff (M := .sphere) (N := .sphere) U f).mp hf).2
          (sphereFinite z⁻¹) hFinz
        apply (analytic_germ.mp (H'.2 .finite e (OnePoint.coe_ne_infty _) ?_)).differentiableAt
        change Fin z⁻¹ ∈ (chart (M := .sphere) e).source
        rwa [← hpoint]
      have hE' : (sphereCoordinate e ∘ F) =ᶠ[𝓝 z] (sphereCoordinate e ∘ Fin) ∘ Inv.inv :=
        hE.mono (fun w hw => congrArg (sphereCoordinate e) hw)
      have hdChart : sphereDifferentialChart (Fin z⁻¹) = e := congrArg sphereDifferentialChart hpoint.symm
      change quadraticPull Inv.inv (sphereDifferentialIn .finite (sphereQuadraticPull f q)) z = _
      change sphereDifferentialIn .finite (sphereQuadraticPull f q) z⁻¹ =
        planeSphereQuadraticPull Fin q z⁻¹ at H
      simp only [quadraticPull, ClQuadSpec.quadraticPull, H, planeSphereQuadraticPull,
        ClQuadSpec.planeSphereQuadraticPull, hdChart]
      change _ = quadraticPull (sphereCoordinate e ∘ F) (sphereDifferentialIn e q) z
      unfold quadraticPull ClQuadSpec.quadraticPull
      rw [hE'.deriv_eq, deriv_comp z hD' (differentiableAt_id.inv h0)]
      simp only [Function.comp_apply, hpoint]
      ring

theorem sphereQuadraticPull_order : sphereQuadraticPull_order_type := by
  intro U V f q x h hf hn hq hnt
  let c : SphereCoordinate := sphereDifferentialChart x.val
  let d : SphereCoordinate := sphereDifferentialChart (f x)
  let a := sphereCoordinate c x.val
  let g := coordinateMap (M := .sphere) (N := .sphere) c d f
  have hc : x.val ∈ (chart (M := .sphere) c).source := chart_valid .sphere x.val
  have hd : f x ∈ (chart (M := .sphere) d).source := chart_valid .sphere (f x)
  have hca : (sphereCoordinate c).symm a = x.val := (sphereCoordinate c).left_inv hc
  have hda : g a = sphereCoordinate d (f x) := congrArg (sphereCoordinate d ∘ f) hca
  have hfd := (holomorphic_iff (M := .sphere) (N := .sphere) U f).mp hf
  have hg : AnalyticAt ℂ g a :=
    analytic_germ.mp ((hfd.2 x x.property).2 c d hc hd)
  have hnc : ¬ EventuallyConst g (𝓝 a) := by
    intro H
    exact coordinate_not_constant (M := .sphere) (N := .sphere) hf hn x.property hc hd
      (by
        obtain ⟨v, hv⟩ := H.eventuallyEq_const
        change ∀ᶠ z in 𝓝 a, g z = g a
        exact hv.mono (fun z hz => hz.trans hv.self_of_nhds.symm))
  have hqg : MeromorphicAt (sphereDifferentialIn d q) (g a) := by
    apply hq.2 d
    rw [ClQuadSpec.sphereDifferentialDomain, mem_preimage, hda, (sphereCoordinate d).left_inv hd]
    exact h x.property
  have hpull : sphereDifferentialIn c (sphereQuadraticPull (U := U) f q) =ᶠ[𝓝 a]
      quadraticPull g (sphereDifferentialIn d q) := by
    have hsym : ContinuousAt ((sphereCoordinate c).symm) a :=
      chart_inverse_continuous (M := .sphere) c ((sphereCoordinate c).map_source hc)
    have hp : Tendsto ((sphereCoordinate c).symm) (𝓝 a) (𝓝 x.val) := by
      simpa only [hca] using hsym.tendsto
    have hpf : Tendsto (f ∘ (sphereCoordinate c).symm) (𝓝 a) (𝓝 (f x)) :=
      (hfd.2 x x.property).1.tendsto.comp hp
    filter_upwards [hp (hfd.1.mem_nhds x.property),
      hpf ((chart_open (M := .sphere) d).mem_nhds hd)] with w hw hwf
    exact sphereQuadraticPull_in_charts hf q c d w hw hwf
  have hdeg : planeLocalDegree g a = localDegree f x := by
    change analyticOrderNatAt (fun z => g z - g a) a =
      analyticOrderNatAt (fun z => g z - sphereCoordinate d (f x)) a
    rw [hda]
  have hnt' : quadraticOrderAt (sphereDifferentialIn d q) (g a) ≠ ⊤ := by
    rwa [hda]
  have H := quadraticPull_order g (sphereDifferentialIn d q) a hg hnc hqg hnt'
  change quadraticOrderAt (sphereDifferentialIn c (sphereQuadraticPull (U := U) f q)) a = _
  unfold quadraticOrderAt ClQuadSpec.quadraticOrderAt
  rw [meromorphicOrderAt_congr (hpull.filter_mono nhdsWithin_le_nhds)]
  change quadraticOrderAt (quadraticPull g (sphereDifferentialIn d q)) a = _
  change ClQuadSpec.quadraticOrderAt (ClQuadSpec.quadraticPull g (sphereDifferentialIn d q)) a = _
  rw [H]
  change _ = (localDegree f x : WithTop ℤ) * quadraticOrderAt (sphereDifferentialIn d q)
    (sphereCoordinate d (f x)) + 2 * (((localDegree f x : ℤ) - 1 : ℤ) : WithTop ℤ)
  change DegreeDefsSpec.planeLocalDegree g a = localDegree f x at hdeg
  rw [hdeg, hda]

private def ratPlaneDomain {d : ℕ} (f : Rat d) : Set ℂ :=
  (f.val ∘ sphereFinite) ⁻¹' (sphereCoordinate .finite).source

private def ratPlaneMap {d : ℕ} (f : Rat d) : ℂ → ℂ :=
  coordinateMap (M := .sphere) (N := .sphere) .finite .finite f.val

private theorem rat_continuous {d : ℕ} (f : Rat d) : Continuous f.val :=
  continuousOn_univ.mp (D12Complex.sphereHolomorphicOn_continuousOn _ _ (rat_holomorphic f))

private theorem ratPlaneDomain_open {d : ℕ} (f : Rat d) : IsOpen (ratPlaneDomain f) :=
  (chart_open (M := .sphere) .finite).preimage
    ((rat_continuous f).comp OnePoint.continuous_coe)

private theorem ratPlane_holomorphic {d : ℕ} (f : Rat d) :
    Holomorphic (M := .plane) (N := .plane) (ratPlaneDomain f) (ratPlaneMap f) := by
  refine ⟨ratPlaneDomain_open f, fun z hz => ?_⟩
  have h := ((holomorphic_iff (M := .sphere) (N := .sphere) _ _).mp
    (rat_holomorphic f)).2 (sphereFinite z) (mem_univ _)
  exact (analytic_germ.mp (h.2 .finite .finite (OnePoint.coe_ne_infty z) hz)).differentiableAt

private theorem ratPlane_image_point {d : ℕ} (f : Rat d) {z : ℂ}
    (hz : z ∈ ratPlaneDomain f) : sphereFinite (ratPlaneMap f z) = f.val (sphereFinite z) :=
  (sphereCoordinate .finite).left_inv hz

private theorem ratPlane_nonconstant {d : ℕ} (f : Rat d) :
    ComponentwiseNonconstant (ratPlaneDomain f) (ratPlaneMap f) := by
  intro z hz he
  have hsub :
      connectedComponentIn (ratPlaneDomain f) z ⊆
        sphereFinite ⁻¹' {p | f.val p = f.val (sphereFinite z)} := by
    intro w hw
    have hwD := connectedComponentIn_subset _ _ hw
    change f.val (sphereFinite w) = _
    rw [← ratPlane_image_point f hwD, he hw, ratPlane_image_point f hz]
  exact infinite_of_mem_nhds z (connectedComponentIn_mem_nhds ((ratPlaneDomain_open f).mem_nhds hz))
    (((rat_fibers_finite f (f.val (sphereFinite z))).preimage
      D12Complex.sphereFinite_injective.injOn).subset hsub)

private theorem rat_nonconstant_component {d : ℕ} (f : Rat d) :
    ComponentwiseNonconstant (univ : Set S) f.val := by
  intro p _ he
  apply rat_nonconstant f
  use f.val p
  funext z
  apply he
  simp [connectedComponentIn_univ]

private def ratExceptional {d : ℕ} (f : Rat d) : Set S :=
  {f.val sphereInfty} ∪ f.val '' GermSpec.criticalPoints (M := .sphere) (N := .sphere) (univ : Set S) f.val

private theorem ratExceptional_countable {d : ℕ} (f : Rat d) :
    (ratExceptional f).Countable := by
  have h := (discrete_critical (M := .sphere) (N := .sphere)
    (rat_holomorphic f) (rat_nonconstant_component f)).2
  exact (countable_singleton _).union (h.image f.val)

private theorem finiteQuadraticMeasure_apply {q : SphereQuadraticDifferential (univ : Set S)}
    {A : Set S} (hA : MeasurableSet A) :
    sphereQuadraticMeasure q A = ∫⁻ z in sphereFinite ⁻¹' A,
      (‖sphereDifferentialIn .finite q z‖₊ : ℝ≥0∞) ∂planeArea := by
  change Measure.map sphereFinite
    ((planeArea.restrict univ).withDensity _) A = _
  rw [Measure.restrict_univ, Measure.map_apply finite_measurable hA,
    withDensity_apply _ (finite_measurable hA)]

private theorem ratPlane_fiberMultiplicity {d : ℕ} (f : Rat d) {y : ℂ}
    (hy : sphereFinite y ∉ ratExceptional f) :
    fiberMultiplicity (ratPlaneDomain f) (ratPlaneMap f) y = d := by
  obtain ⟨A, hA, hN⟩ := rat_fiber_total f (sphereFinite y)
  have hreg : ∀ p ∈ A, localDegree f.val p = 1 := by
    intro p hp
    have hnc := rat_nonconstant_component f
    have hf := rat_holomorphic f
    obtain ⟨r, W, φ, ψ, hr, hpos, _⟩ := power_normal_form (M := .sphere) (N := .sphere)
      (chosenChart .sphere p) (chosenChart .sphere (f.val p)) hf hnc (mem_univ _)
      (chart_valid .sphere p) (chart_valid .sphere (f.val p))
    have hle : ¬ 1 < localDegree f.val p := fun hc =>
      hy (Or.inr ⟨p, ⟨mem_univ _, hc⟩, (hA p).mp hp⟩)
    change 0 < localDegree f.val p at hpos
    omega
  have hcard : A.card = d := by
    change ∑ p ∈ A, localDegree f.val p = d at hN
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℕ)) hreg] at hN
    simpa using hN
  let B := ratPlaneDomain f ∩ (ratPlaneMap f) ⁻¹' {y}
  have himage : sphereFinite '' B = (A : Set S) := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hA _).2 ((ratPlane_image_point f hz.1).symm.trans (congrArg sphereFinite hz.2))
    · intro hp
      have hfp := (hA p).1 hp
      rcases D12Complex.sphere_eq_infty_or_finite p with he | ⟨z, he⟩
      · exact (hy (Or.inl (hfp.symm.trans (congrArg f.val he)))).elim
      · subst p
        have hz : z ∈ ratPlaneDomain f := by
          change f.val (D12Complex.sphereFinite z) ≠ sphereInfty
          rw [hfp]
          exact OnePoint.coe_ne_infty y
        exact ⟨z, ⟨hz, D12Complex.sphereFinite_injective
          ((ratPlane_image_point f hz).trans hfp)⟩, rfl⟩
  change (B.encard : ℝ≥0∞) = d
  rw [← D12Complex.sphereFinite_injective.encard_image B, himage,
    encard_coe_eq_coe_finsetCard, hcard]
  simp

private theorem ratPlane_analytic {d : ℕ} (f : Rat d) :
    AnalyticOnNhd ℂ (ratPlaneMap f) (ratPlaneDomain f) := by
  intro z hz
  exact analytic_germ.mp
    (((holomorphic_iff (M := .plane) (N := .plane) _ _).mp (ratPlane_holomorphic f)).2 z hz |>.2
      () () trivial trivial)

open private null_image_of_areaFormula from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Change

private theorem ratPlane_image_null {d : ℕ} (f : Rat d) {N : Set ℂ}
    (hN : planeArea N = 0) : planeArea (ratPlaneMap f '' (ratPlaneDomain f ∩ N)) = 0 := by
  let T := ratPlaneDomain f ∩ toMeasurable planeArea N
  have hT : MeasurableSet T :=
    (ratPlaneDomain_open f).measurableSet.inter (measurableSet_toMeasurable _ _)
  have hzero : planeArea T = 0 := measure_mono_null inter_subset_right
    ((measure_toMeasurable N).trans hN)
  have h := holomorphic_area (M := .plane) (N := .plane)
    (ratPlane_holomorphic f) (ratPlane_nonconstant f) hT inter_subset_left
  exact measure_mono_null (image_mono (inter_subset_inter_right _ (subset_toMeasurable _ _)))
    (null_image_of_areaFormula h hzero)

private theorem ratPlane_ae_avoid {d : ℕ} (f : Rat d) {N : Set ℂ}
    (hN : planeArea N = 0) :
    ∀ᵐ z ∂planeArea.restrict (ratPlaneDomain f), ratPlaneMap f z ∉ N := by
  let F := ratPlaneMap f
  let U := ratPlaneDomain f
  let K := toMeasurable planeArea N
  let g := K.indicator (fun _ : ℂ => (1 : ℝ≥0∞))
  let J := fun z => ENNReal.ofReal (‖deriv F z‖ ^ 2)
  have hK := measurableSet_toMeasurable planeArea N
  have hg : Measurable g := measurable_const.indicator hK
  have hU := (ratPlaneDomain_open f).measurableSet
  have hArea := holomorphic_area (M := .plane) (N := .plane)
    (ratPlane_holomorphic f) (ratPlane_nonconstant f) hU Subset.rfl
  have hbad : ∀ᵐ y ∂planeArea, y ∉ K := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using (measure_toMeasurable N).trans hN
  have hzero : (∫⁻ z in U, J z * g (F z) ∂planeArea) = 0 := by
    calc
      _ = ∫⁻ y, fiberMultiplicity U F y * g y ∂planeArea := hArea.2 g hg
      _ = 0 := by
        rw [← lintegral_zero]
        apply lintegral_congr_ae
        filter_upwards [hbad] with y hy
        simp [g, indicator_of_notMem hy]
  have hF := ratPlane_analytic f
  have hFcont : ContinuousOn F U := fun z hz => (hF z hz).continuousAt.continuousWithinAt
  have hDcont : ContinuousOn (deriv F) U := fun z hz =>
    (hF.deriv z hz).continuousAt.continuousWithinAt
  have hJ : AEMeasurable J (planeArea.restrict U) :=
    ENNReal.measurable_ofReal.comp_aemeasurable ((hDcont.aemeasurable hU).norm.pow_const 2)
  have hG : AEMeasurable (g ∘ F) (planeArea.restrict U) :=
    hg.comp_aemeasurable (hFcont.aemeasurable hU)
  have hae := (lintegral_eq_zero_iff' (hJ.mul hG)).mp hzero
  let C := GermSpec.criticalPoints (M := .plane) (N := .plane) U F
  have hC : C.Countable := (discrete_critical (ratPlane_holomorphic f) (ratPlane_nonconstant f)).2
  have hcn : ∀ᵐ z ∂planeArea, z ∉ C := by
    rw [ae_iff]
    change (volume : Measure ℂ) {z | ¬ z ∉ C} = 0
    simpa only [not_not, Set.ofPred_mem_eq] using hC.measure_zero (volume : Measure ℂ)
  filter_upwards [hae, ae_restrict_mem hU, hcn.filter_mono Measure.absolutelyContinuous_restrict.ae_le]
    with z hz hzu hzc
  have hd : deriv F z ≠ 0 := fun he =>
    hzc ((derivative_order (M := .plane) (N := .plane) () ()
      (ratPlane_holomorphic f) (ratPlane_nonconstant f) hzu trivial trivial).2.mpr he)
  intro h
  have hmem : F z ∈ K := subset_toMeasurable _ _ h
  have hJpos : 0 < J z := ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hd))
  have hz' : J z * g (F z) = 0 := hz
  exact hJpos.ne' (by simpa [g, indicator_of_mem hmem] using hz')

theorem sphereQuadraticPull_mass : sphereQuadraticPull_mass_type := by
  intro d f q hq _
  let a := sphereDifferentialIn .finite q
  let ar := hq.mk a
  let F := ratPlaneMap f
  let U := ratPlaneDomain f
  have hU : MeasurableSet U := (ratPlaneDomain_open f).measurableSet
  have hcount : Uᶜ.Countable := by
    have hEq : Uᶜ = sphereFinite ⁻¹' {p | f.val p = sphereInfty} := by
      ext z
      change ¬ (¬ (f.val (sphereFinite z) = sphereInfty)) ↔ _
      simp
    rw [hEq]
    exact ((rat_fibers_finite f sphereInfty).preimage
      D12Complex.sphereFinite_injective.injOn).countable
  have hnull : ∀ᵐ z ∂planeArea, z ∈ U := by
    rw [ae_iff]
    exact hcount.measure_zero (volume : Measure ℂ)
  have hUae : U =ᵐ[planeArea] univ := hnull.mono fun z hz => propext (iff_true_intro hz)
  have harea := holomorphic_area (M := .plane) (N := .plane)
    (ratPlane_holomorphic f) (ratPlane_nonconstant f) hU (Subset.rfl)
  have hq' : Measurable (fun z => (‖ar z‖₊ : ℝ≥0∞)) :=
    hq.measurable_mk.nnnorm.coe_nnreal_ennreal
  have hae : a =ᵐ[planeArea] ar := hq.ae_eq_mk
  have hpre : ∀ᵐ z ∂planeArea.restrict U, a (F z) = ar (F z) := by
    have hN : planeArea {y | a y ≠ ar y} = 0 := (ae_iff.mp hae)
    exact (ratPlane_ae_avoid f hN).mono (fun z hz => not_not.mp hz)
  rw [finiteQuadraticMeasure_apply MeasurableSet.univ, finiteQuadraticMeasure_apply MeasurableSet.univ,
    preimage_univ, ← setLIntegral_congr hUae, Measure.restrict_univ]
  calc
    _ = ∫⁻ z in U, ENNReal.ofReal (‖deriv F z‖ ^ 2) * (‖ar (F z)‖₊ : ℝ≥0∞) ∂planeArea := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hU, hpre] with z hz hza
      have hz' : f.val ((sphereCoordinate .finite).symm z) ∈ (sphereCoordinate .finite).source := hz
      have h := sphereQuadraticPull_in_charts (rat_holomorphic f) q .finite .finite z (mem_univ _) hz'
      change (‖sphereDifferentialIn .finite (sphereQuadraticPull (U := univ) f.val q) z‖₊ : ℝ≥0∞) = _
      rw [h]
      change (‖a (F z) * deriv F z ^ 2‖₊ : ℝ≥0∞) = _
      rw [hza]
      simp [nnnorm_mul, nnnorm_pow, ENNReal.ofReal_pow (norm_nonneg _), mul_comm]
      rfl
    _ = ∫⁻ y, fiberMultiplicity U F y * (‖ar y‖₊ : ℝ≥0∞) ∂planeArea := harea.2 _ hq'
    _ = (d : ℝ≥0∞) * ∫⁻ y, (‖ar y‖₊ : ℝ≥0∞) ∂planeArea := by
      rw [← lintegral_const_mul _ hq']
      apply lintegral_congr_ae
      have hbad := (ratExceptional_countable f).preimage D12Complex.sphereFinite_injective
      have hgood : ∀ᵐ y ∂planeArea, sphereFinite y ∉ ratExceptional f := by
        rw [ae_iff]
        change (volume : Measure ℂ) {z | ¬ sphereFinite z ∉ ratExceptional f} = 0
        simp only [not_not]
        exact hbad.measure_zero _
      filter_upwards [hgood] with y hy
      change fiberMultiplicity (ratPlaneDomain f) (ratPlaneMap f) y * _ = _
      rw [ratPlane_fiberMultiplicity f hy]
    _ = _ := by
      congr 1
      exact lintegral_congr_ae (hae.symm.mono fun y hy =>
        congrArg (fun z : ℂ => (‖z‖₊ : ℝ≥0∞)) hy)

private theorem regular_partition {U T : Set ℂ} {F : ℂ → ℂ}
    (hF : Holomorphic (M := .plane) (N := .plane) U F) (hT : MeasurableSet T)
    (hTU : T ⊆ U) (hreg : ∀ z ∈ T, deriv F z ≠ 0) :
    ∃ P : ℕ → Set ℂ, (⋃ i, P i) = T ∧ Pairwise (fun i j => Disjoint (P i) (P j)) ∧
      ∀ i, MeasurableSet (P i) ∧ InjOn F (P i) := by
  classical
  have hlocal (z : T) : ∃ (W : Set ℂ), IsOpen W ∧ z.val ∈ W ∧ InjOn F W := by
    have hAna := analytic_germ.mp
      (((holomorphic_iff (M := .plane) (N := .plane) U F).mp hF).2 z (hTU z.property) |>.2
        () () trivial trivial)
    have hn := hAna.analyticOrderAt_sub_eq_one_of_deriv_ne_zero (hreg z z.property)
    have hd : GermSpec.degree (M := .plane) (N := .plane) F z = 1 := by
      change (analyticOrderAt (fun w => F w - F z) z).toNat = 1
      change analyticOrderAt (fun w => F w - F z) z = 1 at hn
      rw [hn]
      rfl
    obtain ⟨W, _, _, hz, _, _, hW, _, _, _, hInv, _⟩ :=
      local_inverse (M := .plane) (N := .plane) hF (hTU z.property) hd
    exact ⟨W, hW.1, hz, hInv.injOn⟩
  choose W hWo hWz hWi using hlocal
  obtain ⟨I, hI, hIW⟩ := TopologicalSpace.isOpen_iUnion_countable W hWo
  let V (i : ℕ) := enumerateCountable (hI.image W) ∅ i
  have hV i : IsOpen (V i) ∧ InjOn F (V i) := by
    rcases mem_insert_iff.mp (range_enumerateCountable_subset (hI.image W) ∅ ⟨i, rfl⟩) with h | h
    · simp [show V i = ∅ from h]
    · obtain ⟨z, _, hz⟩ := h
      rw [show V i = W z from hz.symm]
      exact ⟨hWo z, hWi z⟩
  have hTV : T ⊆ ⋃ i, V i := by
    intro z hz
    have h : z ∈ ⋃ w, W w := mem_iUnion.mpr ⟨⟨z, hz⟩, hWz ⟨z, hz⟩⟩
    rw [← hIW] at h
    obtain ⟨w, hw⟩ := mem_iUnion.mp h
    obtain ⟨hwI, hzw⟩ := mem_iUnion.mp hw
    obtain ⟨i, hi⟩ := subset_range_enumerate (hI.image W) ∅ ⟨w, hwI, rfl⟩
    exact mem_iUnion.mpr ⟨i, by rwa [show V i = W w from hi]⟩
  let P := disjointed (fun i => T ∩ V i)
  refine ⟨P, ?_, disjoint_disjointed _, fun i => ⟨?_, ?_⟩⟩
  · rw [iUnion_disjointed, ← inter_iUnion, inter_eq_self_of_subset_left hTV]
  · exact MeasurableSet.disjointed (fun i => hT.inter (hV i).1.measurableSet) i
  · exact (hV i).2.mono ((disjointed_le _ i).trans inter_subset_right)

private theorem sheet_density {U P : Set ℂ} {F a : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F U) (hP : MeasurableSet P) (hPU : P ⊆ U)
    (hi : InjOn F P) (hreg : ∀ z ∈ P, deriv F z ≠ 0) (ha : Measurable a) :
    ∃ w : ℂ → ℝ≥0∞, Measurable w ∧
      (∀ z ∈ P, w (F z) = (‖a z / deriv F z ^ 2‖₊ : ℝ≥0∞)) ∧
      (∫⁻ y, w y ∂planeArea) = ∫⁻ z in P, (‖a z‖₊ : ℝ≥0∞) ∂planeArea := by
  classical
  let k : P → ℝ≥0∞ := fun z => (‖a z / deriv F z ^ 2‖₊ : ℝ≥0∞)
  have hcont : ContinuousOn F P := fun z hz => (hF z (hPU hz)).continuousAt.continuousWithinAt
  have hemb := hcont.measurableEmbedding hP hi
  have hdcont : ContinuousOn (deriv F) P :=
    fun z hz => (hF.deriv z (hPU hz)).continuousAt.continuousWithinAt
  have hdk : Measurable (fun z : P => deriv F z.val) :=
    (continuousOn_iff_continuous_domRestrict.mp hdcont).measurable
  have hk : Measurable k :=
    (((ha.comp measurable_subtype_coe).div (hdk.pow_const 2)).nnnorm).coe_nnreal_ennreal
  let w := Function.extend (P.domRestrict F) k (fun _ => 0)
  have hw : ∀ z ∈ P, w (F z) = (‖a z / deriv F z ^ 2‖₊ : ℝ≥0∞) := by
    intro z hz
    exact hemb.injective.extend_apply k (fun _ => 0) ⟨z, hz⟩
  refine ⟨w, hemb.measurable_extend hk measurable_const, hw, ?_⟩
  have hd : ∀ z ∈ P, DifferentiableAt ℂ F z :=
    fun z hz => (hF z (hPU hz)).differentiableAt
  obtain ⟨himg, hchange, _⟩ := plane_change F P (fun z => fderiv ℝ F z) hP hi
    (fun z hz => ((hd z hz).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt)
  have he : (F '' P).indicator w = w := by
    funext y
    by_cases hy : y ∈ F '' P
    · exact indicator_of_mem hy _
    · rw [indicator_of_notMem hy]
      symm
      exact Function.extend_apply' k _ y (fun ⟨z, hz⟩ => hy ⟨z, z.property, hz⟩)
  rw [← show (∫⁻ y in F '' P, w y ∂planeArea) = ∫⁻ y, w y ∂planeArea by
    rw [← lintegral_indicator himg, he]]
  rw [hchange w]
  apply setLIntegral_congr_fun hP
  intro z hz
  change ENNReal.ofReal |(fderiv ℝ F z).det| * w (F z) = (‖a z‖₊ : ℝ≥0∞)
  rw [abs_det_complex F z (hd z hz), hw z hz]
  have hn : ‖deriv F z‖ ≠ 0 := norm_ne_zero_iff.mpr (hreg z hz)
  change ENNReal.ofReal (‖deriv F z‖ ^ 2) * (‖a z / deriv F z ^ 2‖₊ : ℝ≥0∞) = _
  change ENNReal.ofReal (‖deriv F z‖ ^ 2) * ‖a z / deriv F z ^ 2‖ₑ = _
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (sq_nonneg _),
    norm_div, norm_pow, ← mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 2 hn)]
  exact ofReal_norm _

theorem sphereQuadraticPush_measure_le : sphereQuadraticPush_measure_le_type := by
  classical
  intro d f q ff ha _
  let a := sphereDifferentialIn .finite q
  let ar := ha.mk a
  let F := ratPlaneMap f
  let U := ratPlaneDomain f
  let E := ratExceptional f
  let r := sphereQuadraticPush f.val q ff
  change sphereQuadraticMeasure r ≤ Measure.map f.val (sphereQuadraticMeasure q)
  refine Measure.le_iff.mpr fun A hA => ?_
  let B := sphereFinite ⁻¹' (A \ E)
  let T := U ∩ (f.val ∘ sphereFinite) ⁻¹' (A \ E)
  have hE : MeasurableSet E := (ratExceptional_countable f).measurableSet
  have hB : MeasurableSet B := finite_measurable (hA.diff hE)
  have hf : Measurable f.val := (rat_continuous f).measurable
  have hT : MeasurableSet T :=
    (ratPlaneDomain_open f).measurableSet.inter ((hf.comp finite_measurable) (hA.diff hE))
  have hreg : ∀ z ∈ T, deriv F z ≠ 0 := by
    intro z hz hzero
    have hc : sphereFinite z ∈ (chart (M := .sphere) .finite).source := OnePoint.coe_ne_infty z
    have hd : f.val (sphereFinite z) ∈ (chart (M := .sphere) .finite).source := hz.1
    have H := (derivative_order (M := .sphere) (N := .sphere) .finite .finite
      (rat_holomorphic f) (rat_nonconstant_component f) (mem_univ _) hc hd).2
    exact hz.2.2 (Or.inr ⟨sphereFinite z, H.mpr hzero, rfl⟩)
  have hhol := ratPlane_holomorphic f
  obtain ⟨P, hPT, hdisj, hP⟩ := regular_partition hhol hT inter_subset_left hreg
  have hPi (i : ℕ) : P i ⊆ T := fun z hz => hPT ▸ mem_iUnion.mpr ⟨i, hz⟩
  have hAna : AnalyticOnNhd ℂ F U := ratPlane_analytic f
  choose w hw hwF hwIntegral using
    fun i => sheet_density hAna (hP i).1 ((hPi i).trans inter_subset_left) (hP i).2
      (fun z hz => hreg z (hPi i hz)) ha.measurable_mk
  let N := {z | a z ≠ ar z}
  have hNa : a =ᵐ[planeArea] ar := ha.ae_eq_mk
  have hN : planeArea N = 0 := ae_iff.mp hNa
  have hGood : ∀ᵐ y ∂planeArea, y ∉ F '' (U ∩ N) := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using ratPlane_image_null f hN
  have hpoint (y : ℂ) (hy : y ∈ B) (hy' : y ∉ F '' (U ∩ N)) :
      (‖sphereDifferentialIn .finite r y‖₊ : ℝ≥0∞) ≤ ∑' i, w i y := by
    let Y : (univ : Set S) := ⟨sphereFinite y, mem_univ _⟩
    let L := (ff Y).toFinset
    let summand (x : (univ : Set S)) : ℂ :=
      let c := sphereDifferentialChart x.val
      q.coefficient x /
        deriv (sphereCoordinate .finite ∘ f.val ∘ (sphereCoordinate c).symm)
          (sphereCoordinate c x.val) ^ 2
    have hcoef : sphereDifferentialIn .finite r y = ∑ x ∈ L, summand x := by
      have h := stored_coefficient r Y
      simpa only [Y, stored_chart_finite, finite_at, r, sphereQuadraticPush,
        ClQuadSpec.sphereQuadraticPush, L, summand] using h
    have hsum : (‖sphereDifferentialIn .finite r y‖₊ : ℝ≥0∞) ≤
        ∑ x ∈ L, (‖summand x‖₊ : ℝ≥0∞) := by
      rw [hcoef, ← ENNReal.ofNNReal_finsetSum]
      exact ENNReal.coe_le_coe.mpr (nnnorm_sum_le _ _)
    refine hsum.trans ?_
    have hpre (x : L) : ∃ z : ℂ, sphereFinite z = x.val.val ∧ z ∈ T ∧ F z = y := by
      have hx0 : x.val ∈ {u : (univ : Set S) | f.val u.val = Y.val} :=
        (Set.Finite.mem_toFinset (ff Y)).mp x.property
      have hx : f.val x.val.val = sphereFinite y := hx0
      rcases D12Complex.sphere_eq_infty_or_finite x.val.val with he | ⟨z, he⟩
      · exact (hy.2 (Or.inl (hx.symm.trans (congrArg f.val he)))).elim
      · have hfx : f.val (sphereFinite z) = sphereFinite y := (congrArg f.val he.symm).trans hx
        have hzU : z ∈ U := by
          change f.val (sphereFinite z) ≠ sphereInfty
          rw [hfx]
          exact OnePoint.coe_ne_infty y
        have hzT : z ∈ T := by
          refine ⟨hzU, ?_⟩
          change f.val (sphereFinite z) ∈ A \ E
          rwa [hfx]
        exact ⟨z, he.symm, hzT, D12Complex.sphereFinite_injective
          ((ratPlane_image_point f hzU).trans hfx)⟩
    choose z hzx hzT hzF using hpre
    have hzP (x : L) : ∃ i, z x ∈ P i := mem_iUnion.mp (hPT.symm ▸ hzT x)
    choose j hj using hzP
    have hji : Function.Injective j := by
      intro x x' he
      have hzz : z x = z x' := (hP (j x)).2 (hj x) (he ▸ hj x') ((hzF x).trans (hzF x').symm)
      exact Subtype.ext (Subtype.ext ((hzx x).symm.trans ((congrArg sphereFinite hzz).trans (hzx x'))))
    have hweights (x : L) : (‖summand x.val‖₊ : ℝ≥0∞) = w (j x) y := by
      rw [← hzF x, hwF (j x) (z x) (hj x)]
      have hx : x.val = ⟨sphereFinite (z x), mem_univ _⟩ := Subtype.ext (hzx x).symm
      have hdef : a (z x) = q.coefficient ⟨sphereFinite (z x), mem_univ _⟩ := by
        simpa only [stored_chart_finite, finite_at] using
          stored_coefficient q ⟨sphereFinite (z x), mem_univ _⟩
      have haz : a (z x) = ar (z x) := by
        by_contra hn
        exact hy' ⟨z x, ⟨(hzT x).1, hn⟩, hzF x⟩
      change _ = (‖ar (z x) / deriv F (z x) ^ 2‖₊ : ℝ≥0∞)
      simp only [summand, hx, stored_chart_finite, finite_at, ← haz, hdef]
      rfl
    calc
      _ = ∑ x ∈ L.attach, (‖summand x.val‖₊ : ℝ≥0∞) := (Finset.sum_attach _ _).symm
      _ = ∑ x ∈ L.attach, w (j x) y := Finset.sum_congr rfl fun x _ => hweights x
      _ = ∑ i ∈ L.attach.image j, w i y := by
        rw [Finset.sum_image (hji.injOn : Set.InjOn j (↑L.attach : Set L))]
      _ ≤ ∑' i, w i y := ENNReal.sum_le_tsum _
  have hBae : B =ᵐ[planeArea] sphereFinite ⁻¹' A := by
    have hbad := (ratExceptional_countable f).preimage D12Complex.sphereFinite_injective
    have hgood : ∀ᵐ y ∂planeArea, sphereFinite y ∉ E := by
      rw [ae_iff]
      change (volume : Measure ℂ) {y | ¬ sphereFinite y ∉ E} = 0
      simp only [not_not]
      exact hbad.measure_zero _
    filter_upwards [hgood] with y hy
    exact propext (and_iff_left_of_imp fun _ => hy)
  rw [finiteQuadraticMeasure_apply hA, ← setLIntegral_congr hBae, Measure.map_apply hf hA,
    finiteQuadraticMeasure_apply (hf hA)]
  calc
    _ ≤ ∫⁻ y in B, ∑' i, w i y ∂planeArea := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hB, hGood.filter_mono Measure.absolutelyContinuous_restrict.ae_le]
        with y hy hy'
      exact hpoint y hy hy'
    _ ≤ ∫⁻ y, ∑' i, w i y ∂planeArea := setLIntegral_le_lintegral _ _
    _ = ∫⁻ z in T, (‖ar z‖₊ : ℝ≥0∞) ∂planeArea := by
      rw [lintegral_tsum (fun i => (hw i).aemeasurable), ← hPT,
        lintegral_iUnion (fun i => (hP i).1) hdisj]
      exact tsum_congr hwIntegral
    _ = ∫⁻ z in T, (‖a z‖₊ : ℝ≥0∞) ∂planeArea := by
      apply lintegral_congr_ae
      exact (hNa.symm.filter_mono Measure.absolutelyContinuous_restrict.ae_le).mono
        (fun z hz => congrArg (fun w : ℂ => (‖w‖₊ : ℝ≥0∞)) hz)
    _ ≤ _ := lintegral_mono_set (fun z hz => hz.2.1)

end YeChenII
