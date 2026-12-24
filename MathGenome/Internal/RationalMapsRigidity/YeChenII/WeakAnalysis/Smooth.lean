import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Smooth
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.NonzeroDerivative
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Mobius
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Orientation
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Qcweak
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.LocallyConstant.Basic

open Set Filter Metric
open scoped Topology ContDiff
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII

abbrev SphereSmooth := SmoothSpec.SphereSmooth
abbrev PositiveSphereJacobian := SmoothSpec.PositiveSphereJacobian
abbrev SmoothSphereBeltrami := SmoothSpec.SmoothSphereBeltrami
abbrev reciprocalExtension := SmoothSpec.reciprocalExtension

private theorem reciprocal_error {H : ℂ → ℂ}
    (hH : NonzeroDerivativeSpec.Decays (fun z => H z - z)) :
    Tendsto (fun w : ℂ => H w⁻¹ - w⁻¹) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨R, _, C, _, hbound⟩ := hH
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlarge := (tendsto_norm_inv_nhdsNE_zero_atTop (α := ℂ)).eventually (eventually_gt_atTop R)
  have hb : ∀ᶠ w : ℂ in 𝓝[≠] 0, ‖H w⁻¹ - w⁻¹‖ ≤ C * ‖w‖ :=
    hlarge.mono fun w hw => by
      simpa only [norm_inv, div_inv_eq_mul] using hbound w⁻¹ hw
  have hsmall : Tendsto (fun w : ℂ => C * ‖w‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (((continuous_norm.continuousAt (x := (0 : ℂ))).tendsto).mono_left nhdsWithin_le_nhds :
      Tendsto (fun w : ℂ => ‖w‖) (𝓝[≠] 0) (𝓝 ‖(0 : ℂ)‖)).const_mul C
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb hsmall

private theorem reciprocal_normalized {H : ℂ → ℂ}
    (hH : NonzeroDerivativeSpec.Decays (fun z => H z - z)) :
    Tendsto (fun w : ℂ => w * H w⁻¹) (𝓝[≠] 0) (𝓝 1) := by
  have hne : ∀ᶠ w : ℂ in 𝓝[≠] 0, w ≠ 0 := self_mem_nhdsWithin
  have hid : Tendsto (fun w : ℂ => w) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h := tendsto_const_nhds (x := (1 : ℂ)) |>.add (hid.mul (reciprocal_error hH))
  refine (by simpa using h : Tendsto (fun w : ℂ => 1 + w * (H w⁻¹ - w⁻¹))
    (𝓝[≠] 0) (𝓝 1)).congr' (hne.mono fun w hw => ?_)
  rw [mul_sub, mul_inv_cancel₀ hw]
  ring

theorem reciprocal_extension : SmoothSpec.reciprocal_extension_type := by
  intro H hH hdecay
  have hlim := reciprocal_normalized hdecay
  have hne : ∀ᶠ w : ℂ in 𝓝[≠] 0, w ≠ 0 := self_mem_nhdsWithin
  have hderiv : HasDerivAt (reciprocalExtension H) 1 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine (show Tendsto (fun w : ℂ => (w * H w⁻¹)⁻¹) (𝓝[≠] 0) (𝓝 1) from
      by simpa using hlim.inv₀ one_ne_zero).congr' (hne.mono fun w hw => ?_)
    simp [slope_def_module, reciprocalExtension, SmoothSpec.reciprocalExtension, hw, mul_inv_rev, mul_comm]
  refine ⟨Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
    hderiv.continuousAt, hderiv⟩
  obtain ⟨R, _, hR⟩ := hH
  have hlarge := (tendsto_norm_inv_nhdsNE_zero_atTop (α := ℂ)).eventually (eventually_gt_atTop R)
  have hnonzero := hlim.eventually (isOpen_ne.mem_nhds (show (1 : ℂ) ≠ 0 from one_ne_zero))
  filter_upwards [hne, hlarge, hnonzero] with w hw hwR hwH
  have hd : DifferentiableAt ℂ H w⁻¹ :=
    hR.differentiableAt (isOpen_lt continuous_const continuous_norm |>.mem_nhds hwR)
  have hcomp : DifferentiableAt ℂ (fun v : ℂ => (H v⁻¹)⁻¹) w :=
    (hd.comp w (differentiableAt_inv hw)).inv (fun hh => hwH (mul_eq_zero_of_right w hh))
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hw] with v hv
  simp [SmoothSpec.reciprocalExtension, hv]

/-- The reciprocal germ has a holomorphic local inverse at the image of zero. -/
theorem reciprocal_extension_local_inverse : SmoothSpec.reciprocal_extension_local_inverse_type := by
  intro H hH hd
  obtain ⟨ha, hD⟩ := reciprocal_extension H hH hd
  have hn : deriv (reciprocalExtension H) 0 ≠ 0 := hD.deriv.symm ▸ one_ne_zero
  have hzero : reciprocalExtension H 0 = 0 := by simp [SmoothSpec.reciprocalExtension]
  let e := ha.hasStrictDerivAt.localInverse _ _ _ hn
  have hai : AnalyticAt ℂ e (reciprocalExtension H 0) := ha.analyticAt_localInverse hn
  have hri : ∀ᶠ z in 𝓝 (reciprocalExtension H 0), reciprocalExtension H (e z) = z :=
    ha.hasStrictDerivAt.eventually_right_inverse hn
  rw [hzero] at hai hri
  exact ⟨e, hai, ha.hasStrictDerivAt.eventually_left_inverse hn, hri⟩

/-- A compact local homeomorphism over a connected base has a single sheet
if any one of its fibers is a singleton. -/
private theorem bijective_of_singleton_fiber {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] [PreconnectedSpace Y]
    {F : X → Y} (hF : IsLocalHomeomorph F) {x : X} {y : Y}
    (hy : F ⁻¹' {y} = {x}) : Function.Bijective F := by
  classical
  have hcover := isLocalHomeomorph_iff_isCoveringMap.mp hF
  let sheets (b : Y) := Nat.card (F ⁻¹' {b})
  have hloc : IsLocallyConstant sheets := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro b
    obtain ⟨hdisc, U, hb, ho, hpre, T, hT⟩ := hcover b
    filter_upwards [ho.mem_nhds hb] with a ha
    have hev : IsEvenlyCovered F a (F ⁻¹' {b}) := ⟨hdisc, U, ha, ho, hpre, T, hT⟩
    exact (Nat.card_congr hev.fiberHomeomorph.toEquiv).symm
  have hycard : sheets y = 1 := by
    dsimp [sheets]
    rw [hy]
    exact Nat.card_unique
  have hunique (b : Y) : Subsingleton (F ⁻¹' {b}) ∧ Nonempty (F ⁻¹' {b}) :=
    Nat.card_eq_one_iff_unique.mp ((hloc.apply_eq_of_preconnectedSpace b y).trans hycard)
  constructor
  · intro a b hab
    have hs := (hunique (F a)).1
    exact congrArg Subtype.val (hs.elim ⟨a, rfl⟩ ⟨b, hab.symm⟩)
  · intro b
    obtain ⟨u⟩ := (hunique b).2
    exact ⟨u.val, u.property⟩


open D12Complex.Mobius
open QcSpec (sphereMapIn sphereMapCoordinateDomain)

open private homeChart from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private abbrev smoothChart (c : SphereCoordinate) : OpenPartialHomeomorph S ℂ :=
  homeChart (M := .sphere) c

private theorem smoothChart_equiv (c : SphereCoordinate) :
    (smoothChart c).toPartialEquiv = sphereCoordinate c := by cases c <;> rfl

private theorem smoothChart_target (c : SphereCoordinate) :
    (smoothChart c).target = univ := by cases c <;> rfl

private theorem has_smoothChart (x : S) : ∃ c, x ∈ (smoothChart c).source := by
  by_cases h : x = sphereInfty
  · exact ⟨.reciprocal, h ▸ OnePoint.infty_ne_coe 0⟩
  · exact ⟨.finite, h⟩

private theorem chart_domain_eq (F : S → S) (c d : SphereCoordinate) :
    sphereMapCoordinateDomain univ F c d = (F ∘ (smoothChart c).symm) ⁻¹' (smoothChart d).source := by
  have hc := smoothChart_equiv c
  have hd := smoothChart_equiv d
  rw [QcSpec.sphereMapCoordinateDomain, QcSpec.sourceCoordinateDomain, ← hc, ← hd]
  change (smoothChart c).target ∩ _ ∩ _ = _
  simp [smoothChart_target, Function.comp_def]

private theorem chart_domain_open {F : S → S} (hF : Continuous F) (c d : SphereCoordinate) :
    IsOpen (sphereMapCoordinateDomain univ F c d) := by
  rw [chart_domain_eq]
  apply (smoothChart d).open_source.preimage (hF.comp _)
  exact continuousOn_univ.mp (by simpa [smoothChart_target] using (smoothChart c).continuousOn_symm)

private theorem chart_formula (F : S → S) (c d : SphereCoordinate) :
    sphereMapIn F c d = (smoothChart d) ∘ F ∘ (smoothChart c).symm := by
  unfold QcSpec.sphereMapIn
  rw [← smoothChart_equiv c, ← smoothChart_equiv d]
  rfl

private theorem chart_mem {F : S → S} {x : S} {c d : SphereCoordinate}
    (hc : x ∈ (smoothChart c).source) (hd : F x ∈ (smoothChart d).source) :
    smoothChart c x ∈ sphereMapCoordinateDomain univ F c d := by
  rw [chart_domain_eq]
  simpa only [mem_preimage, Function.comp_apply, (smoothChart c).left_inv hc] using hd

private theorem sphere_local_homeomorph {F : S → S}
    (hF : SphereSmooth F) (hJ : PositiveSphereJacobian F) : IsLocalHomeomorph F := by
  apply IsLocalHomeomorph.mk
  intro x
  obtain ⟨c, hc⟩ := has_smoothChart x
  obtain ⟨d, hd⟩ := has_smoothChart (F x)
  have hz := chart_mem hc hd
  let g := sphereMapIn F c d
  let z := smoothChart c x
  have hg : ContDiffAt ℝ ∞ g z :=
    (hF.2 c d).contDiffAt ((chart_domain_open hF.1 c d).mem_nhds hz)
  let L := (fderiv ℝ g z).toContinuousLinearEquivOfDetNeZero (ne_of_gt (hJ c d z hz))
  have hD : HasFDerivAt g (L : ℂ →L[ℝ] ℂ) z :=
    (hg.differentiableAt (by simp)).hasFDerivAt
  let e := hg.toOpenPartialHomeomorph g hD (by simp)
  have hz' : z ∈ e.source := hg.mem_toOpenPartialHomeomorph_source hD (by simp)
  let U := sphereMapCoordinateDomain univ F c d
  let E := (smoothChart c).trans ((e.restr U).trans (smoothChart d).symm)
  refine ⟨E, ?_, ?_⟩
  · simp only [E, OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage]
    exact ⟨hc, (e.restr_source' U (chart_domain_open hF.1 c d)).symm ▸ ⟨hz', hz⟩,
      by change _ ∈ (smoothChart d).target; rw [smoothChart_target]; trivial⟩
  · intro y hy
    change y ∈ E.source at hy
    simp only [E, OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage] at hy
    change F y = (smoothChart d).symm (g (smoothChart c y))
    have hyU := ((e.restr_source' U (chart_domain_open hF.1 c d)) ▸ hy.2.1).2
    rw [show U = sphereMapCoordinateDomain univ F c d from rfl, chart_domain_eq] at hyU
    rw [mem_preimage, Function.comp_apply, (smoothChart c).left_inv hy.1] at hyU
    rw [show g = sphereMapIn F c d from rfl, chart_formula, Function.comp_apply, Function.comp_apply,
      (smoothChart c).left_inv hy.1]
    exact ((smoothChart d).left_inv hyU).symm


private theorem smooth_inverse (G : S ≃ₜ S)
    (hF : SphereSmooth G) (hJ : PositiveSphereJacobian G) : SphereSmooth G.symm := by
  refine ⟨G.symm.continuous, fun d c => ?_⟩
  refine fun w hw => ContDiffAt.contDiffWithinAt ?_
  have hx := hw
  rw [chart_domain_eq] at hx
  let y := (smoothChart d).symm w
  let x := G.symm y
  have hc : x ∈ (smoothChart c).source := hx
  have hd : y ∈ (smoothChart d).source := (smoothChart d).map_target (by rw [smoothChart_target]; trivial)
  have hdx : G x ∈ (smoothChart d).source := by simpa [x] using hd
  let g := sphereMapIn G c d
  let z := smoothChart c x
  have hz := chart_mem hc hdx
  have hgw : g z = w := by
    rw [show g = sphereMapIn G c d from rfl, chart_formula]
    simp only [z, Function.comp_apply, (smoothChart c).left_inv hc, x, G.apply_symm_apply]
    exact (smoothChart d).right_inv (by rw [smoothChart_target]; trivial)
  have hg : ContDiffAt ℝ ∞ g z :=
    (hF.2 c d).contDiffAt ((chart_domain_open hF.1 c d).mem_nhds hz)
  let L := (fderiv ℝ g z).toContinuousLinearEquivOfDetNeZero (ne_of_gt (hJ c d z hz))
  have hD : HasFDerivAt g (L : ℂ →L[ℝ] ℂ) z :=
    (hg.differentiableAt (by simp)).hasFDerivAt
  let e := hg.toOpenPartialHomeomorph g hD (by simp)
  have hef : (e : ℂ → ℂ) = g := rfl
  have hze : z ∈ e.source := hg.mem_toOpenPartialHomeomorph_source hD (by simp)
  have hes : ContDiffAt ℝ ∞ (e.symm : ℂ → ℂ) w := by
    rw [← hgw]
    exact hg.to_localInverse hD (by simp)
  have hgc : ContinuousAt (sphereMapIn G.symm d c) w := by
    rw [chart_formula]
    have h1 : ContinuousAt ((smoothChart d).symm : ℂ → S) w :=
      (smoothChart d).continuousAt_symm (by rw [smoothChart_target]; trivial)
    have h2 : ContinuousAt (G.symm : S → S) y := G.symm.continuous.continuousAt
    have h3 : ContinuousAt ((G.symm : S → S) ∘ (smoothChart d).symm) w := h2.comp h1
    exact ContinuousAt.comp (g := (smoothChart c : S → ℂ))
      (f := (G.symm : S → S) ∘ (smoothChart d).symm)
      ((smoothChart c).continuousAt hc) h3
  have hevent := hgc.preimage_mem_nhds (e.open_source.mem_nhds (by
    simpa only [chart_formula, Function.comp_apply] using hze))
  apply hes.congr_of_eventuallyEq
  filter_upwards [hevent, (chart_domain_open G.symm.continuous d c).mem_nhds hw] with v hv hv'
  have hvalid : G.symm ((smoothChart d).symm v) ∈ (smoothChart c).source := by
    rwa [chart_domain_eq] at hv'
  have heq : g (sphereMapIn G.symm d c v) = v := by
    rw [show g = sphereMapIn G c d from rfl, chart_formula G, chart_formula G.symm]
    simp only [Function.comp_apply, (smoothChart c).left_inv hvalid, G.apply_symm_apply]
    exact (smoothChart d).right_inv (by rw [smoothChart_target]; trivial)
  calc
    sphereMapIn G.symm d c v = e.symm (e (sphereMapIn G.symm d c v)) := (e.left_inv hv).symm
    _ = e.symm v := congrArg e.symm (hef ▸ heq)

private def chartMatrix : SphereCoordinate → ℂ → Coefficients
  | .finite, a => !![1, a; 0, 1]
  | .reciprocal, a => !![0, 1; 1, a]

private theorem chartMatrix_regular (c : SphereCoordinate) (a : ℂ) :
    Regular (chartMatrix c a) := by
  cases c <;> simp [chartMatrix, Regular, Matrix.det_fin_two]

private theorem chartMatrix_source (c : SphereCoordinate) (a v : ℂ) :
    mobiusMap (chartMatrix c a) (sphereFinite v) = (smoothChart c).symm (v + a) := by
  cases c with
  | finite =>
    change spherePair _ _ = D12Complex.sphereFinite (v + a)
    simp [chartMatrix, spherePair]
  | reciprocal =>
    change spherePair _ _ = D12Complex.infinityParametrization (v + a)
    simp [chartMatrix, spherePair, D12Complex.infinityParametrization, one_div,
      D12Complex.sphereInfty, D12Complex.sphereFinite]

private theorem chartMatrix_target (d : SphereCoordinate) {y : S}
    (hy : y ∈ (smoothChart d).source) :
    mobiusMap (chartMatrix d 0) y = sphereFinite (smoothChart d y) := by
  rw [← (smoothChart d).left_inv hy]
  have ha : ∀ v : ℂ, mobiusMap (chartMatrix d 0) ((smoothChart d).symm v) = sphereFinite v := by
    intro v
    cases d with
    | finite =>
      change spherePair _ _ = _
      simp [chartMatrix, spherePair, sphereFinite]
    | reciprocal =>
      change mobiusMap _ (D12Complex.infinityParametrization v) = _
      by_cases hv : v = 0
      · subst v
        simp only [D12Complex.infinityParametrization]
        simp [mobiusMap, chartMatrix, spherePair, D12Complex.sphereInfty, sphereFinite]
      · simp only [D12Complex.infinityParametrization, ite_eq_right hv]
        change spherePair _ _ = _
        simp [chartMatrix, spherePair, inv_ne_zero hv, sphereFinite]
  rw [ha, (smoothChart d).right_inv ((smoothChart d).map_source hy)]

private theorem orientation_of_sphere_jacobian (G : S ≃ₜ S)
    (hF : SphereSmooth G) (hJ : PositiveSphereJacobian G) : OrientationPreserving G := by
  apply orientationPreserving_of_positiveJacobian
  intro x
  obtain ⟨c, hc⟩ := has_smoothChart x
  obtain ⟨d, hd⟩ := has_smoothChart (G x)
  let a := smoothChart c x
  let g := sphereMapIn G c d
  have haz := chart_mem hc hd
  have hg : DifferentiableAt ℝ g a :=
    ((hF.2 c d).contDiffAt ((chart_domain_open hF.1 c d).mem_nhds haz)).differentiableAt (by simp)
  have hD : HasFDerivAt (fun v : ℂ => g (v + a)) (fderiv ℝ g a) 0 := by
    have ht : HasFDerivAt (fun v : ℂ => v + a) (ContinuousLinearMap.id ℝ ℂ) 0 :=
      (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).add_const a
    change HasFDerivAt (g ∘ (fun v : ℂ => v + a)) (fderiv ℝ g a) 0
    simpa using (show HasFDerivAt g (fderiv ℝ g a) (0 + a) by simpa using hg.hasFDerivAt).comp 0 ht
  refine ⟨chartMatrix c a, chartMatrix d 0, fderiv ℝ g a, chartMatrix_regular c a,
    chartMatrix_regular d 0, ?_, ?_, ?_, hJ c d a haz⟩
  · rw [chartMatrix_source, zero_add, (smoothChart c).left_inv hc]
  · rw [chartMatrix_target d hd]
    exact OnePoint.coe_ne_infty _
  · apply hD.congr_of_eventuallyEq
    have ht : ContinuousAt (fun v : ℂ => v + a) 0 := continuousAt_id.add continuousAt_const
    have hev : ∀ᶠ v : ℂ in 𝓝 0, v + a ∈ sphereMapCoordinateDomain univ G c d :=
      ht.preimage_mem_nhds (by simpa using (chart_domain_open hF.1 c d).mem_nhds haz)
    filter_upwards [hev] with v hv
    rw [chart_domain_eq] at hv
    change G ((smoothChart c).symm (v + a)) ∈ (smoothChart d).source at hv
    unfold OrientationSpec.orientationCoordinate
    rw [chartMatrix_source, chartMatrix_target d hv]
    rw [show g = sphereMapIn G c d from rfl, chart_formula]
    rfl

theorem global_diffeomorphism : SmoothSpec.global_diffeomorphism_type := by
  rintro F hF hJ ⟨x, y, hy⟩
  have hl := sphere_local_homeomorph hF hJ
  let G := IsHomeomorph.homeomorph F ⟨hF.1, hl.isOpenMap, bijective_of_singleton_fiber hl hy⟩
  exact ⟨G, rfl, smooth_inverse G hF hJ, orientation_of_sphere_jacobian G hF hJ⟩


open Complex (I)
open QcSpec (planeDz planeDbar planePartial wirtingerZ wirtingerBar)
open CoefficientSpec (beltramiPullValue sphereCoefficientIn)
open private fderiv_complex wirtinger_comp from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Qcweak

private theorem complex_wirtinger {P : ℂ → ℂ} {z : ℂ} (hP : DifferentiableAt ℂ P z) :
    planeDz P z = deriv P z ∧ planeDbar P z = 0 := by
  have hI : I * (deriv P z * I) = -deriv P z := by
    linear_combination deriv P z * Complex.I_sq
  unfold planeDz planeDbar planePartial wirtingerZ wirtingerBar
  rw [fderiv_complex hP 1, fderiv_complex hP I, mul_one, hI]
  constructor <;> ring

private theorem real_comp_wirtinger {F P : ℂ → ℂ} {z : ℂ}
    (hF : DifferentiableAt ℝ F (P z)) (hP : DifferentiableAt ℝ P z) :
    planeDz (F ∘ P) z = planeDz F (P z) * planeDz P z +
      planeDbar F (P z) * star (planeDbar P z) ∧
    planeDbar (F ∘ P) z = planeDz F (P z) * planeDbar P z +
      planeDbar F (P z) * star (planeDz P z) := by
  have hd := (hF.hasFDerivAt.comp z hP.hasFDerivAt).fderiv
  unfold planeDz planeDbar planePartial
  rw [hd]
  exact wirtinger_comp _ _

private theorem complex_jacobian {P : ℂ → ℂ} {z : ℂ} (hP : DifferentiableAt ℂ P z)
    (ha : deriv P z ≠ 0) : 0 < (fderiv ℝ P z).det := by
  rw [← Qcweak.jacobian_eq_det P z]
  obtain ⟨hZ, hbar⟩ := complex_wirtinger hP
  change 0 < ‖planeDz P z‖ ^ 2 - ‖planeDbar P z‖ ^ 2
  rw [hZ, hbar]
  simpa using (sq_pos_of_pos (norm_pos_iff.mpr ha))

private theorem jacobian_comp {F P : ℂ → ℂ} {z : ℂ}
    (hF : DifferentiableAt ℝ F (P z)) (hP : DifferentiableAt ℝ P z) :
    (fderiv ℝ (F ∘ P) z).det = (fderiv ℝ F (P z)).det * (fderiv ℝ P z).det := by
  rw [(hF.hasFDerivAt.comp z hP.hasFDerivAt).fderiv]
  exact LinearMap.det_comp _ _

private theorem principal_continuous {H : ℂ → ℂ} (hH : Continuous H)
    (hd : NonzeroDerivativeSpec.Decays (fun z => H z - z)) :
    Continuous (OnePoint.map H) := by
  apply OnePoint.continuous_map hH
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  apply Filter.tendsto_atTop.2
  intro b
  obtain ⟨R, hR, C, hC, hbound⟩ := hd
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop R,
    tendsto_norm_cobounded_atTop.eventually_ge_atTop (b + C / R)] with z hz hb
  have hle : ‖H z - z‖ ≤ C / R :=
    (hbound z hz).trans (div_le_div_of_nonneg_left hC hR hz.le)
  have htri := norm_sub_le (H z) (H z - z)
  rw [sub_sub_cancel] at htri
  linarith

private theorem principal_holomorphic_exterior {β H : ℂ → ℂ}
    (hs : HasCompactSupport β) (hH : ContDiff ℝ ∞ H)
    (he : ∀ z, planeDbar H z = β z * planeDz H z) :
    ∃ R > (0 : ℝ), DifferentiableOn ℂ H {z | R < ‖z‖} := by
  obtain ⟨R, hR, hbound⟩ := hs.isCompact.isBounded.exists_pos_norm_le
  refine ⟨R, hR, fun z hz => DifferentiableAt.differentiableWithinAt ?_⟩
  have hzβ : β z = 0 := by
    by_contra hn
    exact (not_lt_of_ge (hbound z (subset_tsupport _ hn))) hz
  have hd : planeDbar H z = 0 := by simp [he, hzβ]
  refine differentiableAt_complex_iff_differentiableAt_real.mpr
    ⟨(hH.differentiable (by simp)) z, ?_⟩
  unfold planeDbar planePartial wirtingerBar at hd
  rw [div_eq_zero_iff] at hd
  rcases hd with heq | hn
  · rw [smul_eq_mul]
    linear_combination -I * heq + fderiv ℝ H z I * Complex.I_sq
  · norm_num at hn

private theorem reciprocal_map_formula (H : ℂ → ℂ) :
    sphereMapIn (OnePoint.map H) .reciprocal .reciprocal = reciprocalExtension H := by
  funext z
  rw [chart_formula]
  change D12Complex.infinityCoordinate (OnePoint.map H (D12Complex.infinityParametrization z)) = _
  by_cases hz : z = 0 <;>
    simp [D12Complex.infinityCoordinate, D12Complex.infinityParametrization,
      D12Complex.sphereInfty, D12Complex.sphereFinite, SmoothSpec.reciprocalExtension,
      hz, OnePoint.map_infty, OnePoint.map_some, OnePoint.elim] <;> rfl


private def chartPlane : SphereCoordinate → ℂ → ℂ
  | .finite => id
  | .reciprocal => Inv.inv

private theorem chartPlane_jet {c : SphereCoordinate} {z : ℂ}
    (hz : c = .reciprocal → z ≠ 0) :
    ContDiffAt ℝ ∞ (chartPlane c) z ∧ DifferentiableAt ℂ (chartPlane c) z ∧
      deriv (chartPlane c) z ≠ 0 := by
  cases c with
  | finite => simp [chartPlane, contDiffAt_id, differentiableAt_id]
  | reciprocal =>
    have hn := hz rfl
    refine ⟨contDiffAt_id.inv hn, differentiableAt_inv hn, ?_⟩
    rw [chartPlane, (hasDerivAt_inv hn).deriv]
    exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hn))

private theorem chartPlane_param {c : SphereCoordinate} {z : ℂ}
    (hz : c = .reciprocal → z ≠ 0) :
    (smoothChart c).symm z = sphereFinite (chartPlane c z) := by
  cases c with
  | finite => rfl
  | reciprocal =>
    change D12Complex.infinityParametrization z = _
    simp [D12Complex.infinityParametrization, hz rfl, chartPlane, sphereFinite]

private theorem principal_finite_chart_formula (H : ℂ → ℂ) (c d : SphereCoordinate) {z : ℂ}
    (hz : c = .reciprocal → z ≠ 0) :
    sphereMapIn (OnePoint.map H) c d =ᶠ[𝓝 z] chartPlane d ∘ (H ∘ chartPlane c) := by
  have h : ∀ᶠ v in 𝓝 z, c = .reciprocal → v ≠ 0 := by
    by_cases hc : c = .reciprocal
    · have hne : ∀ᶠ v : ℂ in 𝓝 z, v ≠ 0 := isOpen_ne.mem_nhds (hz hc)
      simpa [hc] using hne
    · simp [hc]
  filter_upwards [h] with v hv
  rw [chart_formula, Function.comp_apply, Function.comp_apply, chartPlane_param hv]
  cases d <;> rfl

private theorem principal_chart_coefficient (β : ℂ → ℂ) {c : SphereCoordinate} {z : ℂ}
    (hz : c = .reciprocal → z ≠ 0) :
    sphereCoefficientIn c (fun x => OnePoint.elim x 0 β) z =
      beltramiPullValue (deriv (chartPlane c) z) (β (chartPlane c z)) := by
  cases c with
  | finite => simp [sphereCoefficientIn, beltramiPullValue, chartPlane, OnePoint.elim]; rfl
  | reciprocal =>
    rw [show deriv (chartPlane .reciprocal) z = -(z ^ 2)⁻¹ from
      (hasDerivAt_inv (hz rfl)).deriv]
    rfl

private theorem principal_chart_at_finite {β H : ℂ → ℂ} (hH : ContDiff ℝ ∞ H)
    (he : ∀ z, planeDbar H z = β z * planeDz H z)
    (hJ : ∀ z, 0 < (fderiv ℝ H z).det) {c d : SphereCoordinate} {z : ℂ}
    (hz : c = .reciprocal → z ≠ 0)
    (hv : z ∈ sphereMapCoordinateDomain univ (OnePoint.map H) c d) :
    let g := sphereMapIn (OnePoint.map H) c d
    ContDiffAt ℝ ∞ g z ∧ 0 < (fderiv ℝ g z).det ∧
      planeDbar g z = sphereCoefficientIn c (fun x => OnePoint.elim x 0 β) z * planeDz g z := by
  dsimp only
  let P := chartPlane c
  let T := chartPlane d
  have ht : d = .reciprocal → H (P z) ≠ 0 := by
    rintro rfl
    rw [chart_domain_eq] at hv
    rw [mem_preimage, Function.comp_apply, chartPlane_param hz] at hv
    intro he
    change (sphereFinite (H (P z))) ≠ sphereFinite 0 at hv
    exact hv (congrArg sphereFinite he)
  obtain ⟨hPs, hP, hnP⟩ := chartPlane_jet hz
  obtain ⟨hTs, hT, hnT⟩ := chartPlane_jet ht
  have hHs := hH.contDiffAt (x := P z)
  have hHd := hHs.differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hC := hHd.comp z (hP.restrictScalars ℝ)
  have hform := principal_finite_chart_formula H c d hz
  have hfd := hform.fderiv_eq (𝕜 := ℝ)
  have hpos : 0 < (fderiv ℝ (T ∘ (H ∘ P)) z).det := by
    rw [jacobian_comp (F := T) (P := H ∘ P) (hT.restrictScalars ℝ) hC,
      jacobian_comp hHd (hP.restrictScalars ℝ)]
    exact mul_pos (complex_jacobian hT hnT) (mul_pos (hJ _) (complex_jacobian hP hnP))
  have hEq : planeDbar (T ∘ (H ∘ P)) z =
      sphereCoefficientIn c (fun x => OnePoint.elim x 0 β) z * planeDz (T ∘ (H ∘ P)) z := by
    obtain ⟨hPz, hPb⟩ := complex_wirtinger hP
    obtain ⟨hTz, hTb⟩ := complex_wirtinger hT
    obtain ⟨hdz, hdb⟩ := real_comp_wirtinger hHd (hP.restrictScalars ℝ)
    obtain ⟨htz, htb⟩ := real_comp_wirtinger (F := T) (P := H ∘ P) (hT.restrictScalars ℝ) hC
    rw [htb, htz, hdz, hdb]
    simp only [P, T, Function.comp_apply] at *
    rw [hTb, hTz, hPz, hPb, he, principal_chart_coefficient β hz]
    unfold beltramiPullValue
    simp only [star_zero, mul_zero, add_zero, zero_add]
    field_simp [hnP]
    ring
  refine ⟨(hTs.comp z (hHs.comp z hPs)).congr_of_eventuallyEq hform, ?_, ?_⟩
  · rwa [hfd]
  · unfold planeDbar planeDz planePartial at hEq ⊢
    rwa [hfd]

private theorem principal_chart_properties {β H : ℂ → ℂ} (hβ : HasCompactSupport β)
    (hH : ContDiff ℝ ∞ H)
    (he : ∀ z, planeDbar H z = β z * planeDz H z)
    (hJ : ∀ z, 0 < (fderiv ℝ H z).det)
    (hd : NonzeroDerivativeSpec.Decays (fun z => H z - z)) :
    SmoothSphereBeltrami β (OnePoint.map H) ∧ PositiveSphereJacobian (OnePoint.map H) ∧
      AnalyticAt ℂ (sphereMapIn (OnePoint.map H) .reciprocal .reciprocal) 0 ∧
      HasDerivAt (sphereMapIn (OnePoint.map H) .reciprocal .reciprocal) 1 0 := by
  obtain ⟨ha, hder⟩ := reciprocal_extension H (principal_holomorphic_exterior hβ hH he) hd
  change AnalyticAt ℂ (reciprocalExtension H) 0 at ha
  change HasDerivAt (reciprocalExtension H) 1 0 at hder
  rw [← reciprocal_map_formula H] at ha hder
  have hcharts (c d : SphereCoordinate) (z : ℂ)
      (hz : z ∈ sphereMapCoordinateDomain univ (OnePoint.map H) c d) :
      let g := sphereMapIn (OnePoint.map H) c d
      ContDiffAt ℝ ∞ g z ∧ 0 < (fderiv ℝ g z).det ∧
        planeDbar g z = sphereCoefficientIn c (fun x => OnePoint.elim x 0 β) z * planeDz g z := by
    by_cases h : c = .reciprocal ∧ z = 0
    · obtain ⟨rfl, rfl⟩ := h
      have hd : d = .reciprocal := by
        rw [chart_domain_eq] at hz
        cases d with
        | reciprocal => rfl
        | finite =>
          change OnePoint.map H (D12Complex.infinityParametrization 0) ≠ OnePoint.infty at hz
          exact (hz (by simp [D12Complex.infinityParametrization, D12Complex.sphereInfty])).elim
      subst d
      have hj := complex_jacobian hder.differentiableAt (hder.deriv.symm ▸ one_ne_zero)
      have hsm : AnalyticAt ℝ (sphereMapIn (OnePoint.map H) .reciprocal .reciprocal) 0 := ha.restrictScalars
      refine ⟨hsm.contDiffAt, hj, ?_⟩
      rw [(complex_wirtinger hder.differentiableAt).2]
      simp [sphereCoefficientIn, beltramiPullValue]
    · exact principal_chart_at_finite hH he hJ (fun hc hz' => h ⟨hc, hz'⟩) hz
  exact ⟨⟨⟨principal_continuous hH.continuous hd,
    fun c d z hz => (hcharts c d z hz).1.contDiffWithinAt⟩,
    fun c d z hz => (hcharts c d z hz).2.2⟩,
    fun c d z hz => (hcharts c d z hz).2.1, ha, hder⟩

private theorem principal_solution_with_jacobian :
    ∀ (β : ℂ → ℂ) (k : ℝ), ContDiff ℝ ∞ β → HasCompactSupport β →
      (∀ z, ‖β z‖ ≤ k) → k < 1 →
      ∃ G : S ≃ₜ S, SmoothSpec.ExtendsPrincipalSolution β G ∧
        SmoothSphereBeltrami β G ∧ SphereSmooth G.symm ∧ OrientationPreserving G ∧
        PositiveSphereJacobian G := by
  intro β k hβ hβc hbound hk
  obtain ⟨u, u₂, f, f₂, H, w, hu, hu₂, hf, hf₂, hfc, hf₂c, hfu, hf₂u, hHf, hwf,
    hH, hw, he, hwe, hd, hQ, hDz, hJ⟩ := NonzeroDerivative.smooth_principal_derivative β k hβ hβc hbound hk
  let F := OnePoint.map H
  obtain ⟨heq, hj, ha, hder⟩ := principal_chart_properties hβc hH he (fun z => (hJ z).1) hd
  have hfiber : F ⁻¹' {sphereInfty} = {sphereInfty} := by
    ext x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z =>
      change ((H z : ℂ) : OnePoint ℂ) = OnePoint.infty ↔ (z : OnePoint ℂ) = OnePoint.infty
      simp
  obtain ⟨G, hG, hGs, hGo⟩ := global_diffeomorphism F heq.1 hj ⟨_, _, hfiber⟩
  refine ⟨G, ⟨u, f, hu, hfu, hf, hfc, ?_, ?_, ?_, ?_⟩, ?_, hGs, hGo, ?_⟩
  · intro z
    rw [show G (sphereFinite z) = F (sphereFinite z) from congrFun hG _]
    change sphereFinite (H z) = _
    rw [hHf]
  · exact congrFun hG sphereInfty
  · rwa [hG]
  · rwa [hG]
  · rwa [hG]

  · rwa [hG]

theorem smooth_principal_solution : SmoothSpec.smooth_principal_solution_type := by
  intro β k hs hc hb hk
  obtain ⟨G, hpr, he, hGs, hGo, _⟩ :=
    principal_solution_with_jacobian β k hs hc hb hk
  exact ⟨G, hpr, he, hGs, hGo⟩

private theorem continuous_mobius_map (M : Coefficients) (hM : Regular M) :
    Continuous (mobiusMap M) :=
  continuous_iff_continuousAt.mpr fun x => (mobiusMap_holomorphic M hM).2 x (mem_univ x) |>.1

private theorem mobius_chart_derivative (M : Coefficients) (hM : Regular M)
    {c d : SphereCoordinate} {z : ℂ}
    (hz : z ∈ sphereMapCoordinateDomain univ (mobiusMap M) c d) :
    ∃ a ≠ 0, HasDerivAt (sphereMapIn (mobiusMap M) c d) a z := by
  let N := M.submatrix (MobiusSpec.chartOrder d) (MobiusSpec.chartOrder c)
  have hN : N.det ≠ 0 := by
    have hperm : N = (M.submatrix id
        ((MobiusSpec.chartOrder d).symm.trans (MobiusSpec.chartOrder c))).submatrix
          (MobiusSpec.chartOrder d) (MobiusSpec.chartOrder d) := by
      ext i j
      simp [N, Matrix.submatrix_apply]
    rw [hperm, Matrix.det_submatrix_equiv_self, Matrix.det_permute']
    exact mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _)) hM
  have hformula (w : ℂ) (hw : w ∈ sphereMapCoordinateDomain univ (mobiusMap M) c d) :
      N 1 0 * w + N 1 1 ≠ 0 ∧
      sphereMapIn (mobiusMap M) c d w = (N 0 0 * w + N 0 1) / (N 1 0 * w + N 1 1) := by
    apply (mobiusMap_chartFormula M hM c d w).mp
    rw [chart_domain_eq] at hw
    rw [← smoothChart_equiv c, ← smoothChart_equiv d]
    exact hw
  have hn := (hformula z hz).1
  have ha := ((hasDerivAt_id z).const_mul (N 0 0)).add_const (N 0 1)
  have hb := ((hasDerivAt_id z).const_mul (N 1 0)).add_const (N 1 1)
  have hd := ha.div hb hn
  have he : N 0 0 * 1 * (N 1 0 * z + N 1 1) -
      (N 0 0 * z + N 0 1) * (N 1 0 * 1) = N.det := by
    rw [Matrix.det_fin_two]
    ring
  simp only [id_eq] at hd
  rw [he] at hd
  refine ⟨_, div_ne_zero hN (pow_ne_zero _ hn), hd.congr_of_eventuallyEq ?_⟩
  filter_upwards [(chart_domain_open (continuous_mobius_map M hM) c d).mem_nhds hz] with w hw
  exact (hformula w hw).2

private theorem mobius_sphere_smooth (M : Coefficients) (hM : Regular M) :
    SphereSmooth (mobiusMap M) := by
  refine ⟨continuous_mobius_map M hM, fun c d z hz => ?_⟩
  have ho := chart_domain_open (continuous_mobius_map M hM) c d
  have ha : AnalyticAt ℂ (sphereMapIn (mobiusMap M) c d) z :=
    (show DifferentiableOn ℂ (sphereMapIn (mobiusMap M) c d) _ from
      fun w hw => by
        obtain ⟨a, _, ha⟩ := mobius_chart_derivative M hM hw
        exact ha.differentiableAt.differentiableWithinAt).analyticAt (ho.mem_nhds hz)
  have hs : AnalyticAt ℝ (sphereMapIn (mobiusMap M) c d) z := ha.restrictScalars
  exact (hs.contDiffAt (n := ∞)).contDiffWithinAt

private theorem chart_composition {F T : S → S} (hF : Continuous F)
    {c b d : SphereCoordinate} {z : ℂ}
    (hb : z ∈ sphereMapCoordinateDomain univ F c b) :
    sphereMapIn (T ∘ F) c d =ᶠ[𝓝 z] sphereMapIn T b d ∘ sphereMapIn F c b := by
  filter_upwards [(chart_domain_open hF c b).mem_nhds hb] with w hw
  have hb' : F ((smoothChart c).symm w) ∈ (smoothChart b).source := by
    rwa [chart_domain_eq] at hw
  simp only [chart_formula, Function.comp_apply, (smoothChart b).left_inv hb']

private theorem intermediate_domains {F T : S → S}
    {c d : SphereCoordinate} {z : ℂ}
    (hd : z ∈ sphereMapCoordinateDomain univ (T ∘ F) c d) :
    ∃ b : SphereCoordinate, z ∈ sphereMapCoordinateDomain univ F c b ∧
      sphereMapIn F c b z ∈ sphereMapCoordinateDomain univ T b d := by
  obtain ⟨b, hb⟩ := has_smoothChart (F ((smoothChart c).symm z))
  refine ⟨b, by rwa [chart_domain_eq], ?_⟩
  rw [chart_domain_eq] at hd ⊢
  simpa only [chart_formula, mem_preimage, Function.comp_apply, (smoothChart b).left_inv hb] using hd

private theorem sphere_smooth_comp {F T : S → S} (hF : SphereSmooth F) (hT : SphereSmooth T) :
    SphereSmooth (T ∘ F) := by
  refine ⟨hT.1.comp hF.1, fun c d z hz => ?_⟩
  obtain ⟨b, hb, ht⟩ := intermediate_domains hz
  have hf := (hF.2 c b).contDiffAt ((chart_domain_open hF.1 c b).mem_nhds hb)
  have hg := (hT.2 b d).contDiffAt ((chart_domain_open hT.1 b d).mem_nhds ht)
  exact ((hg.comp z hf).congr_of_eventuallyEq (chart_composition (T := T) (d := d) hF.1 hb)).contDiffWithinAt

private theorem mobius_postcomposition {β : ℂ → ℂ} {F : S → S}
    (hF : SmoothSphereBeltrami β F) (hJ : PositiveSphereJacobian F)
    (M : Coefficients) (hM : Regular M) :
    SmoothSphereBeltrami β (mobiusMap M ∘ F) ∧ PositiveSphereJacobian (mobiusMap M ∘ F) := by
  have hfs := hF.1
  have hms := mobius_sphere_smooth M hM
  have hlocal (c d : SphereCoordinate) (z : ℂ)
      (hz : z ∈ sphereMapCoordinateDomain univ (mobiusMap M ∘ F) c d) :
      let g := sphereMapIn (mobiusMap M ∘ F) c d
      planeDbar g z = sphereCoefficientIn c (fun x => OnePoint.elim x 0 β) z * planeDz g z ∧
        0 < (fderiv ℝ g z).det := by
    dsimp only
    obtain ⟨b, hb, ht⟩ := intermediate_domains hz
    let f := sphereMapIn F c b
    let m := sphereMapIn (mobiusMap M) b d
    have hf : DifferentiableAt ℝ f z :=
      ((hfs.2 c b).contDiffAt ((chart_domain_open hfs.1 c b).mem_nhds hb)).differentiableAt (by simp)
    obtain ⟨a, hna, hmd⟩ := mobius_chart_derivative M hM ht
    have hm : DifferentiableAt ℂ m (f z) := hmd.differentiableAt
    have hdet := complex_jacobian hm (hmd.deriv.symm ▸ hna)
    have hd := (chart_composition (T := mobiusMap M) (d := d) hfs.1 hb).fderiv_eq (𝕜 := ℝ)
    constructor
    · have he : planeDbar (m ∘ f) z =
          sphereCoefficientIn c (fun x => OnePoint.elim x 0 β) z * planeDz (m ∘ f) z := by
        obtain ⟨hcz, hcb⟩ := real_comp_wirtinger (hm.restrictScalars ℝ) hf
        have hmb := (complex_wirtinger hm).2
        have hfb : planeDbar f z =
            sphereCoefficientIn c (fun x => OnePoint.elim x 0 β) z * planeDz f z := hF.2 c b z hb
        rw [hcz, hcb, hmb, hfb]
        ring
      unfold planeDz planeDbar planePartial at he ⊢
      rwa [hd]
    · rw [hd, jacobian_comp (F := m) (P := f) (hm.restrictScalars ℝ) hf]
      exact mul_pos hdet (hJ c b z hb)
  exact ⟨⟨sphere_smooth_comp hfs hms, fun c d z hz => (hlocal c d z hz).1⟩,
    fun c d z hz => (hlocal c d z hz).2⟩

private def tripleOfInj (p : Fin 3 → S) (hp : Function.Injective p) : MobiusTriple :=
  ⟨(p 0, p 1, p 2), hp.ne (by decide), hp.ne (by decide), hp.ne (by decide)⟩

theorem smooth_normalized_solution : SmoothSpec.smooth_normalized_solution_type := by
  intro β k hβ hc hb hk p q hp hq
  obtain ⟨G, hpr, he, hGs, hGo, hj⟩ :=
    principal_solution_with_jacobian β k hβ hc hb hk
  let t := tripleOfInj (G ∘ p) (G.injective.comp hp)
  let u := tripleOfInj q hq
  obtain ⟨⟨M, hM, hmat⟩, h0, h1, h2, _⟩ := mobiusNormalization_unique t u
  let N : S ≃ₜ S :=
    { toFun := mobiusMap M
      invFun := mobiusMap (inverseCoefficients M)
      left_inv := (mobiusMap_inverse M hM).1
      right_inv := (mobiusMap_inverse M hM).2
      continuous_toFun := continuous_mobius_map M hM
      continuous_invFun := continuous_mobius_map _ (regular_inverseCoefficients M hM) }
  obtain ⟨hF, hJ⟩ := mobius_postcomposition he hj M hM
  refine ⟨G, N, hpr, he, hGs, hGo, ⟨M, hM, rfl⟩, ⟨hp, hq, ?_⟩, hF, ?_, ?_⟩
  · intro i
    rw [hmat] at h0 h1 h2
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · exact sphere_smooth_comp (F := N.symm) (T := G.symm)
      (mobius_sphere_smooth _ (regular_inverseCoefficients M hM)) hGs
  · exact orientation_of_sphere_jacobian (G.trans N) hF.1 hJ


open MeasureTheory
open QcSpec (HasW12Derivatives HasWeakPartial PlaneLocallyL2 PlaneWeakBeltrami)
open private compact_memLp locallyIntegrable_of_l2 pair_restrict smooth_test_identity
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Qcweak

private theorem smooth_hasW12Derivatives {U : Set ℂ} {g : ℂ → ℂ}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) :
    HasW12Derivatives U g (planePartial 1 g) (planePartial I g) := by
  have hs (z : ℂ) (hz : z ∈ U) := hg.contDiffAt (hU.mem_nhds hz)
  have hg2 : PlaneLocallyL2 U g := fun K hK hKU =>
    compact_memLp hK (hg.continuousOn.mono hKU) 2
  have hp (e : ℂ) : PlaneLocallyL2 U (planePartial e g) := by
    intro K hK hKU
    apply compact_memLp hK _ 2
    intro z hz
    exact (((hs z (hKU hz)).continuousAt_fderiv (by simp)).clm_apply
      continuousAt_const).continuousWithinAt
  have hwp (e : ℂ) : HasWeakPartial U e g (planePartial e g) := by
    refine ⟨hU, locallyIntegrable_of_l2 hU hg2, locallyIntegrable_of_l2 hU (hp e), ?_⟩
    intro φ hφ
    have hder : Function.support (planePartial e φ) ⊆ tsupport (φ : ℂ → ℂ) :=
      (subset_tsupport _).trans (tsupport_fderiv_apply_subset ℝ e)
    rw [pair_restrict (subset_tsupport _) hφ, pair_restrict hder hφ]
    exact smooth_test_identity φ rfl (fun z hz => (hs z (hφ hz)).of_le (by simp)) e
  exact ⟨hg2, hp 1, hp I, hwp 1, hwp I⟩

/-- The classical solution supplies the Sobolev derivatives in the upstream chart convention. -/
theorem smoothSphereBeltrami_planeWeak {β : ℂ → ℂ} {F : S → S}
    (hF : SmoothSphereBeltrami β F) (c d : SphereCoordinate) :
    PlaneWeakBeltrami (sphereMapCoordinateDomain univ F c d)
      (sphereCoefficientIn c (fun x => OnePoint.elim x 0 β)) (sphereMapIn F c d) := by
  let U := sphereMapCoordinateDomain univ F c d
  let g := sphereMapIn F c d
  have hU := chart_domain_open hF.1.1 c d
  refine ⟨planePartial 1 g, planePartial I g, smooth_hasW12Derivatives hU (hF.1.2 c d), ?_⟩
  exact (ae_restrict_mem hU.measurableSet).mono (hF.2 c d)

end YeChenII
