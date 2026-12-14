import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZContinuationLocalEnergy
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZContinuationCutoff
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZContinuationGreen
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZContinuationInitialEnergy
namespace LocalUniformity.Eisenstein.ZContinuationLocalEnergy

open MeasureTheory Topology Filter
open scoped ContDiff InnerProductSpace
open Hyperbolic ZSeriesSpec ZQuotientSpec ZEnergySpec
open KubSpec (Group)
open ZContinuationCutoffSpec (IsHeightCutoff cutoffMean eigenvalue endHeightFunction)
open ZContinuationInitialEnergySpec (Represents convergenceDomain CommonInvariance combination meanLeading)
open ZContinuationGreenSpec (quotientGradient)
open ZContinuationLocalEnergySpec

noncomputable section

attribute [local instance] ZEnergySpec.orbitBorel
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

open private isOpen_upper smoothGradient_norm_sq
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyFoundation
open private smooth_action from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZQuotient

private theorem lift_mul {H : Subgroup Group} (u v : OrbitSpace H → ℂ) :
    liftScalar (u * v) = liftScalar u * liftScalar v := by
  funext p
  by_cases hp : p ∈ upper <;> simp [liftScalar, hp]

private theorem gradient_mul {H : Subgroup Group} (d : VolumeFrame H)
    {u v : OrbitSpace H → ℂ} (hu : ContDiffOn ℝ ∞ (liftScalar u) upper)
    (hv : ContDiffOn ℝ ∞ (liftScalar v) upper) (p : Upper) :
    smoothGradient d (u * v) p =
      u (project H p) • smoothGradient d v p + v (project H p) • smoothGradient d u p := by
  have hdu := (hu.contDiffAt (isOpen_upper.mem_nhds p.property)).differentiableAt (by simp)
  have hdv := (hv.contDiffAt (isOpen_upper.mem_nhds p.property)).differentiableAt (by simp)
  apply PiLp.ext
  intro i
  simp only [smoothGradient, PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    partialDerivative, lift_mul, fderiv_mul hdu hdv,
    add_apply, smul_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [liftScalar, dite_eq_left p.property]
  ring

private theorem gradient_at_project {H : Subgroup Group} (d : VolumeFrame H)
    {u : OrbitSpace H → ℂ} (charts : QuotientCharts H) (hu : SmoothTest u) (p : Upper) :
    quotientGradient d u (project H p) = smoothGradient d u p := by
  have he : project H (project H p).out = project H p := Quot.out_eq _
  obtain ⟨a, ha, hEq, _, _⟩ := charts.2.2.2 _ _ he
  exact ZEnergy.smoothGradient_respects_orbits d hu ⟨a, ha, hEq⟩

private theorem quotient_continuous {H : Subgroup Group} {u : OrbitSpace H → ℂ}
    (hu : ContDiffOn ℝ ∞ (liftScalar u) upper) : Continuous u := by
  apply isQuotientMap_quot_mk.continuous_iff.mpr
  have h := continuousOn_iff_continuous_domRestrict.mp hu.continuousOn
  change Continuous (fun p : Upper => u (project H p))
  convert h using 1
  funext p
  simp [liftScalar, p.property]

private theorem gradient_zero {H : Subgroup Group} (d : VolumeFrame H)
    {u : OrbitSpace H → ℂ} {x : OrbitSpace H} (hx : x ∉ tsupport u) :
    quotientGradient d u x = 0 := by
  let p : Upper := x.out
  let U : Set Upper := project H ⁻¹' (tsupport u)ᶜ
  have hU : IsOpen U := isClosed_closure.isOpen_compl.preimage continuous_quot_mk
  have hpU : p.val ∈ (Subtype.val : Upper → Coordinates) '' U :=
    ⟨p, by simpa [U, p, project] using hx, rfl⟩
  have hu0 : liftScalar u =ᶠ[𝓝 p.val] (fun _ => 0) := by
    filter_upwards [((isOpen_upper.isOpenMap_subtype_val _ hU).mem_nhds hpU)] with y hy
    obtain ⟨q, hq, rfl⟩ := hy
    simp [liftScalar, q.property, image_eq_zero_of_notMem_tsupport hq]
  change smoothGradient d u p = 0
  apply PiLp.ext
  intro i
  simp [smoothGradient, partialDerivative, hu0.fderiv_eq]

private theorem gradient_norm_continuous {H : Subgroup Group} (d : VolumeFrame H)
    {u : OrbitSpace H → ℂ} (charts : QuotientCharts H) (hu : SmoothTest u) :
    Continuous (fun x => ‖quotientGradient d u x‖) := by
  have hpart (i : Fin 3) :
      Continuous (fun p : Upper => partialDerivative i (liftScalar u) p.val) := by
    have hp : ContinuousOn (partialDerivative i (liftScalar u)) upper :=
      (hu.2.continuousOn_fderiv_of_isOpen isOpen_upper (by simp)).clm_apply continuousOn_const
    exact continuousOn_iff_continuous_domRestrict.mp hp
  have hy : Continuous (fun p : Upper => (p.val 2 : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_apply 2).comp continuous_subtype_val)
  have hnormsq : Continuous (fun x => ‖quotientGradient d u x‖ ^ 2) := by
    apply isQuotientMap_quot_mk.continuous_iff.mpr
    change Continuous (fun p : Upper => ‖quotientGradient d u (project H p)‖ ^ 2)
    simp_rw [gradient_at_project d charts hu, smoothGradient_norm_sq]
    exact continuous_finsetSum _ fun i _ => ((hy.mul (hpart i)).norm).pow 2
  simpa only [Real.sqrt_sq (norm_nonneg _)] using hnormsq.sqrt

private theorem smoothTest_mul {H : Subgroup Group} {u v : OrbitSpace H → ℂ}
    (hu : SmoothTest u) (hv : ContDiffOn ℝ ∞ (liftScalar v) upper) : SmoothTest (u * v) :=
  ⟨hu.1.mul_right, lift_mul u v ▸ hu.2.mul hv⟩

/-- A pointwise linear action with a uniform norm bound gives a bounded map on L². -/
private theorem pointwise_map
    {X E F : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (B : X → E →L[ℂ] F) (C : ℝ) (hC : ∀ x, ‖B x‖ ≤ C)
    (hmeas : ∀ f : Lp E 2 μ, AEStronglyMeasurable (fun x => B x (f x)) μ) :
    ∃ L : Lp E 2 μ →L[ℂ] Lp F 2 μ,
      ∀ f, (fun x => L f x) =ᵐ[μ] fun x => B x (f x) := by
  have hbd (f : Lp E 2 μ) : ∀ᵐ x ∂μ, ‖B x (f x)‖ ≤ C * ‖f x‖ :=
    Eventually.of_forall fun x => (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  have hm (f : Lp E 2 μ) := MemLp.of_le_mul (Lp.memLp f) (hmeas f) (hbd f)
  let T (f : Lp E 2 μ) := (hm f).toLp (fun x => B x (f x))
  have hT (f : Lp E 2 μ) : (fun x => T f x) =ᵐ[μ] fun x => B x (f x) := (hm f).coeFn_toLp
  let L : Lp E 2 μ →ₗ[ℂ] Lp F 2 μ :=
    { toFun := T
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hT (f + g), hT f, hT g, Lp.coeFn_add f g,
          Lp.coeFn_add (T f) (T g)] with x h₁ h₂ h₃ h₄ h₅
        change T (f + g) x = (T f + T g) x
        simp only [h₁, h₂, h₃, h₄, h₅, map_add, Pi.add_apply]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [hT (c • f), hT f, Lp.coeFn_smul c f,
          Lp.coeFn_smul c (T f)] with x h₁ h₂ h₃ h₄
        change T (c • f) x = (c • T f) x
        simp only [h₁, h₂, h₃, h₄, map_smul, Pi.smul_apply] }
  refine ⟨L.mkContinuous C (fun f => Lp.norm_le_mul_norm_of_ae_le_mul ?_), hT⟩
  filter_upwards [hT f, hbd f] with x hx hb
  change ‖T f x‖ ≤ _
  rw [hx]
  exact hb

private theorem multiplyLp
    {X E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a : X → ℂ} (ha : AEStronglyMeasurable a μ) {C : ℝ} (hb : ∀ x, ‖a x‖ ≤ C) :
    ∃ L : Lp E 2 μ →L[ℂ] Lp E 2 μ,
      ∀ f, (fun x => L f x) =ᵐ[μ] fun x => a x • f x :=
  pointwise_map (fun x => ContinuousLinearMap.lsmul ℂ ℂ (a x)) C
    (fun x => (ContinuousLinearMap.opNorm_lsmul_apply_le _).trans (hb x))
    (fun f => ha.smul (Lp.aestronglyMeasurable f))

private theorem scalarToGradient
    {H : Subgroup Group} {d : VolumeFrame H} {g : OrbitSpace H → Gradient}
    (hg : AEStronglyMeasurable g d.measure) {C : ℝ} (hb : ∀ x, ‖g x‖ ≤ C) :
    ∃ L : ScalarL2 d →L[ℂ] GradientL2 d,
      ∀ f, (fun x => L f x) =ᵐ[d.measure] fun x => f x • g x :=
  pointwise_map (fun x => ContinuousLinearMap.toSpanSingleton ℂ (g x)) C
    (fun x => by simpa using hb x) (fun f => (Lp.aestronglyMeasurable f).smul hg)

theorem multiplication_conditional : multiplicationStatement := by
  intro H m geom d χ hχ
  let : T2Space (OrbitSpace H) := geom.2.2.1.1
  obtain ⟨g, hmχ, hmg, hg⟩ := ZEnergy.smooth_graph H m geom d χ hχ
  have hgq : g = quotientGradient d χ := by
    funext x
    rw [← Quot.out_eq x]
    exact (hg x.out).trans (gradient_at_project d geom.2.2.1 hχ x.out).symm
  rw [hgq] at hmg
  obtain ⟨C, hC⟩ := hχ.1.exists_bound_of_continuousOn (quotient_continuous hχ.2).continuousOn
  obtain ⟨D, hD⟩ := hχ.1.exists_bound_of_continuousOn (gradient_norm_continuous d geom.2.2.1 hχ).continuousOn
  have hχb (x) : ‖χ x‖ ≤ max C 0 := by
    by_cases hx : x ∈ tsupport χ
    · exact (hC x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact le_max_right _ _
  have hgb (x) : ‖quotientGradient d χ x‖ ≤ max D 0 := by
    by_cases hx : x ∈ tsupport χ
    · simpa only [Real.norm_of_nonneg (norm_nonneg _)] using
        (hD x hx).trans (le_max_left _ _)
    · rw [gradient_zero d hx, norm_zero]
      exact le_max_right _ _
  obtain ⟨M, hM⟩ := multiplyLp (E := ℂ) hmχ.aestronglyMeasurable hχb
  obtain ⟨N, hN⟩ := multiplyLp (E := Gradient) hmχ.aestronglyMeasurable hχb
  obtain ⟨P, hP⟩ := scalarToGradient hmg.aestronglyMeasurable hgb
  let fst : Ambient d →L[ℂ] ScalarL2 d := WithLp.fstL 2 ℂ _ _
  let snd : Ambient d →L[ℂ] GradientL2 d := WithLp.sndL 2 ℂ _ _
  let A : Ambient d →L[ℂ] Ambient d :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm.toContinuousLinearMap.comp
      ((M.comp fst).prod (N.comp snd + P.comp fst))
  have hA (u : Ambient d) : (A u).fst = M u.fst ∧ (A u).snd = N u.snd + P u.fst :=
    ⟨rfl, rfl⟩
  have hgraph : Set.MapsTo A {u | SmoothGraph d u} {u | SmoothGraph d u} := by
    rintro _ ⟨v, gv, hmv, hmvg, hv, hgv, rfl⟩
    have htest := smoothTest_mul hχ hv.2
    obtain ⟨w, hw, hwg, hwEq⟩ := ZEnergy.smooth_graph H m geom d (χ * v) htest
    refine ⟨χ * v, w, hw, hwg, htest, hwEq, ?_⟩
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change (A _).fst = hw.toLp (χ * v)
      rw [(hA _).1]
      apply Lp.ext
      filter_upwards [hM (hmv.toLp v), hmv.coeFn_toLp, hw.coeFn_toLp] with x h₁ h₂ h₃
      simp only [h₁, h₂, h₃, WithLp.toLp_fst, Pi.mul_apply, smul_eq_mul]
    · change (A _).snd = hwg.toLp w
      rw [(hA _).2]
      apply Lp.ext
      filter_upwards [hN (hmvg.toLp gv), hP (hmv.toLp v), hmv.coeFn_toLp, hmvg.coeFn_toLp,
        hwg.coeFn_toLp, Lp.coeFn_add (N (hmvg.toLp gv)) (P (hmv.toLp v))] with x h₁ h₂ h₃ h₄ h₅ h₆
      simp only [WithLp.toLp_snd, WithLp.toLp_fst, h₁, h₂, h₃, h₄, h₅, h₆, Pi.add_apply]
      obtain ⟨p, rfl⟩ := Quot.exists_rep x
      rw [hwEq, hgv, gradient_at_project d geom.2.2.1 hχ, gradient_mul d hχ.2 hv.2]
  have hclosed (u : EnergySpace d) : A u.val ∈ energySubmodule d := by
    have hu := u.property
    change u.val ∈ (energySubmodule d : Set (Ambient d)) at hu
    change A u.val ∈ (energySubmodule d : Set (Ambient d))
    rw [ZEnergy.energySubmodule_eq_closure] at hu ⊢
    exact hgraph.closure A.continuous hu
  let L : EnergySpace d →L[ℂ] EnergySpace d :=
    (A.comp (energySubmodule d).subtypeL).codRestrict _ hclosed
  refine ⟨L, fun u => ⟨?_, ?_⟩⟩
  · change (fun x => (A u.val).fst x) =ᵐ[d.measure] _
    rw [(hA _).1]
    exact hM _
  · change (fun x => (A u.val).snd x) =ᵐ[d.measure] _
    rw [(hA _).2]
    filter_upwards [hN u.val.snd, hP u.val.fst,
      Lp.coeFn_add (N u.val.snd) (P u.val.fst)] with x h₁ h₂ h₃
    simp only [h₃, Pi.add_apply, h₁, h₂]
    rfl

private theorem smoothTest_representation {H : Subgroup Group} {m : Integer}
    (geom : Geometry H m) (d : VolumeFrame H)
    (u : OrbitSpace H → ℂ) (hu : SmoothTest u) :
    ∃ v : EnergySpace d, Represents v u ∧
      (fun x => gradientMap d v x) =ᵐ[d.measure] quotientGradient d u := by
  obtain ⟨g, hm, hmg, hg⟩ := ZEnergy.smooth_graph H m geom d u hu
  let a : Ambient d := WithLp.toLp 2 (hm.toLp u, hmg.toLp g)
  have ha : SmoothGraph d a := ⟨u, g, hm, hmg, hu, hg, rfl⟩
  let v : EnergySpace d := ⟨a, by
    change a ∈ (energySubmodule d : Set (Ambient d))
    rw [ZEnergy.energySubmodule_eq_closure]
    exact subset_closure ha⟩
  refine ⟨v, hm.coeFn_toLp, hmg.coeFn_toLp.mono ?_⟩
  intro x hx
  change hmg.toLp g x = quotientGradient d u x
  obtain ⟨p, rfl⟩ := Quot.exists_rep x
  exact hx.trans ((hg p).trans (gradient_at_project d geom.2.2.1 hu p).symm)

private theorem operator_exp_analytic
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (A : X →L[ℂ] X) (u : X) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => (NormedSpace.exp (z • A)) u) s := by
  let T : ℂ →L[ℂ] (X →L[ℂ] X) := (ContinuousLinearMap.id ℂ ℂ).smulRight A
  have h := (NormedSpace.exp_analytic (𝕂 := ℂ) (T s)).comp (T.analyticAt s)
  let ev : (X →L[ℂ] X) →L[ℂ] X := ContinuousLinearMap.apply ℂ X u
  exact (ev.analyticAt _).comp h

local instance energyEndomorphismNormedRing {H : Subgroup Group} (d : VolumeFrame H) :
    NormedRing (EnergySpace d →L[ℂ] EnergySpace d) := ContinuousLinearMap.toNormedRing

private theorem represented_exp {H : Subgroup Group} {d : VolumeFrame H}
    (A : EnergySpace d →L[ℂ] EnergySpace d) (g : OrbitSpace H → ℂ)
    (hA : ∀ u, Represents (A u) (fun x => g x * scalarMap d u x))
    (u : EnergySpace d) (s : ℂ) :
    Represents ((NormedSpace.exp (s • A)) u)
      (fun x => Complex.exp (s * g x) * scalarMap d u x) := by
  let := ZEnergy.energySpace_complete d
  let B : EnergySpace d →L[ℂ] EnergySpace d := s • A
  let L := (scalarMap d).comp ((ContinuousLinearMap.apply ℂ (EnergySpace d) u))
  have hp (n : ℕ) :
      Represents ((B ^ n) u) (fun x => (s * g x) ^ n * scalarMap d u x) := by
    induction n with
    | zero => exact Eventually.of_forall (fun x => by simp)
    | succ n ih =>
      have heb : (B ^ (n + 1)) u = s • A ((B ^ n) u) := by
        rw [pow_succ']
        rfl
      rw [heb]
      unfold Represents at ih ⊢
      rw [map_smul]
      filter_upwards [Lp.coeFn_smul s (scalarMap d (A ((B ^ n) u))), hA ((B ^ n) u), ih]
        with x h₁ h₂ h₃
      simp only [h₁, h₂, h₃, Pi.smul_apply, smul_eq_mul, pow_succ]
      ring
  let f (n : ℕ) : ScalarL2 d := L (((n.factorial : ℂ)⁻¹) • B ^ n)
  have hnorm : Summable (fun n => ‖f n‖) := by
    apply ((NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) B).mul_left
      (‖scalarMap d‖ * ‖u‖)).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    let Q := ((n.factorial : ℂ)⁻¹) • B ^ n
    change ‖scalarMap d (Q u)‖ ≤ (‖scalarMap d‖ * ‖u‖) * ‖Q‖
    calc
      _ ≤ ‖scalarMap d‖ * ‖Q u‖ := (scalarMap d).le_opNorm _
      _ ≤ ‖scalarMap d‖ * (‖Q‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (Q.le_opNorm _) (scalarMap d).opNorm_nonneg
      _ = _ := by ring
  have hts : L (NormedSpace.exp B) = ∑' n, f n :=
    ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B).mapL L).tsum_eq.symm
  have hcoe : ∀ᵐ x ∂d.measure, ∀ n, f n x =
      ((n.factorial : ℂ)⁻¹) • ((s * g x) ^ n * scalarMap d u x) := by
    rw [ae_all_iff]
    intro n
    filter_upwards [hp n, Lp.coeFn_smul ((n.factorial : ℂ)⁻¹) (scalarMap d ((B ^ n) u))] with x h₁ h₂
    change (scalarMap d (((n.factorial : ℂ)⁻¹) • ((B ^ n) u))) x = _
    rw [map_smul, h₂]
    change ((n.factorial : ℂ)⁻¹) • scalarMap d ((B ^ n) u) x = _
    rw [h₁]
  change (fun x => L (NormedSpace.exp B) x) =ᵐ[d.measure] _
  rw [hts]
  filter_upwards [Lp.hasSum_coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr hnorm), hcoe]
    with x hx hf
  apply hx.unique
  have hex := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (s * g x)).mul_right
    (scalarMap d u x)
  simpa only [hf, smul_eq_mul, mul_assoc, Complex.exp_eq_exp_ℂ] using hex

private theorem endHeight_bound {H : Subgroup Group} {m : Integer} {T : ℝ}
    (e : End H m T) (charts : QuotientCharts H) {K : Set (OrbitSpace H)}
    (hK : IsCompact K) (t : ℝ) (ht : T < t) :
    ∃ Y ≥ t, ∀ x ∈ K, ∀ hx : x ∈ cuspRegion H e.representative T,
      (e.coord.symm ⟨x, hx⟩).2.val ≤ Y := by
  let f (y : ℝ) : ℂ := (max (y - t) 0 : ℝ)
  have hcont : Continuous f :=
    Complex.continuous_ofReal.comp ((continuous_id.sub continuous_const).max continuous_const)
  have hz : ∀ y ≤ t, f y = 0 := fun y hy => by simp [f, max_eq_right (sub_nonpos.mpr hy)]
  have hc : Continuous (endHeightFunction e f) := by
    apply isQuotientMap_quot_mk.continuous_iff.mpr
    change Continuous (fun p : Upper => endHeightFunction e f (project H p))
    apply continuous_iff_continuousAt.mpr
    intro p
    have hp (q : Upper) : liftScalar (endHeightFunction e f) q.val =
        endHeightFunction e f (project H q) := by simp [liftScalar, q.property]
    simp_rw [← hp]
    change ContinuousAt (liftScalar (endHeightFunction e f) ∘ Subtype.val) p
    refine ContinuousAt.comp (g := liftScalar (endHeightFunction e f)) ?_
      continuous_subtype_val.continuousAt
    by_cases he : project H p ∈ cuspRegion H e.representative T
    · obtain ⟨g, _, _, hEq⟩ :=
        ZContinuationCutoff.endHeightFunction_local_profile e charts f p.property he
      have hg := (smooth_action g p.property).1.continuousAt
      exact (hcont.continuousAt.comp ((continuous_apply 2).continuousAt.comp hg)).congr hEq.symm
    · have hEq := ZContinuationCutoff.endHeightFunction_local_zero e charts f ht hz p.property he
      exact continuousAt_const.congr hEq.symm
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨t + max D 0, le_add_of_nonneg_right (le_max_right _ _), ?_⟩
  intro x hx he
  have h := hD x hx
  simp only [endHeightFunction, dite_eq_left he, f, Complex.norm_real,
    Real.norm_of_nonneg (le_max_right _ _)] at h
  linarith [le_max_left ((e.coord.symm ⟨x, he⟩).2.val - t) (0 : ℝ), le_max_left D (0 : ℝ)]

private theorem cusp_height_gt_of_mem {H : Subgroup Group} {m : Integer} {T Y : ℝ}
    (e : End H m T) (hTY : T ≤ Y) {x : OrbitSpace H}
    (hx : x ∈ cuspRegion H e.representative Y) :
    ∃ he : x ∈ cuspRegion H e.representative T, Y < (e.coord.symm ⟨x, he⟩).2.val := by
  obtain ⟨p, hp, q, hq, rfl⟩ := hx
  have hpT : p ∈ high T := hTY.trans_lt hp
  let z : (ℂ ⧸ e.lattice) × Set.Ioi T :=
    (QuotientAddGroup.mk (horizontal p.val), ⟨p.val 2, hpT⟩)
  have he := e.coord_lift p hpT q hq
  have hsub : e.coord z = ⟨project H q, ⟨p, hpT, q, hq, rfl⟩⟩ := Subtype.ext he
  refine ⟨⟨p, hpT, q, hq, rfl⟩, ?_⟩
  rw [← hsub, e.coord.symm_apply_apply]
  exact hp

private theorem localized_end_power {H : Subgroup Group} {m : Integer} {T : ℝ}
    (geom : Geometry H m) (hT : 0 < T) (d : VolumeFrame H) (e : End H m T)
    (χ₀ : ℝ → ℝ) (hχ₀ : IsHeightCutoff T χ₀)
    (χ : OrbitSpace H → ℂ) (hχ : SmoothTest χ) :
    ∃ P : ℂ → EnergySpace d, (∀ s, AnalyticAt ℂ P s) ∧
      ∀ s, Represents (P s)
        (fun x => χ x * endHeightFunction e (fun y => (χ₀ y : ℂ) * (y : ℂ) ^ s) x) := by
  let : T2Space (OrbitSpace H) := geom.2.2.1.1
  obtain ⟨t, ht, htzero⟩ := hχ₀.2.2.1
  obtain ⟨Y, hY, hbound⟩ := endHeight_bound e geom.2.2.1 hχ.1 t ht.1
  let l := (T + t) / 2
  have hTl : T < l := by dsimp [l]; linarith [ht.1]
  have hlt : l < t := by dsimp [l]; linarith [ht.1]
  let f (y : ℝ) : ℂ := ((Real.smoothTransition ((y - l) / (t - l)) *
    Real.smoothTransition (Y + 1 - y) * Real.log y : ℝ) : ℂ)
  have hf : ContDiffOn ℝ ∞ f (Set.Ioi T) := by
    have h₁ : ContDiff ℝ ∞ (fun y : ℝ => Real.smoothTransition ((y - l) / (t - l))) :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (t - l))
    have h₂ : ContDiff ℝ ∞ (fun y : ℝ => Real.smoothTransition (Y + 1 - y)) :=
      Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
    have hlog : ContDiffOn ℝ ∞ Real.log (Set.Ioi T) :=
      Real.contDiffOn_log.mono (fun y hy => (hT.trans hy).ne')
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn ((h₁.mul h₂).contDiffOn.mul hlog)
  have hlow (y : ℝ) (hy : y ≤ l) : f y = 0 := by
    simp [f, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) (sub_pos.mpr hlt).le)]
  have hhigh (y : ℝ) (hy : Y + 1 ≤ y) : f y = 0 := by
    simp [f, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy)]
  have hfval (y : ℝ) (hy : t ≤ y) (hy' : y ≤ Y) : f y = (Real.log y : ℂ) := by
    simp [f, Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (sub_pos.mpr hlt)).mpr (by linarith : 1 * (t - l) ≤ y - l)),
      Real.smoothTransition.one_of_one_le (show 1 ≤ Y + 1 - y by linarith)]
  let g := endHeightFunction e f
  have hg : SmoothTest g := by
    refine ⟨?_, ZContinuationCutoff.endHeightFunction_smooth e geom.2.2.1 f hf hTl hlow⟩
    obtain ⟨K, hK, hcontain⟩ := ZEnergy.End.truncated_subset_compact (Y := Y+1) e hT
    apply HasCompactSupport.of_support_subset_isCompact hK
    intro x hx
    have hxt : x ∈ cuspRegion H e.representative T := by
      by_contra hn
      exact hx (by simp [g, endHeightFunction, hn])
    apply hcontain
    refine ⟨hxt, ?_⟩
    intro hh
    obtain ⟨he, hy⟩ := cusp_height_gt_of_mem e (show T ≤ Y+1 by linarith [ht.1]) hh
    exact hx (by simp [g, endHeightFunction, he, hhigh _ hy.le])
  let v : OrbitSpace H → ℂ := χ * endHeightFunction e (fun y => (χ₀ y : ℂ))
  have hv : SmoothTest v :=
    smoothTest_mul hχ (ZContinuationCutoff.endHeightFunction_smooth e geom.2.2.1 _
      ((Complex.ofRealCLM.contDiff.comp hχ₀.1).contDiffOn) ht.1
      (fun y hy => by simp [htzero y hy]))
  obtain ⟨u, hu, _⟩ := smoothTest_representation geom d v hv
  obtain ⟨A, hA⟩ := multiplication_conditional geom d g hg
  let := ZEnergy.energySpace_complete d
  let P (s : ℂ) := (NormedSpace.exp (s • A)) u
  refine ⟨P, ?_, ?_⟩
  · exact operator_exp_analytic A u
  · intro s
    filter_upwards [represented_exp A g (fun u => (hA u).1) u s, hu] with x hx hux
    change scalarMap d (P s) x = _
    rw [hx, hux]
    by_cases hxs : x ∈ tsupport χ
    · by_cases he : x ∈ cuspRegion H e.representative T
      · let y := (e.coord.symm ⟨x, he⟩).2.val
        by_cases hyt : y ≤ t
        · simp only [v, endHeightFunction, dite_eq_left he, Pi.mul_apply]
          change _ * (χ x * (χ₀ y : ℂ)) = χ x * ((χ₀ y : ℂ) * (y : ℂ) ^ s)
          simp [htzero y hyt]
        · have hgp : g x = (Real.log y : ℂ) := by
            simpa only [g, endHeightFunction, dite_eq_left he] using
              hfval y (le_of_not_ge hyt) (hbound x hxs he)
          have hy : 0 < y := hT.trans (e.coord.symm ⟨x, he⟩).2.property
          have hpow : Complex.exp (s * (Real.log y : ℂ)) = (y : ℂ) ^ s := by
            rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'),
              ← Complex.ofReal_log hy.le, mul_comm]
          rw [hgp, hpow]
          simp only [v, endHeightFunction, dite_eq_left he, Pi.mul_apply]
          change (y : ℂ) ^ s * (χ x * (χ₀ y : ℂ)) = χ x * ((χ₀ y : ℂ) * (y : ℂ) ^ s)
          ring
      · simp [v, endHeightFunction, he]
    · simp [v, image_eq_zero_of_notMem_tsupport hxs]

theorem localized_mean_conditional : localizedMeanStatement := by
  classical
  intro H m T geom hT d e χ₀ c b hχ₀ hb χ hχ
  choose P hP hrep using fun i =>
    localized_end_power geom (by linarith : 0 < T) d (e.endAt i) χ₀ hχ₀ χ hχ
  let V (s : ℂ) := ∑ i, (c i • P i s +
      (b i s / (s - criticalParameter)) • P i (2 - s))
  refine ⟨V, ?_, ?_⟩
  · have he : V = ∑ i, (fun s : ℂ => c i • P i s +
        (b i s / (s - criticalParameter)) • P i (2 - s)) := by
      funext s
      simp [V, Finset.sum_apply]
    rw [he]
    apply MeromorphicOn.sum
    intro i _ s hs
    have hsub : AnalyticAt ℂ (fun z : ℂ => 2 - z) s := analyticAt_const.sub analyticAt_id
    have hd : AnalyticAt ℂ (fun z : ℂ => z - criticalParameter) s :=
      analyticAt_id.sub analyticAt_const
    exact ((hP i s).const_smul (c := c i)).meromorphicAt.add
      (((hb i s hs).meromorphicAt.div hd.meromorphicAt).smul
        (((hP i (2 - s)).comp hsub).meromorphicAt))
  · intro s
    unfold Represents
    simp only [V, map_sum, map_add, map_smul]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun i => c i • scalarMap d (P i s) +
        (b i s / (s - criticalParameter)) • scalarMap d (P i (2 - s))),
      ae_all_iff.mpr (fun i => hrep i s), ae_all_iff.mpr (fun i => hrep i (2 - s)),
      ae_all_iff.mpr (fun i => Lp.coeFn_smul (c i) (scalarMap d (P i s))),
      ae_all_iff.mpr (fun i => Lp.coeFn_smul (b i s / (s - criticalParameter))
        (scalarMap d (P i (2 - s)))),
      ae_all_iff.mpr (fun i => Lp.coeFn_add (c i • scalarMap d (P i s))
        ((b i s / (s - criticalParameter)) • scalarMap d (P i (2 - s))))] with x hsum h₁ h₂ h₃ h₄ h₅
    rw [hsum]
    simp only [cutoffMean, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [h₅ i]
    simp only [Pi.add_apply, h₃ i, h₄ i, Pi.smul_apply, smul_eq_mul, h₁ i, h₂ i]
    by_cases he : x ∈ cuspRegion H (e.endAt i).representative T
    · simp only [endHeightFunction, dite_eq_left he]
      ring
    · simp [endHeightFunction, he]

open private laplacian_congr_eventually meromorphic_map from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZContinuationCutoff
open ZContinuationGreenSpec (compactStatement quotientLaplacian)
open ZContinuationInitialEnergySpec (quotientEigenfunctionStatement)

private theorem eq_of_represents {H : Subgroup Group} {d : VolumeFrame H}
    (hi : Function.Injective (scalarMap d)) {u v : EnergySpace d} {f : OrbitSpace H → ℂ}
    (hu : Represents u f) (hv : Represents v f) : u = v :=
  hi (Lp.ext (hu.trans hv.symm))

private theorem lift_eq_near {H : Subgroup Group} {O : Set (OrbitSpace H)}
    (hO : IsOpen O) {u f : OrbitSpace H → ℂ} (he : Set.EqOn u f O)
    (p : Upper) (hp : project H p ∈ O) :
    liftScalar u =ᶠ[𝓝 p.val] liftScalar f := by
  let W : Set Upper := project H ⁻¹' O
  have hW : IsOpen W := hO.preimage continuous_quot_mk
  have h : p.val ∈ (Subtype.val : Upper → Coordinates) '' W := ⟨p, hp, rfl⟩
  filter_upwards [(isOpen_upper.isOpenMap_subtype_val W hW).mem_nhds h] with q hq
  obtain ⟨r, hr, rfl⟩ := hq
  simpa [liftScalar, r.property] using he hr

private theorem integral_restrict_support
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} {K : Set X} {f : X → E}
    (hf : ∀ x ∉ K, f x = 0) : (∫ x in K, f x ∂μ) = ∫ x, f x ∂μ := by
  symm
  simpa only [Measure.restrict_univ] using
    (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := μ) (f := f)
      MeasurableSet.univ (Set.subset_univ K) (fun x hx => hf x hx.2))

private theorem localized_weak_of_eigenfunction
    (green : compactStatement)
    {H : Subgroup Group} {m : Integer} (geom : Geometry H m) (d : VolumeFrame H)
    {χ f φ : OrbitSpace H → ℂ} (hχ : SmoothTest χ)
    (hf : ContDiffOn ℝ ∞ (liftScalar f) upper) {ell : ℂ}
    (hEig : ∀ p : Upper, laplacian (liftScalar f) p.val = ell * f (project H p))
    (hφ : SmoothTest φ) {O : Set (OrbitSpace H)} (hO : IsOpen O) (hφO : tsupport φ ⊆ O)
    (hone : Set.EqOn χ (fun _ => 1) O)
    {u v : EnergySpace d} (hu : Represents u (χ * f)) (hv : Represents v φ) :
    energyPair u v - (1 + ell) * l2Pair (scalarMap d u) (scalarMap d v) = 0 := by
  have htest := smoothTest_mul hχ hf
  obtain ⟨u', hu', hgu⟩ := smoothTest_representation geom d (χ * f) htest
  obtain ⟨v', hv', hgv⟩ := smoothTest_representation geom d φ hφ
  have hi := (ZEnergy.weak_gradient H m geom d).1
  have hgu' : (fun x => gradientMap d u x) =ᵐ[d.measure] quotientGradient d (χ * f) :=
    by rw [eq_of_represents hi hu hu']; exact hgu
  have hgv' : (fun x => gradientMap d v x) =ᵐ[d.measure] quotientGradient d φ :=
    by rw [eq_of_represents hi hv hv']; exact hgv
  let : BorelSpace (OrbitSpace H) := ⟨rfl⟩
  have hmeas : MeasurableSet (tsupport φ) := isClosed_closure.measurableSet
  have hEq : Set.EqOn (χ * f) f O := fun x hx => by
    change χ x * f x = f x
    rw [hone hx, one_mul]
  have hLap : ∀ x ∈ tsupport φ, quotientLaplacian (χ * f) x = ell * (χ * f) x := by
    intro x hx
    have hp : project H x.out ∈ O := by
      change Quot.mk _ x.out ∈ O
      rw [Quot.out_eq]
      exact hφO hx
    unfold quotientLaplacian
    rw [laplacian_congr_eventually (lift_eq_near hO hEq x.out hp), hEig]
    change ell * f (Quot.mk _ x.out) = _
    rw [Quot.out_eq, hEq (hφO hx)]
  have hGradPair :
      ⟪gradientMap d v, gradientMap d u⟫_ℂ =
        ell * l2Pair (scalarMap d u) (scalarMap d v) := calc
    _ = ∫ x, ⟪quotientGradient d φ x, quotientGradient d (χ * f) x⟫_ℂ ∂d.measure := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hgu', hgv'] with x h₁ h₂
      rw [h₁, h₂]
    _ = ∫ x in tsupport φ, ⟪quotientGradient d φ x, quotientGradient d (χ * f) x⟫_ℂ ∂d.measure := by
      symm
      exact integral_restrict_support (fun x hx => by rw [gradient_zero d hx, inner_zero_left])
    _ = ∫ x in tsupport φ, quotientLaplacian (χ * f) x * star (φ x) ∂d.measure :=
      (green geom d _ φ htest.2 hφ).symm
    _ = ∫ x in tsupport φ, ell * ((χ * f) x * star (φ x)) ∂d.measure := by
      apply setIntegral_congr_fun hmeas
      intro x hx
      change quotientLaplacian (χ * f) x * star (φ x) = ell * ((χ * f) x * star (φ x))
      rw [hLap x hx, mul_assoc]
    _ = ∫ x, ell * ((χ * f) x * star (φ x)) ∂d.measure := by
      apply integral_restrict_support
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport hx, star_zero, mul_zero, mul_zero]
    _ = _ := by
      rw [integral_const_mul, ZEnergy.l2Pair_eq_integral]
      congr 1
      apply integral_congr_ae
      filter_upwards [hu, hv] with x h₁ h₂
      rw [h₁, h₂]
  change l2Pair (scalarMap d u) (scalarMap d v) + ⟪gradientMap d v, gradientMap d u⟫_ℂ -
    (1 + ell) * l2Pair (scalarMap d u) (scalarMap d v) = 0
  rw [hGradPair]
  ring

theorem local_continuation_conditional
    (green : compactStatement) (initial : quotientEigenfunctionStatement) :
    localContinuationStatement := by
  intro ν π a H m geom hinv T hT d e χ₀ b hχ₀ hb V₀ U₀ hU hagree χ hχ
  obtain ⟨M, hM⟩ := multiplication_conditional geom d χ hχ
  obtain ⟨Vχ, hVχ, hrv⟩ := localized_mean_conditional geom hT d e χ₀
    (fun i => meanLeading ν π a (e.endAt i).representative) b hχ₀ hb χ hχ
  let Fχ (z : ℂ) := M (U₀ z) + Vχ z
  have hF : MeromorphicOn Fχ CuspSpec.continuationDomain :=
    fun z hz => (meromorphic_map M (hU z hz)).add (hVχ z hz)
  have hRep (z : ℂ) : Represents (Fχ z) (fun x => χ x * (scalarMap d (U₀ z) x + V₀ z x)) := by
    unfold Represents
    simp only [Fχ, map_add]
    filter_upwards [Lp.coeFn_add (scalarMap d (M (U₀ z))) (scalarMap d (Vχ z)),
      (hM (U₀ z)).1, hrv z] with x h₁ h₂ h₃
    simp only [h₁, Pi.add_apply, h₂, h₃, mul_add]
    rfl
  refine ⟨Fχ, hF, fun s hs => Eventually.of_forall hRep, ?_⟩
  intro φ hφ ⟨O, hO, hφO, hone⟩ v hv s hs
  let J := (innerSL ℂ v.val).comp (energySubmodule d).subtypeL
  let L := (innerSL ℂ (scalarMap d v)).comp (scalarMap d)
  let err (z : ℂ) := J (Fχ z) - (1 + eigenvalue z) * L (Fχ z)
  have hErr : MeromorphicOn err CuspSpec.continuationDomain := by
    intro z hz
    have hweight : AnalyticAt ℂ (fun w : ℂ => 1 + eigenvalue w) z :=
      analyticAt_const.add (analyticAt_id.mul (analyticAt_const.sub analyticAt_id))
    exact (meromorphic_map J (hF z hz)).sub
      (hweight.meromorphicAt.mul (meromorphic_map L (hF z hz)))
  have h3 : (3 : ℂ) ∈ convergenceDomain := by change 2 < (3 : ℂ).re; norm_num
  have hopen : IsOpen convergenceDomain := isOpen_lt continuous_const Complex.continuous_re
  have h3near : ∀ᶠ z in 𝓝[≠] (3 : ℂ), z ∈ convergenceDomain :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (hopen.mem_nhds h3)
  have herr0 : err =ᶠ[𝓝[≠] (3 : ℂ)] 0 := by
    filter_upwards [h3near, hagree 3 h3] with z hz ⟨f, hf, huf⟩
    obtain ⟨g, hg, hgs, hge⟩ := initial ν π a H hinv z hz
    have efg : f = g := by
      funext x
      obtain ⟨p, rfl⟩ := Quot.exists_rep x
      exact (hf p).trans (hg p).symm
    rw [efg] at huf
    have hloc : Represents (Fχ z) (χ * g) := by
      filter_upwards [hRep z, huf] with x hx hy
      change scalarMap d (Fχ z) x = χ x * (scalarMap d (U₀ z) x + V₀ z x) at hx
      change scalarMap d (U₀ z) x = g x - V₀ z x at hy
      change scalarMap d (Fχ z) x = χ x * g x
      rw [hx, hy, sub_add_cancel]
    change energyPair (Fχ z) v -
      (1 + eigenvalue z) * l2Pair (scalarMap d (Fχ z)) (scalarMap d v) = 0
    exact localized_weak_of_eigenfunction green geom d
      (χ := χ) (f := g) (φ := φ) hχ hgs (ell := eigenvalue z) hge hφ hO hφO hone hloc hv
  have h3D : (3 : ℂ) ∈ CuspSpec.continuationDomain := by
    change (7 / 6 : ℝ) < (3 : ℂ).re
    norm_num
  have hD : IsPreconnected CuspSpec.continuationDomain :=
    (convex_halfSpace_gt (𝕜 := ℝ) Complex.reCLM.toLinearMap.isLinear (7 / 6)).isPreconnected
  have hh := hErr.meromorphicOrderAt_eq_top_of_isPreconnected hD h3D hs
    (meromorphicOrderAt_eq_top_iff.mpr herr0)
  exact meromorphicOrderAt_eq_top_iff.mp hh

end
end LocalUniformity.Eisenstein.ZContinuationLocalEnergy

theorem _root_.«LocalUniformity».«Eisenstein».«ZContinuationLocalEnergy».«local_continuation» : _root_.«LocalUniformity».«Eisenstein».«ZContinuationLocalEnergySpec».«localContinuationStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZContinuationLocalEnergy».«local_continuation_conditional» (@_root_.«LocalUniformity».«Eisenstein».«ZContinuationGreen».«compact_green») (@_root_.«LocalUniformity».«Eisenstein».«ZContinuationInitialEnergy».«original_quotient_eigenfunction»)
theorem _root_.«LocalUniformity».«Eisenstein».«ZContinuationLocalEnergy».«localized_mean» : _root_.«LocalUniformity».«Eisenstein».«ZContinuationLocalEnergySpec».«localizedMeanStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZContinuationLocalEnergy».«localized_mean_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«ZContinuationLocalEnergy».«multiplication» : _root_.«LocalUniformity».«Eisenstein».«ZContinuationLocalEnergySpec».«multiplicationStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«ZContinuationLocalEnergy».«multiplication_conditional»
