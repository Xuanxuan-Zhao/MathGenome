import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZContinuationCutoff
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyFoundation
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZQuotient
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSpace
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeries
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace LocalUniformity.Eisenstein.ZContinuationCutoff

open MeasureTheory Topology Filter
open ContinuousLinearMap
open scoped ContDiff
open Hyperbolic ZSeriesSpec ZQuotientSpec ZEnergySpec
open ZContinuationCutoffSpec hiding endHeightFunction heightForcing cutoffMean cutoffForcing
open KubSpec (Group)

noncomputable section

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

local instance orbitBorel (H : Subgroup Group) : MeasurableSpace (OrbitSpace H) :=
  borel (OrbitSpace H)

local notation "continuationDomain" => CuspSpec.continuationDomain

def endHeightFunction : endHeightFunctionType := @ZContinuationCutoffSpec.endHeightFunction
def heightForcing : heightForcingType := ZContinuationCutoffSpec.heightForcing
def cutoffMean : cutoffMeanType := @ZContinuationCutoffSpec.cutoffMean
def cutoffForcing : cutoffForcingType := @ZContinuationCutoffSpec.cutoffForcing

open private upper_open from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSpace
open private embedded_det cpow_smooth from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeries

private theorem meromorphic_map {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (A : X →L[ℂ] Y)
    {f : ℂ → X} {s : ℂ} (hf : MeromorphicAt f s) :
    MeromorphicAt (fun z => A (f z)) s := by
  obtain ⟨n, hn⟩ := hf
  refine ⟨n, ?_⟩
  simpa only [Function.comp_def, map_smul] using (A.analyticAt _).comp hn

theorem exists_height_cutoff {T : ℝ} (hT : 0 < T) : ∃ χ, IsHeightCutoff T χ := by
  let t := 3 * T / 2
  have ht : T < t ∧ t < 2 * T := by dsimp [t]; constructor <;> linarith
  have hpos : 0 < 2 * T - t := sub_pos.mpr ht.2
  let χ : ℝ → ℝ := fun y => Real.smoothTransition ((y - t) / (2 * T - t))
  have hsmooth : ContDiff ℝ ∞ (fun y : ℝ => (y - t) / (2 * T - t)) :=
    (contDiff_id.sub contDiff_const).div_const _
  refine ⟨χ, Real.smoothTransition.contDiff.comp hsmooth, ?_, ⟨t, ht, ?_⟩, ?_⟩
  · intro y
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro y hy
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hy) hpos.le)
  · intro y hy
    exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ hpos).mpr (by linarith))


open private act_upper act_one act_mul smooth_action height_le_of_c_ne_zero
  height_of_triangular normSq_ge_one from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZQuotient

theorem endHeightFunction_coord {H : Subgroup Group} {m : Integer} {T : ℝ}
    (e : End H m T) (f : ℝ → ℂ) (z : ℂ ⧸ e.lattice) (y : Set.Ioi T) :
    endHeightFunction e f (e.coord (z,y)).val = f y.val := by
  rw [endHeightFunction, ZContinuationCutoffSpec.endHeightFunction, dite_eq_left (e.coord (z,y)).property, e.coord.symm_apply_apply]

private theorem action_height_upper_bound (g : Group) {x : Coordinates} (hx : x ∈ upper) :
    integralAction g x 2 ≤ max (x 2) (1 / x 2) := by
  by_cases h : g 1 0 = 0
  · rw [height_of_triangular h hx]
    exact le_max_left _ _
  · refine (height_le_of_c_ne_zero hx h).trans ((div_le_div_of_nonneg_left (by norm_num) hx ?_).trans
      (le_max_right _ _))
    exact le_mul_of_one_le_left hx.le (normSq_ge_one h)

theorem endHeightFunction_at_lift {H : Subgroup Group} {m : Integer} {T : ℝ}
    (e : End H m T) (f : ℝ → ℂ) {h : Group} (hh : h ∈ H) (x : Upper)
    (hx : T < integralAction (e.representative⁻¹ * h) x.val 2) :
    endHeightFunction e f (project H x) = f (integralAction (e.representative⁻¹ * h) x.val 2) := by
  let p : Upper := ⟨_, act_upper (e.representative⁻¹ * h) x.property⟩
  let q : Upper := ⟨integralAction h x.val, act_upper h x.property⟩
  have hq : q.val = integralAction e.representative p.val := by
    change integralAction h x.val = integralAction e.representative
      (integralAction (e.representative⁻¹ * h) x.val)
    rw [← act_mul _ _ x.property, ← mul_assoc, mul_inv_cancel, one_mul]
  have hproj : project H x = project H q := Quot.sound ⟨h, hh, rfl⟩
  rw [hproj, ← e.coord_lift p hx q hq, endHeightFunction_coord]

theorem endHeightFunction_local_profile {H : Subgroup Group} {m : Integer} {T : ℝ}
    (e : End H m T) (hChart : QuotientCharts H) (f : ℝ → ℂ)
    {x : Coordinates} (hx : x ∈ upper)
    (hp : project H ⟨x,hx⟩ ∈ cuspRegion H e.representative T) :
    ∃ g : Group, T < integralAction g x 2 ∧
      (e.coord.symm ⟨project H ⟨x,hx⟩,hp⟩).2.val = integralAction g x 2 ∧
      liftScalar (endHeightFunction e f) =ᶠ[𝓝 x] (fun w => f (integralAction g w 2)) := by
    let p : Upper := ⟨x,hx⟩
    have hmem := hp
    obtain ⟨q, hq, r, hr, hre⟩ := hmem
    obtain ⟨h, hh, he, _, _⟩ := hChart.2.2.2 p r hre.symm
    have hA : integralAction (e.representative⁻¹ * h) x = q.val := by
      rw [act_mul _ _ hx, show integralAction h x = r.val from he, hr,
        ← act_mul _ _ q.property, inv_mul_cancel, act_one q.property]
    let Y : Coordinates → ℝ := fun w => integralAction (e.representative⁻¹ * h) w 2
    have hY : ContDiffAt ℝ ∞ Y x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff.contDiffAt.comp x
        ((smooth_action (e.representative⁻¹ * h) hx).1.of_le (by simp)))
    have hYt : T < Y x := by change T < integralAction _ x 2; rw [hA]; exact hq
    have hEq : liftScalar (endHeightFunction e f) =ᶠ[𝓝 x] (fun w => f (Y w)) := by
      filter_upwards [upper_open.mem_nhds hx, hY.continuousAt.eventually (eventually_gt_nhds hYt)]
        with w hw hwY
      simpa only [liftScalar, dite_eq_left hw] using
        (endHeightFunction_at_lift e f hh (⟨w,hw⟩ : Upper) hwY)
    refine ⟨e.representative⁻¹ * h, hYt, ?_, hEq⟩
    have heY := endHeightFunction_at_lift e (fun y => (y : ℂ)) hh p hYt
    rw [endHeightFunction, ZContinuationCutoffSpec.endHeightFunction, dite_eq_left (show project H p ∈ _ from hp)] at heY
    exact_mod_cast heY

theorem endHeightFunction_local_zero {H : Subgroup Group} {m : Integer} {T : ℝ}
    (e : End H m T) (hChart : QuotientCharts H) (f : ℝ → ℂ)
    {t : ℝ} (ht : T < t) (hzero : ∀ y ≤ t, f y = 0)
    {x : Coordinates} (hx : x ∈ upper)
    (hp : project H ⟨x,hx⟩ ∉ cuspRegion H e.representative T) :
    liftScalar (endHeightFunction e f) =ᶠ[𝓝 x] (fun _ => 0) := by
    let : T2Space (OrbitSpace H) := hChart.1
    let p : Upper := ⟨x,hx⟩
    let Y : Coordinates → ℝ := fun w => max (w 2) (1 / w 2)
    have hx₂ : 0 < x 2 := hx
    have hY : ContinuousAt Y x := (continuous_apply 2).continuousAt.max
      (continuousAt_const.div (continuous_apply 2).continuousAt hx₂.ne')
    let M := max t (Y x + 1)
    have hM : Y x < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    let slab : Set ((ℂ ⧸ e.lattice) × Set.Ioi T) :=
      Set.univ ×ˢ (Subtype.val ⁻¹' Set.Icc t M)
    have hslab : IsCompact slab := by
      let : CompactSpace (ℂ ⧸ e.lattice) := e.lattice_at.2.1
      refine isCompact_univ.prod (IsEmbedding.subtypeVal.isCompact_preimage' isCompact_Icc ?_)
      intro y hy
      exact ⟨⟨y, ht.trans_le hy.1⟩, rfl⟩
    let K := (fun v => (e.coord v).val) '' slab
    have hK : IsCompact K := hslab.image (continuous_subtype_val.comp e.coord.continuous)
    have hKreg : K ⊆ cuspRegion H e.representative T := by
      rintro _ ⟨v, _, rfl⟩
      exact (e.coord v).property
    have hpK : project H p ∈ Kᶜ := fun h => hp (hKreg h)
    let prj : Upper → OrbitSpace H := project H
    have hOpen : IsOpen (Subtype.val '' (prj ⁻¹' Kᶜ)) :=
      upper_open.isOpenMap_subtype_val _ (hK.isClosed.isOpen_compl.preimage continuous_quot_mk)
    have hnear : ∀ᶠ w in 𝓝 x, w ∈ (Subtype.val '' (prj ⁻¹' Kᶜ)) :=
      hOpen.mem_nhds ⟨p, hpK, rfl⟩
    filter_upwards [hnear, hY.eventually (eventually_lt_nhds hM)] with w hw hwb
    obtain ⟨w', hw', rfl⟩ := hw
    simp only [liftScalar, dite_eq_left w'.property]
    by_cases hreg : project H w' ∈ cuspRegion H e.representative T
    · obtain ⟨q, hq, r, hr, hre⟩ := hreg
      obtain ⟨h, hh, he, _, _⟩ := hChart.2.2.2 w' r hre.symm
      have hA : integralAction (e.representative⁻¹ * h) w'.val = q.val := by
        rw [act_mul _ _ w'.property, he, hr, ← act_mul _ _ q.property, inv_mul_cancel, act_one q.property]
      have hhigh : q.val 2 ≤ M := by
        rw [← hA]
        exact (action_height_upper_bound _ w'.property).trans hwb.le
      have hlow : q.val 2 ≤ t := by
        by_contra! hlt
        apply hw'
        let v : (ℂ ⧸ e.lattice) × Set.Ioi T :=
          (QuotientAddGroup.mk (horizontal q.val), ⟨q.val 2, hq⟩)
        exact ⟨v, ⟨Set.mem_univ _, hlt.le, hhigh⟩, (e.coord_lift q hq r hr).trans hre⟩
      rw [← hre, ← e.coord_lift q hq r hr, endHeightFunction_coord]
      exact hzero _ hlow
    · simp only [endHeightFunction, ZContinuationCutoffSpec.endHeightFunction, dite_eq_right hreg]

/-- A height profile vanishing on a collar extends smoothly across the
boundary of its end. The compact slab argument also applies when the
profile grows at arbitrarily large heights. -/
theorem endHeightFunction_smooth {H : Subgroup Group} {m : Integer} {T : ℝ}
    (e : End H m T) (hChart : QuotientCharts H)
    (f : ℝ → ℂ) (hf : ContDiffOn ℝ ∞ f (Set.Ioi T))
    {t : ℝ} (ht : T < t) (hzero : ∀ y ≤ t, f y = 0) :
    ContDiffOn ℝ ∞ (liftScalar (endHeightFunction e f)) upper := by
  intro x hx
  by_cases hp : project H ⟨x,hx⟩ ∈ cuspRegion H e.representative T
  · obtain ⟨g, hgt, _, hEq⟩ := endHeightFunction_local_profile e hChart f hx hp
    let Y : Coordinates → ℝ := fun w => integralAction g w 2
    have hY : ContDiffAt ℝ ∞ Y x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff.contDiffAt.comp x
        ((smooth_action g hx).1.of_le (by simp)))
    exact (((hf.contDiffAt (isOpen_Ioi.mem_nhds hgt)).comp x hY).congr_of_eventuallyEq
      hEq).contDiffWithinAt
  · have hEq := endHeightFunction_local_zero e hChart f ht hzero hx hp
    have hSmooth : ContDiffAt ℝ ∞ (fun _ : Coordinates => (0 : ℂ)) x := contDiffAt_const
    exact (hSmooth.congr_of_eventuallyEq hEq).contDiffWithinAt

open scoped ContinuousMap

/-- Powers of a continuous positive height are entire in the uniform norm on
a compact set. The same holds in the norm of any finite (L^2) measure there. -/
theorem analytic_height_powers {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (h : C(X, ℝ)) (hh : ∀ x, 0 < h x) :
    ∃ P : ℂ → C(X, ℂ), (∀ s, AnalyticAt ℂ P s) ∧
      ∀ s x, P s x = (h x : ℂ) ^ s := by
  let logh : C(X, ℂ) := ⟨fun x => (Real.log (h x) : ℂ),
    Complex.continuous_ofReal.comp (h.continuous.log fun x => (hh x).ne')⟩
  let P : ℂ → C(X, ℂ) := fun s => NormedSpace.exp (s • logh)
  refine ⟨P, ?_, ?_⟩
  · intro s
    exact (NormedSpace.exp_analytic (𝕂 := ℂ) (s • logh)).comp
      (f := fun z : ℂ => z • logh) (((ContinuousLinearMap.id ℂ ℂ).smulRight logh).analyticAt s)
  · intro s x
    let ev := ContinuousMap.evalAlgHom ℂ ℂ x
    have hev : Continuous ev := continuous_eval_const x
    change ev (NormedSpace.exp (s • logh)) = (h x : ℂ) ^ s
    rw [NormedSpace.map_exp ev hev, ← Complex.exp_eq_exp_ℂ,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast (hh x).ne'),
      ← Complex.ofReal_log (hh x).le]
    congr 1
    change s * (Real.log (h x) : ℂ) = (Real.log (h x) : ℂ) * s
    exact mul_comm _ _

/-- On a compact annulus the four coefficient profiles of the differentiated
height cutoff give a meromorphic family in the volume norm. -/
private theorem meromorphic_continuous_profiles
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (h : C(X, ℝ)) (hh : ∀ x, 0 < h x)
    (p₀ p₁ q₀ q₁ : C(X, ℂ)) (c : ℂ) {b : ℂ → ℂ}
    (hb : AnalyticOnNhd ℂ b continuationDomain) :
    ∃ B : ℂ → C(X, ℂ), MeromorphicOn B continuationDomain ∧
      ∀ s x, B s x =
        c * ((p₀ x + s * p₁ x) * (h x : ℂ) ^ s) +
          (b s / (s - criticalParameter)) *
            ((q₀ x + (2 - s) * q₁ x) * (h x : ℂ) ^ (2 - s)) := by
  obtain ⟨P, hP, hp⟩ := analytic_height_powers h hh
  let Q : ℂ → C(X, ℂ) := fun s =>
    c • ((p₀ + s • p₁) * P s) +
      (b s / (s - criticalParameter)) • ((q₀ + (2 - s) • q₁) * P (2 - s))
  refine ⟨Q, ?_, ?_⟩
  · intro s hs
    have hsub : AnalyticAt ℂ (fun z : ℂ => 2 - z) s :=
      analyticAt_const.sub analyticAt_id
    have hp₁ : AnalyticAt ℂ (fun z => p₀ + z • p₁) s :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have hq₁ : AnalyticAt ℂ (fun z => q₀ + (2 - z) • q₁) s :=
      analyticAt_const.add (hsub.smul analyticAt_const)
    have hd : AnalyticAt ℂ (fun z : ℂ => z - criticalParameter) s :=
      analyticAt_id.sub analyticAt_const
    exact (((hp₁.mul (hP s)).const_smul (c := c)).meromorphicAt).add
      (((hb s hs).meromorphicAt.div hd.meromorphicAt).smul
        ((hq₁.mul ((hP (2 - s)).comp hsub)).meromorphicAt))
  · intro s x
    simp [Q, hp]

/-- On a compact annulus the four coefficient profiles of the differentiated
height cutoff give a meromorphic family in the volume norm. -/
theorem meromorphic_height_profiles
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (h : C(X, ℝ)) (hh : ∀ x, 0 < h x)
    (p₀ p₁ q₀ q₁ : C(X, ℂ)) (c : ℂ) {b : ℂ → ℂ}
    (hb : AnalyticOnNhd ℂ b continuationDomain) :
    ∃ B : ℂ → Lp ℂ 2 μ, MeromorphicOn B continuationDomain ∧
      ∀ s, (fun x => B s x) =ᵐ[μ] fun x =>
        c * ((p₀ x + s * p₁ x) * (h x : ℂ) ^ s) +
          (b s / (s - criticalParameter)) *
            ((q₀ x + (2 - s) * q₁ x) * (h x : ℂ) ^ (2 - s)) := by
  obtain ⟨Q, hQ, hform⟩ := meromorphic_continuous_profiles h hh p₀ p₁ q₀ q₁ c hb
  let L : C(X, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ
  refine ⟨fun s => L (Q s), fun s hs => meromorphic_map L (hQ s hs), ?_⟩
  intro s
  filter_upwards [ContinuousMap.coeFn_toLp (μ := μ) (p := 2) (𝕜 := ℂ) (Q s)] with x hx
  exact hx.trans (hform s x)

/-- Pull back a continuous profile on a compact interval by a measurable
height map and extend by zero off a finite-volume annulus. -/
private theorem finite_volume_profile
    {X M : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace M] (μ : Measure M) {K : Set M} (hK : MeasurableSet K)
    (hfin : μ K < ⊤) (h : M → X) (hh : Measurable h) :
    ∃ L : C(X, ℂ) →L[ℂ] Lp ℂ 2 μ, ∀ f : C(X, ℂ),
      (fun x => L f x) =ᵐ[μ] K.indicator (f ∘ h) := by
  let : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hfin⟩
  have hm (f : C(X, ℂ)) : MemLp (f ∘ h) 2 (μ.restrict K) :=
    MemLp.of_bound ((f.continuous.measurable.comp hh).aestronglyMeasurable) ‖f‖
      (Filter.Eventually.of_forall (fun x => ContinuousMap.norm_coe_le_norm f (h x)))
  have hmem (f : C(X, ℂ)) : MemLp (K.indicator (f ∘ h)) 2 μ :=
    (memLp_indicator_iff_restrict hK.nullMeasurableSet).mpr (hm f)
  let T (f : C(X, ℂ)) := (hmem f).toLp (K.indicator (f ∘ h))
  let L₀ : C(X, ℂ) →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := T
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [(hmem (f + g)).coeFn_toLp, (hmem f).coeFn_toLp, (hmem g).coeFn_toLp,
          Lp.coeFn_add (T f) (T g)] with x h₁ h₂ h₃ h₄
        change T (f + g) x = (T f + T g) x
        change T (f + g) x = _ at h₁
        change T f x = _ at h₂
        change T g x = _ at h₃
        change (T f + T g) x = T f x + T g x at h₄
        rw [h₄, h₁, h₂, h₃]
        by_cases hx : x ∈ K <;> simp [hx]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [(hmem (c • f)).coeFn_toLp, (hmem f).coeFn_toLp,
          Lp.coeFn_smul c (T f)] with x h₁ h₂ h₃
        change T (c • f) x = (c • T f) x
        change T (c • f) x = _ at h₁
        change T f x = _ at h₂
        change (c • T f) x = c • T f x at h₃
        rw [h₃, h₁, h₂]
        by_cases hx : x ∈ K <;> simp [hx] }
  have hnorm (f : C(X, ℂ)) :
      ‖L₀ f‖ ≤ (measureUnivNNReal (μ.restrict K) : ℝ) ^ ((2 : ENNReal).toReal⁻¹) * ‖f‖ := by
    have hbd := Lp.norm_le_of_ae_bound (f := (hm f).toLp (f ∘ h)) (norm_nonneg f)
      ((hm f).coeFn_toLp.mono fun x hx => hx ▸ ContinuousMap.norm_coe_le_norm f (h x))
    simpa only [L₀, LinearMap.coe_mk, AddHom.coe_mk, T, Lp.norm_toLp,
      eLpNorm_indicator_eq_eLpNorm_restrict hK.nullMeasurableSet] using hbd
  refine ⟨L₀.mkContinuous _ hnorm, fun f => (hmem f).coeFn_toLp⟩

private theorem height_partial (f : ℝ → ℂ) (j : Fin 3) {p : Coordinates}
    (hf : DifferentiableAt ℝ f (p 2)) :
    partialDerivative j (fun q => f (q 2)) p = if j = 2 then deriv f (p 2) else 0 := by
  let P : Coordinates →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have h := hf.hasDerivAt.hasFDerivAt.comp p P.hasFDerivAt
  change HasFDerivAt (fun q : Coordinates => f (q 2)) _ p at h
  unfold partialDerivative
  rw [h.fderiv]
  by_cases hj : j = 2
  · subst j
    simp [P]
  · simp [P, hj]

/-- The positive hyperbolic Laplacian on a height profile in
three-dimensional upper half-space. -/
private theorem height_laplacian (f : ℝ → ℂ) {p : Coordinates} (hp : p ∈ upper)
    (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0)) :
    laplacian (fun q => f (q 2)) p =
      -(p 2 : ℂ) ^ 2 * deriv (deriv f) (p 2) + (p 2 : ℂ) * deriv f (p 2) := by
  have h₁ (q : Coordinates) (hq : q ∈ upper) (j : Fin 3) :
      partialDerivative j (fun w => f (w 2)) q = if j = 2 then deriv f (q 2) else 0 :=
    height_partial f j ((hf.contDiffAt (isOpen_Ioi.mem_nhds hq)).differentiableAt (by simp))
  have hdf := (hf.deriv_of_isOpen isOpen_Ioi (by simp : (1 : ℕ∞ω) + 1 ≤ ∞)).contDiffAt
    (isOpen_Ioi.mem_nhds hp)
  have hd : DifferentiableAt ℝ (deriv f) (p 2) := hdf.differentiableAt one_ne_zero
  have h₂ (j : Fin 3) : partialDerivative j (partialDerivative j (fun q => f (q 2))) p =
      if j = 2 then deriv (deriv f) (p 2) else 0 := by
    have he : partialDerivative j (fun q => f (q 2)) =ᶠ[𝓝 p]
        (fun q => if j = 2 then deriv f (q 2) else 0) := by
      filter_upwards [upper_open.mem_nhds hp] with q hq using h₁ q hq j
    change (fderiv ℝ _ p) (Pi.single j 1) = _
    rw [he.fderiv_eq (𝕜 := ℝ)]
    by_cases hj : j = 2
    · simpa only [hj, ite_true, partialDerivative] using height_partial (deriv f) j hd
    · simp [hj]
  simp [laplacian, h₁ p hp, h₂]


/-- The first two derivatives of the transition vanish off the open
transition interval, including at both endpoints. -/
private theorem height_cutoff_deriv_support {χ : ℝ → ℝ} {l u : ℝ}
    (h : ContDiff ℝ ∞ χ) (hl : ∀ y ≤ l, χ y = 0) (hu : ∀ y ≥ u, χ y = 1) :
    ∀ y ∉ Set.Ioo l u, deriv χ y = 0 ∧ deriv (deriv χ) y = 0 := by
  have h' := (contDiff_infty_iff_deriv.mp h).2
  have hfirst : ∀ y ∉ Set.Ioo l u, deriv χ y = 0 := by
    have hclosed : IsClosed {y : ℝ | deriv χ y = 0} :=
      isClosed_eq (h.continuous_deriv (by simp)) continuous_const
    have hlo : Set.Iio l ⊆ {y : ℝ | deriv χ y = 0} := by
      intro y hy
      have he : χ =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) :=
        (eventually_lt_nhds hy).mono (fun t ht => hl t ht.le)
      change deriv χ y = 0
      rw [he.deriv_eq, deriv_const]
    have hhi : Set.Ioi u ⊆ {y : ℝ | deriv χ y = 0} := by
      intro y hy
      have he : χ =ᶠ[𝓝 y] (fun _ => (1 : ℝ)) :=
        (eventually_gt_nhds hy).mono (fun t ht => hu t ht.le)
      change deriv χ y = 0
      rw [he.deriv_eq, deriv_const]
    have hL := closure_minimal hlo hclosed
    have hU := closure_minimal hhi hclosed
    rw [closure_Iio] at hL
    rw [closure_Ioi] at hU
    intro y hy
    by_cases hy' : y ≤ l
    · exact hL hy'
    · exact hU (le_of_not_gt (fun hu' => hy ⟨lt_of_not_ge hy', hu'⟩))
  have hclosed : IsClosed {y : ℝ | deriv (deriv χ) y = 0} :=
    isClosed_eq (h'.continuous_deriv (by simp)) continuous_const
  have hlo : Set.Iio l ⊆ {y : ℝ | deriv (deriv χ) y = 0} := by
    intro y hy
    have he : deriv χ =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) :=
      (eventually_lt_nhds hy).mono (fun t ht => hfirst t (fun hmem => (lt_asymm ht) hmem.1))
    change deriv (deriv χ) y = 0
    rw [he.deriv_eq, deriv_const]
  have hhi : Set.Ioi u ⊆ {y : ℝ | deriv (deriv χ) y = 0} := by
    intro y hy
    have he : deriv χ =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) :=
      (eventually_gt_nhds hy).mono (fun t ht => hfirst t (fun hmem => (lt_asymm ht) hmem.2))
    change deriv (deriv χ) y = 0
    rw [he.deriv_eq, deriv_const]
  have hL := closure_minimal hlo hclosed
  have hU := closure_minimal hhi hclosed
  rw [closure_Iio] at hL
  rw [closure_Ioi] at hU
  intro y hy
  refine ⟨hfirst y hy, ?_⟩
  by_cases hy' : y ≤ l
  · exact hL hy'
  · exact hU (le_of_not_gt (fun hu' => hy ⟨lt_of_not_ge hy', hu'⟩))

/-- The forcing generated by a height cutoff is exactly the commutator
with the positive hyperbolic Laplacian. -/
private theorem cutoff_height_forcing (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (r : ℂ) {p : Coordinates} (hp : p ∈ upper) :
    let f := (fun q : Coordinates => (χ (q 2) : ℂ) * (q 2 : ℂ) ^ r);
    -(laplacian f p - eigenvalue r * f p) =
      ((p 2 : ℂ) ^ 2 * Complex.ofReal (deriv (deriv χ) (p 2)) +
        (2 * r - 1) * (p 2 : ℂ) * Complex.ofReal (deriv χ (p 2))) * (p 2 : ℂ) ^ r := by
  dsimp only
  let Q (s : ℂ) (y : ℝ) : ℂ := (y : ℂ) ^ s
  let F (y : ℝ) := (χ y : ℂ) * Q r y
  let y := p 2
  have hy : 0 < y := hp
  have hyne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hdQ (s : ℂ) {t : ℝ} (ht : 0 < t) :
      HasDerivAt (Q s) (s * Q (s - 1) t) t :=
    (Complex.hasStrictDerivAt_cpow_const (c := s)
      (Complex.ofReal_mem_slitPlane.mpr ht)).hasDerivAt.comp_ofReal
  have hf : ContDiffOn ℝ ∞ F (Set.Ioi 0) := by
    intro t ht
    exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp t hχ.contDiffAt).mul
      (cpow_smooth contDiffAt_id ht r)).contDiffWithinAt
  have Dχ (t : ℝ) := (hχ.differentiable (by simp) t).hasDerivAt.ofReal_comp
  have hχ' := (contDiff_infty_iff_deriv.mp hχ).2
  have DDχ (t : ℝ) := (hχ'.differentiable (by simp) t).hasDerivAt.ofReal_comp
  have D₁ {t : ℝ} (ht : 0 < t) :
      deriv F t = Complex.ofReal (deriv χ t) * Q r t + (χ t : ℂ) * (r * Q (r - 1) t) := by
    change deriv ((fun y : ℝ => (χ y : ℂ)) * Q r) t = _
    simpa only [add_comm] using ((Dχ t).mul (hdQ r ht)).deriv
  have he : deriv F =ᶠ[𝓝 y]
      (fun t => Complex.ofReal (deriv χ t) * Q r t + (χ t : ℂ) * (r * Q (r - 1) t)) :=
    (eventually_gt_nhds hy).mono (fun _ ht => D₁ ht)
  have D₂ :
      deriv (deriv F) y =
        Complex.ofReal (deriv (deriv χ) y) * Q r y +
        Complex.ofReal (deriv χ y) * (r * Q (r - 1) y) +
        (Complex.ofReal (deriv χ y) * (r * Q (r - 1) y) +
          (χ y : ℂ) * (r * ((r - 1) * Q (r - 2) y))) := by
    rw [he.deriv_eq]
    have h := ((DDχ y).mul (hdQ r hy)).add
      ((Dχ y).mul ((hdQ (r - 1) hy).const_mul r))
    rw [show r - 1 - 1 = r - 2 by ring] at h
    convert h.deriv using 1
  change -(laplacian (fun q => F (q 2)) p - eigenvalue r * F y) = _
  rw [height_laplacian F hp hf]
  change -(-(y : ℂ)^2 * deriv (deriv F) y + (y : ℂ) * deriv F y -
    eigenvalue r * F y) = _
  rw [D₂, D₁ hy]
  simp only [F, Q, eigenvalue, Complex.cpow_sub _ _ hyne, Complex.cpow_one]
  rw [Complex.cpow_two]
  field_simp
  ring



private theorem end_forcing_meromorphic
    {H : Subgroup Group} {m : Integer} {T : ℝ} (hd : QuotientCharts H)
    (d : VolumeFrame H) (e : End H m T)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) {l u : ℝ} (hl : T < l) (hlp : 0 < l)
    (hlu : l ≤ u) (hzero : ∀ y ≤ l, χ y = 0) (hone : ∀ y ≥ u, χ y = 1)
    (c : ℂ) {b : ℂ → ℂ} (hb : AnalyticOnNhd ℂ b continuationDomain) :
    let Q (s : ℂ) := endHeightFunction e (fun y => c * heightForcing χ s y +
      (b s / (s - criticalParameter)) * heightForcing χ (2 - s) y)
    ∃ B : ℂ → ScalarL2 d, MeromorphicOn B continuationDomain ∧
      ∀ s, (fun x => B s x) =ᵐ[d.measure] Q s ∧ HasCompactSupport (Q s) := by
  dsimp only
  classical
  let : T2Space (OrbitSpace H) := hd.1
  let : MeasurableSpace (OrbitSpace H) := borel (OrbitSpace H)
  let : BorelSpace (OrbitSpace H) := ⟨rfl⟩
  let : CompactSpace (ℂ ⧸ e.lattice) := e.lattice_at.2.1
  let : IsLocallyFiniteMeasure d.measure := ZEnergy.volume_locallyFinite hd d
  let X := Set.Icc l u
  let : CompactSpace X := isCompact_iff_compactSpace.mp isCompact_Icc
  let ht (y : X) : Set.Ioi T := ⟨y.val, hl.trans_le y.property.1⟩
  let F (w : (ℂ ⧸ e.lattice) × X) : OrbitSpace H := (e.coord (w.1, ht w.2)).val
  let K := Set.range F
  have htc : Continuous ht := continuous_subtype_val.subtype_mk _
  have hFc : Continuous F :=
    continuous_subtype_val.comp (e.coord.continuous.comp
      (continuous_fst.prodMk (htc.comp continuous_snd)))
  have hK : IsCompact K := isCompact_range hFc
  have hKe : K ⊆ cuspRegion H e.representative T := by
    rintro _ ⟨w, rfl⟩
    exact (e.coord (w.1, ht w.2)).property
  let incl (x : K) : cuspRegion H e.representative T := ⟨x.val, hKe x.property⟩
  let h₀ (x : K) : ℝ := (e.coord.symm (incl x)).2.val
  have h₀K (x : K) : h₀ x ∈ X := by
    obtain ⟨w, hw⟩ := x.property
    have he : incl x = e.coord (w.1, ht w.2) := Subtype.ext hw.symm
    change (e.coord.symm (incl x)).2.val ∈ X
    rw [he, e.coord.symm_apply_apply]
    exact w.2.property
  let hKmap (x : K) : X := ⟨h₀ x, h₀K x⟩
  have hc : Continuous hKmap := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtype_val.comp (continuous_snd.comp
      (e.coord.symm.continuous.comp (continuous_subtype_val.subtype_mk _)))
  let h (x : OrbitSpace H) : X :=
    if hx : x ∈ K then hKmap ⟨x,hx⟩ else ⟨l, le_rfl, hlu⟩
  have hmeas : Measurable h :=
    hc.measurable.dite measurable_const hK.isClosed.measurableSet
  let hX : C(X, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hf₁ := (contDiff_infty_iff_deriv.mp hχ).2
  have hf₂ := (contDiff_infty_iff_deriv.mp hf₁).2
  let p₀ : C(X, ℂ) := ⟨fun y => (y.val : ℂ)^2 * Complex.ofReal (deriv (deriv χ) y.val) -
    (y.val : ℂ) * Complex.ofReal (deriv χ y.val), by
    exact (((Complex.continuous_ofReal.comp continuous_subtype_val).pow 2).mul
      (Complex.continuous_ofReal.comp (hf₂.continuous.comp continuous_subtype_val))).sub
      ((Complex.continuous_ofReal.comp continuous_subtype_val).mul
        (Complex.continuous_ofReal.comp (hf₁.continuous.comp continuous_subtype_val)))⟩
  let p₁ : C(X, ℂ) := ⟨fun y => 2 * (y.val : ℂ) * Complex.ofReal (deriv χ y.val), by
    exact (continuous_const.mul (Complex.continuous_ofReal.comp continuous_subtype_val)).mul
      (Complex.continuous_ofReal.comp (hf₁.continuous.comp continuous_subtype_val))⟩
  obtain ⟨Q, hQ, hform⟩ :=
    meromorphic_continuous_profiles hX (fun y => hlp.trans_le y.property.1) p₀ p₁ p₀ p₁ c hb
  obtain ⟨L, hL⟩ := finite_volume_profile d.measure hK.isClosed.measurableSet hK.measure_lt_top h hmeas
  let D (s : ℂ) := endHeightFunction e (fun y => c * heightForcing χ s y +
    (b s / (s - criticalParameter)) * heightForcing χ (2 - s) y)
  have hOutside (s : ℂ) {x : OrbitSpace H} (hxK : x ∉ K) : D s x = 0 := by
    unfold D endHeightFunction ZContinuationCutoffSpec.endHeightFunction
    by_cases hxe : x ∈ cuspRegion H e.representative T
    · rw [dite_eq_left hxe]
      let v := e.coord.symm ⟨x,hxe⟩
      let y := v.2
      have hy : y.val ∉ Set.Ioo l u := by
        intro hy
        apply hxK
        refine ⟨(v.1,⟨y.val,hy.1.le,hy.2.le⟩), ?_⟩
        have hv : (e.coord v).val = x := by simp [v]
        exact hv
      obtain ⟨hd₁, hd₂⟩ := height_cutoff_deriv_support hχ hzero hone y.val hy
      change c * heightForcing χ s y.val +
        (b s / (s - criticalParameter)) * heightForcing χ (2 - s) y.val = 0
      simp [heightForcing, ZContinuationCutoffSpec.heightForcing, hd₁, hd₂]
    · simp only [dite_eq_right hxe]
  refine ⟨fun s => L (Q s), fun s hs => meromorphic_map L (hQ s hs), ?_⟩
  intro s
  change (fun x => L (Q s) x) =ᵐ[d.measure] D s ∧ HasCompactSupport (D s)
  refine ⟨?_, HasCompactSupport.of_support_subset_isCompact hK ?_⟩
  · filter_upwards [hL (Q s)] with x hx
    rw [hx]
    by_cases hxK : x ∈ K
    · dsimp only [D]
      rw [Set.indicator_of_mem hxK, Function.comp_apply, hform, endHeightFunction,
        ZContinuationCutoffSpec.endHeightFunction, dite_eq_left (hKe hxK),
        show h x = hKmap ⟨x,hxK⟩ by simp [h, hxK]]
      simp only [hX, p₀, p₁, hKmap, h₀, incl, ContinuousMap.coe_mk, heightForcing,
        ZContinuationCutoffSpec.heightForcing]
      ring
    · rw [Set.indicator_of_notMem hxK, hOutside s hxK]
  · intro x hx
    by_contra hn
    exact hx (hOutside s hn)



private theorem partialDerivative_linear (j : Fin 3) (c : ℂ) {f g : Coordinates → ℂ}
    {p : Coordinates} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialDerivative j (fun q => c * f q + g q) p =
      c * partialDerivative j f p + partialDerivative j g p := by
  unfold partialDerivative
  change (fderiv ℝ ((fun q => c * f q) + g) p) _ = _
  rw [fderiv_add (hf.const_mul c) hg, fderiv_const_mul hf]
  rfl

private theorem laplacian_linear (c : ℂ) {f g : Coordinates → ℂ} {p : Coordinates}
    (hp : p ∈ upper) (hf : ContDiffOn ℝ ∞ f upper) (hg : ContDiffOn ℝ ∞ g upper) :
    laplacian (fun q => c * f q + g q) p = c * laplacian f p + laplacian g p := by
  have hd (u : Coordinates → ℂ) (hu : ContDiffOn ℝ ∞ u upper) {x : Coordinates}
      (hx : x ∈ upper) : DifferentiableAt ℝ u x :=
    (hu.contDiffAt (upper_open.mem_nhds hx)).differentiableAt (by simp)
  have hd' (u : Coordinates → ℂ) (hu : ContDiffOn ℝ ∞ u upper) (j : Fin 3) :
      DifferentiableAt ℝ (partialDerivative j u) p := by
    have h := hu.fderiv_of_isOpen upper_open (by simp : (1 : ℕ∞ω) + 1 ≤ ∞)
    exact ((h.contDiffAt (upper_open.mem_nhds hp)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have he (j : Fin 3) : partialDerivative j (fun q => c * f q + g q) =ᶠ[𝓝 p]
      (fun q => c * partialDerivative j f q + partialDerivative j g q) := by
    filter_upwards [upper_open.mem_nhds hp] with x hx
    exact partialDerivative_linear j c (hd f hf hx) (hd g hg hx)
  have h₂ j : partialDerivative j (partialDerivative j (fun q => c * f q + g q)) p =
      c * partialDerivative j (partialDerivative j f) p +
        partialDerivative j (partialDerivative j g) p := by
    have h := (he j).fderiv_eq (𝕜 := ℝ)
    change (fderiv ℝ (partialDerivative j (fun q => c * f q + g q)) p) _ = _
    rw [h]
    exact partialDerivative_linear j c (hd' f hf j) (hd' g hg j)
  simp only [laplacian, (he 2).eq_of_nhds, h₂, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem laplacian_congr_eventually {f g : Coordinates → ℂ} {p : Coordinates}
    (h : f =ᶠ[𝓝 p] g) : laplacian f p = laplacian g p := by
  have hd (j : Fin 3) : partialDerivative j f =ᶠ[𝓝 p] partialDerivative j g := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with x hx
    exact congrArg (fun L : Coordinates →L[ℝ] ℂ => L (Pi.single j 1)) hx
  have hdd (j : Fin 3) :
      partialDerivative j (partialDerivative j f) p = partialDerivative j (partialDerivative j g) p :=
    congrArg (fun L : Coordinates →L[ℝ] ℂ => L (Pi.single j 1)) ((hd j).fderiv_eq (𝕜 := ℝ))
  simp only [laplacian, hdd, (hd 2).eq_of_nhds]

private theorem laplacian_const_zero (p : Coordinates) : laplacian (fun _ => (0 : ℂ)) p = 0 := by
  have hz : ∀ j : Fin 3, partialDerivative j (fun _ => (0 : ℂ)) = fun _ => 0 := by
    intro j
    funext x
    simp [partialDerivative]
  simp [laplacian, hz]

private theorem cutoff_profile_pointwise
    {H : Subgroup Group} {m : Integer} {T : ℝ} (hd : QuotientCharts H)
    (e : End H m T) (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) {l : ℝ} (hl : T < l)
    (hzero : ∀ y ≤ l, χ y = 0) (c b s : ℂ) (p : Upper) :
    let f := (fun y : ℝ => (χ y : ℂ) * (c * (y : ℂ)^s + b * (y : ℂ)^(2-s)));
    -(laplacian (liftScalar (endHeightFunction e f)) p.val -
      eigenvalue s * endHeightFunction e f (project H p)) =
      endHeightFunction e (fun y => c * heightForcing χ s y + b * heightForcing χ (2-s) y)
        (project H p) := by
  dsimp only
  let f := fun y : ℝ => (χ y : ℂ) * (c * (y : ℂ)^s + b * (y : ℂ)^(2-s))
  let D := fun y : ℝ => c * heightForcing χ s y + b * heightForcing χ (2-s) y
  by_cases hreg : project H p ∈ cuspRegion H e.representative T
  · obtain ⟨g, hgp, hcoord, he⟩ := endHeightFunction_local_profile e hd f p.property hreg
    let F (r : ℂ) := fun x : Coordinates => (χ (x 2) : ℂ) * (x 2 : ℂ)^r
    let G := fun x : Coordinates => f (x 2)
    let q := integralAction g p.val
    have hq : q ∈ upper := act_upper g p.property
    have hF (r : ℂ) : ContDiffOn ℝ ∞ (F r) upper := by
      intro x hx
      let P : Coordinates →L[ℝ] ℝ := ContinuousLinearMap.proj 2
      have hx' : 0 < P x := hx
      have hPow := cpow_smooth P.contDiff.contDiffAt hx' r
      have hC : ContDiffAt ℝ ∞ (fun y => (χ (y 2) : ℂ)) x :=
        (Complex.ofRealCLM.contDiff.contDiffAt.comp (P x) hχ.contDiffAt).comp x P.contDiff.contDiffAt
      exact (hC.mul hPow).contDiffWithinAt
    have hG : G = fun x => c * F s x + b * F (2 - s) x := by
      funext x
      unfold G f F
      ring
    have hGs : ContDiffOn ℝ ∞ G upper := by
      rw [hG]
      exact (contDiffOn_const.mul (hF _)).add (contDiffOn_const.mul (hF _))
    have hLP : laplacian (liftScalar (endHeightFunction e f)) p.val = laplacian G q := by
      rw [laplacian_congr_eventually he]
      exact Hyperbolic.Implementation.laplacianInvariance _ G _ (embedded_det g) p.property
        (hGs.of_le (by simp))
    have hval : endHeightFunction e f (project H p) = G q := by
      simpa only [liftScalar, dite_eq_left p.property] using he.eq_of_nhds
    let y := q 2
    have hDval : endHeightFunction e D (project H p) = D y := by
      rw [endHeightFunction, ZContinuationCutoffSpec.endHeightFunction, dite_eq_left hreg, hcoord]
    change -(laplacian (liftScalar (endHeightFunction e f)) p.val -
      eigenvalue s * endHeightFunction e f (project H p)) = endHeightFunction e D (project H p)
    rw [hLP,hval,hDval,hG, laplacian_linear c hq (hF _) (contDiffOn_const.mul (hF _))]
    have hscale : laplacian (fun x => b * F (2-s) x) q = b * laplacian (F (2-s)) q := by
      simpa only [add_zero, laplacian_const_zero] using
        (laplacian_linear (f := F (2-s)) (g := fun _ => 0) b hq (hF _) contDiffOn_const)
    rw [hscale]
    have h₁ := cutoff_height_forcing χ hχ s hq
    have h₂ := cutoff_height_forcing χ hχ (2-s) hq
    change -(laplacian (F s) q - eigenvalue s * F s q) = heightForcing χ s y at h₁
    change -(laplacian (F (2-s)) q - eigenvalue (2-s) * F (2-s) q) = heightForcing χ (2-s) y at h₂
    rw [show eigenvalue (2-s) = eigenvalue s by unfold eigenvalue; ring] at h₂
    rw [show D y = c * heightForcing χ s y + b * heightForcing χ (2-s) y from rfl, ← h₁, ← h₂]
    ring
  · have he := endHeightFunction_local_zero e hd f hl (fun y hy => by simp [f,hzero y hy]) p.property hreg
    change -(laplacian (liftScalar (endHeightFunction e f)) p.val -
      eigenvalue s * endHeightFunction e f (project H p)) = endHeightFunction e D (project H p)
    rw [laplacian_congr_eventually he, laplacian_const_zero]
    simp only [endHeightFunction, ZContinuationCutoffSpec.endHeightFunction, dite_eq_right hreg, mul_zero, sub_zero, neg_zero]


private theorem laplacian_sum {ι : Type*} (S : Finset ι) (f : ι → Coordinates → ℂ)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) upper) {p : Coordinates} (hp : p ∈ upper) :
    laplacian (∑ i ∈ S, f i) p = ∑ i ∈ S, laplacian (f i) p := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact laplacian_const_zero p
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    rw [← ih]
    have hS : ContDiffOn ℝ ∞ (∑ j ∈ S, f j) upper := by
      rw [show (∑ j ∈ S, f j) = (fun x => ∑ j ∈ S, f j x) from
        funext (fun x => by simp only [Finset.sum_apply])]
      exact ContDiffOn.sum (fun j _ => hf j)
    have h := laplacian_linear 1 hp (hf i) hS
    simp only [one_mul] at h
    exact h

private theorem aeLp_sum {ι M : Type*} [MeasurableSpace M] {μ : Measure M}
    (S : Finset ι) (B : ι → Lp ℂ 2 μ) (f : ι → M → ℂ)
    (hf : ∀ i, (fun x => B i x) =ᵐ[μ] f i) :
    (fun x => (∑ i ∈ S, B i) x) =ᵐ[μ] fun x => ∑ i ∈ S, f i x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
    exact hx
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (B i) (∑ j ∈ S, B j), hf i, ih] with x hx hxi hxS
    exact hx.trans (by simp only [Pi.add_apply, hxi, hxS])

/-- Assemble the cutoff means and their forcing on the actual quotient. -/
theorem cutoff : cutoffStatement := by
  classical
  intro H m T hd hT d e c b hb
  have hT' : 0 < T := by linarith
  obtain ⟨χ, hχ⟩ := exists_height_cutoff hT'
  obtain ⟨l, hl, hzero⟩ := hχ.2.2.1
  let P (i : Fin e.count) (s : ℂ) (y : ℝ) :=
    (χ y : ℂ) * (c i * (y : ℂ) ^ s + (b i s / (s - criticalParameter)) * (y : ℂ) ^ (2 - s))
  let Q (i : Fin e.count) (s : ℂ) (y : ℝ) :=
    c i * heightForcing χ s y + (b i s / (s - criticalParameter)) * heightForcing χ (2 - s) y
  have hB (i : Fin e.count) :
      ∃ B : ℂ → ScalarL2 d, MeromorphicOn B continuationDomain ∧
        ∀ s, (fun x => B s x) =ᵐ[d.measure] endHeightFunction (e.endAt i) (Q i s) ∧
          HasCompactSupport (endHeightFunction (e.endAt i) (Q i s)) :=
    end_forcing_meromorphic hd d (e.endAt i) χ hχ.1 hl.1 (hT'.trans hl.1)
      hl.2.le hzero hχ.2.2.2 (c i) (hb i)
  choose B hmero hrep using hB
  refine ⟨χ, ∑ i, B i, hχ, MeromorphicOn.sum (fun i _ => hmero i), ?_⟩
  intro s _ _
  let J (i : Fin e.count) := endHeightFunction (e.endAt i) (P i s)
  let D (i : Fin e.count) := endHeightFunction (e.endAt i) (Q i s)
  have hLift : liftScalar (ZContinuationCutoffSpec.cutoffMean e χ c b s) = ∑ i, liftScalar (J i) := by
    funext x
    by_cases hx : x ∈ upper
    · simp only [liftScalar, dite_eq_left hx, Finset.sum_apply]
      rfl
    · simp [liftScalar, hx, Finset.sum_apply]
  have hJ (i : Fin e.count) : ContDiffOn ℝ ∞ (liftScalar (J i)) upper := by
    apply endHeightFunction_smooth _ hd _ ?_ hl.1 (fun y hy => by simp [P, hzero y hy])
    intro y hy
    have hpow (r : ℂ) := cpow_smooth contDiffAt_id (hT'.trans hy) r
    have hc : ContDiffAt ℝ ∞ (fun y => (χ y : ℂ)) y :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp y hχ.1.contDiffAt
    exact (hc.mul ((contDiffAt_const.mul (hpow s)).add
      (contDiffAt_const.mul (hpow (2 - s))))).contDiffWithinAt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i z y
    let x := ((e.endAt i).coord (z,y)).val
    have hx : x ∈ cuspRegion H (e.endAt i).representative T :=
      ((e.endAt i).coord (z,y)).property
    change (∑ j, J j x) = P i s y.val
    rw [Finset.sum_eq_single i]
    · exact endHeightFunction_coord _ _ _ _
    · intro j _ hji
      have hj : x ∉ cuspRegion H (e.endAt j).representative T :=
        fun hj => Set.disjoint_left.mp (e.disjoint hji) hj hx
      simp [J, endHeightFunction, ZContinuationCutoffSpec.endHeightFunction, hj]
    · simp
  · intro x hx
    have hn (i : Fin e.count) : x ∉ cuspRegion H (e.endAt i).representative T :=
      fun hi => hx (Set.mem_iUnion.mpr ⟨i, hi⟩)
    change (∑ i, J i x) = 0
    simp [J, endHeightFunction, ZContinuationCutoffSpec.endHeightFunction, hn]
  · rw [hLift]
    rw [show (∑ i, liftScalar (J i)) = (fun x => ∑ i, liftScalar (J i) x) from
      funext (fun x => by simp only [Finset.sum_apply])]
    exact ContDiffOn.sum (fun i _ => hJ i)
  · simp only [Finset.sum_apply]
    change (fun x => (∑ i, B i s) x) =ᵐ[d.measure] fun x => ∑ i, D i x
    exact aeLp_sum Finset.univ (fun i => B i s) D (fun i => (hrep i s).1)
  · intro x hx
    by_cases ht : x ∈ tail e T
    · refine ⟨ht, ?_⟩
      intro ht₂
      obtain ⟨i, p, hp, q, hq, rfl⟩ := Set.mem_iUnion.mp ht₂
      have hpT : p ∈ high T := by
        change 2 * T < p.val 2 at hp
        change T < p.val 2
        linarith
      have hi : project H q ∈ cuspRegion H (e.endAt i).representative T := ⟨p,hpT,q,hq,rfl⟩
      apply hx
      change (∑ j, D j (project H q)) = 0
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j = i
      · subst j
        change endHeightFunction (e.endAt i) (Q i s) (project H q) = 0
        rw [← (e.endAt i).coord_lift p hpT q hq, endHeightFunction_coord]
        have hOut : p.val 2 ∉ Set.Ioo l (2*T) := fun hz => (lt_asymm hp) hz.2
        obtain ⟨hz₁, hz₂⟩ := height_cutoff_deriv_support hχ.1 hzero hχ.2.2.2 _ hOut
        simp [Q, heightForcing, ZContinuationCutoffSpec.heightForcing, hz₁, hz₂]
      · have hj' : project H q ∉ cuspRegion H (e.endAt j).representative T :=
          fun hpj => Set.disjoint_left.mp (e.disjoint hj) hpj hi
        simp [D, endHeightFunction, ZContinuationCutoffSpec.endHeightFunction, hj']
    · exfalso
      apply hx
      have hn (i : Fin e.count) : x ∉ cuspRegion H (e.endAt i).representative T :=
        fun hi => ht (Set.mem_iUnion.mpr ⟨i, hi⟩)
      change (∑ j, D j x) = 0
      simp [D, endHeightFunction, ZContinuationCutoffSpec.endHeightFunction, hn]
  · have hD : ZContinuationCutoffSpec.cutoffForcing e χ c b s = ∑ i, D i := by
      funext x
      simp only [Finset.sum_apply]
      rfl
    rw [hD]
    have hcompact (S : Finset (Fin e.count)) : HasCompactSupport (∑ i ∈ S, D i) := by
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact HasCompactSupport.zero
      | insert i S hi ih =>
        rw [Finset.sum_insert hi]
        exact (hrep i s).2.add ih
    exact hcompact Finset.univ
  · intro p
    rw [hLift, laplacian_sum _ _ hJ p.property]
    change (∑ i, D i (project H p)) =
      -((∑ i, laplacian (liftScalar (J i)) p.val) - eigenvalue s * ∑ i, J i (project H p))
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ =>
      (cutoff_profile_pointwise hd (e.endAt i) χ hχ.1 hl.1 hzero
        (c i) (b i s / (s - criticalParameter)) s p).symm)


end

end LocalUniformity.Eisenstein.ZContinuationCutoff
