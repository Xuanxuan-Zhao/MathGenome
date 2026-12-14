import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZHeightTest
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSpace
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.InnerProductSpace.LinearMap

open MeasureTheory Set Filter Topology
open scoped ENNReal Function

namespace LocalUniformity.Eisenstein.ZHeightTest

open Hyperbolic ZSeriesSpec ZQuotientSpec ZHeightTestSpec
open KubSpec (Group)
open private action_measurable from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSpace

noncomputable section

local instance (H : Subgroup Group) : MeasurableSpace (OrbitSpace H) := borel _
local instance (H : Subgroup Group) : BorelSpace (OrbitSpace H) := ⟨rfl⟩

private theorem analytic_pullback {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (P : E →L[ℂ] F)
    {f : ℂ → E} {s : ℂ} (h : MeromorphicAt f s) : MeromorphicAt (P ∘ f) s := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  simpa only [Function.comp_def, map_smul] using (P.analyticAt _).comp hn

theorem continuation : continuationStatement := by
  intro E F G _ _ _ _ _ _ P Q f g D O _ hD hO hne hOD hf hg heq s hs
  let d := fun z => P (f z) - Q (g z)
  have hd : MeromorphicOn d D := fun z hz =>
    (analytic_pullback P (hf z hz)).sub (analytic_pullback Q (hg z hz))
  obtain ⟨z, hz⟩ := hne
  have hz₀ : d =ᶠ[𝓝[≠] z] 0 := by
    filter_upwards [nhdsWithin_le_nhds (hO.mem_nhds hz)] with t ht
    exact sub_eq_zero.mpr (heq ht)
  have hzord := meromorphicOrderAt_eq_top_iff.mpr hz₀
  have hsord := hd.meromorphicOrderAt_eq_top_of_isPreconnected hD (hOD hz) hs hzord
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hsord] with t ht
  exact sub_eq_zero.mp ht

private theorem isOpen_upper : IsOpen upper :=
  isOpen_lt continuous_const (continuous_apply 2)

private theorem projection_on_upper (H : Subgroup Group) (p : Coordinates) (hp : p ∈ upper) :
    projection H p = project H ⟨p, hp⟩ := by
  simp [projection, hp]

private theorem projection_measurable (H : Subgroup Group) : Measurable (projection H) := by
  classical
  let e : Upper → OrbitSpace H := project H
  have he : Measurable e := continuous_quot_mk.measurable
  intro B hB
  have hpre : MeasurableSet (Subtype.val '' (e ⁻¹' B)) :=
    (MeasurableEmbedding.subtype_coe isOpen_upper.measurableSet).measurableSet_image.mpr (he hB)
  have hsplit : projection H ⁻¹' B =
      Subtype.val '' (e ⁻¹' B) ∪ (upperᶜ ∩ (fun _ : Coordinates =>
        project H ⟨fun _ => 1, by norm_num [upper]⟩) ⁻¹' B) := by
    ext p
    by_cases hp : p ∈ upper
    · simp [projection, hp, e]
    · simp [projection, hp, e]
  rw [hsplit]
  exact hpre.union (isOpen_upper.measurableSet.compl.inter (measurable_const hB))

private theorem horizontal_continuous : Continuous horizontal := by
  have h : Continuous (fun p : Coordinates => (p 0, p 1)) :=
    (continuous_apply 0).prodMk (continuous_apply 1)
  exact Complex.equivRealProdCLM.symm.continuous.comp h

private theorem prism_compact (Q : PeriodCell) (a b : ℝ) : IsCompact (prism Q a b) := by
  have hr : IsCompact Q.region :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  let e : ℂ × ℝ → Coordinates := fun q => ![q.1.re, q.1.im, q.2]
  have he : Continuous e := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [e, Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop
  have hEq : prism Q a b = e '' (Q.region ×ˢ Icc a b) := by
    ext p
    constructor
    · intro hp
      refine ⟨(horizontal p, p 2), hp, ?_⟩
      funext i
      fin_cases i <;> rfl
    · rintro ⟨⟨z, y⟩, hz, rfl⟩
      have hhor : horizontal (e (z,y)) = z := by
        apply Complex.ext <;> rfl
      change horizontal (e (z,y)) ∈ Q.region ∧ e (z,y) 2 ∈ Icc a b
      rw [hhor]
      exact hz
  rw [hEq]
  exact (hr.prod isCompact_Icc).image he

private theorem integralAction_det (g : Group) : (g.val.map embedding).det = 1 := by
  change (embedding.toRingHom.mapMatrix g.val).det = 1
  rw [← embedding.toRingHom.map_det, g.property, map_one]

private theorem integralAction_upper (g : Group) :
    MapsTo (integralAction g) upper upper :=
  fun _p hp => (Hyperbolic.Implementation.actionFormula _ _ (integralAction_det g) hp).1

private theorem integralAction_measurable (g : Group) : Measurable (integralAction g) := by
  exact action_measurable _

private theorem integralAction_volume (g : Group) :
    Measure.map (integralAction g) hyperbolicVolume = hyperbolicVolume :=
  Hyperbolic.Implementation.volumeInvariance _ (integralAction_det g)

private theorem lp_pullback {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {j : X → Y} (hj : Measurable j)
    {c : ℝ≥0∞} (hc : c ≠ ∞) (hle : μ.map j ≤ c • ν) :
    ∃ P : L2 ν →L[ℂ] L2 μ, ∀ f : L2 ν, P f =ᵐ[μ] f ∘ j := by
  let M := Lp.LpToLpOfMeasureLeSMul (E := ℂ) (p := 2) hc hle
  let Mℂ : L2 ν →L[ℂ] L2 (μ.map j) :=
    { toFun := M
      map_add' := M.map_add
      map_smul' := by
        intro z f
        apply Lp.ext
        have h := Measure.absolutelyContinuous_of_le_smul hle
        filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul hc hle (z • f),
          h.ae_eq (Lp.coeFn_smul z f), Lp.coeFn_smul z (M f),
          Lp.coeFn_LpToLpOfMeasureLeSMul hc hle f] with x h₁ h₂ h₃ h₄
        change M (z • f) x = (z • M f) x
        change M (z • f) x = (z • f) x at h₁
        change M f x = f x at h₄
        rw [h₁, h₂, h₃]
        change z • f x = z • M f x
        rw [h₄]
      cont := M.cont }
  let A : MeasurePreserving j μ (μ.map j) := ⟨hj, rfl⟩
  refine ⟨(Lp.compMeasurePreservingₗᵢ ℂ j A).toContinuousLinearMap.comp Mℂ, fun f => ?_⟩
  exact (Lp.coeFn_compMeasurePreserving (M f) A).trans
    (A.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_LpToLpOfMeasureLeSMul hc hle f))

private theorem projection_chart (H : Subgroup Group) (hc : QuotientCharts H) (p : Upper) :
    ∃ U : Set Coordinates, p.val ∈ U ∧ IsOpen U ∧ U ⊆ upper ∧
      InjOn (projection H) U ∧ IsOpen (projection H '' U) := by
  obtain ⟨V, ho, hp, he⟩ := hc.2.2.1 p
  let U : Set Coordinates := Subtype.val '' V
  have hU : U ⊆ upper := by rintro _ ⟨q, _, rfl⟩; exact q.property
  refine ⟨U, mem_image_of_mem _ hp, isOpen_upper.isOpenMap_subtype_val _ ho, hU, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ heq
    rw [projection_on_upper _ _ x.property, projection_on_upper _ _ y.property] at heq
    exact congrArg (fun v : V => v.val.val) (he.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) heq)
  · have him : projection H '' U = range (fun q : V => project H q.val) := by
      ext z
      constructor
      · rintro ⟨_, ⟨q,hq,rfl⟩, rfl⟩
        exact ⟨⟨q,hq⟩, (projection_on_upper _ _ q.property).symm⟩
      · rintro ⟨q,rfl⟩
        exact ⟨q.val.val, ⟨q.val,q.property,rfl⟩, projection_on_upper _ _ q.val.property⟩
    rw [him]
    exact he.isOpen_range

private theorem prism_volume_le (Q : PeriodCell) {a b : ℝ} (ha : 0 < a) :
    prismVolume Q a b ≤ ENNReal.ofReal (b ^ 3) • hyperbolicVolume.restrict (prism Q a b) := by
  let K := prism Q a b
  have hK := (prism_compact Q a b).isClosed.measurableSet
  have hu : K ⊆ upper := fun _ hp => ha.trans_le hp.2.1
  refine Measure.le_iff.mpr (fun S hS => ?_)
  rw [prismVolume, Measure.smul_apply, Measure.restrict_apply hS, Measure.restrict_apply hS,
    Hyperbolic.hyperbolicVolume, withDensity_apply _ (hS.inter hK)]
  have hsu : S ∩ K ⊆ upper := inter_subset_right.trans hu
  have he : (volume.restrict upper).restrict (S ∩ K) = volume.restrict (S ∩ K) := by
    rw [Measure.restrict_restrict (hS.inter hK), inter_eq_left.mpr hsu]
  change volume (S ∩ K) ≤ ENNReal.ofReal (b ^ 3) * _
  have hm : Measurable (fun p : Coordinates => ENNReal.ofReal (1 / p 2 ^ 3)) := by fun_prop
  rw [he, ← lintegral_const_mul _ hm]
  have hl : ∀ᵐ p ∂(volume.restrict (S ∩ K)), (1 : ℝ≥0∞) ≤
      ENNReal.ofReal (b ^ 3) * ENNReal.ofReal (1 / p 2 ^ 3) := by
    filter_upwards [ae_restrict_mem (hS.inter hK)] with p hp
    have hy : 0 < p 2 := hu hp.2
    have hyb : p 2 ≤ b := hp.2.2.2
    rw [← ENNReal.ofReal_mul (pow_nonneg (hy.trans_le hyb).le 3), ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_one_div, le_div_iff₀ (pow_pos hy 3), one_mul]
    exact pow_le_pow_left₀ hy.le hyb 3
  have h := lintegral_mono_ae hl
  simpa using h

private theorem pullback_measure_le {H : Subgroup Group} (hc : QuotientCharts H)
    {μ : Measure (OrbitSpace H)} (hμ : IsQuotientVolume H μ)
    (g : Group) (Q : PeriodCell) {a b : ℝ} (ha : 0 < a)
    {W : Set (OrbitSpace H)} (hW : IsOpen W)
    (hKW : translatedProjection H g '' prism Q a b ⊆ W) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧
      Measure.map (translatedProjection H g) (prismVolume Q a b) ≤ c • μ.restrict W := by
  classical
  let K := prism Q a b
  let A := integralAction g
  let j := translatedProjection H g
  let d := ENNReal.ofReal (b ^ 3)
  have hK := prism_compact Q a b
  have hu : K ⊆ upper := fun _ hp => ha.trans_le hp.2.1
  have hj : Measurable j := (projection_measurable H).comp (integralAction_measurable g)
  have hA : Measurable A := integralAction_measurable g
  have hcA : ContinuousOn A upper := fun p hp =>
    ((Hyperbolic.Implementation.metricInvariance _ _ (integralAction_det g) hp).1.continuousAt).continuousWithinAt
  choose U hpU hoU huU hiU _ using projection_chart H hc
  have hov (i : Upper) : IsOpen (upper ∩ A ⁻¹' U i) := by
    obtain ⟨V,hVo,hV⟩ := continuousOn_iff'.mp hcA (U i) (hoU i)
    rw [inter_comm, hV]
    exact hVo.inter isOpen_upper
  obtain ⟨I, hI⟩ := hK.elim_finite_subcover (fun i : Upper => upper ∩ A ⁻¹' U i)
    hov (by
      intro p hp
      let i : Upper := ⟨A p, integralAction_upper g (hu hp)⟩
      exact mem_iUnion.mpr ⟨i, hu hp, hpU i⟩)
  refine ⟨d * (I.card : ℝ≥0∞), by simp [d, ENNReal.mul_ne_top], Measure.le_iff.mpr ?_⟩
  intro S hS
  let B := S ∩ W
  have hB : MeasurableSet B := hS.inter hW.measurableSet
  have hsub : j ⁻¹' S ∩ K ⊆ ⋃ i ∈ I, j ⁻¹' B ∩ A ⁻¹' U i := by
    intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hI hp.2)
    obtain ⟨hiI, hpi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hiI, ⟨hp.1, hKW ⟨p,hp.2,rfl⟩⟩, hpi.2⟩⟩
  have hpiece (i : Upper) :
      hyperbolicVolume (j ⁻¹' B ∩ A ⁻¹' U i) ≤ μ B := by
    have hm := congrArg (fun v : Measure Coordinates => v (projection H ⁻¹' B ∩ U i))
      (integralAction_volume g)
    rw [Measure.map_apply hA ((projection_measurable H hB).inter (hoU i).measurableSet)] at hm
    have hchart := congrArg (fun v : Measure (OrbitSpace H) => v B)
      (hμ (U i) (hoU i) (huU i) (hiU i))
    change Measure.map (projection H) (hyperbolicVolume.restrict (U i)) B =
      μ.restrict (projection H '' U i) B at hchart
    rw [Measure.map_apply (projection_measurable H) hB,
      Measure.restrict_apply (projection_measurable H hB)] at hchart
    change hyperbolicVolume (j ⁻¹' B ∩ A ⁻¹' U i) =
      hyperbolicVolume (projection H ⁻¹' B ∩ U i) at hm
    rw [hm, hchart]
    exact Measure.restrict_le_self B
  calc
    Measure.map j (prismVolume Q a b) S ≤
        Measure.map j (d • hyperbolicVolume.restrict K) S :=
      Measure.map_mono (prism_volume_le Q ha) hj S
    _ = d * hyperbolicVolume (j ⁻¹' S ∩ K) := by
      rw [Measure.map_apply hj hS, Measure.smul_apply, Measure.restrict_apply (hj hS)]
      rfl
    _ ≤ d * ∑ i ∈ I, hyperbolicVolume (j ⁻¹' B ∩ A ⁻¹' U i) :=
      by gcongr; exact (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ d * ∑ _i ∈ I, μ B := by gcongr; exact hpiece _
    _ = ((d * (I.card : ℝ≥0∞)) • μ.restrict W) S := by
      rw [Measure.smul_apply, Measure.restrict_apply hS, Finset.sum_const, nsmul_eq_mul]
      exact (mul_assoc _ _ _).symm

theorem pullback : pullbackStatement := by
  intro H m hgeom μ hμ g Q a b ha _ W hW hKW
  obtain ⟨c, hc, hle⟩ := pullback_measure_le hgeom.2.2.1 hμ g Q ha hW hKW
  exact lp_pullback ((projection_measurable H).comp (integralAction_measurable g)) hc hle

theorem functional : functionalStatement := by
  intro H m hgeom μ hμ g Q a b ha hab W hW hKW η φ hη hφ
  obtain ⟨P, hP⟩ := pullback H m hgeom μ hμ g Q a b ha hab W hW hKW
  let ν := prismVolume Q a b
  let w : Coordinates → ℂ := fun p =>
    η (horizontal p) * star (φ (p 2) / (Q.area : ℂ))
  have hw : Continuous w := by
    have hη' := hη.1.comp horizontal_continuous
    have hy : Continuous (fun p : Coordinates => p 2) := continuous_apply 2
    have hφ' := hφ.1.continuous.comp hy
    exact hη'.mul (continuous_star.comp (hφ'.div_const _))
  have hk := prism_compact Q a b
  let : IsFiniteMeasure ν := ⟨by simpa [ν, prismVolume] using hk.measure_lt_top (μ := volume)⟩
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hw.continuousOn
  have hm : MemLp w 2 ν := MemLp.of_bound hw.aestronglyMeasurable C (by
    filter_upwards [ae_restrict_mem hk.isClosed.measurableSet (μ := volume)] with p hp
    exact hC p hp)
  let w₂ := hm.toLp w
  let L := (innerSL ℂ w₂).comp P
  refine ⟨L, ?_, ?_⟩
  · intro f
    change innerSL ℂ w₂ (P f) = _
    rw [innerSL_apply_apply, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp, hP f] with p hp hp'
    rw [RCLike.inner_apply, hp, hp']
    simp [w, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  · intro F s₀ N c hF
    filter_upwards [hF] with s hs
    simpa only [Function.comp_apply, map_smul] using hs.mapL L

private theorem integralAction_mul (g h : Group) {p : Coordinates} (hp : p ∈ upper) :
    integralAction (g * h) p = integralAction g (integralAction h p) := by
  have he : ((g * h).val.map embedding) = g.val.map embedding * h.val.map embedding :=
    embedding.toRingHom.mapMatrix.map_mul _ _
  exact (congrArg (fun M => action M p) he).trans
    (Hyperbolic.Implementation.actionLaws.2 _ _ p (integralAction_det g) (integralAction_det h) hp)

private theorem integralAction_one {p : Coordinates} (hp : p ∈ upper) :
    integralAction 1 p = p := by
  have he : ((1 : Group).val.map embedding) = 1 := embedding.toRingHom.mapMatrix.map_one
  exact (congrArg (fun M => action M p) he).trans (Hyperbolic.Implementation.actionLaws.1 _ hp)

private theorem integralAction_inv (g : Group) {p : Coordinates} (hp : p ∈ upper) :
    integralAction g⁻¹ (integralAction g p) = p := by
  rw [← integralAction_mul _ _ hp, inv_mul_cancel, integralAction_one hp]

private theorem projection_invariant {H : Subgroup Group} (g : H) {p : Coordinates}
    (hp : p ∈ upper) : projection H (integralAction g.val p) = projection H p := by
  rw [projection_on_upper _ _ (integralAction_upper g.val hp), projection_on_upper _ _ hp]
  exact (Quot.sound ⟨g.val, g.property, rfl⟩).symm

private theorem projection_eq_exists {H : Subgroup Group} (hc : QuotientCharts H)
    {p q : Coordinates} (hp : p ∈ upper) (hq : q ∈ upper)
    (he : projection H p = projection H q) : ∃ h : H, integralAction h.val p = q := by
  rw [projection_on_upper _ _ hp, projection_on_upper _ _ hq] at he
  obtain ⟨h, hh, heq, _⟩ := hc.2.2.2 ⟨p,hp⟩ ⟨q,hq⟩ he
  exact ⟨⟨h,hh⟩, heq⟩

private theorem projection_open {H : Subgroup Group} (hc : QuotientCharts H)
    {U : Set Coordinates} (ho : IsOpen U) (hu : U ⊆ upper) :
    IsOpen (projection H '' U) := by
  have he : (project H) ⁻¹' (projection H '' U) =
      ⋃ h : H, (fun p : Upper => integralAction h.val p.val) ⁻¹' U := by
    ext p
    constructor
    · rintro ⟨q,hq,heq⟩
      rw [← projection_on_upper _ _ p.property] at heq
      obtain ⟨h,hh⟩ := projection_eq_exists hc p.property (hu hq) heq.symm
      exact mem_iUnion.mpr ⟨h, by simpa [hh] using hq⟩
    · intro hp
      obtain ⟨h,hh⟩ := mem_iUnion.mp hp
      exact ⟨_, hh, (projection_invariant h p.property).trans (projection_on_upper _ _ p.property)⟩
  apply isQuotientMap_quot_mk.isOpen_preimage.mp
  rw [he]
  apply isOpen_iUnion
  intro h
  apply ho.preimage
  apply continuous_iff_continuousAt.mpr
  intro p
  exact ((Hyperbolic.Implementation.metricInvariance _ _ (integralAction_det h.val)
    p.property).1.continuousAt).comp continuous_subtype_val.continuousAt

private theorem action_unique {H : Subgroup Group} (hf : FreeAction H) {p : Coordinates}
    (hp : p ∈ upper) {h k : H} (he : integralAction h.val p = integralAction k.val p) : h = k := by
  have hfix : integralAction (k.val⁻¹ * h.val) p = p := by
    rw [integralAction_mul _ _ hp, he, integralAction_inv _ hp]
  have e := hf _ (H.mul_mem (H.inv_mem k.property) h.property) ⟨p,hp⟩ hfix
  exact Subtype.ext (inv_mul_eq_one.mp e).symm

private theorem group_countable : Countable Group := by
  have : Countable Integer := Function.Injective.countable (f := fun z : Integer => (z.re,z.im))
    (fun _ _ e => QuadraticAlgebra.ext (congrArg Prod.fst e) (congrArg Prod.snd e))
  have : Countable (Matrix (Fin 2) (Fin 2) Integer) := by
    change Countable (Fin 2 → Fin 2 → Integer)
    infer_instance
  exact Subtype.val_injective.countable

/-- Two injective charts give the same measure to every measurable subset of their overlap. -/
private theorem chart_agree {H : Subgroup Group} (hf : FreeAction H) (hc : QuotientCharts H)
    {U V : Set Coordinates} (hmU : MeasurableSet U) (hmV : MeasurableSet V)
    (huU : U ⊆ upper) (huV : V ⊆ upper)
    (hiU : InjOn (projection H) U) (hiV : InjOn (projection H) V)
    {S : Set (OrbitSpace H)} (hS : MeasurableSet S)
    (hSU : S ⊆ projection H '' U) (hSV : S ⊆ projection H '' V) :
    Measure.map (projection H) (hyperbolicVolume.restrict U) S =
      Measure.map (projection H) (hyperbolicVolume.restrict V) S := by
  have := group_countable
  let A := (projection H) ⁻¹' S ∩ U
  let B := (projection H) ⁻¹' S ∩ V
  have hA : MeasurableSet A := (projection_measurable H hS).inter hmU
  have hB : MeasurableSet B := (projection_measurable H hS).inter hmV
  let E := fun h : H => A ∩ (integralAction h.val) ⁻¹' B
  let F := fun h : H => B ∩ (integralAction h.val⁻¹) ⁻¹' A
  have hE : ∀ h, MeasurableSet (E h) := fun h =>
    hA.inter (integralAction_measurable h.val hB)
  have hF : ∀ h, MeasurableSet (F h) := fun h =>
    hB.inter (integralAction_measurable h.val⁻¹ hA)
  have hecov : (⋃ h, E h) = A := by
    apply Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
    intro p hp
    obtain ⟨q,hq,he⟩ := hSV hp.1
    obtain ⟨h,hh⟩ := projection_eq_exists hc (huU hp.2) (huV hq) he.symm
    have hqS : q ∈ projection H ⁻¹' S := by
      change projection H q ∈ S
      rw [he]
      exact hp.1
    refine mem_iUnion.mpr ⟨h, hp, ?_⟩
    rw [mem_preimage, hh]
    exact ⟨hqS, hq⟩
  have hfcov : (⋃ h, F h) = B := by
    apply Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
    intro p hp
    obtain ⟨q,hq,he⟩ := hSU hp.1
    obtain ⟨h,hh⟩ := projection_eq_exists hc (huV hp.2) (huU hq) he.symm
    have hqS : q ∈ projection H ⁻¹' S := by
      change projection H q ∈ S
      rw [he]
      exact hp.1
    refine mem_iUnion.mpr ⟨h⁻¹, hp, ?_⟩
    change integralAction h.val⁻¹⁻¹ p ∈ A
    rw [inv_inv, hh]
    exact ⟨hqS, hq⟩
  have hEd : Pairwise (Disjoint on E) := by
    intro h k hne
    refine disjoint_left.mpr (fun p hp hk => hne ?_)
    have hpu := huU hp.1.2
    apply action_unique hf hpu
    exact hiV hp.2.2 hk.2.2 ((projection_invariant h hpu).trans (projection_invariant k hpu).symm)
  have hFd : Pairwise (Disjoint on F) := by
    intro h k hne
    refine disjoint_left.mpr (fun p hp hk => hne ?_)
    have hpu := huV hp.1.2
    apply inv_injective
    apply action_unique hf hpu
    exact hiU hp.2.2 hk.2.2
      ((projection_invariant h⁻¹ hpu).trans (projection_invariant k⁻¹ hpu).symm)
  have hpair (h : H) : hyperbolicVolume (E h) = hyperbolicVolume (F h) := by
    have hmap := congrArg (fun μ : Measure Coordinates => μ (F h)) (integralAction_volume h.val)
    change Measure.map (integralAction h.val) hyperbolicVolume (F h) =
      hyperbolicVolume (F h) at hmap
    rw [Measure.map_apply (integralAction_measurable h.val) (hF h)] at hmap
    have hset : E h = (integralAction h.val) ⁻¹' F h ∩ upper := by
      ext p
      constructor
      · intro hp
        have hpu := huU hp.1.2
        exact ⟨⟨hp.2, by
          change integralAction h.val⁻¹ (integralAction h.val p) ∈ A
          rw [integralAction_inv _ hpu]
          exact hp.1⟩, hpu⟩
      · intro hp
        have hpa : integralAction h.val⁻¹ (integralAction h.val p) ∈ A := hp.1.2
        rw [integralAction_inv _ hp.2] at hpa
        exact ⟨hpa, hp.1.1⟩
    have hrestrict : hyperbolicVolume.restrict upper = hyperbolicVolume := by
      rw [Hyperbolic.hyperbolicVolume, restrict_withDensity isOpen_upper.measurableSet,
        Measure.restrict_restrict isOpen_upper.measurableSet, inter_self]
    rw [hset, ← Measure.restrict_apply (integralAction_measurable h.val (hF h)), hrestrict, hmap]
  rw [Measure.map_apply (projection_measurable H) hS,
    Measure.map_apply (projection_measurable H) hS,
    Measure.restrict_apply (projection_measurable H hS),
    Measure.restrict_apply (projection_measurable H hS)]
  change hyperbolicVolume A = hyperbolicVolume B
  rw [← hecov, ← hfcov, measure_iUnion hEd hE, measure_iUnion hFd hF]
  exact tsum_congr hpair

theorem quotient_volume : quotientVolumeStatement := by
  classical
  intro H m hgeom
  have hc := hgeom.2.2.1
  let : SecondCountableTopology (OrbitSpace H) := hc.2.1
  let Z := projection H
  have hZ := projection_measurable H
  choose V hpV hoV huV hiV himV using projection_chart H hc
  have : Nonempty Upper := ⟨⟨fun _ => 1, by norm_num [upper]⟩⟩
  obtain ⟨idx,hcov⟩ := (isLindelof_univ (X := OrbitSpace H)).indexed_countable_subcover
    (fun p => Z '' V p) himV (by
      intro z _
      obtain ⟨p,rfl⟩ := Quot.mk_surjective z
      exact mem_iUnion.mpr ⟨p,p.val,hpV p,projection_on_upper _ _ p.property⟩)
  let C := fun n => Z '' V (idx n)
  let D := disjointed C
  have hD : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed (fun n => (himV (idx n)).measurableSet)
  have hDC : ∀ n, D n ⊆ C n := disjointed_subset C
  have hcover : (⋃ n, D n) = univ := by rw [iUnion_disjointed]; exact subset_antisymm (subset_univ _) hcov
  let ν := fun n => Measure.map Z (hyperbolicVolume.restrict (V (idx n)))
  refine ⟨Measure.sum (fun n => (ν n).restrict (D n)), ?_⟩
  intro U hoU huU hiU
  let I := Z '' U
  have hI : MeasurableSet I := (projection_open hc hoU huU).measurableSet
  let ξ := Measure.map Z (hyperbolicVolume.restrict U)
  refine Measure.ext fun S hS => ?_
  change ξ S = (Measure.sum (fun n => (ν n).restrict (D n))).restrict I S
  rw [Measure.restrict_apply hS, Measure.sum_apply _ (hS.inter hI)]
  have hξ : ξ S = ξ (S ∩ I) := by
    rw [Measure.map_apply hZ hS, Measure.map_apply hZ (hS.inter hI),
      Measure.restrict_apply (hZ hS), Measure.restrict_apply (hZ (hS.inter hI))]
    congr 1
    ext p
    exact ⟨fun h => ⟨⟨h.1,mem_image_of_mem _ h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  have hpairs : Pairwise (Disjoint on fun n => S ∩ I ∩ D n) := by
    intro n k hne
    exact (disjoint_disjointed C hne).mono inter_subset_right inter_subset_right
  have hparts : ξ (S ∩ I) = ∑' n, ξ (S ∩ I ∩ D n) := by
    rw [← measure_iUnion hpairs (fun n => (hS.inter hI).inter (hD n)),
      ← inter_iUnion, hcover, inter_univ]
  rw [hξ, hparts]
  refine tsum_congr fun n => ?_
  rw [Measure.restrict_apply (hS.inter hI)]
  exact chart_agree hgeom.1 hc hoU.measurableSet (hoV _).measurableSet huU (huV _)
    hiU (hiV _) ((hS.inter hI).inter (hD n)) (inter_subset_left.trans inter_subset_right)
    (inter_subset_right.trans (hDC n))

end
end LocalUniformity.Eisenstein.ZHeightTest
