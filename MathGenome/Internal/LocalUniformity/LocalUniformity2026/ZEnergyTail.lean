import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZEnergyTail
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZEnergyBox
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZEnergyCuspMeasure
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyFoundation

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyBox
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyCuspMeasure
namespace LocalUniformity.Eisenstein.ZEnergy

open MeasureTheory Filter Set Function
open Hyperbolic ZQuotientSpec ZEnergySpec ZSeriesSpec ZEnergyCuspMeasureSpec
open KubSpec (Group)
open scoped ContDiff ENNReal InnerProductSpace
attribute [local instance] ZEnergySpec.orbitBorel ZEnergySpec.torusBorel

local instance (H : Subgroup Group) : BorelSpace (OrbitSpace H) := ⟨rfl⟩

noncomputable section

open private smoothGradient_norm_sq integralAction_det integralAction_mem_upper isOpen_upper
  pullbackL2 pullbackL2_ae complexLp_norm_sq fiber_memLp from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyFoundation

private theorem derivative_sq_le (D : Coordinates →L[ℝ] ℂ) (v : Coordinates) :
    ‖D v‖ ^ 2 ≤
      (∑ i : Fin 3, (v i) ^ 2) * (∑ i : Fin 3, ‖D (Pi.single i 1)‖ ^ 2) := by
  classical
  have hv : (∑ i : Fin 3, v i • Pi.single i (1 : ℝ)) = v := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply]
  have h : ‖D v‖ ≤ ∑ i : Fin 3, ‖v i‖ * ‖D (Pi.single i 1)‖ := by
    have hD (i : Fin 3) : D (v i • Pi.single i 1) = v i • D (Pi.single i 1) :=
      D.map_smul (v i) (Pi.single i 1)
    calc
      ‖D v‖ = ‖∑ i : Fin 3, D (v i • Pi.single i 1)‖ := by rw [← map_sum, hv]
      _ ≤ ∑ i : Fin 3, ‖D (v i • Pi.single i 1)‖ := norm_sum_le _ _
      _ = _ := by simp_rw [hD, norm_smul]
  calc
    _ ≤ (∑ i : Fin 3, ‖v i‖ * ‖D (Pi.single i 1)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    _ ≤ _ := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin 3 => ‖v i‖)
          (fun i : Fin 3 => ‖D (Pi.single i 1)‖))

private def periodLinear {H : Subgroup Group} {m : Integer} {T : ℝ} {e : End H m T}
    (p : Period e) : (Fin 2 → ℝ) →L[ℝ] Coordinates :=
  ContinuousLinearMap.pi ![Complex.reCLM.comp p.basis.equivFun.symm.toLinearMap.toContinuousLinearMap,
    Complex.imCLM.comp p.basis.equivFun.symm.toLinearMap.toContinuousLinearMap, 0]

private def periodPoint {H : Subgroup Group} {m : Integer} {T : ℝ} {e : End H m T}
    (p : Period e) (y : ℝ) (x : Fin 2 → ℝ) : Coordinates :=
  periodLinear p x + ![0, 0, y]

private theorem periodPoint_height {H : Subgroup Group} {m : Integer} {T : ℝ}
    {e : End H m T} (p : Period e) (y : ℝ) (x : Fin 2 → ℝ) :
    periodPoint p y x 2 = y := by simp [periodPoint, periodLinear]

private theorem periodPoint_horizontal {H : Subgroup Group} {m : Integer} {T : ℝ}
    {e : End H m T} (p : Period e) (y : ℝ) (x : Fin 2 → ℝ) :
    horizontal (periodPoint p y x) = p.basis.equivFun.symm x := by
  apply Complex.ext <;> simp [horizontal, periodPoint, periodLinear]

private def periodEnergyConstant {H : Subgroup Group} {m : Integer} {T : ℝ}
    {e : End H m T} (p : Period e) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 3, (periodLinear p (Pi.single i 1) j) ^ 2

private theorem periodEnergyConstant_nonneg {H : Subgroup Group} {m : Integer} {T : ℝ}
    {e : End H m T} (p : Period e) : 0 ≤ periodEnergyConstant p :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private def periodFunction {H : Subgroup Group} {m : Integer} {T : ℝ}
    {e : End H m T} (p : Period e) (u : OrbitSpace H → ℂ) (y : ℝ) :
    (Fin 2 → ℝ) → ℂ :=
  fun x => liftScalar u (integralAction e.representative (periodPoint p y x))

private theorem periodFunction_eq {H : Subgroup Group} {m : Integer} {T : ℝ}
    {e : End H m T} (p : Period e) (u : OrbitSpace H → ℂ) (hT : 0 ≤ T)
    (y : Ioi T) (x : Fin 2 → ℝ) :
    periodFunction p u y x = u (cuspMap e (y, QuotientAddGroup.mk (p.basis.equivFun.symm x))) := by
  let P : Upper := ⟨periodPoint p y x, by
    change 0 < periodPoint p y x 2
    rw [periodPoint_height]
    exact hT.trans_lt y.property⟩
  let Q : Upper := ⟨integralAction e.representative P.val,
    integralAction_mem_upper _ P⟩
  have hP : P ∈ high T := by
    change T < periodPoint p y x 2
    rw [periodPoint_height]
    exact y.property
  have hcoord :
      cuspMap e (y, QuotientAddGroup.mk (p.basis.equivFun.symm x)) = project H Q := by
    have hz : horizontal P.val = p.basis.equivFun.symm x := periodPoint_horizontal p y x
    have hy : (⟨P.val 2, hP⟩ : Ioi T) = y := Subtype.ext (periodPoint_height p y x)
    change (e.coord (QuotientAddGroup.mk (p.basis.equivFun.symm x), y)).val = _
    simpa only [hz, hy] using e.coord_lift P hP Q rfl
  rw [hcoord]
  change liftScalar u Q.val = u (project H Q)
  unfold liftScalar
  rw [dite_eq_left Q.property]

private theorem periodFunction_smooth_bound {H : Subgroup Group} {m : Integer} {T : ℝ}
    {e : End H m T} (p : Period e) (d : VolumeFrame H) {u : OrbitSpace H → ℂ}
    {g : OrbitSpace H → Gradient} (hu : SmoothTest u)
    (hg : ∀ q : Upper, g (project H q) = smoothGradient d u q)
    (hT : 0 ≤ T) (y : Ioi T) :
    ContDiff ℝ ∞ (periodFunction p u y) ∧ ∀ x,
      (∑ i : Fin 2, ‖BoxSpec.boxPartial (periodFunction p u y) i x‖ ^ 2) ≤
        periodEnergyConstant p * y.val⁻¹ ^ 2 *
          ‖g (cuspMap e (y, QuotientAddGroup.mk (p.basis.equivFun.symm x)))‖ ^ 2 := by
  have hmap (x : Fin 2 → ℝ) :
      HasFDerivAt (periodPoint p y) (periodLinear p) x :=
    (periodLinear p).hasFDerivAt.add_const _
  have hpoint (x : Fin 2 → ℝ) : ContDiffAt ℝ ∞ (periodPoint p y) x :=
    ((periodLinear p).contDiff.add contDiff_const).contDiffAt
  have hpositive : 0 < y.val := hT.trans_lt y.property
  have hp (x : Fin 2 → ℝ) : periodPoint p y x ∈ upper := by
    change 0 < periodPoint p y x 2
    rwa [periodPoint_height]
  let P (x : Fin 2 → ℝ) : Upper := ⟨periodPoint p y x, hp x⟩
  let Q (x : Fin 2 → ℝ) : Upper := ⟨integralAction e.representative (P x).val,
    integralAction_mem_upper _ (P x)⟩
  have hact (x : Fin 2 → ℝ) :
      ContDiffAt ℝ ∞ (integralAction e.representative) (P x).val :=
    ((Hyperbolic.Implementation.metricInvariance _ _ (integralAction_det _)
      (P x).property).1.of_le (by simp))
  have htest (x : Fin 2 → ℝ) : ContDiffAt ℝ ∞ (liftScalar u) (Q x).val :=
    hu.2.contDiffAt (isOpen_upper.mem_nhds (Q x).property)
  refine ⟨contDiff_iff_contDiffAt.mpr (fun x => (htest x).comp x ((hact x).comp x (hpoint x))),
    fun x => ?_⟩
  let A := fderiv ℝ (integralAction e.representative) (P x).val
  let D := fderiv ℝ (liftScalar u) (Q x).val
  have hchain : fderiv ℝ (periodFunction p u y) x = D.comp (A.comp (periodLinear p)) :=
    (((htest x).differentiableAt (by simp)).hasFDerivAt.comp x
      (((hact x).differentiableAt (by simp)).hasFDerivAt.comp x (hmap x))).fderiv
  have hcoord : cuspMap e (y, QuotientAddGroup.mk (p.basis.equivFun.symm x)) =
      project H (Q x) := by
    have hy : (P x).val 2 = y.val := periodPoint_height p y x
    have hh : horizontal (P x).val = p.basis.equivFun.symm x :=
      periodPoint_horizontal p y x
    have hz : (P x) ∈ high T := by
      change T < (P x).val 2
      exact hy ▸ y.property
    have h := e.coord_lift (P x) hz (Q x) rfl
    change (e.coord (QuotientAddGroup.mk (p.basis.equivFun.symm x), y)).val = _
    simpa only [hh, show (⟨(P x).val 2, hz⟩ : Ioi T) = y from Subtype.ext hy] using h
  rw [hcoord, hg, smoothGradient_norm_sq]
  have hgrad : (∑ j : Fin 3, ‖((Q x).val 2 : ℂ) *
      partialDerivative j (liftScalar u) (Q x).val‖ ^ 2) =
      (Q x).val 2 ^ 2 * ∑ j : Fin 3, ‖D (Pi.single j 1)‖ ^ 2 := by
    have hq : 0 < (Q x).val 2 := (Q x).property
    simp only [partialDerivative, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq,
      mul_pow, Finset.mul_sum, D]
  rw [hgrad, periodEnergyConstant, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  let v := periodLinear p (Pi.single i 1)
  have hm := (Hyperbolic.Implementation.metricInvariance _ _ (integralAction_det e.representative)
    (P x).property).2 v v
  have hmetric : (∑ j : Fin 3, (A v j) ^ 2) =
      (∑ j : Fin 3, (v j) ^ 2) * y.val⁻¹ ^ 2 * (Q x).val 2 ^ 2 := by
    change (∑ j : Fin 3, A v j * A v j) / (Q x).val 2 ^ 2 =
      (∑ j : Fin 3, v j * v j) / (P x).val 2 ^ 2 at hm
    simp only [← pow_two, show (P x).val 2 = y.val from periodPoint_height p y x] at hm
    have hq : 0 < (Q x).val 2 := (Q x).property
    rw [inv_pow, ← div_eq_mul_inv]
    exact (div_eq_iff (pow_ne_zero 2 hq.ne')).mp hm
  simp only [BoxSpec.boxPartial, hchain, ContinuousLinearMap.comp_apply]
  calc
    _ ≤ (∑ j : Fin 3, (A v j) ^ 2) * ∑ j : Fin 3, ‖D (Pi.single j 1)‖ ^ 2 :=
      derivative_sq_le D (A v)
    _ = _ := by rw [hmetric]; ring


private theorem unit_box_measure :
    volume.restrict (BoxSpec.box (0 : Fin 2 → ℝ) 1) = volume.restrict unitSquare := by
  change (Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ))).restrict _ =
    (Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ))).restrict _
  change (Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ))).restrict
    (Set.pi univ fun _ => Ioc (0 : ℝ) 1) =
    (Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ))).restrict unitSquare
  rw [Measure.restrict_pi_pi, Measure.restrict_pi_pi]
  simp_rw [restrict_Ico_eq_restrict_Ioc]

private theorem integral_preserving {X Z E : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {ν : Measure Z}
    {k : X → Z} (hk : MeasurePreserving k μ ν) {f : Z → E}
    (hf : AEStronglyMeasurable f ν) :
    (∫ x, f (k x) ∂μ) = ∫ z, f z ∂ν := by
  rw [← hk.map_eq] at hf ⊢
  exact (integral_map hk.measurable.aemeasurable hf).symm

private def TwoDimensionalBoxBound (C : ℝ) : Prop :=
  ∀ {a b : Fin 2 → ℝ} {δ : ℝ}, 0 < δ →
      (∀ i, a i < b i ∧ b i - a i ≤ δ) →
      ∀ {U : Set (Fin 2 → ℝ)}, IsOpen U → Set.Icc a b ⊆ U →
        ∀ {f : (Fin 2 → ℝ) → ℂ}, ContDiffOn ℝ ∞ f U →
          (∫ x in BoxSpec.box a b, ‖f x - BoxSpec.boxMean a b f‖ ^ 2) ≤
            C * δ ^ 2 * ∫ x in BoxSpec.box a b, ∑ i : Fin 2, ‖BoxSpec.boxPartial f i x‖ ^ 2

private theorem period_slice_estimate {H : Subgroup Group} {m : Integer} {T : ℝ}
    {e : End H m T} (p : Period e) (d : VolumeFrame H) {u : OrbitSpace H → ℂ}
    {g : OrbitSpace H → Gradient} (hu : SmoothTest u)
    (hg : ∀ q : Upper, g (project H q) = smoothGradient d u q)
    (hT : 0 ≤ T) (C : ℝ) (hC : 0 ≤ C)
    (hbox : TwoDimensionalBoxBound C)
    (hperiod : MeasurePreserving (fun x => QuotientAddGroup.mk (p.basis.equivFun.symm x))
      (volume.restrict unitSquare) e.horizontalMeasure)
    (y : Ioi T) (Y : ℝ) (hY : 0 < Y) (hy : Y < y.val)
    (hIu : Integrable (fun z => u (cuspMap e (y, z))) e.horizontalMeasure)
    (hIg : Integrable (fun z => ‖g (cuspMap e (y, z))‖ ^ 2) e.horizontalMeasure) :
    (∫ z, ‖u (cuspMap e (y, z)) - horizontalMean e u y‖ ^ 2 ∂e.horizontalMeasure) ≤
      (C * periodEnergyConstant p * Y⁻¹ ^ 2) *
        ∫ z, ‖g (cuspMap e (y, z))‖ ^ 2 ∂e.horizontalMeasure := by
  let f := periodFunction p u y
  let k : (Fin 2 → ℝ) → ℂ ⧸ e.lattice :=
    fun x => QuotientAddGroup.mk (p.basis.equivFun.symm x)
  have hf : ∀ x, f x = u (cuspMap e (y, k x)) := periodFunction_eq p u hT y
  have hM : BoxSpec.boxMean 0 1 f = horizontalMean e u y := by
    unfold BoxSpec.boxMean
    simp only [Pi.one_apply, Pi.zero_apply, sub_zero, Finset.prod_const_one, inv_one, one_smul]
    rw [unit_box_measure]
    simp_rw [hf]
    exact integral_preserving hperiod hIu.aestronglyMeasurable
  have hleft := integral_preserving hperiod
    ((hIu.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.pow 2 :
      AEStronglyMeasurable (fun z => ‖u (cuspMap e (y, z)) - horizontalMean e u y‖ ^ 2)
        e.horizontalMeasure)
  obtain ⟨hfs, hb⟩ := periodFunction_smooth_bound p d hu hg hT y
  have hB := hbox (a := 0) (b := 1) (δ := 1) (by norm_num)
    (fun _ => by norm_num) isOpen_univ (subset_univ _) hfs.contDiffOn
  change (∫ x in BoxSpec.box 0 1, ‖f x - BoxSpec.boxMean 0 1 f‖ ^ 2) ≤ _ at hB
  rw [unit_box_measure, hM] at hB
  simp_rw [hf] at hB
  change (∫ x, ‖u (cuspMap e (y, k x)) - horizontalMean e u y‖ ^ 2
      ∂(volume.restrict unitSquare)) =
      (∫ z, ‖u (cuspMap e (y, z)) - horizontalMean e u y‖ ^ 2 ∂e.horizontalMeasure) at hleft
  rw [← hleft]
  refine hB.trans ?_
  have hR : Integrable (fun x => (periodEnergyConstant p * Y⁻¹ ^ 2) *
      ‖g (cuspMap e (y, k x))‖ ^ 2) (volume.restrict unitSquare) :=
    (hperiod.integrable_comp_of_integrable hIg).const_mul _
  have hle (x) : (∑ i : Fin 2, ‖BoxSpec.boxPartial f i x‖ ^ 2) ≤
      (periodEnergyConstant p * Y⁻¹ ^ 2) * ‖g (cuspMap e (y, k x))‖ ^ 2 := by
    refine (hb x).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    refine mul_le_mul_of_nonneg_left ?_ (periodEnergyConstant_nonneg p)
    exact pow_le_pow_left₀ (inv_nonneg.mpr (hY.trans hy).le) (inv_anti₀ hY hy.le) 2
  have hcont : Continuous fun x => ∑ i : Fin 2, ‖BoxSpec.boxPartial f i x‖ ^ 2 := by
    apply continuous_finsetSum
    intro i _
    exact ((hfs.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2
  have hL : Integrable (fun x => ∑ i : Fin 2, ‖BoxSpec.boxPartial f i x‖ ^ 2)
      (volume.restrict unitSquare) :=
    hR.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact hle x)
  simp only [one_pow, mul_one]
  calc
    _ ≤ C * ∫ x, (periodEnergyConstant p * Y⁻¹ ^ 2) *
        ‖g (cuspMap e (y, k x))‖ ^ 2 ∂(volume.restrict unitSquare) :=
      mul_le_mul_of_nonneg_left (integral_mono hL hR hle) hC
    _ = _ := by
      rw [integral_const_mul, integral_preserving hperiod hIg.aestronglyMeasurable]
      ring


private theorem cuspMap_preimage_high {H : Subgroup Group} {m : Integer} {T Y : ℝ}
    (e : End H m T) (hT : 0 ≤ T) (hTY : T ≤ Y) :
    cuspMap e ⁻¹' cuspRegion H e.representative Y = {y : Ioi T | Y < y.val} ×ˢ univ := by
  ext ⟨y, z⟩
  constructor
  · rintro ⟨p, hp, q, hq, hq'⟩
    let y' : Ioi T := ⟨p.val 2, hTY.trans_lt hp⟩
    have hc : (e.coord (QuotientAddGroup.mk (horizontal p.val), y')).val =
        (e.coord (z, y)).val := (e.coord_lift p y'.property q hq).trans hq'
    have heq := congrArg Prod.snd (e.coord.injective (Subtype.ext hc))
    change y' = y at heq
    exact ⟨show Y < y.val from heq ▸ hp, trivial⟩
  · rintro ⟨hy, _⟩
    obtain ⟨w, rfl⟩ := (QuotientAddGroup.mk'_surjective e.lattice) z
    let p : Upper := ⟨![w.re, w.im, y.val], hT.trans_lt y.property⟩
    let q : Upper := ⟨integralAction e.representative p.val, integralAction_mem_upper _ p⟩
    refine ⟨p, hy, q, rfl, ?_⟩
    exact (e.coord_lift p y.property q rfl).symm.trans (by
      simp [cuspMap, p, horizontal])

private theorem truncated_cusp_measure {H : Subgroup Group} {m : Integer} {T Y : ℝ}
    {e : End H m T} (d : VolumeFrame H) (p : Period e) (hT : 0 ≤ T) (hTY : T ≤ Y)
    (hvol : Measure.map (cuspMap e) (p.covolume • (heightVolume T).prod e.horizontalMeasure) =
      d.measure.restrict (cuspRegion H e.representative T)) :
    MeasurePreserving (cuspMap e)
      ((p.covolume • (heightVolume T).restrict {y | Y < y.val}).prod e.horizontalMeasure)
      (d.measure.restrict (cuspRegion H e.representative Y)) := by
  let : SFinite (heightVolume T) := heightVolume_sFinite T
  let : IsProbabilityMeasure e.horizontalMeasure := ⟨e.probability⟩
  refine ⟨cuspMap_measurable e, ?_⟩
  have hm := (End.isOpen_highRegion e hT hTY).measurableSet
  have hsub : cuspRegion H e.representative Y ⊆ cuspRegion H e.representative T := by
    rintro x ⟨q, hq, r⟩
    exact ⟨q, hTY.trans_lt hq, r⟩
  have h := congrArg (fun μ : Measure (OrbitSpace H) =>
    μ.restrict (cuspRegion H e.representative Y)) hvol
  change (Measure.map _ _).restrict _ = (d.measure.restrict _).restrict _ at h
  rw [Measure.restrict_map (cuspMap_measurable e) hm, cuspMap_preimage_high e hT hTY,
    Measure.restrict_smul, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.restrict_restrict hm, Set.inter_eq_left.mpr hsub] at h
  rw [Measure.prod_smul_left]
  exact h

section Centering

variable {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
  (μ : Measure X) (ν : Measure Z) [SFinite μ] [IsProbabilityMeasure ν]

private def fiberCenter : Lp ℂ 2 (μ.prod ν) →L[ℂ] Lp ℂ 2 (μ.prod ν) :=
  ContinuousLinearMap.id ℂ _ -
    (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ Prod.fst
      (measurePreserving_fst (μ := μ) (ν := ν))).toContinuousLinearMap.comp (fiberAverage μ ν)

private theorem fiberCenter_ae (f : Lp ℂ 2 (μ.prod ν)) (v : X × Z → ℂ)
    (hv : (f : X × Z → ℂ) =ᵐ[μ.prod ν] v) :
    (fiberCenter μ ν f : X × Z → ℂ) =ᵐ[μ.prod ν]
      fun x => v x - ∫ z, v (x.1, z) ∂ν := by
  let mp := measurePreserving_fst (μ := μ) (ν := ν)
  let L := Lp.compMeasurePreserving Prod.fst mp (fiberAverage μ ν f)
  have hm := (fiberAverage_ae μ ν f).trans
    ((Measure.ae_ae_of_ae_prod hv).mono fun _ h => integral_congr_ae h)
  have hL := (Lp.coeFn_compMeasurePreserving (fiberAverage μ ν f) mp).trans
    (mp.quasiMeasurePreserving.ae_eq_comp hm)
  filter_upwards [Lp.coeFn_sub f L, hv, hL] with x h hx hmean
  change (f - L) x = _
  change L x = _ at hmean
  calc
    _ = f x - L x := h
    _ = _ := by rw [hx, hmean]; rfl

end Centering


private theorem gradient_norm_sq {H : Subgroup Group} {d : VolumeFrame H}
    (g : GradientL2 d) : ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂d.measure := by
  apply Complex.ofReal_injective
  calc
    ((‖g‖ ^ 2 : ℝ) : ℂ) = ⟪g, g⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl
    _ = ∫ x, ((‖g x‖ ^ 2 : ℝ) : ℂ) ∂d.measure := by
      rw [L2.inner_def]
      congr 1
      funext x
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl
    _ = _ := integral_complex_ofReal

private theorem smooth_end_centered_bound {H : Subgroup Group} {m : Integer} {T : ℝ}
    {e : End H m T} (p : Period e) (d : VolumeFrame H)
    (τ : Measure (Ioi T)) [SFinite τ] [IsProbabilityMeasure e.horizontalMeasure]
    (Y : ℝ) (hT : 0 ≤ T) (hY : 0 < Y) (hτ : ∀ᵐ y ∂τ, Y < y.val)
    (C : ℝ) (hC : 0 ≤ C) (hbox : TwoDimensionalBoxBound C)
    (hperiod : MeasurePreserving (fun x => QuotientAddGroup.mk (p.basis.equivFun.symm x))
      (volume.restrict unitSquare) e.horizontalMeasure)
    (mp : MeasurePreserving (cuspMap e) (τ.prod e.horizontalMeasure)
      (d.measure.restrict (cuspRegion H e.representative Y)))
    {a : Ambient d} (ha : SmoothGraph d a) :
    ‖fiberCenter τ e.horizontalMeasure
        (pullbackL2 mp.measurable (mp.map_eq.le.trans Measure.restrict_le_self) a.fst)‖ ^ 2 ≤
      (C * periodEnergyConstant p * Y⁻¹ ^ 2) * ‖a‖ ^ 2 := by
  obtain ⟨u, g, hu, hg, hus, hgs, rfl⟩ := ha
  let ν := e.horizontalMeasure
  let F := fiberCenter τ ν (pullbackL2 mp.measurable
    (mp.map_eq.le.trans Measure.restrict_le_self) (hu.toLp u))
  let U : Ioi T × (ℂ ⧸ e.lattice) → ℂ := fun x => u (cuspMap e x)
  let G : Ioi T × (ℂ ⧸ e.lattice) → ℝ := fun x => ‖g (cuspMap e x)‖ ^ 2
  let B : Ioi T × (ℂ ⧸ e.lattice) → ℝ :=
    fun x => ‖U x - horizontalMean e u x.1‖ ^ 2
  have huEq := mp.quasiMeasurePreserving.ae_eq_comp (ae_restrict_of_ae hu.coeFn_toLp)
  have hF := fiberCenter_ae τ ν _ U
    ((pullbackL2_ae mp.measurable (mp.map_eq.le.trans Measure.restrict_le_self)
      (hu.toLp u)).trans huEq)
  have hFB : (fun x => ‖F x‖ ^ 2) =ᵐ[τ.prod ν] B :=
    hF.mono fun _ hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx
  have hB : Integrable B (τ.prod ν) := (Lp.memLp F).norm.integrable_sq.congr hFB
  have hU : MemLp U 2 (τ.prod ν) :=
    (hu.mono_measure Measure.restrict_le_self).comp_measurePreserving mp
  have hG : Integrable G (τ.prod ν) :=
    ((hg.mono_measure Measure.restrict_le_self).comp_measurePreserving mp).norm.integrable_sq
  have hgrad : (∫ x, G x ∂(τ.prod ν)) ≤ ‖(hg.toLp g)‖ ^ 2 := by
    rw [show (∫ x, G x ∂(τ.prod ν)) =
        ∫ x in cuspRegion H e.representative Y, ‖g x‖ ^ 2 ∂d.measure from
      integral_preserving mp (hg.norm.integrable_sq.mono_measure
        Measure.restrict_le_self).aestronglyMeasurable]
    rw [gradient_norm_sq (d := d)]
    refine (setIntegral_le_integral hg.norm.integrable_sq (ae_of_all _ fun x => sq_nonneg _)).trans ?_
    exact le_of_eq (integral_congr_ae (hg.coeFn_toLp.mono fun x hx =>
      congrArg (fun z : Gradient => ‖z‖ ^ 2) hx.symm))
  change ‖F‖ ^ 2 ≤ _
  rw [complexLp_norm_sq, integral_congr_ae hFB, MeasureTheory.integral_prod B hB]
  calc
    _ ≤ ∫ y, (C * periodEnergyConstant p * Y⁻¹ ^ 2) * (∫ z, G (y, z) ∂ν) ∂τ := by
      refine integral_mono_ae hB.integral_prod_left (hG.integral_prod_left.const_mul _) ?_
      filter_upwards [hτ, fiber_memLp τ ν hU, hG.prod_right_ae] with y hy hIy hGy
      exact period_slice_estimate p d hus hgs hT C hC hbox hperiod y Y hY hy
        (hIy.integrable (by norm_num)) hGy
    _ = (C * periodEnergyConstant p * Y⁻¹ ^ 2) * (∫ x, G x ∂(τ.prod ν)) := by
      rw [integral_const_mul, MeasureTheory.integral_prod G hG]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (hgrad.trans ?_) (by
        exact mul_nonneg (mul_nonneg hC (periodEnergyConstant_nonneg p)) (sq_nonneg _))
      let b : Ambient d := WithLp.toLp 2 (hu.toLp u, hg.toLp g)
      have hn : ‖b.snd‖ ≤ ‖b‖ := WithLp.norm_snd_le (ScalarL2 d) b
      exact pow_le_pow_left₀ (norm_nonneg _) hn 2


private theorem single_end_estimate {H : Subgroup Group} {m : Integer} {T : ℝ}
    {e : End H m T} (p : Period e) (d : VolumeFrame H)
    (hT : 2 ≤ T) (hnull : heightNullStatement)
    (C : ℝ) (hC : 0 ≤ C) (hbox : TwoDimensionalBoxBound C)
    (hperiod : MeasurePreserving (fun x => QuotientAddGroup.mk (p.basis.equivFun.symm x))
      (volume.restrict unitSquare) e.horizontalMeasure)
    (hvol : Measure.map (cuspMap e) (p.covolume • (heightVolume T).prod e.horizontalMeasure) =
      d.measure.restrict (cuspRegion H e.representative T))
    (Y : ℝ) (hY : 2 * T < Y) (a : EnergySpace d)
    (hz : ∀ᵐ y ∂(Measure.comap Subtype.val (volume.restrict (Ioi (2 * T)))),
      horizontalMean e (fun x => scalarMap d a x) y = 0) :
    (∫ x in cuspRegion H e.representative Y, ‖scalarMap d a x‖ ^ 2 ∂d.measure) ≤
      (C * periodEnergyConstant p * Y⁻¹ ^ 2) * ‖a‖ ^ 2 := by
  let τ := p.covolume • (heightVolume T).restrict {y | Y < y.val}
  let ν := e.horizontalMeasure
  let : SFinite (heightVolume T) := heightVolume_sFinite T
  let : SFinite τ := by dsimp [τ]; infer_instance
  let : IsProbabilityMeasure ν := ⟨e.probability⟩
  have ht : 0 ≤ T := by linarith
  have hy : 0 < Y := by linarith
  have mp : MeasurePreserving (cuspMap e) (τ.prod ν)
      (d.measure.restrict (cuspRegion H e.representative Y)) :=
    truncated_cusp_measure d p ht (by linarith) hvol
  let P := pullbackL2 mp.measurable (mp.map_eq.le.trans Measure.restrict_le_self)
  let F : Ambient d →L[ℂ] Lp ℂ 2 (τ.prod ν) :=
    (fiberCenter τ ν).comp (P.comp (WithLp.fstL 2 ℂ _ _))
  have hτ : ∀ᵐ y ∂τ, Y < y.val := by
    apply Measure.ae_smul_measure (c := p.covolume)
    exact ae_restrict_mem (measurableSet_lt measurable_const measurable_subtype_coe)
  have hclosed : IsClosed {b : Ambient d |
      ‖F b‖ ^ 2 ≤ (C * periodEnergyConstant p * Y⁻¹ ^ 2) * ‖b‖ ^ 2} :=
    isClosed_le (F.continuous.norm.pow 2) ((continuous_norm.pow 2).const_mul _)
  have ha : a.val ∈ closure {b | SmoothGraph d b} := by
    rw [← energySubmodule_eq_closure]
    exact a.property
  have hbound : ‖F a.val‖ ^ 2 ≤ (C * periodEnergyConstant p * Y⁻¹ ^ 2) * ‖a‖ ^ 2 :=
    closure_minimal (fun _ hb =>
      smooth_end_centered_bound p d τ Y ht hy hτ C hC hbox hperiod mp hb)
      hclosed ha
  have hzτ : ∀ᵐ y ∂τ, horizontalMean e (fun x => scalarMap d a x) y = 0 := by
    rw [← hnull T hT] at hz
    exact Measure.ae_smul_measure (ae_restrict_of_ae_restrict_of_subset
      (fun _ h => hY.trans h) hz) p.covolume
  have hF : (F a.val : Ioi T × (ℂ ⧸ e.lattice) → ℂ) =ᵐ[τ.prod ν]
      fun x => scalarMap d a (cuspMap e x) := by
    have hp := pullbackL2_ae mp.measurable (mp.map_eq.le.trans Measure.restrict_le_self) (scalarMap d a)
    have hf := fiberCenter_ae τ ν _ _ hp
    refine hf.trans ?_
    filter_upwards [(measurePreserving_fst (μ := τ) (ν := ν)).quasiMeasurePreserving.ae hzτ]
      with x hx
    change scalarMap d a (cuspMap e x) - horizontalMean e (fun y => scalarMap d a y) x.1 = _
    change horizontalMean e (fun y => scalarMap d a y) x.1 = 0 at hx
    rw [hx, sub_zero]
  have hmass : ‖F a.val‖ ^ 2 =
      ∫ x in cuspRegion H e.representative Y, ‖scalarMap d a x‖ ^ 2 ∂d.measure := by
    rw [complexLp_norm_sq]
    refine (integral_congr_ae (hF.mono fun _ hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx)).trans ?_
    exact integral_preserving mp (((Lp.memLp (scalarMap d a)).norm.integrable_sq).mono_measure
      Measure.restrict_le_self).aestronglyMeasurable
  exact hmass ▸ hbound

/-- Conditional squared tail estimate, uniform in the truncation height. -/
theorem tail_estimate_conditional
    (hbox : BoxSpec.boxPoincareStatement)
    (hvol : cuspVolumeStatement)
    (hnull : heightNullStatement)
    (hperiod : periodStatement) :
    ZEnergyTailSpec.tailStatement := by
  classical
  intro H m geom T hT d e
  obtain ⟨C, hC, hbox₂⟩ := hbox 2
  have hbox' : TwoDimensionalBoxBound C := hbox₂
  choose p _ _ _ _ hfirst hsecond using fun i : Fin e.count => hperiod (e.endAt i)
  let B (i : Fin e.count) := C * periodEnergyConstant (p i)
  refine ⟨∑ i, B i, Finset.sum_nonneg (fun i _ => mul_nonneg hC
    (periodEnergyConstant_nonneg (p i))), ?_⟩
  intro Y hY a ha
  let R (i : Fin e.count) := cuspRegion H (e.endAt i).representative Y
  have hTY : T ≤ Y := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hsub (i : Fin e.count) : R i ⊆ cuspRegion H (e.endAt i).representative T := by
    rintro x ⟨q, hq, r⟩
    exact ⟨q, hTY.trans_lt hq, r⟩
  have hR : Pairwise (Disjoint on R) := by
    intro i j hij
    exact (e.disjoint hij).mono (hsub i) (hsub j)
  have hI := (Lp.memLp (scalarMap d a)).norm.integrable_sq
  change (∫ x in ⋃ i, R i, ‖scalarMap d a x‖ ^ 2 ∂d.measure) ≤ _
  rw [integral_iUnion_fintype (fun i => (End.isOpen_highRegion (e.endAt i) hT0 hTY).measurableSet)
    hR (fun _ => hI.integrableOn)]
  simp only [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  exact single_end_estimate (p i) d hT hnull C hC hbox' ((hsecond i).comp (hfirst i))
    (hvol (e.endAt i) d (p i) geom hT) Y hY a (ha i)

/-- Squared (L^2) cusp mass bound for the zero-horizontal-mean energy space. -/
theorem tail_estimate : ZEnergyTailSpec.tailStatement :=
  tail_estimate_conditional box_poincare cusp_volume height_null horizontal_period

end
end LocalUniformity.Eisenstein.ZEnergy
