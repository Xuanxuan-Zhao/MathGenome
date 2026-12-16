import MathGenome.Internal.ShiftLimits.ShiftLimits.Prediction.PastBit
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Prediction.Erasure
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Batteries.Tactic.OpenPrivate

open MeasureTheory ProbabilityTheory Filter
open scoped ComplexConjugate

namespace ShiftLimits

noncomputable section

set_option linter.style.haveILetI false

open ErasureSpec (Realization)
open PastBitSpec (backgroundField)
open MomentsSpec (fourierMoment)

abbrev observedSites := ErasureSpec.observedSites
abbrev erasureLaw := ErasureSpec.erasureLaw
abbrev phaseMean := ErasureSpec.phaseMean

private theorem measurable_site (i : ℤ) : Measurable (fun p : Realization => multiplyPaths p i) :=
  (measurable_pi_apply i).comp measurable_multiplyPaths

private theorem bitPast_le_past {D : Set Circle} (hD : MeasurableSet D) (i : ℤ) :
    pastField (arcBits D ∘ multiplyPaths) i ≤ pastField multiplyPaths i := by
  classical
  let f (z : {j : ℤ // j < i} → Circle) (j : {j : ℤ // j < i}) : Bool :=
    decide (z j ∈ D)
  have hf : Measurable f := measurable_pi_iff.mpr fun j => by
    apply measurable_to_bool
    convert (measurable_pi_apply (X := fun _ : {j : ℤ // j < i} => Circle) j) hD using 1
    ext z
    change (decide (z j ∈ D) = true) ↔ z j ∈ D
    exact decide_eq_true_iff
  exact MeasurableSpace.comap_le_comap_of_eq_comp f hf rfl

private theorem observedSites_bounds (past : Bool) (i : ℤ) :
    pastField multiplyPaths i ≤ observationField (observedSites past i) multiplyPaths ∧
      observationField (observedSites past i) multiplyPaths ≤ otherField multiplyPaths i := by
  cases past
  · exact ⟨pastField_le_otherField multiplyPaths i, le_rfl⟩
  · exact ⟨le_rfl, pastField_le_otherField multiplyPaths i⟩

private theorem arcProbability_condExp {X Y : ProcessLaw Circle} {ν : ProbabilityMeasure Circle}
    (h : IsNoiseRepresentation X Y ν) {D : Set Circle} (hD : MeasurableSet D) (i : ℤ)
    (past : Bool) :
    let μ := (productRealization Y ν).toMeasure
    μ⟦(fun p : Realization => multiplyPaths p i) ⁻¹' D | observationField (observedSites past i) multiplyPaths⟧
      =ᵐ[μ] arcSuccessProbability ν D i := by
  let μ := (productRealization Y ν).toMeasure
  let E := (fun p : Realization => multiplyPaths p i) ⁻¹' D
  let u := E.indicator (1 : Realization → ℝ)
  let G := observationField (observedSites past i) multiplyPaths
  let H := backgroundField ⊔ otherField multiplyPaths i
  letI : MeasurableSpace Realization := Prod.instMeasurableSpace
  have hg := observedSites_bounds past i
  have hH : H ≤ Prod.instMeasurableSpace :=
    sup_le measurable_fst.comap_le (measurable_observedPath measurable_multiplyPaths).comap_le
  have hGH : G ≤ H := hg.2.trans le_sup_right
  obtain ⟨b, hbm, hbe⟩ := arcProbabilityPastMeasurable h hD i
  have hbG : Measurable[G] b := hbm.mono ((bitPast_le_past hD i).trans hg.1) le_rfl
  have hbint : Integrable b μ := by
    apply Integrable.of_bound ((hbG.mono (hGH.trans hH) le_rfl).aestronglyMeasurable) 1
    filter_upwards [hbe] with p he
    rw [← he]
    change ‖((rotateLaw (p.1 i) ν : Measure Circle) D).toReal‖ ≤ 1
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact measureReal_le_one
  have hcond : μ[u | H] =ᵐ[μ] b :=
    (arcBitCondExpGivenBackgroundAndOthers Y ν hD i).trans hbe
  exact (condExp_condExp_of_le hGH hH).symm.trans
    ((condExp_congr_ae hcond).trans ((EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable (hGH.trans hH) hbG.stronglyMeasurable hbint)).trans hbe.symm))

theorem erasureLawMeasurable : ErasureSpec.erasureLawMeasurableStatement := by
  intro Y ν past i
  refine (Kernel.measurable (siteConditionalLaw (productRealization Y ν).toMeasure
    (observedSites past i) multiplyPaths i)).comp ?_
  exact measurable_iff_comap_le.mpr le_rfl

private theorem erasureLaw_apply_ae {X Y : ProcessLaw Circle} {ν : ProbabilityMeasure Circle}
    (h : IsNoiseRepresentation X Y ν) {D : Set Circle} (hD : MeasurableSet D)
    (past : Bool) (i : ℤ) :
    ∀ᵐ p ∂(productRealization Y ν).toMeasure,
      erasureLaw Y ν past i p D = (rotateLaw (p.1 i) ν : Measure Circle) D := by
  have he := (condDistrib_ae_eq_condExp
    (μ := (productRealization Y ν).toMeasure)
    (measurable_observedPath (I := observedSites past i) measurable_multiplyPaths)
    (measurable_site i) hD).trans (arcProbability_condExp h hD i past)
  filter_upwards [he] with p hp
  haveI : IsProbabilityMeasure (erasureLaw Y ν past i p) := by
    dsimp [erasureLaw, ErasureSpec.erasureLaw, StructureSpec.siteConditionalLaw]
    infer_instance
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hp

/-- Initial half-open arcs based at the cut for the principal argument, with rational
upper endpoints. The principal argument is injective and has a measurable left inverse. -/
private def circleArg (z : Circle) : ℝ := Complex.arg (z : ℂ)

private theorem measurable_circleArg : Measurable circleArg :=
  Complex.measurable_arg.comp (continuous_subtype_val : Continuous (fun z : Circle => (z : ℂ))).measurable

private theorem circleMeasure_ext_arcs {μ ρ : Measure Circle}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (h : ∀ q : ℚ, μ (circleArg ⁻¹' Set.Iic (q : ℝ)) = ρ (circleArg ⁻¹' Set.Iic (q : ℝ))) :
    μ = ρ := by
  have hm : μ.map circleArg = ρ.map circleArg := by
    apply ext_of_generate_finite _ ((BorelSpace.measurable_eq (α := ℝ)).trans Real.borel_eq_generateFrom_Iic_rat)
      Real.isPiSystem_Iic_rat
    · intro s hs
      obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hs
      have hqs : s = Set.Iic (q : ℝ) := hq
      subst s
      simpa only [Measure.map_apply measurable_circleArg measurableSet_Iic] using h q
    · simp
  have hexp := congrArg (Measure.map Circle.exp) hm
  have hid : Circle.exp ∘ circleArg = id := funext Circle.exp_arg
  simpa only [Measure.map_map Circle.exp.continuous.measurable measurable_circleArg, hid,
    Measure.map_id] using hexp

theorem erasureLaw_ae : ErasureSpec.erasureLawStatement := by
  intro X Y ν h
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun past => ?_
  have he := ae_all_iff.mpr (fun q : ℚ =>
    erasureLaw_apply_ae h (measurable_circleArg measurableSet_Iic : MeasurableSet
      (circleArg ⁻¹' Set.Iic (q : ℝ))) past i)
  filter_upwards [he] with p hp
  haveI : IsProbabilityMeasure (erasureLaw Y ν past i p) := by
    dsimp [erasureLaw, ErasureSpec.erasureLaw, StructureSpec.siteConditionalLaw]
    infer_instance
  exact circleMeasure_ext_arcs hp


theorem erasureLawOnRealization : ErasureSpec.erasureLawOnRealizationStatement := by
  intro Ω _ P X Y ν r h hr
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun past => ?_
  let I := observedSites past i
  let O := observedPath I multiplyPaths
  let L (p : Realization) := multiplyPaths p i
  have hO : Measurable O := measurable_observedPath measurable_multiplyPaths
  have hL : Measurable L := measurable_site i
  have hk : condDistrib L O (productRealization Y ν).toMeasure
      =ᵐ[P.toMeasure.map (O ∘ r)] condDistrib (L ∘ r) (O ∘ r) P.toMeasure := by
    simpa only [hr.map_eq] using condDistrib_map (ν := P.toMeasure) (X := O) (Y := L)
      hO.aemeasurable hL.aemeasurable hr.measurable.aemeasurable
  filter_upwards [ae_of_ae_map (hO.comp hr.measurable).aemeasurable hk,
    hr.quasiMeasurePreserving.ae (erasureLaw_ae h)] with ω hω hrot
  exact hω.symm.trans (hrot i past)

private theorem continuous_circleCoe : Continuous (fun z : Circle => (z : ℂ)) :=
  continuous_subtype_val

private theorem continuous_circleCharacter (a : ℤ) :
    Continuous (fun z : Circle => (z : ℂ) ^ a) :=
  continuous_circleCoe.zpow₀ a fun z => Or.inl (by exact Circle.coe_ne_zero z)

private theorem integral_rotatedCharacter (ν : ProbabilityMeasure Circle) (v : Circle) (a : ℤ) :
    (∫ z : Circle, (z : ℂ) ^ a ∂(rotateLaw v ν : Measure Circle)) =
      (v : ℂ) ^ a * fourierMoment ν a := by
  change (∫ z : Circle, (z : ℂ) ^ a ∂(ν : Measure Circle).map (fun z => v * z)) = _
  have hv : Measurable (fun z : Circle => v * z) := measurable_const.mul measurable_id
  rw [integral_map hv.aemeasurable
    (continuous_circleCharacter a).stronglyMeasurable.aestronglyMeasurable]
  simp only [Circle.coe_mul, mul_zpow, integral_const_mul, fourierMoment]

theorem erasureMoments : ErasureSpec.erasureMomentsStatement := by
  intro X Y ν h
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun past => ae_all_iff.mpr fun a => ?_
  let μ := (productRealization Y ν).toMeasure
  have hint : Integrable (fun p : Realization => (multiplyPaths p i : ℂ) ^ a) μ :=
    Integrable.of_bound (((continuous_circleCharacter a).measurable.comp
      (measurable_site i)).aestronglyMeasurable) 1 (ae_of_all _ fun p => by simp [norm_zpow])
  have he := siteConditionalExpectation_ae_eq_integral μ (observedSites past i) i
    measurable_multiplyPaths (continuous_circleCharacter a).stronglyMeasurable hint
  filter_upwards [he, erasureLaw_ae h] with p hp hk
  refine hp.trans ?_
  change (∫ z : Circle, (z : ℂ) ^ a ∂ErasureSpec.erasureLaw Y ν past i p) = _
  rw [hk i past]
  exact integral_rotatedCharacter ν (p.1 i) a

theorem erasureMeanNorm : ErasureSpec.erasureMeanNormStatement := by
  intro X Y ν h
  filter_upwards [erasureMoments h] with p hp
  intro i past
  have he : phaseMean Y ν past i p = (p.1 i : ℂ) * fourierMoment ν 1 := by
    simpa [phaseMean, ErasureSpec.phaseMean] using hp i past 1
  simp [he]

private theorem rotateLaw_rotateLaw (v w : Circle) (ν : ProbabilityMeasure Circle) :
    rotateLaw v (rotateLaw w ν) = rotateLaw (v * w) ν := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((ν : Measure Circle).map (fun z => w * z)).map (fun z => v * z) = _
  have hv : Measurable (fun z : Circle => v * z) := measurable_const.mul measurable_id
  have hw : Measurable (fun z : Circle => w * z) := measurable_const.mul measurable_id
  rw [Measure.map_map hv hw]
  simp only [Function.comp_def, mul_assoc, ProcessSpec.rotateLaw, ProbabilityMeasure.toMeasure_map]

private theorem rotateLaw_one (ν : ProbabilityMeasure Circle) : rotateLaw 1 ν = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  change (ν : Measure Circle).map (fun z => 1 * z) = _
  simp

theorem erasureReadPhase : ErasureSpec.erasureReadPhaseStatement := by
  intro X Y ν h
  filter_upwards [erasureLaw_ae h] with p hp
  intro i past v
  rw [hp i past]
  constructor
  · intro he
    have he' := congrArg (rotateLaw (p.1 i)⁻¹) (ProbabilityMeasure.toMeasure_injective he)
    simpa only [rotateLaw_rotateLaw, inv_mul_cancel, rotateLaw_one] using he'.symm
  · intro he
    have he' := congrArg (rotateLaw (p.1 i)) he
    have hv : p.1 i * ((p.1 i)⁻¹ * v) = v := by group
    rw [rotateLaw_rotateLaw, hv] at he'
    exact congrArg (fun m : ProbabilityMeasure Circle => m.toMeasure) he'.symm

open private measurable_rotationProbability from MathGenome.Internal.ShiftLimits.ShiftLimits.Prediction.PastBit in
private theorem canonicalLaw_exists_rotation {X Y : ProcessLaw Circle}
    {ν : ProbabilityMeasure Circle} (h : IsNoiseRepresentation X Y ν) :
    let O := observedPath (observedSites true 0) (id : Path Circle → Path Circle)
    ∀ᵐ x ∂(X : Measure (Path Circle)).map O, ∃ v : Circle,
      siteConditionalLaw (X : Measure (Path Circle)) (observedSites true 0) id 0 x =
        (rotateLaw v ν : Measure Circle) := by
  let I := observedSites true 0
  let μ := (productRealization Y ν).toMeasure
  let O := observedPath I (id : Path Circle → Path Circle)
  let B (p : Realization) := p.1 0
  let L (x : Path Circle) := x 0
  let R := observedPath I multiplyPaths
  let K := siteConditionalLaw X.toMeasure I id 0
  have hm : μ.map multiplyPaths = X.toMeasure := congrArg (fun m : ProcessLaw Circle =>
    m.toMeasure) h.2.2.symm
  have hO : Measurable O := measurable_observedPath measurable_id
  have hR : Measurable R := measurable_observedPath measurable_multiplyPaths
  have hB : Measurable B := (measurable_pi_apply 0).comp measurable_fst
  have hL : Measurable L := measurable_pi_apply 0
  have hmap : μ.map R = X.toMeasure.map O :=
    (Measure.map_map hO measurable_multiplyPaths).symm.trans (congrArg (Measure.map O) hm)
  have hK : K =ᵐ[μ.map R] siteConditionalLaw μ I multiplyPaths 0 := by
    obtain ⟨_, _, rfl⟩ := h
    exact condDistrib_map (ν := μ) (X := O) (Y := L) (f := multiplyPaths)
      hO.aemeasurable hL.aemeasurable measurable_multiplyPaths.aemeasurable
  let arc (q : ℚ) := circleArg ⁻¹' Set.Iic (q : ℝ)
  let good (r : (I → Circle) × Circle) : Prop :=
    ∀ q : ℚ, (K r.1 (arc q)).toReal = ((rotateLaw r.2 ν : Measure Circle) (arc q)).toReal
  have hgood : MeasurableSet {r | good r} := by
    have he : {r | good r} = ⋂ q : ℚ, {r : (I → Circle) × Circle |
        (K r.1 (arc q)).toReal = ((rotateLaw r.2 ν : Measure Circle) (arc q)).toReal} := by
      ext r
      simp [good]
    rw [he]
    refine MeasurableSet.iInter fun q => ?_
    have ha : MeasurableSet (arc q) := measurable_circleArg measurableSet_Iic
    exact measurableSet_eq_fun ((K.measurable_coe ha).ennreal_toReal.comp measurable_fst)
      ((measurable_rotationProbability ν ha).comp measurable_snd)
  have hae : ∀ᵐ p ∂μ, good (R p, B p) := by
    filter_upwards [ae_of_ae_map hR.aemeasurable hK, erasureLaw_ae h] with p hp he
    intro q
    exact congrArg (fun m : Measure Circle => (m (arc q)).toReal) (hp.trans (he 0 true))
  have hpair : Measurable (fun p => (R p, B p)) := hR.prodMk hB
  have hpush := (ae_map_iff hpair.aemeasurable hgood).mpr hae
  rw [← compProd_map_condDistrib hR.aemeasurable hB.aemeasurable] at hpush
  have hfiber := Measure.ae_ae_of_ae_compProd hpush
  change ∀ᵐ x ∂X.toMeasure.map O, ∃ v, K x = (rotateLaw v ν : Measure Circle)
  rw [← hmap]
  filter_upwards [hfiber] with x hx
  obtain ⟨v, hv⟩ := hx.exists
  haveI : IsProbabilityMeasure (K x) := by
    dsimp [K, siteConditionalLaw, StructureSpec.siteConditionalLaw]
    infer_instance
  refine ⟨v, circleMeasure_ext_arcs fun q => ?_⟩
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (hv q)

theorem noiseRotationOrbit : ErasureSpec.noiseRotationOrbitStatement := by
  intro X Y Z ν ρ hY hZ
  obtain ⟨x, ⟨v, hv⟩, ⟨w, hw⟩⟩ :=
    ((canonicalLaw_exists_rotation hY).and (canonicalLaw_exists_rotation hZ)).exists
  have he := ProbabilityMeasure.toMeasure_injective (hv.symm.trans hw)
  have hν : rotateLaw (v⁻¹ * w) ρ = ν := by
    have ht := congrArg (rotateLaw v⁻¹) he
    simpa only [rotateLaw_rotateLaw, inv_mul_cancel, rotateLaw_one] using ht.symm
  have hρ : rotateLaw (w⁻¹ * v) ν = ρ := by
    have ht := congrArg (rotateLaw w⁻¹) he
    simpa only [rotateLaw_rotateLaw, inv_mul_cancel, rotateLaw_one] using ht
  apply Set.Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    exact ⟨u * (v⁻¹ * w), by exact (rotateLaw_rotateLaw u _ _).symm.trans (congrArg (rotateLaw u) hν)⟩
  · rintro _ ⟨u, rfl⟩
    exact ⟨u * (w⁻¹ * v), by exact (rotateLaw_rotateLaw u _ _).symm.trans (congrArg (rotateLaw u) hρ)⟩

private theorem integral_centeredSq (ν : ProbabilityMeasure Circle) :
    (∫ z : Circle, ‖(z : ℂ) - fourierMoment ν 1‖ ^ 2 ∂(ν : Measure Circle)) =
      1 - ‖fourierMoment ν 1‖ ^ 2 := by
  let c := fourierMoment ν 1
  let f (z : Circle) : ℂ := (z : ℂ) * conj c
  have hi : Integrable (fun z : Circle => (z : ℂ)) ν.toMeasure :=
    Integrable.of_bound continuous_circleCoe.measurable.aestronglyMeasurable 1
      (ae_of_all _ fun z => by simp)
  have hf : Integrable f ν.toMeasure := hi.mul_const _
  have hfint : (∫ z, f z ∂ν.toMeasure) = c * conj c := by
    dsimp only [f]
    rw [integral_mul_const]
    congr 1
    simp [c, fourierMoment]
  have hre : (∫ z, (f z).re ∂ν.toMeasure) = ‖c‖ ^ 2 := by
    rw [show (∫ z, (f z).re ∂ν.toMeasure) = (∫ z, f z ∂ν.toMeasure).re from
      Complex.reCLM.integral_comp_comm hf, hfint, Complex.mul_conj']
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  change (∫ z : Circle, ‖(z : ℂ) - c‖ ^ 2 ∂ν.toMeasure) = 1 - ‖c‖ ^ 2
  simp_rw [Complex.sq_norm, Complex.normSq_sub, Circle.normSq_coe]
  change (∫ z, 1 + Complex.normSq c - 2 * (f z).re ∂ν.toMeasure) = _
  have hr : Integrable (fun z => (f z).re) ν.toMeasure := Complex.reCLM.integrable_comp hf
  rw [integral_sub (integrable_const _) (hr.const_mul 2), integral_const_mul, hre]
  simp only [integral_const, probReal_univ, one_smul, Complex.normSq_eq_norm_sq]
  ring

private theorem integral_rotatedCenteredSq (ν : ProbabilityMeasure Circle) (v : Circle) :
    (∫ z : Circle, ‖(z : ℂ) - (v : ℂ) * fourierMoment ν 1‖ ^ 2
      ∂(rotateLaw v ν : Measure Circle)) = 1 - ‖fourierMoment ν 1‖ ^ 2 := by
  have hv : Measurable (fun z : Circle => v * z) := measurable_const.mul measurable_id
  have hf : Continuous (fun z : Circle => ‖(z : ℂ) - (v : ℂ) * fourierMoment ν 1‖ ^ 2) :=
    (continuous_circleCoe.sub continuous_const).norm.pow 2
  change (∫ z : Circle, ‖(z : ℂ) - (v : ℂ) * fourierMoment ν 1‖ ^ 2
    ∂ν.toMeasure.map (fun z => v * z)) = _
  rw [integral_map hv.aemeasurable hf.stronglyMeasurable.aestronglyMeasurable]
  simpa only [Circle.coe_mul, ← mul_sub, Complex.norm_mul, Circle.norm_coe, one_mul] using
    integral_centeredSq ν

private theorem erasureSquaredError_at {X Y : ProcessLaw Circle} {ν : ProbabilityMeasure Circle}
    (h : IsNoiseRepresentation X Y ν) (i : ℤ) :
    let μ := (productRealization Y ν).toMeasure
    MeasureTheory.condExp (otherField multiplyPaths i) μ
      (fun p => ‖(multiplyPaths p i : ℂ) - phaseMean Y ν false i p‖ ^ 2)
        =ᵐ[μ] fun _ => 1 - ‖fourierMoment ν 1‖ ^ 2 := by
  let μ := (productRealization Y ν).toMeasure
  let I := observedSites false i
  let O := observedPath I multiplyPaths
  let L (p : Realization) := multiplyPaths p i
  let K := siteConditionalLaw μ I multiplyPaths i
  let m (x : I → Circle) : ℂ := ∫ z : Circle, (z : ℂ) ∂K x
  let f (r : (I → Circle) × Circle) := ‖(r.2 : ℂ) - m r.1‖ ^ 2
  have hO : Measurable O := measurable_observedPath measurable_multiplyPaths
  have hL : Measurable L := measurable_site i
  have hm : StronglyMeasurable m := continuous_circleCoe.stronglyMeasurable.integral_kernel (κ := K)
  have hf : StronglyMeasurable f :=
    ((continuous_circleCoe.stronglyMeasurable.comp_measurable measurable_snd).sub
      (hm.comp_measurable measurable_fst)).norm.pow 2
  have hmBound (x : I → Circle) : ‖m x‖ ≤ 1 := by
    haveI : IsProbabilityMeasure (K x) := by
      dsimp [K, siteConditionalLaw, StructureSpec.siteConditionalLaw]
      infer_instance
    exact (norm_integral_le_integral_norm _).trans_eq (by simp)
  have hfi : Integrable (fun p => f (O p, L p)) μ := by
    refine Integrable.of_bound (hf.comp_measurable (hO.prodMk hL)).aestronglyMeasurable 4
      (ae_of_all _ fun p => ?_)
    have hnorm : ‖(L p : ℂ) - m (O p)‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [Circle.norm_coe]; linarith [hmBound (O p)])
    change |‖(L p : ℂ) - m (O p)‖ ^ 2| ≤ 4
    rw [abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = 4 := by norm_num
  have hLi : Integrable (fun p => (L p : ℂ)) μ :=
    Integrable.of_bound (continuous_circleCoe.measurable.comp hL).aestronglyMeasurable 1
      (ae_of_all _ fun p => by simp)
  have hmean : phaseMean Y ν false i =ᵐ[μ] fun p => m (O p) :=
    siteConditionalExpectation_ae_eq_integral μ I i measurable_multiplyPaths
      continuous_circleCoe.stronglyMeasurable hLi
  have herror : (fun p => ‖(L p : ℂ) - phaseMean Y ν false i p‖ ^ 2) =ᵐ[μ]
      (fun p => f (O p, L p)) := hmean.mono fun p hp => by simp only [f, hp]
  refine (condExp_congr_ae herror).trans
    ((condExp_prod_ae_eq_integral_condDistrib hO hL.aemeasurable hf hfi).trans ?_)
  filter_upwards [erasureLaw_ae h, erasureMoments h, hmean] with p hp hmoment hmeanp
  have hmval : m (O p) = (p.1 i : ℂ) * fourierMoment ν 1 :=
    hmeanp.symm.trans (by simpa [phaseMean, ErasureSpec.phaseMean] using hmoment i false 1)
  change (∫ z, ‖(z : ℂ) - m (O p)‖ ^ 2 ∂ErasureSpec.erasureLaw Y ν false i p) = _
  rw [hmval, hp i false]
  exact integral_rotatedCenteredSq ν (p.1 i)

theorem erasureSquaredError : ErasureSpec.erasureSquaredErrorStatement := by
  intro X Y ν h
  exact ae_all_iff.mpr (erasureSquaredError_at h)

theorem erasurePredictionGain : ErasureSpec.erasurePredictionGainStatement := by
  intro X Y ν h
  dsimp only
  intro i
  have hG : otherField multiplyPaths i ≤ Prod.instMeasurableSpace :=
    (measurable_observedPath measurable_multiplyPaths).comap_le
  have he := integral_congr_ae (erasureSquaredError_at h i)
  rw [integral_condExp hG] at he
  rw [he]
  simp

end

end ShiftLimits
