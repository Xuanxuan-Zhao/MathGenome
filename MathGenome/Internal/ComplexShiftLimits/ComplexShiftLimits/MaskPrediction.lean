import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MaskPrediction
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskStationary
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Recovery
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteFibreEntropy
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.LiftProperties
import Mathlib.Topology.Separation.Connected
import Batteries.Tactic.OpenPrivate

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace ComplexShiftLimits.MaskPrediction

open MaskPredictionSpec MaskStationarySpec
open ResidueSpec (ProfiniteInt residueHaar translate diagonal)
open EntropySpec (observedField completedField IsConditionalLaw finiteKernelProduct
  RecoveryHypotheses)
open ShiftLimits.ProcessSpec (Path ProcessLaw pairPaths firstProcessMarginal
  secondProcessMarginal Stationary circleHaar)

open private map_completion measurable_infiniteProduct
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel
open private stationary_marginal from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskStationary
open private measurable_scaleMasked from MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AbstractMask

noncomputable section

set_option maxHeartbeats 900000

local notation "Hatom" => EntropySpec.atomicEntropy
local notation "rate" => EntropySpec.processEntropy

private abbrev bg {A E : Type*} (x : Path (A × E)) : Path A := fun i => (x i).1
private abbrev obs {A E : Type*} (x : Path (A × E)) : Path E := fun i => (x i).2

private theorem measurable_bg {A E : Type*} [MeasurableSpace A] [MeasurableSpace E] :
    Measurable (bg : Path (A × E) → Path A) :=
  Measurable.of_eval fun i => (measurable_pi_apply i).fst

private theorem measurable_obs {A E : Type*} [MeasurableSpace A] [MeasurableSpace E] :
    Measurable (obs : Path (A × E) → Path E) :=
  Measurable.of_eval fun i => (measurable_pi_apply i).snd

private theorem pair_measurable {B A E : Type*}
    [MeasurableSpace B] [MeasurableSpace A] [MeasurableSpace E]
    {b : B → Path A} (hb : Measurable b) :
    Measurable (fun x : B × Path E => pairPaths (b x.1) x.2) :=
  Measurable.of_eval fun i =>
    (((measurable_pi_apply i).comp hb).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)

private theorem lintegral_completion_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂P.completion = ∫⁻ x, f x ∂P := by
  have hid : @Measurable (NullMeasurableSpace Ω P) Ω _ _ id :=
    fun _ hs => hs.nullMeasurableSet
  calc
    _ = ∫⁻ x, f x ∂(@Measure.map (NullMeasurableSpace Ω P) Ω _ _ id P.completion) :=
      (lintegral_map hf hid).symm
    _ = _ := by
      have e := map_completion P (f := (fun x : Ω => x)) measurable_id
      exact congrArg (fun m : Measure Ω => ∫⁻ x, f x ∂m) (e.trans (Measure.map_id' (μ := P)))

/-- Recode a mixture of independent site laws as a stationary background
and observation process with its actual block conditional laws. -/
private theorem productRecovery {B A : Type*} [MeasurableSpace B] [MeasurableSpace A]
    [StandardBorelSpace A]
    (ν : ProbabilityMeasure B) (κ : Kernel B (Path ℂ)) [IsMarkovKernel κ]
    (site : ℤ → Kernel B ℂ) [∀ h, IsMarkovKernel (site h)]
    (b : B → Path A) (d : Path A → B) (hb : Measurable b) (hd : Measurable d)
    (hdb : Function.LeftInverse d b)
    (hprod : ∀ a, κ a = Measure.infinitePi (fun h => site h a))
    (hz : rate (ν.map b) = 0)
    (step : B → B) (hstep : Function.Semiconj b step shift)
    (heq : ∀ i a, site i (step a) = site (i + 1) a)
    (hs : MeasurePreserving (Prod.map step shift)
      ((ν : Measure B) ⊗ₘ κ) ((ν : Measure B) ⊗ₘ κ)) :
    let Q : ProbabilityMeasure (B × Path ℂ) := ⟨(ν : Measure B) ⊗ₘ κ, inferInstance⟩
    let f (x : B × Path ℂ) := pairPaths (b x.1) x.2
    let μ := Q.map f
    let K (x : Path (A × ℂ)) (i : ℤ) : ProbabilityMeasure ℂ :=
      ⟨site i (d (bg x)), inferInstance⟩
    RecoveryHypotheses μ K := by
  intro Q f μ K
  let P : Measure (Path (A × ℂ)) := μ
  let G (_ : Unit) := observedField P (bg : Path (A × ℂ) → Path A) Set.univ
  have hf : Measurable f := pair_measurable hb
  have hμ : (Q : Measure (B × Path ℂ)).map f = P :=
    (ProbabilityMeasure.toMeasure_map Q).symm
  have hstationary : Stationary μ :=
    stationary_marginal hs hf hμ (fun x => by
      funext i
      exact Prod.ext (congrFun (hstep x.1) i) rfl)
  have hproj : firstProcessMarginal μ = ν.map b := by
    apply Subtype.ext
    change P.map bg = (ν : Measure B).map b
    rw [← hμ, Measure.map_map measurable_bg hf]
    change ((ν : Measure B) ⊗ₘ κ).map (b ∘ Prod.fst) = _
    rw [← Measure.map_map hb measurable_fst]
    exact congrArg (Measure.map b) (Measure.fst_compProd _ _)
  let R (x : Path (A × ℂ)) (i : (Set.univ : Set ℤ)) := bg x i
  have hR : Measurable R := Measurable.of_eval fun i =>
    (measurable_pi_apply (i : ℤ)).comp measurable_bg
  have hRG : Measurable[G ()] R := by
    have hraw : Measurable[MeasurableSpace.comap R inferInstance] R :=
      Measurable.of_comap_le le_rfl
    exact hraw.mono (show MeasurableSpace.comap R inferInstance ≤ G () from
      le_eventuallyMeasurableSpace) le_rfl
  have hbgG : Measurable[G ()] (bg : Path (A × ℂ) → Path A) :=
    @Measurable.of_eval _ ℤ (fun _ => A) (G ()) _ _ fun i =>
      (measurable_pi_apply (⟨i, Set.mem_univ i⟩ : (Set.univ : Set ℤ))).comp hRG
  have hk (i : ℤ) : Measurable (fun a => (⟨site i a, inferInstance⟩ :
      ProbabilityMeasure ℂ)) := (site i).measurable.subtype_mk
  have hKG : Measurable[G ()] K := @Measurable.of_eval _ ℤ _ (G ()) _ _ fun i => (hk i).comp (hd.comp hbgG)
  have hK : Measurable K := Measurable.of_eval fun i =>
    (hk i).comp (hd.comp measurable_bg)
  have hKe : ∀ᵐ x ∂P, K (shift x) = shift (K x) := by
    have he : MeasurableSet {x : Path (A × ℂ) | b (d (bg x)) = bg x} :=
      measurableSet_eq_fun (hb.comp (hd.comp measurable_bg)) measurable_bg
    have hgood : ∀ᵐ x ∂P, b (d (bg x)) = bg x := by
      rw [← hμ, ae_map_iff hf.aemeasurable he]
      exact ae_of_all _ fun x => congrArg b (hdb x.1)
    filter_upwards [hgood] with x hx
    funext i
    apply Subtype.ext
    change site i (d (shift (bg x))) = site (i + 1) (d (bg x))
    conv_lhs => rw [← hx, ← hstep, hdb]
    exact heq i _
  refine ⟨hstationary, ?_, hKG, hKe, fun J => ?_⟩
  · rwa [hproj]
  let Y (x : Path (A × ℂ)) (i : J) := obs x i
  have hY : Measurable Y := Measurable.of_eval fun i =>
    (measurable_pi_apply (i : ℤ)).comp measurable_obs
  have hfinite {m : MeasurableSpace (Path (A × ℂ))} (hm : Measurable[m] K) :
      Measurable[m] (finiteKernelProduct K J) := by
    have h := @measurable_infiniteProduct _ J (fun _ => ℂ) m _ _
      (fun i => (measurable_pi_apply (i : ℤ)).comp hm)
    change @Measurable _ _ m _ (fun x =>
      (⟨Measure.pi (fun i : J => (K x i : Measure ℂ)), inferInstance⟩ : ProbabilityMeasure (J → ℂ)))
    convert h using 1
    funext x
    exact Subtype.ext (Measure.infinitePi_eq_pi _).symm
  change IsConditionalLaw P (G ()) Y (finiteKernelProduct K J)
  refine ⟨hfinite hKG, fun s hS t ht => ?_⟩
  obtain ⟨u, hu, htu⟩ := ht
  obtain ⟨v, hv, rfl⟩ := hu
  have hU : MeasurableSet (R ⁻¹' v) := hR hv
  have hmass : Measurable (fun x => (finiteKernelProduct K J x : Measure (J → ℂ)) s) :=
    (Measure.measurable_coe hS).comp (measurable_subtype_coe.comp (hfinite hK))
  have htu' : t =ᵐ[P.completion] R ⁻¹' v := htu
  rw [Measure.restrict_congr_set htu', measure_congr (ae_eq_set_inter htu' EventuallyEq.rfl)]
  change (∫⁻ x in R ⁻¹' v, (finiteKernelProduct K J x : Measure (J → ℂ)) s
    ∂P.completion) = P (R ⁻¹' v ∩ Y ⁻¹' s)
  have hUc : @MeasurableSet (NullMeasurableSpace _ P) _ (R ⁻¹' v) :=
    hU.nullMeasurableSet
  rw [← lintegral_indicator hUc]
  erw [lintegral_completion_eq P (hmass.indicator hU)]
  rw [← hμ, lintegral_map (hmass.indicator hU) hf, Measure.map_apply hf (hU.inter (hY hS))]
  change (∫⁻ x, (R ⁻¹' v).indicator
      (fun y => (finiteKernelProduct K J y : Measure (J → ℂ)) s) (f x) ∂((ν : Measure B) ⊗ₘ κ)) = _
  erw [Measure.lintegral_compProd ((hmass.indicator hU).comp hf),
    Measure.compProd_apply (hf (hU.inter (hY hS)))]
  apply lintegral_congr
  intro a
  change (∫⁻ y, (R ⁻¹' v).indicator
      (fun x => (finiteKernelProduct K J x : Measure (J → ℂ)) s) (f (a, y)) ∂κ a) =
    κ a (Prod.mk a ⁻¹' (f ⁻¹' (R ⁻¹' v ∩ Y ⁻¹' s)))
  let bR (a : B) (i : (Set.univ : Set ℤ)) := b a i
  by_cases ha : bR a ∈ v
  · have hleft (y : Path ℂ) :
        (R ⁻¹' v).indicator
          (fun x => (finiteKernelProduct K J x : Measure (J → ℂ)) s) (f (a, y)) =
        (Measure.pi (fun i : J => site i a)) s := by
      rw [Set.indicator_of_mem (show f (a, y) ∈ R ⁻¹' v from ha)]
      change (Measure.pi (fun i : J => site i (d (b a)))) s = _
      rw [hdb]
    simp_rw [hleft, lintegral_const, measure_univ, mul_one]
    have hpre : Prod.mk a ⁻¹' (f ⁻¹' (R ⁻¹' v ∩ Y ⁻¹' s)) =
        J.restrict ⁻¹' s := by
      ext y
      change (bR a ∈ v ∧ J.restrict y ∈ s) ↔ J.restrict y ∈ s
      simp [ha]
    rw [hpre, ← Measure.map_apply (Finset.measurable_restrict J) hS, hprod,
      Measure.infinitePi_map_restrict]
  · have hleft (y : Path ℂ) :
        (R ⁻¹' v).indicator
          (fun x => (finiteKernelProduct K J x : Measure (J → ℂ)) s) (f (a, y)) = 0 :=
      Set.indicator_of_notMem (show f (a, y) ∉ R ⁻¹' v from ha) _
    have hpre : Prod.mk a ⁻¹' (f ⁻¹' (R ⁻¹' v ∩ Y ⁻¹' s)) = ∅ := by
      ext y
      change (bR a ∈ v ∧ J.restrict y ∈ s) ↔ y ∈ (∅ : Set (Path ℂ))
      simp [ha]
    simp_rw [hleft, lintegral_zero, hpre, measure_empty]

open private infiniteInvariantSingleton from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteFibreEntropy
open private map_rootKernel_power from MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.LiftProperties
open private measurable_profiniteResiduePath profiniteResiduePath_translate
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ZeroBackground

private theorem rootSingletonMass (r : ℕ+) (w x : Circle) (hx : x ^ (r : ℕ) = w) :
    ShiftLimits.LiftingSpec.rootKernel r w {x} = ((r : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  let a := ShiftLimits.LiftingSpec.rootSection r w
  let f (j : Fin (r : ℕ)) := a * ShiftLimits.LiftingSpec.rootOfUnity r j
  have ha : a ^ (r : ℕ) = w := ShiftLimits.rootSection_pow r w
  have hf : Function.Injective f := (ShiftLimits.rootFiber r a).1
  have hm : x ∈ Set.range f := by
    rw [(ShiftLimits.rootFiber r a).2]
    exact hx.trans ha.symm
  obtain ⟨j, hj⟩ := hm
  have he : (∑ i : Fin (r : ℕ), Measure.dirac (f i) {x}) = 1 := by
    rw [Finset.sum_eq_single j]
    · rw [hj, Measure.dirac_apply_of_mem (Set.mem_singleton x)]
    · intro i _ hi
      have hne : f i ≠ x := fun hc => hi (hf (hc.trans hj.symm))
      simp [hne]
    · simp
  rw [ShiftLimits.rootKernel_uniform r w a ha, Measure.smul_apply, smul_eq_mul,
    Measure.coe_finsetSum, Finset.sum_apply]
  change ((r : ℕ) : ℝ≥0∞)⁻¹ * _ = _
  rw [he, mul_one]

private theorem rootAtomicEntropy (r : ℕ+) (ν : ProbabilityMeasure Circle) :
    Hatom (NoiseSpec.liftLaw r ν) =
      Hatom ν + ENNReal.ofReal (Real.logb 2 (r : ℕ)) := by
  apply (FiniteFibreEntropy.uniformRoots ν (ShiftLimits.LiftingSpec.rootKernel r)
    r r.pos ?_).2
  refine ae_of_all _ fun w => ⟨?_, fun x y hx hy => ?_⟩
  · rw [← Measure.map_apply (f := fun z : Circle => z ^ (r : ℕ))
      (measurable_id.pow_const _) (measurableSet_singleton w),
      map_rootKernel_power, Measure.dirac_apply_of_mem (Set.mem_singleton w)]
  · rw [rootSingletonMass r w x hx, rootSingletonMass r w y hy]

private theorem scale_measurable (M : ResidueMask) (i : ℤ) (z : ProfiniteInt) :
    Measurable (scaleMasked M i z) :=
  (measurable_scaleMasked M i).comp measurable_prodMk_left

private theorem scale_injective (M : ResidueMask) (i : ℤ) (z : ProfiniteInt)
    (h : 0 < M.radius (translate i z)) : Function.Injective (scaleMasked M i z) := by
  intro x y hxy
  apply Subtype.ext
  change ((M.radius (translate i z) : ℝ) : ℂ) * (x : ℂ) =
    ((M.radius (translate i z) : ℝ) : ℂ) * (y : ℂ) at hxy
  exact mul_left_cancel₀ (by exact_mod_cast h.ne') hxy

private theorem rootedSiteEntropy (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise)
    (i : ℤ) (a : MaskBackground) :
    Hatom (⟨maskSiteKernel M r ρ i a, inferInstance⟩ : ProbabilityMeasure ℂ) =
      {z | 0 < M.radius (translate i z)}.indicator
        (fun _ => ENNReal.ofReal (Real.logb 2 (r : ℕ)) + Hatom ρ.val) a.1 := by
  classical
  by_cases ha : 0 < M.radius (translate i a.1)
  · rw [Set.indicator_of_mem (show a.1 ∈ {z | 0 < M.radius (translate i z)} from ha)]
    let u := maskPhase M (translate i a.1) * a.2 i
    let η := NoiseSpec.rotateLaw u ρ.val
    have hs : (⟨maskSiteKernel M r ρ i a, inferInstance⟩ : ProbabilityMeasure ℂ) =
        (NoiseSpec.liftLaw r η).map (scaleMasked M i a.1) :=
      Subtype.ext (maskSiteKernelApply M r ρ i a)
    have hrot : Hatom η = Hatom ρ.val :=
      FiniteFibreEntropy.injectiveObservation ρ.val _ (measurable_const.mul measurable_id)
        (fun _ _ h => mul_left_cancel h)
    erw [hs, FiniteFibreEntropy.injectiveObservation _ _ (scale_measurable M i a.1)
      (scale_injective M i a.1 ha), rootAtomicEntropy, hrot, add_comm]
  · rw [Set.indicator_of_notMem (show a.1 ∉ {z | 0 < M.radius (translate i z)} from ha)]
    exact (AtomicEntropy.zeroIffDirac _).2
      ⟨0, maskSiteErasure M r ρ i a (le_zero_iff.mp (le_of_not_gt ha))⟩

private theorem haarSiteEntropy (M : ResidueMask) (i : ℤ) (z : ProfiniteInt) :
    Hatom (⟨haarMaskSiteKernel M i z, inferInstance⟩ : ProbabilityMeasure ℂ) =
      {a | 0 < M.radius (translate i a)}.indicator (fun _ => (⊤ : ℝ≥0∞)) z := by
  classical
  by_cases hz : 0 < M.radius (translate i z)
  · rw [Set.indicator_of_mem (show z ∈ {a | 0 < M.radius (translate i a)} from hz)]
    have he : (⟨haarMaskSiteKernel M i z, inferInstance⟩ : ProbabilityMeasure ℂ) =
        circleHaar.map (scaleMasked M i z) :=
      Subtype.ext (haarMaskSiteKernelApply M i z)
    erw [he, FiniteFibreEntropy.injectiveObservation _ _ (scale_measurable M i z)
      (scale_injective M i z hz)]
    unfold EntropySpec.atomicEntropy EntropySpec.pointInformation
    have h (x : Circle) : (circleHaar : Measure Circle) {x} = 0 := by
      let hNontrivial : Nontrivial Circle := ⟨⟨1, -1, fun he => by
        have hh := congrArg (fun z : Circle => (z : ℂ)) he
        norm_num at hh⟩⟩
      let hInfinite : Infinite Circle := PreconnectedSpace.infinite
      let hInv : (circleHaar : Measure Circle).IsMulLeftInvariant := by
        change OrdinaryV89.AffineRecords.circleLaw.IsMulLeftInvariant
        unfold OrdinaryV89.AffineRecords.circleLaw
        infer_instance
      exact infiniteInvariantSingleton circleHaar x
    simp [h]
  · rw [Set.indicator_of_notMem (show z ∉ {a | 0 < M.radius (translate i a)} from hz)]
    exact (AtomicEntropy.zeroIffDirac _).2
      ⟨0, haarMaskSiteErasure M i z (le_zero_iff.mp (le_of_not_gt hz))⟩

private theorem rootedEntropy_zero (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) :
    rootedEntropy M r ρ = 0 ↔ r = 1 ∧ PointNoise ρ := by
  have hlog : ENNReal.ofReal (Real.logb 2 (r : ℕ)) = 0 ↔ r = 1 := by
    rw [ENNReal.ofReal_eq_zero, Real.logb_nonpos_iff (by norm_num)
      (by exact_mod_cast r.pos)]
    constructor
    · intro h
      apply PNat.coe_injective
      exact le_antisymm (by exact_mod_cast h) r.pos
    · rintro rfl
      norm_num
  unfold rootedEntropy PointNoise
  rw [mul_eq_zero, or_iff_right M.live_pos.ne', add_eq_zero, hlog,
    AtomicEntropy.zeroIffDirac]

private theorem translate_zero (z : ProfiniteInt) : translate 0 z = z := by
  simp [ResidueSpec.translate, ResidueSpec.diagonal]

private def rootedDecode (x : Path (ProfiniteInt × Circle)) : MaskBackground :=
  ((x 0).1, fun i => (x i).2)

private theorem measurable_rootedBackground : Measurable maskBackgroundPath :=
  Measurable.of_eval fun i =>
    (((continuous_id.add continuous_const).measurable :
      Measurable (translate i)).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)

private theorem rootedDecode_background : Function.LeftInverse rootedDecode maskBackgroundPath :=
  fun a => Prod.ext (translate_zero a.1) rfl

private theorem rootedBackground_step : Function.Semiconj maskBackgroundPath backgroundStep shift :=
  fun a => funext fun i => Prod.ext (congrFun (profiniteResiduePath_translate a.1) i) rfl

private theorem rooted_background_fst (k : ℕ) (t : Circle) :
    (maskBackgroundKernel k t).fst = residueHaar := by
  rw [maskBackgroundKernelApply]
  unfold Measure.fst
  rw [Measure.map_map measurable_fst]
  · exact Measure.fst_prod
  · exact measurable_fst.prodMk ((measurable_maskedPolynomial k).comp
      (measurable_const.prodMk measurable_snd))

private theorem rootedCalculation (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise)
    (ν : ProbabilityMeasure MaskBackground)
    (hfst : (ν : Measure MaskBackground).fst = residueHaar)
    (hz : rate (ν.map maskBackgroundPath) = 0)
    (hs : MeasurePreserving jointStep ((ν : Measure MaskBackground) ⊗ₘ maskPathKernel M r ρ)
      ((ν : Measure MaskBackground) ⊗ₘ maskPathKernel M r ρ))
    (ξ : ProcessLaw ℂ)
    (hξ : ((ν : Measure MaskBackground) ⊗ₘ maskPathKernel M r ρ).snd = (ξ : Measure (Path ℂ))) :
    let Q : ProbabilityMeasure (MaskBackground × Path ℂ) :=
      ⟨(ν : Measure MaskBackground) ⊗ₘ maskPathKernel M r ρ, inferInstance⟩
    Conclusions (Q.map rootedPath) (rootedK M r ρ) ξ ∧
      rate ξ = rootedEntropy M r ρ ∧
      (rate ξ = 0 ↔ r = 1 ∧ PointNoise ρ) := by
  intro Q
  let μ := Q.map rootedPath
  let K := rootedK M r ρ
  have hf : Measurable rootedPath := pair_measurable measurable_rootedBackground
  have hK : Measurable K := Measurable.of_eval fun i =>
    ((maskSiteKernel M r ρ i).measurable.comp
      (((measurable_pi_apply (0 : ℤ)).fst.fst).prodMk (Measurable.of_eval fun j =>
        (measurable_pi_apply j).fst.snd))).subtype_mk
  have hh : RecoveryHypotheses μ K :=
    productRecovery ν (maskPathKernel M r ρ) (maskSiteKernel M r ρ)
      maskBackgroundPath rootedDecode measurable_rootedBackground
      (((measurable_pi_apply (0 : ℤ)).fst).prodMk
        (Measurable.of_eval fun i => (measurable_pi_apply i).snd))
      rootedDecode_background (maskPathKernelProduct M r ρ) hz backgroundStep
      rootedBackground_step (maskKernelEquivariance M r ρ).1 hs
  have he : secondProcessMarginal μ = ξ := by
    apply Subtype.ext
    change ((Q : Measure (MaskBackground × Path ℂ)).map rootedPath).map obs = _
    exact (Measure.map_map measurable_obs hf).trans hξ
  obtain ⟨hp, hfut, ht, hpin, hout, hpast, hent⟩ := Recovery.recovery μ K hh
  have hentropy : rate ξ = rootedEntropy M r ρ := by
    have hm : Measurable (fun x => Hatom (K x 0)) :=
      AtomicEntropy.measurableInLaw.comp ((measurable_pi_apply (0 : ℤ)).comp hK)
    rw [← he, hent]
    erw [lintegral_completion_eq (μ : Measure (Path ((ProfiniteInt × Circle) × ℂ))) hm]
    change (∫⁻ x, Hatom (K x 0) ∂(Q : Measure _).map rootedPath) = _
    rw [lintegral_map hm hf]
    have hk (x : MaskBackground × Path ℂ) :
        K (rootedPath x) 0 = ⟨maskSiteKernel M r ρ 0 x.1, inferInstance⟩ :=
      Subtype.ext (congrArg (maskSiteKernel M r ρ 0) (rootedDecode_background x.1))
    simp_rw [hk, rootedSiteEntropy, translate_zero]
    let V := {z | 0 < M.radius z}
    let c := ENNReal.ofReal (Real.logb 2 (r : ℕ)) + Hatom ρ.val
    have hc : Measurable (V.indicator (fun _ => c)) :=
      measurable_const.indicator (measurableSet_lt measurable_const M.measurable_radius)
    change (∫⁻ x : MaskBackground × Path ℂ, V.indicator (fun _ => c) x.1.1
      ∂((ν : Measure MaskBackground) ⊗ₘ maskPathKernel M r ρ)) = _
    erw [← lintegral_map (hc.comp (measurable_fst : Measurable
      (Prod.fst : MaskBackground → ProfiniteInt))) measurable_fst]
    change (∫⁻ a : MaskBackground, V.indicator (fun _ => c) a.1
      ∂((ν : Measure MaskBackground) ⊗ₘ maskPathKernel M r ρ).fst) = _
    rw [Measure.fst_compProd]
    erw [← lintegral_map hc measurable_fst]
    change (∫⁻ z, V.indicator (fun _ => c) z ∂(ν : Measure MaskBackground).fst) = _
    rw [hfst, lintegral_indicator (measurableSet_lt measurable_const M.measurable_radius),
      setLIntegral_const, mul_comm]
    rfl
  exact ⟨⟨he, hp, hfut, ht, hpin, hout, hpast⟩, hentropy,
    hentropy ▸ rootedEntropy_zero M r ρ⟩

theorem frozen : Frozen := by
  intro M r ρ k t ν joint
  let base : ProbabilityMeasure MaskBackground := ⟨maskBackgroundKernel k t, inferInstance⟩
  have hQ := ((maskDisintegration M r ρ k).1 t).1
  have hs := (frozenMaskStationary M r ρ k t).1
  rw [hQ] at hs
  have hν : (frozenMaskJointKernel M r ρ k t).snd = (ν : Measure (Path ℂ)) :=
    congrArg (fun κ : Kernel Circle (Path ℂ) => κ t)
      (frozenMaskJointKernel_snd M r ρ k)
  rw [hQ] at hν
  have hj : (⟨(base : Measure MaskBackground) ⊗ₘ maskPathKernel M r ρ, inferInstance⟩ :
      ProbabilityMeasure _) = joint := Subtype.ext hQ.symm
  simpa only [hj] using rootedCalculation M r ρ base (rooted_background_fst k t)
    (frozenMaskBackgroundEntropy k t).2 hs ν hν

theorem rooted : Rooted := by
  intro M r ρ k τ ξ
  let base : ProbabilityMeasure MaskBackground :=
    ⟨maskBackgroundKernel k ∘ₘ (τ : Measure Circle), inferInstance⟩
  let joint := AbstractMaskSpec.maskJointLaw M r ρ k τ
  have hQ := ((maskDisintegration M r ρ k).2.1 τ).2.2.2
  have hs := (maskStationary M r ρ k τ).1
  have hpres : MeasurePreserving Prod.snd (joint : Measure (Circle × (MaskBackground × Path ℂ)))
      ((base : Measure MaskBackground) ⊗ₘ maskPathKernel M r ρ) :=
    ⟨measurable_snd, by exact hQ⟩
  have hp := hpres.of_semiconj hs (fun _ => rfl)
    (frozenMaskStationary M r ρ k 1).1.measurable
  have hξ := maskJointLaw_observed M r ρ k τ
  rw [hQ] at hξ
  have hfst : (base : Measure MaskBackground).fst = residueHaar := by
    ext s hs
    rw [Measure.fst_apply hs]
    change (maskBackgroundKernel k ∘ₘ (τ : Measure Circle)) (Prod.fst ⁻¹' s) = _
    rw [Measure.bind_apply (measurable_fst hs) (maskBackgroundKernel k).aemeasurable]
    simp_rw [← Measure.fst_apply hs, rooted_background_fst]
    simp
  let Q : ProbabilityMeasure (MaskBackground × Path ℂ) :=
    ⟨(base : Measure MaskBackground) ⊗ₘ maskPathKernel M r ρ, inferInstance⟩
  have e : Q.map rootedPath = joint.map (rootedPath ∘ Prod.snd) := by
    apply Subtype.ext
    change ((base : Measure MaskBackground) ⊗ₘ maskPathKernel M r ρ).map rootedPath =
      (joint : Measure (Circle × (MaskBackground × Path ℂ))).map (rootedPath ∘ Prod.snd)
    rw [← hpres.map_eq]
    exact Measure.map_map (show Measurable rootedPath from
      pair_measurable measurable_rootedBackground) measurable_snd
  have h := rootedCalculation M r ρ base hfst (maskBackgroundEntropy k τ).2 hp ξ hξ
  change Conclusions (Q.map rootedPath) (rootedK M r ρ) ξ ∧ _ at h
  rw [e] at h
  exact h

theorem haar : Haar := by
  intro M
  let ν : ProbabilityMeasure ProfiniteInt := ⟨residueHaar, inferInstance⟩
  let μ := (haarMaskJointLaw M).map haarPath
  let K := haarK M
  have hf : Measurable haarPath := pair_measurable measurable_profiniteResiduePath
  have hK : Measurable K := Measurable.of_eval fun i =>
    ((haarMaskSiteKernel M i).measurable.comp (measurable_pi_apply (0 : ℤ)).fst).subtype_mk
  have hh : RecoveryHypotheses μ K :=
    productRecovery ν (haarMaskPathKernel M) (haarMaskSiteKernel M)
      _ (fun x => x 0) measurable_profiniteResiduePath (measurable_pi_apply (0 : ℤ))
      translate_zero (haarMaskPathKernelProduct M) profiniteResidueEntropyZero
      (translate 1) profiniteResiduePath_translate
      (haarMaskKernelEquivariance M).1 (haarMaskStationary M).1
  have he : secondProcessMarginal μ = haarMaskLaw M := by
    apply Subtype.ext
    change (((haarMaskJointLaw M : Measure _).map haarPath).map obs) = _
    exact (Measure.map_map measurable_obs hf).trans (haarMaskJointLaw_observed M)
  obtain ⟨hp, hfut, ht, hpin, hout, hpast, hent⟩ := Recovery.recovery μ K hh
  refine ⟨⟨he, hp, hfut, ht, hpin, hout, hpast⟩, ?_⟩
  have hm : Measurable (fun x => Hatom (K x 0)) :=
    AtomicEntropy.measurableInLaw.comp ((measurable_pi_apply (0 : ℤ)).comp hK)
  change rate (haarMaskLaw M) = ⊤
  erw [← he, hent]
  erw [lintegral_completion_eq (μ : Measure (Path (ProfiniteInt × ℂ))) hm]
  change (∫⁻ x, Hatom (K x 0) ∂(haarMaskJointLaw M : Measure _).map haarPath) = _
  rw [lintegral_map hm hf]
  have hk (x : ProfiniteInt × Path ℂ) :
      K (haarPath x) 0 = ⟨haarMaskSiteKernel M 0 x.1, inferInstance⟩ :=
    Subtype.ext (congrArg (haarMaskSiteKernel M 0) (translate_zero x.1))
  simp_rw [hk, haarSiteEntropy, translate_zero]
  have hV : MeasurableSet {z | 0 < M.radius z} :=
    measurableSet_lt measurable_const M.measurable_radius
  rw [← lintegral_map (measurable_const.indicator hV) measurable_fst]
  change (∫⁻ z, {z | 0 < M.radius z}.indicator (fun _ => ⊤) z
    ∂(residueHaar ⊗ₘ haarMaskPathKernel M).fst) = _
  rw [Measure.fst_compProd, lintegral_indicator hV, setLIntegral_const]
  exact ENNReal.top_mul M.live_pos.ne'

end
end ComplexShiftLimits.MaskPrediction
