import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.NonexactCharacterTest
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CommonCorrection
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TowerHaar
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.StrongHarmonics
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionalStrength
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ExactLimits
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.Lifting

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits

open NonexactCharacterTestSpec ShiftSpec ApproximationSpec JointTestSpec
open PhaseModelSpec CommonCorrectionSpec ResidueSpec

set_option maxHeartbeats 900000

open private stronglyAperiodic_iff_uniform from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.StrongExclusion
open private vanishing_iff_moments from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.StrongHarmonics
open private observed_le_completion from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel

private theorem strongCharacterTest {F : Phase}
    (h : StrongExclusionSpec.StronglyAperiodic F) : StronglyAperiodicPhase F := by
  exact fun χ b => tendsto_PNat_val_atTop_atTop.eventually
    ((stronglyAperiodic_iff_uniform F).mp h χ b)

private theorem harmonicOfPowerIndex {X : ProcessLaw Circle}
    (hX : PowerIndexSpec.powerIndex X ≠ 1) :
    StrongHarmonicsSpec.VanishingHarmonic X (1 : Positive) := by
  classical
  apply (vanishing_iff_moments X (1 : Positive)).mpr
  intro H hH a
  let c := Function.update a 0 1
  have hc : c 0 = 1 := Function.update_self 0 1 a
  have he :
      (∫ x, (x 0 : ℂ) ^ (↑(1 : Positive) : ℕ) *
          ShiftLimits.MomentsSpec.circleMonomial H a x ∂(X : Measure _)) =
        ShiftLimits.MomentsSpec.processMoment X (insert 0 H) c := by
    apply integral_congr_ae
    filter_upwards with x
    unfold ShiftLimits.MomentsSpec.circleMonomial
    rw [Finset.prod_insert hH, hc]
    simp only [show (↑(1 : Positive) : ℕ) = 1 from rfl, pow_one, zpow_one]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by
      have hi0 : i ≠ 0 := fun e => hH (e ▸ hi)
      simp [c, hi0]
  rw [he]
  by_contra hn
  have hm : (1 : ℤ) ∈ PowerIndexSpec.momentExponents X :=
    ⟨one_ne_zero, insert 0 H, c, 0, Finset.mem_insert_self _ _, hc, hn⟩
  have hd := (dvd_powerIndex_iff X (PowerIndexSpec.powerIndex X)).mp dvd_rfl 1 hm
  apply hX
  exact Nat.dvd_one.mp (Int.natCast_dvd.mp hd)

private theorem positiveExactStrong {F : Phase}
    (h : (1 : ℤ) ∉ ApproximationSpec.exactPowers F) (hzero : ApproximationSpec.exactPowers F ≠ {0}) :
    StronglyAperiodicPhase F := by
  obtain ⟨G, hG⟩ := ApproximationAlgebra.exactPowersSubgroup F
  obtain ⟨a, ha⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top G).mp G.isAddCyclic
  have ha0 : a ≠ 0 := by
    intro hz
    apply hzero
    rw [← hG, ← ha, hz]
    simp
  let e : Positive := ⟨a.natAbs, Int.natAbs_pos.mpr ha0⟩
  have he : ApproximationSpec.exactPowers F = (AddSubgroup.zmultiples ((e : ℕ) : ℤ) : Set ℤ) := by
    rw [← hG, ← ha]
    exact congrArg (fun S : AddSubgroup ℤ => (S : Set ℤ)) (Int.zmultiples_natAbs a).symm
  have hm : ((e : ℕ) : ℤ) ∈ ApproximationSpec.exactPowers F := by
    rw [he]
    exact AddSubgroup.mem_zmultiples _
  have he1 : (e : ℕ) ≠ 1 := by
    intro he1
    apply h
    simpa only [he1, Nat.cast_one] using hm
  obtain ⟨χ, w, t, hdata⟩ := hm
  have hp : IsExactPretence (F ^ (e : ℕ)) χ w t := by
    simpa only [zpow_natCast] using hdata
  apply strongCharacterTest
  have hh := (StrongHarmonics.strongHarmonics F 1).mp fun X hX =>
    harmonicOfPowerIndex (fun h1 => he1 (((ExactLimits.limitSet F e χ w t he hp).2 X hX).symm.trans h1))
  simpa only [show (↑(1 : Positive) : ℕ) = 1 from rfl, pow_one] using hh


open scoped MeasureTheory
open ConditionalStrengthSpec
open ShiftLimits.ProcessSpec (circleHaar iid secondProcessMarginal)

noncomputable section

open private probability_map_comp from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling

private theorem unitPart_coe (c : ℂ) :
    (CommonLiveSpec.unitPart c : ℂ) = if c = 0 then 1 else c / (‖c‖ : ℂ) := by
  classical
  by_cases hz : c = 0 <;> simp [CommonLiveSpec.unitPart, hz]

private theorem measurableMultiplier {ι : Type} [Fintype ι]
    (f : ι → Positive → ℂ) (v : ι → ℤ) :
    Measurable (residueMultiplier f v) := by
  classical
  let a := fun (i : ι) (z : ProfiniteInt) =>
    PowerCorrectionSpec.residueCorrection (PowerCorrectionSpec.canonicalCorrection (f i)) z
  have ha (i : ι) : Measurable (a i) := measurableResidueCorrection _
  have hu : Measurable (fun c : ℂ => (CommonLiveSpec.unitPart c : ℂ)) := by
    have h : (fun c : ℂ => (CommonLiveSpec.unitPart c : ℂ)) =
        fun c => if c = 0 then 1 else c / (‖c‖ : ℂ) := by
      funext c
      exact unitPart_coe c
    rw [h]
    exact Measurable.ite (measurableSet_singleton _) measurable_const
      (measurable_id.div (Complex.continuous_ofReal.measurable.comp measurable_norm))
  have hs : MeasurableSet {z | ∀ i, a i z ≠ 0} := by
    rw [show {z | ∀ i, a i z ≠ 0} = ⋂ i, (a i) ⁻¹' ({0} : Set ℂ)ᶜ by ext z; simp]
    exact MeasurableSet.iInter fun i => ha i (measurableSet_singleton 0).compl
  have hprod : Measurable (fun z => ∏ i, (CommonLiveSpec.unitPart (a i z) : ℂ) ^ v i) :=
    Finset.measurable_prod _ fun i _ => (hu.comp (ha i)).pow measurable_const
  have he (z : ProfiniteInt) : residueMultiplier f v z =
      if ∀ i, a i z ≠ 0 then ∏ i, (CommonLiveSpec.unitPart (a i z) : ℂ) ^ v i else 0 := by
    unfold CommonCorrectionSpec.residueMultiplier CommonCorrectionSpec.liveProduct
    split
    · exact (map_prod Circle.coeHom _ _).trans (Finset.prod_congr rfl (fun _ _ => Circle.coe_zpow _ _))
    · rfl
  rw [funext he]
  exact Measurable.ite hs hprod measurable_const

private theorem measurableMaskRead {C : ProfiniteInt → ℂ} (hC : Measurable C) :
    Measurable (fun (z : MarkedPhaseSample) (h : ℤ) => C (ResidueSpec.translate h z.1) * (z.2.2 h : ℂ)) :=
  Measurable.of_eval fun h =>
    (hC.comp ((continuous_id.add continuous_const).measurable.comp measurable_fst)).mul
      (measurable_subtype_coe.comp ((measurable_pi_apply h).comp measurable_snd.snd))

private def maskedModel (C : ProfiniteInt → ℂ) (a : PhaseModelData) : ProcessLaw ℂ :=
  (phaseModelMarkedLaw a).map (fun z h => C (ResidueSpec.translate h z.1) * (z.2.2 h : ℂ))

private theorem maskedModel_eq_limit {ι : Type} [Fintype ι]
    (f : ι → Positive → ℂ) (hf : ∀ i, IsMultiplicative (f i))
    (hr : RetainedModulusWords f) (v : ι → ℤ)
    (L : ProcessLaw ℂ) (hL : IsFullShiftLimit (extend (maskedCharacter f v)) L)
    (N : ℕ → Positive) (a : PhaseModelData)
    (ha : IsMarkedShiftLimitAlong
      (fun _ => (phaseCharacter (fun i => PowerCorrectionSpec.canonicalPhase (f i)) v).circleExtend)
      N (phaseModelMarkedLaw a)) :
    maskedModel (residueMultiplier f v) a = L := by
  let F := phaseCharacter (fun i => PowerCorrectionSpec.canonicalPhase (f i)) v
  let rearrange (x : MarkedPhaseSample) : (Unit × Path Circle) × ProfiniteInt :=
    (((), x.2.2), x.1)
  have hRearrange : Continuous rearrange :=
    (continuous_const.prodMk continuous_snd.snd).prodMk continuous_fst
  have h₁ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ha.2 hRearrange
  have h₂ : Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ =>
      (((), ShiftLimits.ProcessSpec.shiftedRow F.circleExtend n), (n : ProfiniteInt))))
      atTop (𝓝 ((phaseModelMarkedLaw a).map rearrange)) := by
    simpa only [ShiftSpec.markedEmpiricalLaw, probability_map_comp _ (measurable_of_countable _) hRearrange.measurable,
      Function.comp_def, rearrange] using h₁
  let sample (n : ℕ) : (Unit × ProfiniteInt) × Path ℂ :=
    (((), (n : ProfiniteInt)), ShiftLimits.ProcessSpec.shiftedRow (extend (maskedCharacter f v)) n)
  let read (y : (Unit × Path Circle) × ProfiniteInt) : (Unit × ProfiniteInt) × Path ℂ :=
    ((y.1.1, y.2), fun h => residueMultiplier f v (ResidueSpec.translate h y.2) * (y.1.2 h : ℂ))
  let P := phaseModelMarkedLaw a
  have h₃ : Tendsto (fun j => (uniformPrefix (N j)).map sample) atTop
      (𝓝 ((P.map rearrange).map read)) :=
    CommonCorrection.maskedLimit f hf hr v N (fun _ _ => ()) (P.map rearrange) ha.1 h₂
  let proj : (Unit × ProfiniteInt) × Path ℂ → Path ℂ := Prod.snd
  have h₄ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h₃
    (continuous_snd : Continuous proj)
  have hN : Tendsto N atTop atTop := tendsto_atTop.mpr fun n =>
    (ha.1.eventually_ge_atTop (n : ℕ)).mono fun _ hj => hj
  let marked (y : (Unit × Path Circle) × ProfiniteInt) : MarkedPhaseSample :=
    (y.2, 0, y.1.2)
  have hmarked : Measurable marked :=
    measurable_snd.prodMk (measurable_const.prodMk measurable_fst.snd)
  have hread : Measurable read :=
    (measurable_fst.fst.prodMk measurable_snd).prodMk
      ((measurableMaskRead (measurableMultiplier f v)).comp (f := marked) hmarked)
  have hlim : ((P.map rearrange).map read).map proj = maskedModel (residueMultiplier f v) a := by
    calc
      _ = (P.map rearrange).map (proj ∘ read) := probability_map_comp _ hread measurable_snd
      _ = _ := probability_map_comp P hRearrange.measurable (measurable_snd.comp hread)
  have hemp (j : ℕ) : ((uniformPrefix (N j)).map sample).map proj =
      empiricalLaw (extend (maskedCharacter f v)) (N j) :=
    probability_map_comp _ (measurable_of_countable sample) measurable_snd
  rw [hlim] at h₄
  rw [show (fun j => ((uniformPrefix (N j)).map sample).map proj) =
    (fun j => empiricalLaw (extend (maskedCharacter f v)) (N j)) from funext hemp] at h₄
  exact tendsto_nhds_unique h₄ (hL.comp hN)

open private condExpHarmonic measurableHarmonic measurableObserve from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionalStrength
open private norm_phaseHarmonic_le_one from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Probe
open private map_completion from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel

private def ZeroMaskedHarmonic (L : ProcessLaw ℂ) : Prop :=
  ∀ s : Set (otherSites → ℂ), MeasurableSet s →
    ∫ x in (fun (x : Path ℂ) (i : otherSites) => x i) ⁻¹' s,
      ProbeSpec.phaseHarmonic 1 (x 0) ∂(L : Measure (Path ℂ)) = 0

private theorem zeroMaskedHarmonic_iff {A : Type*} [MeasurableSpace A]
    {μ : ProcessLaw (A × ℂ)} {K : Path (A × ℂ) → Path (ProbabilityMeasure ℂ)}
    {L : ProcessLaw ℂ} (h : MaskPredictionSpec.Conclusions μ K L) :
    ZeroMaskedHarmonic L ↔
      (fun x => ∫ z, ProbeSpec.phaseHarmonic 1 z ∂(K x 0 : Measure ℂ)) =ᵐ[
        (μ : Measure (Path (A × ℂ))).completion] 0 := by
  let P : Measure (Path (A × ℂ)) := μ
  let Ω := NullMeasurableSpace (Path (A × ℂ)) P
  let mΩ : MeasurableSpace Ω := @NullMeasurableSpace.instMeasurableSpace _ MeasurableSpace.pi P
  let : MeasurableSpace Ω := mΩ
  let Pc : @Measure Ω mΩ := P.completion
  let obs : Ω → Path ℂ := observe
  let R (x : Ω) (i : otherSites) := obs x i
  let G (_ : Unit) : MeasurableSpace Ω :=
    @EntropySpec.observedField (Path (A × ℂ)) ℂ MeasurableSpace.pi _ P observe otherSites
  let : IsFiniteMeasure Pc := ⟨measure_lt_top P Set.univ⟩
  let Y (x : Ω) := ProbeSpec.phaseHarmonic 1 (obs x 0)
  have hobs : @Measurable Ω (Path ℂ) mΩ _ obs :=
    fun _ hs => (measurableObserve hs).nullMeasurableSet (μ := P)
  have hR : Measurable R := Measurable.of_eval fun i => (measurable_pi_apply i.val).comp hobs
  have hG : G () ≤ mΩ := observed_le_completion (P := P) measurableObserve otherSites
  let : SigmaFinite (Pc.trim hG) := (isFiniteMeasure_trim (μ := Pc) hG).toSigmaFinite
  have hm : Pc.map obs = (L : Measure (Path ℂ)) :=
    (map_completion P measurableObserve).trans
      (congrArg (fun l : ProcessLaw ℂ => (l : Measure (Path ℂ))) h.1)
  have hY : Measurable Y :=
    (measurableHarmonic 1).comp ((measurable_pi_apply 0).comp hobs)
  have hYi : Integrable Y Pc :=
    (integrable_const (μ := Pc) (1 : ℝ)).mono' hY.aestronglyMeasurable
      (ae_of_all _ fun _ => norm_phaseHarmonic_le_one 1 _)
  have htests (s : Set (otherSites → ℂ)) (hs : MeasurableSet s) :
      (∫ x in (fun (x : Path ℂ) (i : otherSites) => x i) ⁻¹' s,
        ProbeSpec.phaseHarmonic 1 (x 0) ∂(L : Measure (Path ℂ))) =
      ∫ x in R ⁻¹' s, Y x ∂Pc := by
    rw [← hm]
    exact setIntegral_map ((Measurable.of_eval fun i : otherSites => measurable_pi_apply i.val) hs)
      ((measurableHarmonic 1).comp (measurable_pi_apply 0)).aestronglyMeasurable hobs.aemeasurable
  have hCE := condExpHarmonic h (by simp : otherSites ∈ ({strictPast, otherSites} : Set (Set ℤ))) 1
  change Pc[Y | G ()] =ᵐ[Pc] _ at hCE
  constructor
  · intro hzero
    suffices (0 : Ω → ℂ) =ᵐ[Pc] Pc[Y | G ()] from (this.trans hCE).symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hG hYi
      (fun s _ _ => integrableOn_zero) (fun s hs _ => ?_)
      stronglyMeasurable_const.aestronglyMeasurable
    obtain ⟨t, ⟨u, hu, rfl⟩, hst⟩ := hs
    change (∫ _ in s, (0 : ℂ) ∂Pc) = _
    rw [integral_zero, Measure.restrict_congr_set (show s =ᵐ[Pc] R ⁻¹' u from hst),
      ← htests u hu]
    exact (hzero u hu).symm
  · intro hzero s hs
    rw [htests s hs]
    have hs' : @MeasurableSet Ω (G ()) (R ⁻¹' s) :=
      ⟨R ⁻¹' s, ⟨s, hs, rfl⟩, EventuallyEq.rfl⟩
    rw [← setIntegral_condExp hG hYi hs']
    exact (integral_congr_ae (ae_restrict_of_ae (hCE.trans hzero))).trans (integral_zero _ _)


open AbstractMaskSpec
open ProbabilityTheory
open scoped NNReal

private def multiplierMask (C : ProfiniteInt → ℂ) (hC : Measurable C)
    (hpos : 0 < residueHaar {z | C z ≠ 0}) (D : ProfiniteInt → Circle)
    (hD : Measurable D) : ResidueMask where
  radius z := ‖C z‖₊
  measurable_radius := hC.nnnorm
  live_pos := by simpa only [nnnorm_pos] using hpos
  livePhase z := CommonLiveSpec.unitPart (C z) * D z
  measurable_livePhase := by
    have h : Measurable (fun x : {z // 0 < ‖C z‖₊} => C x / (‖C x‖ : ℂ)) :=
      (hC.comp measurable_subtype_coe).div
        (Complex.continuous_ofReal.measurable.comp (hC.comp measurable_subtype_coe).norm)
    have hu : Measurable (fun x : {z // 0 < ‖C z‖₊} => CommonLiveSpec.unitPart (C x)) := by
      apply Measurable.subtype_mk
      convert h using 1
      funext z
      have hz : C z ≠ 0 := nnnorm_pos.mp z.property
      change (CommonLiveSpec.unitPart (C z) : ℂ) = _
      rw [unitPart_coe, ite_eq_right hz]
    exact hu.mul (hD.comp measurable_subtype_coe)

private theorem scale_multiplierMask (C : ProfiniteInt → ℂ) (hC : Measurable C)
    (hpos : 0 < residueHaar {z | C z ≠ 0}) (D : ProfiniteInt → Circle)
    (hD : Measurable D) (h : ℤ) (z : ProfiniteInt) (u : Circle) :
    let M := multiplierMask C hC hpos D hD
    scaleMasked M h z (maskPhase M (ResidueSpec.translate h z) * u) =
      C (ResidueSpec.translate h z) * ((D (ResidueSpec.translate h z) * u : Circle) : ℂ) := by
  intro M
  have hrad : M.radius (ResidueSpec.translate h z) = ‖C (ResidueSpec.translate h z)‖₊ := rfl
  by_cases hz : C (ResidueSpec.translate h z) = 0
  · simp [AbstractMaskSpec.scaleMasked, hrad, hz]
  have hp : 0 < M.radius (ResidueSpec.translate h z) := by rw [hrad]; exact nnnorm_pos.mpr hz
  have hp' : (‖C (ResidueSpec.translate h z)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  change (((M.radius (ResidueSpec.translate h z) : ℝ≥0) : ℝ) : ℂ) *
    ((AbstractMaskSpec.maskPhase M (ResidueSpec.translate h z) * u : Circle) : ℂ) = _
  rw [AbstractMaskSpec.maskPhase, dite_eq_left hp, hrad]
  change (‖C (ResidueSpec.translate h z)‖ : ℂ) *
    ((CommonLiveSpec.unitPart (C (ResidueSpec.translate h z)) * D (ResidueSpec.translate h z) * u : Circle) : ℂ) = _
  simp only [Circle.coe_mul]
  have hc : (CommonLiveSpec.unitPart (C (ResidueSpec.translate h z)) : ℂ) =
      C (ResidueSpec.translate h z) / (‖C (ResidueSpec.translate h z)‖ : ℂ) := by
    rw [unitPart_coe, ite_eq_right hz]
  rw [hc]
  field_simp

open private measurable_scaleMasked sampleKernel sampleKernel_markov
  measurable_maskedSite from MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AbstractMask
open private map_compProd_sample iid_joinInnovations joinInnovations measurable_joinInnovations
  positionPathLaw sourceBackground_marginal positionPathLaw_moving
  liftMarkedPhase_as_sample measurable_selectMarkedRoots selectMarkedRoots selectRoots
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexAsMask
open private haarMoment scaleMoment from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionalStrength
open private measurable_localFactor from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexAsMask

private theorem haarMasked_zero (C : ProfiniteInt → ℂ) (hC : Measurable C)
    (hpos : 0 < residueHaar {z | C z ≠ 0}) :
    ZeroMaskedHarmonic (maskedModel C .haar) := by
  let M := multiplierMask C hC hpos (fun _ => 1) measurable_const
  have hModel : maskedModel C .haar = haarMaskLaw M := by
    apply ProbabilityMeasure.toMeasure_injective
    have hf : Measurable (fun x : ProfiniteInt × Path Circle =>
        fun h => scaleMasked M h x.1 (x.2 h)) := by
      apply Measurable.of_eval
      intro h
      let eval (x : ProfiniteInt × Path Circle) : ProfiniteInt × Circle := (x.1, x.2 h)
      have heval : Measurable eval := measurable_fst.prodMk ((measurable_pi_apply h).comp measurable_snd)
      exact (measurable_scaleMasked M h).comp (f := eval) heval
    have hg : Measurable (fun x : ProfiniteInt × Path Circle =>
        fun h => C (ResidueSpec.translate h x.1) * (x.2 h : ℂ)) :=
      (measurableMaskRead hC).comp (f := fun x : ProfiniteInt × Path Circle => (x.1, (0 : ℝ), x.2))
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    have hLaw : (haarMaskLaw M : Measure (Path ℂ)) =
        (residueHaar.prod (iid circleHaar : Measure (Path Circle))).map
          (fun x h => scaleMasked M h x.1 (x.2 h)) := by
      refine (ComplexShiftLimits.haarMaskJointLaw_observed M).symm.trans ?_
      change (residueHaar ⊗ₘ sampleKernel (iid circleHaar)
        (fun (x : ProfiniteInt × Path Circle) h => scaleMasked M h x.1 (x.2 h))).map Prod.snd = _
      rw [map_compProd_sample _ _ _ hf, Measure.map_map measurable_snd (measurable_fst.prodMk hf)]
      rfl
    rw [hLaw, maskedModel, ProbabilityMeasure.toMeasure_map]
    change (residueHaar.prod ((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod
      (iid circleHaar : Measure (Path Circle)))).map _ = _
    let t := Prod.map (id : ProfiniteInt → ProfiniteInt)
      (Prod.snd : ℝ × Path Circle → Path Circle)
    have ht : Measurable t := measurable_id.prodMap measurable_snd
    rw [show (fun (x : MarkedPhaseSample) h => C (ResidueSpec.translate h x.1) * (x.2.2 h : ℂ)) =
      (fun (x : ProfiniteInt × Path Circle) h => C (ResidueSpec.translate h x.1) * (x.2 h : ℂ)) ∘ t from rfl,
      ← Measure.map_map hg ht]
    dsimp only [t]
    rw [← Measure.map_prod_map _ _ measurable_id measurable_snd,
      Measure.map_id, Measure.map_snd_prod, measure_univ, one_smul]
    -- Haar invariance removes the phase of the multiplier at each site.
    let rotate (x : ProfiniteInt × Path Circle) :=
      (x.1, fun h => maskPhase M (ResidueSpec.translate h x.1) * x.2 h)
    have hrot : Measurable rotate := measurable_fst.prodMk (Measurable.of_eval fun h =>
      ((AbstractMaskSpec.measurable_maskPhase M).comp
        ((continuous_id.add continuous_const).measurable.comp measurable_fst)).mul
        ((measurable_pi_apply h).comp measurable_snd))
    have hprod : (residueHaar.prod (iid circleHaar : Measure (Path Circle))).map rotate =
        residueHaar.prod (iid circleHaar : Measure (Path Circle)) := by
      ext s hs
      rw [Measure.map_apply hrot hs, Measure.prod_apply (hrot hs), Measure.prod_apply hs]
      apply lintegral_congr
      intro z
      let r (h : ℤ) (u : Circle) := maskPhase M (ResidueSpec.translate h z) * u
      let rot (x : Path Circle) h := r h (x h)
      have hrot' : Measurable rot := Measurable.of_eval fun h =>
        measurable_const.mul (measurable_pi_apply h)
      change (iid circleHaar : Measure (Path Circle)) (rot ⁻¹' (Prod.mk z ⁻¹' s)) = _
      rw [← Measure.map_apply hrot' (measurable_prodMk_left hs)]
      change (Measure.infinitePi fun _ : ℤ => (circleHaar : Measure Circle)).map rot _ = _
      have hm : (Measure.infinitePi fun _ : ℤ => (circleHaar : Measure Circle)).map rot =
          Measure.infinitePi (fun h : ℤ => (circleHaar : Measure Circle).map (r h)) :=
        Measure.infinitePi_map_pi _ (fun _ : ℤ => measurable_const.mul measurable_id)
      rw [hm]
      have eq (h : ℤ) : (circleHaar : Measure Circle).map (r h) = circleHaar :=
        by
          change OrdinaryV89.AffineRecords.circleLaw.map _ = OrdinaryV89.AffineRecords.circleLaw
          let : Measure.IsMulLeftInvariant OrdinaryV89.AffineRecords.circleLaw := by
            unfold OrdinaryV89.AffineRecords.circleLaw
            infer_instance
          exact (measurePreserving_mul_left _ _).map_eq
      simp_rw [eq]
      rfl
    have heq (x : ProfiniteInt × Path Circle) :
        (fun h => scaleMasked M h (rotate x).1 ((rotate x).2 h)) =
          fun h => C (ResidueSpec.translate h x.1) * (x.2 h : ℂ) := by
      funext h
      simpa [rotate] using scale_multiplierMask C hC hpos (fun _ => 1) measurable_const h x.1 (x.2 h)
    rw [← funext heq]
    exact (Measure.map_map hf hrot).symm.trans (congrArg _ hprod)
  rw [hModel]
  have hk := zeroMaskedHarmonic_iff (μ := (haarMaskJointLaw M).map MaskPredictionSpec.haarPath)
    (K := MaskPredictionSpec.haarK M) (L := haarMaskLaw M) (MaskPrediction.haar M).1
  apply hk.mpr
  refine ae_of_all _ fun x => ?_
  change (∫ z, ProbeSpec.phaseHarmonic 1 z ∂haarMaskSiteKernel M 0 (x 0).1) = 0
  rw [ComplexShiftLimits.haarMaskSiteKernelApply]
  change (∫ z, ProbeSpec.phaseHarmonic 1 z ∂
    (circleHaar.map (scaleMasked M 0 (x 0).1) : Measure ℂ)) = 0
  rw [show scaleMasked M 0 (x 0).1 = fun u : Circle =>
       (((M.radius (ResidueSpec.translate 0 (x 0).1) : ℝ≥0) : ℝ) : ℂ) * (u : ℂ) from rfl,
    scaleMoment _ (NNReal.coe_nonneg _), haarMoment (by norm_num : (1 : ℤ) ≠ 0), ite_self]


open private iidDiracOne from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PoweredWord

private theorem oneRootTag : ShiftLimits.LiftingSpec.uniformRoots 1 = diracProba (1 : Circle) := by
  have he : ShiftLimits.LiftingSpec.rootOfUnity 1 = fun _ => 1 := by
    funext j
    have hj : (j : ℕ) = 0 := Nat.lt_one_iff.mp j.isLt
    simp [ShiftLimits.LiftingSpec.rootOfUnity, hj]
  apply ProbabilityMeasure.toMeasure_injective
  have hmap (ν : ProbabilityMeasure (Fin ((1 : Positive) : ℕ))) :
      (ν.map (ShiftLimits.LiftingSpec.rootOfUnity 1) : Measure Circle) = Measure.dirac 1 := by
    rw [ProbabilityMeasure.toMeasure_map, he, Measure.map_const, measure_univ, one_smul]
  exact hmap _

private theorem rootSection_one (z : Circle) : ShiftLimits.LiftingSpec.rootSection 1 z = z := by
  simpa using ShiftLimits.rootSection_pow 1 z

private theorem liftMarked_one (μ : MarkedLaw Circle) : liftMarkedPhase 1 μ = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [liftMarkedPhase_as_sample, oneRootTag, iidDiracOne]
  change ((μ : Measure MarkedPhaseSample).prod (Measure.dirac (1 : Path Circle))).map
    (selectMarkedRoots 1) = _
  rw [Measure.prod_dirac, Measure.map_map (measurable_selectMarkedRoots _) measurable_prodMk_right]
  have heq : (fun x : MarkedPhaseSample => selectMarkedRoots 1 (x, (1 : Path Circle))) = id := by
    funext x
    change (x.1, x.2.1, fun h => ShiftLimits.LiftingSpec.rootSection 1 (x.2.2 h) * 1) = x
    simp [rootSection_one]
  change (μ : Measure MarkedPhaseSample).map
    (fun x => selectMarkedRoots 1 (x, (1 : Path Circle))) = _
  rw [heq, Measure.map_id]

private theorem movingMaskedLaw (C : ProfiniteInt → ℂ) (hC : Measurable C)
    (hpos : 0 < residueHaar {z | C z ≠ 0}) (χ : ModelCharacter) (w : Phase)
    (d : Positive) (β : ℝ) (ρ : MaskNoise) :
    let M := multiplierMask C hC hpos (localFactor χ w) (measurable_localFactor χ w)
    let m := TopLawSpec.PhaseModel.moving d β
    maskedModel C (.moving 1 χ w d β ρ.val) =
      maskLaw M 1 ρ m.degree (ComplexAsMaskSpec.complexTopLaw m) := by
  intro M m
  let ξ := (positionPathLaw m : Measure (ℝ × Path Circle))
  let B := residueHaar.prod (ξ.map Prod.snd)
  let G := (iid ρ.val : Measure (Path Circle))
  let I := iid (maskInnovation 1 ρ)
  let F (x : MaskBackground × Path (Circle × Circle)) (h : ℤ) :=
    maskedSite M 1 h x.1 (x.2 h).1 (x.2 h).2
  have hF : Measurable F := by
    apply Measurable.of_eval
    intro h
    let g (p : MaskBackground × Path (Circle × Circle)) : MaskBackground × (Circle × Circle) :=
      (p.1, p.2 h)
    have hg : Measurable g := measurable_fst.prodMk ((measurable_pi_apply h).comp measurable_snd)
    exact (measurable_maskedSite M 1 h).comp (f := g) hg
  have hbase :
      (maskBackgroundKernel m.degree ∘ₘ (ComplexAsMaskSpec.complexTopLaw m : Measure Circle)) = B := by
    calc
      _ = ((ComplexAsMaskSpec.complexTopLaw m : Measure Circle) ⊗ₘ
          maskBackgroundKernel m.degree).snd := (Measure.snd_compProd _ _).symm
      _ = (ComplexAsMaskSpec.sourceBackground m : Measure (Circle × MaskBackground)).snd :=
        congrArg Measure.snd (ComplexShiftLimits.sourceBackground m).symm
      _ = _ := sourceBackground_marginal m
  have hMask : (maskLaw M 1 ρ m.degree (ComplexAsMaskSpec.complexTopLaw m) : Measure (Path ℂ)) =
      (B.prod (I : Measure (Path (Circle × Circle)))).map F := by
    rw [← ComplexShiftLimits.maskJointLaw_observed]
    have he := (ComplexShiftLimits.maskDisintegration M 1 ρ m.degree).2.1
      (ComplexAsMaskSpec.complexTopLaw m)
    rw [he.2.2.2, hbase]
    unfold Measure.snd
    change (B ⊗ₘ sampleKernel I F).map Prod.snd = _
    rw [map_compProd_sample _ _ _ hF, Measure.map_map measurable_snd (measurable_fst.prodMk hF)]
    rfl
  let attach (g : Path Circle) := joinInnovations (g, (1 : Path Circle))
  have hAttach : Measurable attach :=
    measurable_joinInnovations.comp (measurable_id.prodMk measurable_const)
  have hI : (I : Measure (Path (Circle × Circle))) = G.map attach := by
    calc
      _ = (G.prod (iid (ShiftLimits.LiftingSpec.uniformRoots 1) : Measure (Path Circle))).map
          joinInnovations := (iid_joinInnovations ρ.val (ShiftLimits.LiftingSpec.uniformRoots 1)).symm
      _ = _ := by
        rw [oneRootTag, iidDiracOne]
        change (G.prod (Measure.dirac (1 : Path Circle))).map joinInnovations = _
        rw [Measure.prod_dirac, Measure.map_map measurable_joinInnovations measurable_prodMk_right]
        rfl
  have hProd := Measure.map_prod_map B G
    (measurable_id : Measurable (id : MaskBackground → MaskBackground)) hAttach
  rw [Measure.map_id, ← hI] at hProd
  apply ProbabilityMeasure.toMeasure_injective
  rw [hMask, hProd, Measure.map_map hF (measurable_id.prodMap hAttach)]
  let forget (p : ProfiniteInt × ((ℝ × Path Circle) × Path Circle)) :
      MaskBackground × Path Circle := ((p.1, p.2.1.2), p.2.2)
  have hforget : Measurable forget :=
    (measurable_fst.prodMk measurable_snd.fst.snd).prodMk measurable_snd.snd
  have hforgetLaw : (residueHaar.prod (ξ.prod G)).map forget = B.prod G := by
    let drop := Prod.map (id : ProfiniteInt → ProfiniteInt)
      (Prod.map (Prod.snd : ℝ × Path Circle → Path Circle) (id : Path Circle → Path Circle))
    have hdrop : Measurable drop := measurable_id.prodMap (measurable_snd.prodMap measurable_id)
    change (residueHaar.prod (ξ.prod G)).map (MeasurableEquiv.prodAssoc.symm ∘ drop) = _
    rw [← Measure.map_map (MeasurableEquiv.measurable _) hdrop]
    dsimp only [drop]
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_snd.prodMap measurable_id),
      Measure.map_id, ← Measure.map_prod_map _ _ measurable_snd measurable_id,
      Measure.map_id, ← Measure.prodAssoc_prod]
    exact MeasurableEquiv.map_symm_map _
  rw [← hforgetLaw, Measure.map_map (hF.comp (measurable_id.prodMap hAttach)) hforget]
  rw [maskedModel, ProbabilityMeasure.toMeasure_map]
  change (liftMarkedPhase 1 (poweredPhaseMarkedLaw χ w
    (PolynomialSpec.polynomialPhasePositionLaw d β) ρ.val) : Measure MarkedPhaseSample).map _ = _
  rw [liftMarked_one, ← positionPathLaw_moving d β]
  change ((residueHaar.prod (ξ.prod G)).map _).map _ = _
  rw [Measure.map_map (measurableMaskRead hC) (measurablePoweredPhaseSample χ w)]
  congr 1
  funext p h
  change C (ResidueSpec.translate h p.1) * (poweredPhaseWord χ w p.1 p.2.1.2 p.2.2 h : ℂ) =
    scaleMasked M h p.1
      (ShiftLimits.LiftingSpec.rootSection 1
        (maskPhase M (ResidueSpec.translate h p.1) * p.2.1.2 h * p.2.2 h) * 1)
  rw [rootSection_one, mul_one, mul_assoc]
  simpa only [PhaseModelSpec.poweredPhaseWord, ResidueSpec.localFactorPath, mul_assoc, M] using
    (scale_multiplierMask C hC hpos (localFactor χ w) (measurable_localFactor χ w)
      h p.1 (p.2.1.2 h * p.2.2 h)).symm


open private pair_measurable measurable_rootedBackground from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskPrediction

private theorem movingMasked_fourier_zero (C : ProfiniteInt → ℂ) (hC : Measurable C)
    (hpos : 0 < residueHaar {z | C z ≠ 0}) (χ : ModelCharacter) (w : Phase)
    (d : Positive) (β : ℝ) (ρ : MaskNoise)
    (hzero : ZeroMaskedHarmonic (maskedModel C (.moving 1 χ w d β ρ.val))) :
    NoiseSpec.fourierMoment ρ.val 1 = 0 := by
  classical
  let M := multiplierMask C hC hpos (localFactor χ w) (measurable_localFactor χ w)
  let m := TopLawSpec.PhaseModel.moving d β
  let τ := ComplexAsMaskSpec.complexTopLaw m
  let Q := maskJointLaw M 1 ρ m.degree τ
  let read := MaskPredictionSpec.rootedPath ∘ (Prod.snd : Circle × (MaskBackground × Path ℂ) → _)
  let μ := Q.map read
  let P : Measure (Path ((ProfiniteInt × Circle) × ℂ)) := μ
  let Z (x : Path ((ProfiniteInt × Circle) × ℂ)) := (x 0).1.1
  have hpred := (MaskPrediction.rooted M 1 ρ m.degree τ).1
  rw [movingMaskedLaw C hC hpos χ w d β ρ] at hzero
  have hzero' := (zeroMaskedHarmonic_iff hpred).mp hzero
  let event : Set ProfiniteInt := {z | C z ≠ 0}
  have hZ : Measurable Z := (measurable_pi_apply (0 : ℤ)).fst.fst
  have hread : Measurable read := by
    exact (pair_measurable measurable_rootedBackground).comp measurable_snd
  have hres : P.map Z = residueHaar := by
    change ((Q : Measure _).map read).map Z = _
    rw [Measure.map_map hZ hread]
    have heq : Z ∘ read = ((Prod.fst : MaskBackground → ProfiniteInt) ∘
        (Prod.fst : MaskBackground × Path ℂ → MaskBackground)) ∘ Prod.snd := by
      funext x
      simp [Z, read, MaskPredictionSpec.rootedPath, MaskStationarySpec.maskBackgroundPath,
        ShiftLimits.ProcessSpec.pairPaths, ResidueSpec.translate, ResidueSpec.diagonal, Function.comp_def]
    rw [heq, ← Measure.map_map (measurable_fst.comp measurable_fst) measurable_snd,
      ← Measure.map_map measurable_fst measurable_fst]
    change (((Q : Measure (Circle × (MaskBackground × Path ℂ))).snd).fst).map Prod.fst = _
    rw [((ComplexShiftLimits.maskDisintegration M 1 ρ m.degree).2.1 τ).2.2.2,
      Measure.fst_compProd, ← Measure.snd_compProd, ← ComplexShiftLimits.sourceBackground m]
    change ((ComplexAsMaskSpec.sourceBackground m : Measure (Circle × MaskBackground)).map
      Prod.snd).map Prod.fst = _
    rw [sourceBackground_marginal, Measure.map_fst_prod, measure_univ, one_smul]
  by_contra hn
  let Zc : NullMeasurableSpace (Path ((ProfiniteInt × Circle) × ℂ)) P → ProfiniteInt :=
    fun x => Z x
  have hnull : ∀ᵐ x ∂P.completion, Zc x ∉ event := by
    filter_upwards [hzero'] with x hx hxLive
    have hz : C (Z x) ≠ 0 := hxLive
    let b : MaskBackground := (Z x, fun i => (x i).1.2)
    change (∫ z, ProbeSpec.phaseHarmonic 1 z ∂maskSiteKernel M 1 ρ 0 b) = 0 at hx
    rw [ComplexShiftLimits.maskSiteKernelApply] at hx
    change (∫ z, ProbeSpec.phaseHarmonic 1 z ∂
      ((NoiseSpec.liftLaw 1 (NoiseSpec.rotateLaw
        (maskPhase M (ResidueSpec.translate 0 b.1) * b.2 0) ρ.val)).map (scaleMasked M 0 b.1) : Measure ℂ)) = 0 at hx
    rw [show scaleMasked M 0 b.1 = fun u : Circle =>
        (((M.radius (ResidueSpec.translate 0 b.1) : ℝ≥0) : ℝ) : ℂ) * (u : ℂ) from rfl,
      scaleMoment _ (NNReal.coe_nonneg _)] at hx
    have htrans : ResidueSpec.translate 0 b.1 = Z x := by simp [ResidueSpec.translate, ResidueSpec.diagonal, b]
    have hr : ((M.radius (ResidueSpec.translate 0 b.1) : ℝ≥0) : ℝ) ≠ 0 := by
      rwa [htrans, show ((M.radius (Z x) : ℝ≥0) : ℝ) = ‖C (Z x)‖ from rfl, norm_ne_zero_iff]
    rw [ite_eq_right hr, NoiseSymmetry.fourierMoment_liftLaw] at hx
    simp only [show (↑(↑(1 : Positive) : ℕ) : ℤ) = 1 from rfl,
      one_dvd, ite_true, Int.ediv_one] at hx
    rw [NoiseSymmetry.fourierMoment_rotateLaw _ _ 1, zpow_one] at hx
    exact (mul_ne_zero (Circle.coe_ne_zero _) hn) hx
  have hmeas : MeasurableSet event := (hC (measurableSet_singleton 0)).compl
  have hc : Measurable Zc := fun _ hs => (hZ hs).nullMeasurableSet (μ := P)
  have hmass : P.completion (Zc ⁻¹' event) = 0 := by
    refine measure_mono_null (μ := P.completion) ?_ (ae_iff.mp hnull)
    intro x hx hnot
    exact hnot hx
  rw [← Measure.map_apply hc hmeas] at hmass
  change (@Measure.map (NullMeasurableSpace _ P) ProfiniteInt _ _ Z P.completion) event = 0 at hmass
  rw [map_completion P hZ, hres] at hmass
  exact hpos.ne' hmass

open private moving_lift powered_repr haar_law from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseMarginals
open private liftProcessLaw_one from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ExactPowers
open private iid_vanishing from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.StrongHarmonics

private theorem vanishingMovingOne (χ : ModelCharacter) (w : Phase)
    (d : Positive) (β : ℝ) (ρ : ProbabilityMeasure Circle)
    (hzero : NoiseSpec.fourierMoment ρ 1 = 0) :
    StrongHarmonicsSpec.VanishingHarmonic (PhaseModelSpec.phaseModelLaw (.moving 1 χ w d β ρ)) 1 := by
  classical
  rw [moving_lift, liftProcessLaw_one]
  apply (vanishing_iff_moments _ _).mpr
  intro H hH a
  let c := Function.update a 0 1
  have hc : c 0 = 1 := Function.update_self 0 1 a
  have he := (powered_repr χ w (PolynomialSpec.polynomialPhasePositionLaw d β)
    (Or.inr ⟨d, β, rfl⟩) ρ).2.2
  have hm := ShiftLimits.processMoment_eq_zero_of_fourierMoment_eq_zero (i := (0 : ℤ))
    (a := c) he (Finset.mem_insert_self 0 H) (by simpa only [hc] using hzero)
  convert hm using 1
  apply integral_congr_ae
  filter_upwards with x
  change (x 0 : ℂ) ^ (↑(1 : Positive) : ℕ) * ShiftLimits.MomentsSpec.circleMonomial H a x =
    ShiftLimits.MomentsSpec.circleMonomial (insert 0 H) c x
  unfold ShiftLimits.MomentsSpec.circleMonomial
  rw [Finset.prod_insert hH, hc]
  simp only [show (↑(1 : Positive) : ℕ) = 1 from rfl, pow_one, zpow_one]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by
    have hi0 : i ≠ 0 := fun e => hH (e ▸ hi)
    simp [c, hi0]

theorem nonexactCharacterTest : nonexactCharacterTestStatement := by
  classical
  intro ι _ f hf hr v F hL hne
  by_cases hExact : ApproximationSpec.exactPowers F = {0}
  swap
  · exact positiveExactStrong hne hExact
  obtain ⟨L, hL⟩ := hL
  obtain ⟨N, hN⟩ := ((TowerHaar.towerHaar F).2.2 hExact).1
  let C := residueMultiplier f v
  have hC : Measurable C := measurableMultiplier f v
  have hpos : 0 < residueHaar {z | C z ≠ 0} := by
    obtain ⟨δ, hδ, hd⟩ := CommonCorrection.density f hf hr v
    have heq : {z | C z ≠ 0} =
        {z | ∀ i, PowerCorrectionSpec.residueCorrection
          (PowerCorrectionSpec.canonicalCorrection (f i)) (ResidueSpec.translate 0 z) ≠ 0} := by
      ext z
      change CommonCorrection.liveProduct v (fun i => PowerCorrectionSpec.residueCorrection
        (PowerCorrectionSpec.canonicalCorrection (f i)) z) ≠ 0 ↔ _
      rw [CommonCorrection.liveProduct_ne_zero_iff]
      simp [ResidueSpec.translate, ResidueSpec.diagonal]
    rw [heq]
    apply pos_iff_ne_zero.mpr
    intro hnull
    have hh := (hd 0).1
    unfold Measure.real at hh
    rw [hnull, ENNReal.toReal_zero] at hh
    exact hδ.ne' hh.symm
  have hHaar : ZeroMaskedHarmonic L :=
    (maskedModel_eq_limit f hf hr v L hL N .haar hN) ▸ haarMasked_zero C hC hpos
  apply strongCharacterTest
  suffices h : ∀ X ∈ shiftLimitSet F.circleExtend, StrongHarmonicsSpec.VanishingHarmonic X 1 by
    simpa only [show (↑(1 : Positive) : ℕ) = 1 from rfl, pow_one] using (StrongHarmonics.strongHarmonics F 1).mp h
  intro X hX
  obtain ⟨M, hM⟩ := hX
  obtain ⟨σ, a, _, hIndex, ha, rfl, hMarked, hData⟩ := phaseNecessity F M X hM
  cases a with
  | haar => rw [haar_law]; exact iid_vanishing 1
  | fixed r χ w t η =>
    have hm : ((r : ℕ) : ℤ) ∈ ApproximationSpec.exactPowers F :=
      ⟨χ, w, t, by simpa only [zpow_natCast] using hData.1⟩
    rw [hExact, Set.mem_singleton_iff] at hm
    exact (r.ne_zero (by exact_mod_cast hm)).elim
  | moving r χ w d β ρ =>
    by_cases hr1 : r = 1
    · subst r
      have he := maskedModel_eq_limit f hf hr v L hL (M ∘ σ) (.moving 1 χ w d β ρ) hMarked
      exact vanishingMovingOne χ w d β ρ
        (movingMasked_fourier_zero C hC hpos χ w d β ⟨ρ, ha.2.2⟩ (he.symm ▸ hHaar))
    · apply harmonicOfPowerIndex
      rw [← hIndex]
      exact fun hr' => hr1 (PNat.coe_injective hr')

end
end ComplexShiftLimits
