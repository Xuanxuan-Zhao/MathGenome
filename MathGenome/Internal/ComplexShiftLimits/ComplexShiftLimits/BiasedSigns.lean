import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.BiasedSigns
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JumpRealization
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.FactorMoments
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal BigOperators

namespace ComplexShiftLimits
noncomputable section

open BiasedSignsSpec
open ShiftLimits.ProcessSpec (circleHaar iid)
open ShiftLimits.MomentsSpec (fourierMoment processMoment circleMonomial)
open PhaseModelSpec (phaseModelLaw poweredPhaseMarkedLaw)
open PolynomialSpec
open private compoundPoisson_moment continuous_circle_power from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JumpRealization
open private probability_map_comp from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open private uniformAngle_character from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TwistLimits

set_option backward.isDefEq.respectTransparency false

private theorem sign_moment (a : unitInterval) (k : ℤ) :
    fourierMoment (signLaw a) k = if Even k then 1 else ((1 - 2 * (a : ℝ) : ℝ) : ℂ) := by
  classical
  change (∫ z : Circle, (z : ℂ) ^ k ∂bernoulliMeasure (-1 : Circle) 1 a) = _
  rw [integral_bernoulliMeasure]
  simp only [Circle.coe_neg, Circle.coe_one, one_zpow, neg_one_zpow_eq_ite]
  split_ifs
  · simp [Complex.real_smul]
  · simp [Complex.real_smul]
    ring

private theorem point_moment (z : Circle) (k : ℤ) :
    fourierMoment (phasePoint z) k = (z : ℂ) ^ k := by
  exact integral_dirac (f := fun x : Circle => (x : ℂ) ^ k) z

theorem poissonSign : poissonSignStatement := by
  intro a ha
  have hpos : 0 < 1 - 2 * (a : ℝ) := by linarith
  have hle : 1 - 2 * (a : ℝ) ≤ 1 := by linarith [a.2.1]
  have hr : (signChangeRate a : ℝ) = -Real.log (1 - 2 * (a : ℝ)) / 2 := by
    apply Real.coe_toNNReal
    linarith [Real.log_nonpos hpos.le hle]
  have hl : JumpRealizationSpec.compoundPoisson (signChangeRate a) (phasePoint (-1)) =
      signLaw a := by
    apply (ShiftLimits.circleLaw_eq_iff_fourierMoments _ _).2
    intro k
    change fourierMoment (JumpRealizationSpec.compoundPoisson (signChangeRate a) (phasePoint (-1))) k =
      fourierMoment (signLaw a) k
    rw [compoundPoisson_moment, point_moment, sign_moment]
    simp only [Circle.coe_neg, Circle.coe_one, neg_one_zpow_eq_ite]
    split_ifs
    · simp
    · rw [show ((signChangeRate a : ℝ≥0) : ℂ) =
            ((-Real.log (1 - 2 * (a : ℝ)) / 2 : ℝ) : ℂ) from congrArg Complex.ofReal hr]
      rw [show ((-Real.log (1 - 2 * (a : ℝ)) / 2 : ℝ) : ℂ) * (-1 - 1) =
          (Real.log (1 - 2 * (a : ℝ)) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, Real.exp_log hpos]
  refine ⟨hr, hl, ?_⟩
  change fourierMoment (JumpRealizationSpec.compoundPoisson (signChangeRate a) (phasePoint (-1))) 1 = _
  rw [hl, sign_moment]
  simp

theorem rotatedSign : rotatedSignStatement := by
  intro a
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (fun z : Circle => -1 * z)
    (bernoulliMeasure (-1 : Circle) 1 (reflectBias a)) = bernoulliMeasure (-1 : Circle) 1 a
  rw [map_bernoulliMeasure]
  have hh : (-1 : Circle) * -1 = 1 := by
    apply Subtype.ext
    simp
  rw [hh, mul_one]
  simp only [bernoulliMeasure_def]
  have hrs : unitInterval.symm (reflectBias a) = a := Subtype.ext (sub_sub_cancel 1 (a : ℝ))
  rw [hrs, add_comm]
  rfl

private theorem angles_one : ResidueSpec.principalAngle (1 : ShiftSpec.Phase) = 0 := by
  funext p
  change Complex.arg 1 = 0
  exact Complex.arg_one

private theorem one_admissible : ResidueSpec.AdmissiblePhase (1 : ShiftSpec.Phase) := by
  unfold ResidueSpec.AdmissiblePhase ResidueSpec.SquareSummablePrimeWeights
  rw [angles_one]
  simp

private theorem trivial_localCharacter (z : ResidueSpec.ProfiniteInt) :
    ResidueSpec.localCharacter trivialCharacter z = 1 := by
  unfold ResidueSpec.localCharacter
  dsimp only
  split
  · apply Subtype.ext
    change (1 : DirichletCharacter ℂ 1) _ = 1
    apply MulChar.one_apply
    assumption
  · rfl

private theorem trivial_localFactorPath :
    ∀ᵐ z ∂ResidueSpec.residueHaar, ResidueSpec.localFactorPath trivialCharacter 1 z = 1 := by
  have hzero (n : ℕ) : ResidueSpec.centredPrimeSum 0 n = 0 := by
    funext z
    simp [ResidueSpec.centredPrimeSum]
  have ht : TendstoInMeasure ResidueSpec.residueHaar
      (ResidueSpec.centredPrimeSum 0) atTop 0 := by
    rw [show ResidueSpec.centredPrimeSum 0 = fun _ => 0 from funext hzero]
    exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall fun _ => tendsto_const_nhds)
  have hd : ∃ f : ResidueSpec.ProfiniteInt → ℝ, Measurable f ∧
      TendstoInMeasure ResidueSpec.residueHaar (ResidueSpec.centredPrimeSum 0) atTop f :=
    ⟨0, measurable_const, ht⟩
  have hae : ResidueSpec.centredSeries 0 =ᵐ[ResidueSpec.residueHaar] 0 := by
    rw [ResidueSpec.centredSeries, dite_eq_left hd]
    exact tendstoInMeasure_ae_unique hd.choose_spec.2 ht
  have hshift (h : ℤ) : ∀ᵐ z ∂ResidueSpec.residueHaar,
      ResidueSpec.centredSeries 0 (ResidueSpec.translate h z) = 0 := by
    have hm : MeasurePreserving (ResidueSpec.translate h) ResidueSpec.residueHaar
        ResidueSpec.residueHaar := measurePreserving_add_right _ _
    exact hm.quasiMeasurePreserving.ae hae
  filter_upwards [ae_all_iff.2 hshift] with z hz
  funext h
  rw [ResidueSpec.localFactorPath, ResidueSpec.localFactor, trivial_localCharacter, angles_one,
    hz h, Circle.exp_zero, one_mul]
  rfl

private theorem haar_moment (k : ℤ) :
    fourierMoment circleHaar k = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst k
    exact ShiftLimits.fourierMoment_zero _
  let z := Circle.exp (Real.pi / (k : ℝ))
  let : (circleHaar : Measure Circle).IsMulLeftInvariant := by
    change OrdinaryV89.AffineRecords.circleLaw.IsMulLeftInvariant
    unfold OrdinaryV89.AffineRecords.circleLaw
    infer_instance
  have hz : (z : ℂ) ^ k = -1 := by
    rw [← Circle.coe_zpow, ← Circle.exp_intCast_mul]
    rw [mul_div_cancel₀ _ (by exact_mod_cast hk : (k : ℝ) ≠ 0)]
    simp
  have he := integral_mul_left_eq_self (μ := (circleHaar : Measure Circle))
    (fun x : Circle => (x : ℂ) ^ k) z
  simp only [Circle.coe_mul, mul_zpow, hz, integral_const_mul] at he
  change (∫ x : Circle, (x : ℂ) ^ k ∂(circleHaar : Measure Circle)) = 0
  linear_combination -he / 2

private theorem angle_to_haar : uniformAngle.map Circle.exp = circleHaar := by
  apply (ShiftLimits.circleLaw_eq_iff_fourierMoments _ _).2
  intro k
  change fourierMoment (uniformAngle.map Circle.exp) k = fourierMoment circleHaar k
  rw [haar_moment]
  change (∫ z : Circle, (z : ℂ) ^ k ∂(uniformAngle.map Circle.exp : Measure Circle)) = _
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map Circle.exp.continuous.measurable.aemeasurable
      (continuous_circle_power k).aestronglyMeasurable]
  exact uniformAngle_character k

private abbrev constantPath (v : Circle) : ShiftSpec.Path Circle := fun _ => v

private theorem measurable_constantPath : Measurable constantPath :=
  Measurable.of_eval fun _ => measurable_id

private theorem degree_one_marginal :
    (polynomialPhasePositionLaw 1 0).map Prod.snd = circleHaar.map constantPath := by
  let A : (Fin 1 → ℝ) → ℝ := fun θ => θ 0
  have hA : Measurable A := measurable_pi_apply 0
  have hc : ∀ (u : ℝ) (θ : Fin 1 → ℝ),
      PolynomialSpec.polynomialPhasePath 1 0 u θ = constantPath (Circle.exp (A θ)) := by
    intro u θ
    funext h
    change Circle.exp ((∑ i : Fin 1, θ i * (h : ℝ) ^ i.val) +
      leadingPhaseCoefficient 1 0 u * (h : ℝ) ^ (1 : ℕ)) = _
    simp [PolynomialSpec.leadingPhaseCoefficient, A]
  have hm : Measurable (fun x : ℝ × (Fin 1 → ℝ) => (x.1, PolynomialSpec.polynomialPhasePath 1 0 x.1 x.2)) := by
    simp only [hc]
    exact measurable_fst.prodMk
      (measurable_constantPath.comp (Circle.exp.continuous.measurable.comp (hA.comp measurable_snd)))
  apply ProbabilityMeasure.toMeasure_injective
  simp only [PolynomialSpec.polynomialPhasePositionLaw, ProbabilityMeasure.toMeasure_map]
  refine (Measure.map_map measurable_snd hm).trans ?_
  have he : (Prod.snd ∘ (fun x : ℝ × (Fin 1 → ℝ) =>
      (x.1, PolynomialSpec.polynomialPhasePath 1 0 x.1 x.2))) =
      constantPath ∘ Circle.exp ∘ A ∘ Prod.snd := funext fun x => hc x.1 x.2
  rw [he]
  let L : Measure (Fin 1 → ℝ) := Measure.pi fun _ => (uniformAngle : Measure ℝ)
  let U : Measure ℝ := (unitIntervalUniform : Measure ℝ)
  change Measure.map ((constantPath ∘ Circle.exp ∘ A) ∘ Prod.snd) (U.prod L) = _
  rw [← Measure.map_map (measurable_constantPath.comp
    (Circle.exp.continuous.measurable.comp hA)) measurable_snd]
  rw [measurePreserving_snd.map_eq]
  refine (Measure.map_map (measurable_constantPath.comp
    Circle.exp.continuous.measurable) hA).symm.trans ?_
  have hEval : Measure.map A L = (uniformAngle : Measure ℝ) :=
    (measurePreserving_eval (μ := fun _ : Fin 1 => (uniformAngle : Measure ℝ)) 0).map_eq
  rw [hEval, ← Measure.map_map measurable_constantPath Circle.exp.continuous.measurable]
  exact congrArg (Measure.map constantPath) (congrArg ProbabilityMeasure.toMeasure angle_to_haar)

private theorem powered_observed (ρ : ProbabilityMeasure Circle) :
    (poweredPhaseMarkedLaw trivialCharacter 1 (polynomialPhasePositionLaw 1 0) ρ).map
      (fun x => x.2.2) =
    ShiftLimits.StructureSpec.representedLaw
      (ShiftLimits.SharedSignLawSpec.constantPhaseLaw circleHaar) ρ := by
  let P := polynomialPhasePositionLaw 1 0
  let G := iid ρ
  let B := (P : Measure (ℝ × ShiftSpec.Path Circle)).prod (G : Measure (ShiftSpec.Path Circle))
  let F : (ℝ × ShiftSpec.Path Circle) × ShiftSpec.Path Circle → ShiftSpec.Path Circle :=
    fun x => ShiftLimits.StructureSpec.multiplyPaths (x.1.2, x.2)
  have hm : Measurable (ShiftLimits.StructureSpec.multiplyPaths :
      ShiftSpec.Path Circle × ShiftSpec.Path Circle → ShiftSpec.Path Circle) :=
    Measurable.of_eval fun h => ((measurable_pi_apply h).comp measurable_fst).mul
      ((measurable_pi_apply h).comp measurable_snd)
  have hF : Measurable F := hm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (fun x : PhaseModelSpec.MarkedPhaseSample => x.2.2)
    (Measure.map (fun x : ResidueSpec.ProfiniteInt × ((ℝ × ShiftSpec.Path Circle) × ShiftSpec.Path Circle) =>
      (x.1, x.2.1.1, PhaseModelSpec.poweredPhaseWord trivialCharacter 1 x.1 x.2.1.2 x.2.2))
      (ResidueSpec.residueHaar.prod B)) = _
  rw [Measure.map_map measurable_snd.snd (measurablePoweredPhaseSample trivialCharacter 1)]
  calc
    _ = Measure.map (F ∘ Prod.snd) (ResidueSpec.residueHaar.prod B) := by
      apply Measure.map_congr
      filter_upwards [Measure.quasiMeasurePreserving_fst (ν := B) |>.ae trivial_localFactorPath]
        with x hx
      funext h
      have hh : ResidueSpec.localFactorPath trivialCharacter 1 x.1 h = 1 :=
        congrFun hx h
      simp [PhaseModelSpec.poweredPhaseWord, hh, F, ShiftLimits.StructureSpec.multiplyPaths]
    _ = Measure.map F B := by
      rw [← Measure.map_map hF measurable_snd, measurePreserving_snd.map_eq]
    _ = _ := by
      change Measure.map (ShiftLimits.StructureSpec.multiplyPaths ∘ Prod.map Prod.snd id) B = _
      rw [← Measure.map_map hm (measurable_snd.prodMap measurable_id)]
      dsimp only [B]
      rw [← Measure.map_prod_map _ _ measurable_snd measurable_id, Measure.map_id]
      have hP : (P : Measure (ℝ × ShiftSpec.Path Circle)).map Prod.snd =
          (ShiftLimits.SharedSignLawSpec.constantPhaseLaw circleHaar : Measure (ShiftSpec.Path Circle)) :=
        congrArg ProbabilityMeasure.toMeasure degree_one_marginal
      rw [hP]
      rfl

private theorem represented_moment (ρ : ProbabilityMeasure Circle) (H : Finset ℤ) (a : ℤ → ℤ) :
    processMoment (ShiftLimits.StructureSpec.representedLaw
      (ShiftLimits.SharedSignLawSpec.constantPhaseLaw circleHaar) ρ) H a =
      (if ∑ i ∈ H, a i = 0 then 1 else 0) * ∏ i ∈ H, fourierMoment ρ (a i) := by
  classical
  have hm := ShiftLimits.processMoment_representedLaw
    (ShiftLimits.SharedSignLawSpec.constantPhaseLaw circleHaar) ρ H a
  change processMoment (ShiftLimits.StructureSpec.representedLaw
    (ShiftLimits.SharedSignLawSpec.constantPhaseLaw circleHaar) ρ) H a =
    processMoment (ShiftLimits.SharedSignLawSpec.constantPhaseLaw circleHaar) H a *
      ∏ i ∈ H, fourierMoment ρ (a i) at hm
  rw [hm]
  clear hm
  congr 1
  rw [ShiftLimits.MomentsSpec.processMoment, ShiftLimits.SharedSignLawSpec.constantPhaseLaw,
    ProbabilityMeasure.toMeasure_map,
    integral_map measurable_constantPath.aemeasurable
      (ShiftLimits.continuous_circleMonomial H a).aestronglyMeasurable]
  change (∫ v : Circle, ∏ i ∈ H, (v : ℂ) ^ a i ∂(circleHaar : Measure Circle)) = _
  have hpow (v : Circle) : (∏ i ∈ H, (v : ℂ) ^ a i) = (v : ℂ) ^ (∑ i ∈ H, a i) := by
    induction H using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih,
        zpow_add₀ (Circle.coe_ne_zero v)]
  simp only [hpow]
  exact haar_moment _

private theorem moving_observed (r : ShiftSpec.Positive) (ρ : ProbabilityMeasure Circle) :
    phaseModelLaw (.moving r trivialCharacter 1 1 0 ρ) =
      NoiseSpec.liftProcessLaw r (ShiftLimits.StructureSpec.representedLaw
        (ShiftLimits.SharedSignLawSpec.constantPhaseLaw circleHaar) ρ) := by
  let μ := poweredPhaseMarkedLaw trivialCharacter 1 (polynomialPhasePositionLaw 1 0) ρ
  have hobs := liftMarkedPhaseObserved r μ
  change (PhaseModelSpec.liftMarkedPhase r μ).map (fun x => x.2.2) =
    NoiseSpec.liftProcessLaw r (μ.map (fun x => x.2.2)) at hobs
  exact hobs.trans (congrArg (NoiseSpec.liftProcessLaw r) (powered_observed ρ))

private theorem moving_sign_order_one (a : unitInterval) :
    phaseModelLaw (.moving 1 trivialCharacter 1 1 0 (signLaw a)) = sharedSignLaw a := by
  rw [moving_observed]
  apply (ShiftLimits.processLaw_eq_iff_moments _ _).2
  intro H e
  have hm := NoiseSymmetry.processMoment_liftProcessLaw 1 (sharedSignLaw a) H e
  change processMoment (NoiseSpec.liftProcessLaw 1 (sharedSignLaw a)) H e =
    processMoment (sharedSignLaw a) H e
  simpa using hm

theorem fairSignModel : fairSignModelStatement := by
  classical
  change phaseModelLaw (.moving 2 trivialCharacter 1 1 0 (phasePoint 1)) = sharedSignLaw halfBias
  rw [moving_observed]
  apply (ShiftLimits.processLaw_eq_iff_moments _ _).2
  intro H e
  let Y := ShiftLimits.SharedSignLawSpec.constantPhaseLaw circleHaar
  let ν := ShiftLimits.StructureSpec.representedLaw Y (phasePoint 1)
  change processMoment (NoiseSpec.liftProcessLaw 2 ν) H e =
    processMoment (ShiftLimits.StructureSpec.representedLaw Y (signLaw halfBias)) H e
  have hl := NoiseSymmetry.processMoment_liftProcessLaw 2 ν H e
  change processMoment (NoiseSpec.liftProcessLaw 2 ν) H e =
    (if ∀ i ∈ H, (2 : ℤ) ∣ e i then processMoment ν H (fun i => e i / 2) else 0) at hl
  rw [hl]
  dsimp only [ν, Y]
  rw [represented_moment, represented_moment]
  simp only [point_moment, Circle.coe_one, one_zpow, Finset.prod_const_one, mul_one, sign_moment]
  have hmean : ((1 - 2 * (halfBias : ℝ) : ℝ) : ℂ) = 0 := by norm_num [halfBias]
  rw [hmean]
  by_cases h : ∀ i ∈ H, (2 : ℤ) ∣ e i
  · have hprod : (∏ i ∈ H, (if Even (e i) then (1 : ℂ) else 0)) = 1 :=
      Finset.prod_eq_one fun i hi => ite_eq_left (even_iff_two_dvd.2 (h i hi))
    have hsum : (∑ i ∈ H, e i) = 2 * (∑ i ∈ H, e i / 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => (Int.mul_ediv_cancel' (h i hi)).symm
    rw [ite_eq_left h, hprod, mul_one, hsum]
    simp
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i, hi, hodd⟩ := h
    have hprod : (∏ j ∈ H, (if Even (e j) then (1 : ℂ) else 0)) = 0 :=
      Finset.prod_eq_zero hi (ite_eq_right (fun he => hodd (even_iff_two_dvd.1 he)))
    rw [hprod, mul_zero]

private theorem phasePoint_one_compound :
    JumpRealizationSpec.compoundPoisson 0 (phasePoint 1) = phasePoint 1 := by
  apply (ShiftLimits.circleLaw_eq_iff_fourierMoments _ _).2
  intro k
  change fourierMoment (JumpRealizationSpec.compoundPoisson 0 (phasePoint 1)) k =
    fourierMoment (phasePoint 1) k
  rw [compoundPoisson_moment, point_moment]
  simp

private theorem realize_moving (r : ShiftSpec.Positive) (ρ : ProbabilityMeasure Circle)
    (h : JumpRealizationSpec.RealizesMoving ρ) :
    ∃ (f : ShiftSpec.Phase) (N : ℕ → ShiftSpec.Positive),
      StrictMono N ∧ ShiftSpec.IsOrdinaryShiftLimitAlong (fun n => f (n : ℕ)) N
        (phaseModelLaw (.moving r trivialCharacter 1 1 0 ρ)) := by
  have hunbounded : ∀ B : ℕ, ∃ N ∈ (Set.univ : Set ShiftSpec.Positive), B < (N : ℕ) :=
    fun B => ⟨⟨B + 1, Nat.succ_pos B⟩, Set.mem_univ _, Nat.lt_succ_self B⟩
  obtain ⟨f, N, _, _, hmono, hlim⟩ :=
    h r 1 0 trivialCharacter 1 one_admissible 0 (fun _ => 1) Set.univ hunbounded
  refine ⟨f, N, hmono, ?_⟩
  unfold ShiftSpec.IsOrdinaryShiftLimitAlong ShiftSpec.IsShiftLimitAlong
    ShiftLimits.ProcessSpec.IsShiftLimitAlong
  rw [phaseExtension f]
  refine ⟨hlim.1, ?_⟩
  have hc : Continuous (fun x : PhaseModelSpec.MarkedPhaseSample => x.2.2) :=
    continuous_snd.comp continuous_snd
  have hh := (ProbabilityMeasure.continuous_map hc).continuousAt.tendsto.comp hlim.2
  change Tendsto (fun j => (ShiftSpec.markedEmpiricalLaw f.circleExtend (N j)).map
    (fun x => x.2.2)) atTop (𝓝 (phaseModelLaw (.moving r trivialCharacter 1 1 0 ρ))) at hh
  have he : (fun j => (ShiftSpec.markedEmpiricalLaw f.circleExtend (N j)).map
      (fun x => x.2.2)) = fun j => ShiftSpec.empiricalLaw f.circleExtend (N j) :=
    funext fun j => markedMarginal f.circleExtend (N j)
  rw [he] at hh
  exact hh

private theorem rotate_identity (ρ : ProbabilityMeasure Circle) :
    NoiseSpec.rotateLaw 1 ρ = ρ := by
  apply ProbabilityMeasure.toMeasure_injective
  simp [ShiftLimits.ProcessSpec.rotateLaw, ProbabilityMeasure.toMeasure_map, Measure.map_id']

theorem biasedSigns : biasedSignsStatement := by
  intro a
  rcases lt_trichotomy (a : ℝ) (1 / 2) with ha | ha | ha
  · let ρ := JumpRealizationSpec.compoundPoisson (signChangeRate a) (phasePoint (-1))
    have hρ : ρ ∈ closure JumpRealizationSpec.compoundPoissonNoise :=
      subset_closure ⟨signChangeRate a, phasePoint (-1), rfl⟩
    have hr := jumpRealization ρ hρ 1
    rw [rotate_identity] at hr
    have he : ρ = signLaw a := (poissonSign a ha).2.1
    rw [he] at hr
    simpa only [moving_sign_order_one] using realize_moving 1 (signLaw a) hr
  · have hhalf : a = halfBias := Subtype.ext ha
    subst a
    have hρ : phasePoint 1 ∈ closure JumpRealizationSpec.compoundPoissonNoise :=
      subset_closure ⟨0, phasePoint 1, phasePoint_one_compound.symm⟩
    have hr := jumpRealization (phasePoint 1) hρ 1
    rw [rotate_identity] at hr
    have hmodel : phaseModelLaw (.moving 2 trivialCharacter 1 1 0 (phasePoint 1)) =
        sharedSignLaw halfBias := fairSignModel
    simpa only [hmodel] using realize_moving 2 (phasePoint 1) hr
  · have hb : (reflectBias a : ℝ) < 1 / 2 := by
      change 1 - (a : ℝ) < 1 / 2
      linarith
    let ρ := JumpRealizationSpec.compoundPoisson (signChangeRate (reflectBias a))
      (phasePoint (-1))
    have hρ : ρ ∈ closure JumpRealizationSpec.compoundPoissonNoise :=
      subset_closure ⟨signChangeRate (reflectBias a), phasePoint (-1), rfl⟩
    have hr := jumpRealization ρ hρ (-1)
    have he : ρ = signLaw (reflectBias a) := (poissonSign (reflectBias a) hb).2.1
    have hrot : NoiseSpec.rotateLaw (-1) (signLaw (reflectBias a)) = signLaw a := rotatedSign a
    rw [he, hrot] at hr
    simpa only [moving_sign_order_one] using realize_moving 1 (signLaw a) hr

theorem biasedSignsComplex : biasedSignsComplexStatement := by
  intro a
  obtain ⟨f, N, hmono, hlim⟩ := biasedSigns a
  let coding : ShiftSpec.Path Circle → ShiftSpec.Path ℂ := fun x h => (x h : ℂ)
  have hc : Continuous coding :=
    continuous_pi fun h => continuous_subtype_val.comp (continuous_apply h)
  have hrow (h : ℤ) :
      coding (ShiftSpec.extend (fun n : ShiftSpec.Positive => f (n : ℕ))) h =
        ShiftSpec.extend (fun n : ShiftSpec.Positive => (f (n : ℕ) : ℂ)) h := by
    by_cases hh : 0 < h <;> simp [coding, ShiftSpec.extend, hh]
  have hemp (j : ℕ) :
      (ShiftSpec.empiricalLaw (ShiftSpec.extend (fun n : ShiftSpec.Positive => f (n : ℕ)))
        (N j)).map coding =
        ShiftSpec.empiricalLaw (ShiftSpec.extend (fun n : ShiftSpec.Positive => (f (n : ℕ) : ℂ)))
          (N j) := by
    refine (probability_map_comp _ (measurable_of_countable _) hc.measurable).trans ?_
    congr 1
    funext n h
    exact hrow ((n : ℤ) + h)
  refine ⟨f, N, hmono, hlim.1, ?_⟩
  have hw := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim.2 hc
  change Tendsto (fun j => (ShiftSpec.empiricalLaw
    (ShiftSpec.extend (fun n : ShiftSpec.Positive => f (n : ℕ))) (N j)).map coding) atTop
    (𝓝 ((sharedSignLaw a).map coding)) at hw
  simp only [hemp] at hw
  exact hw

end
end ComplexShiftLimits
