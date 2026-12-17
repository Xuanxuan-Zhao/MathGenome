import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.RealSigns
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FinitePhase
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.GeneralPrediction
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.GeneralRadius
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Order.MonotoneConvergence

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal

namespace ComplexShiftLimits.RealSigns

open ShiftSpec ResidueSpec PowerCorrectionSpec RealSignsSpec
open ShiftLimits.Phase

noncomputable section

open private phase_prime_coe one_exact zero_twist from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FinitePhase
open private trivialCharacter from MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.PowerSubgroup

private theorem real_prime_phase_sq (f : Positive → ℂ) (hf : IsReal f) :
    canonicalPhase f ^ 2 = 1 := by
  classical
  apply ext_on_primes
  intro p hp
  apply Subtype.ext
  rw [npow_eval, Circle.coe_pow, canonicalPhasePrime f ⟨p, hp⟩]
  let z := f ⟨p, hp.pos⟩
  change (if z = 0 then 1 else z / (‖z‖ : ℂ)) ^ 2 = 1
  by_cases hz : z = 0
  · simp [hz]
  · have hre : (z.re : ℂ) = z := Complex.ext (by simp) (by simpa using (hf ⟨p, hp.pos⟩).symm)
    have hr : z.re ≠ 0 := fun h => hz (by rw [← hre, h, Complex.ofReal_zero])
    rw [ite_eq_right hz]
    nth_rw 1 [← hre]
    rw [← hre, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_div, ← Complex.ofReal_pow]
    norm_cast
    rw [div_pow, sq_abs, div_self (pow_ne_zero _ hr)]

private theorem phase_data (f : Positive → ℂ) (hf : IsReal f) :
    ∃ (e : Positive) (χ : ModelCharacter) (w : Phase) (η : Circle),
      ((e : ℕ) = 1 ∨ (e : ℕ) = 2) ∧
      ApproximationSpec.IsExactPretence (canonicalPhase f ^ (e : ℕ)) χ w 0 ∧
      Tendsto (centreRotation w) atTop (𝓝 η) ∧
      ∀ (N : ℕ → Positive), Tendsto (fun j => (N j : ℕ)) atTop atTop →
        IsMarkedShiftLimitAlong (fun _ => (canonicalPhase f).circleExtend) N
          (PhaseModelSpec.phaseModelMarkedLaw (.fixed e χ w 0 η)) := by
  classical
  let g := canonicalPhase f
  -- Apply the finite-valued result to the unit phase itself, so no primes
  -- are erased in its marked limit.
  let F (n : Positive) : ℂ := g n.val
  have hmul : IsCompletelyMultiplicative F := by
    intro m n
    exact congrArg Subtype.val (g.map_mul m.pos n.pos)
  have hsq : g ^ (2 : ℕ) = 1 := real_prime_phase_sq f hf
  have hF (n : Positive) : F n ^ 2 = 1 := by
    simpa [F, g, npow_eval, Circle.coe_pow] using
      congrArg (fun a : Phase => (a n.val : ℂ)) hsq
  have hfin : (Set.range F).Finite := by
    apply ((Set.finite_singleton (-1 : ℂ)).insert (1 : ℂ)).subset
    rintro _ ⟨n, rfl⟩
    have h := sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using hF n : F n ^ 2 = (1 : ℂ) ^ 2)
    simpa using h
  have hbad : FinitePhaseSpec.badPrimes F = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    fun p hp => Circle.coe_ne_zero (g p.val) hp
  have hext : FinitePhaseSpec.phaseExtension F = g := by
    apply ext_on_primes
    intro p hp
    apply Subtype.ext
    rw [phase_prime_coe F (⟨2, by decide⟩ : Positive) (fun n _ => hF n) ⟨p, hp⟩]
    exact ite_eq_right (Circle.coe_ne_zero (g p))
  obtain ⟨e, χ, w, η, he, _, hex, hη, hm, _⟩ :=
    FinitePhase.nonzeroLimit F hmul hfin ⟨1, Circle.coe_ne_zero _⟩
      (by rw [hbad]; exact hasSum_empty.summable)
  rw [hext] at he hex hm
  have h₂ : (2 : ℤ) ∈ ApproximationSpec.exactPowers g := by
    refine ⟨trivialCharacter, 1, 0, ?_⟩
    change ApproximationSpec.IsExactPretence (g ^ ((2 : ℕ) : ℤ)) trivialCharacter 1 0
    rw [zpow_natCast, hsq]
    exact one_exact
  rw [he] at h₂
  have hd : (e : ℕ) ∣ 2 :=
    Int.natCast_dvd_natCast.mp (Int.mem_zmultiples_iff.mp h₂)
  exact ⟨e, χ, w, η, by have := Nat.le_of_dvd (by decide : 0 < 2) hd; have := e.pos; omega,
    hex, hη, hm⟩

open private probability_map_comp from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open private correctionValue correctionPath_measurable adjoin_correction primeRadius
  arithmeticRadius arithmeticRadius_mul arithmeticRadius_data admissible_unmasked unmasked_eq
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.GeneralModulus
open private tendsto_map_parameter from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Drift

private theorem arithmetic_factorization (f : Positive → ℂ) (hf : f 1 = 1)
    (hm : IsMultiplicative f) (n : Positive) :
    f n = extendPrimePowers (canonicalCorrection f) n *
      (arithmeticRadius (canonicalLogWeight f) n : ℂ) * (canonicalPhase f n.val : ℂ) := by
  classical
  conv_lhs => rw [congrFun (primePowerReconstruction f hf hm) n]
  let a := canonicalLogWeight f
  let g := canonicalPhase f
  have hg (p : ℕ) (hp : p.Prime) :
      g p = (if hh : 0 < p then canonicalPrimePhase f ⟨p, hh⟩ else 1) := by
    exact ofPrimeValues_apply_prime _ _ hp
  change _ = _ * (arithmeticRadius a n : ℂ) * (g n.val : ℂ)
  have hgprod : (g n.val : ℂ) =
      ∏ p ∈ n.val.factorization.support,
        ((if hh : 0 < p then canonicalPrimePhase f ⟨p, hh⟩ else 1 : Circle) : ℂ) ^
          n.val.factorization p := by
    change Circle.coeHom (∏ p ∈ n.val.factorization.support, _) = _
    rw [map_prod]
    rfl
  rw [hgprod]
  simp only [PowerCorrectionSpec.extendPrimePowers, arithmeticRadius, Finsupp.prod,
    Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  simp only [dite_eq_left hprime, primeRadius, PowerCorrectionSpec.radialPhasePower]
  change _ * (_ * (g p : ℂ) ^ n.val.factorization p) = _
  rw [hg p hprime, mul_assoc]

private def fixedModel (f : Positive → ℂ) (ℓ : ℝ) (e : Positive)
    (χ : ModelCharacter) (w : Phase) (η : Circle) : PowerCorrectionModelData :=
  ⟨badPrimes f, canonicalLogWeight f, canonicalCorrection f, ℓ, .fixed e χ w 0 η⟩

private theorem admissible_fixedModel (f : Positive → ℂ) (hf : f 1 = 1)
    (ha : GeneralModulusSpec.admissibleModulus f)
    {ℓ : ℝ} {e : Positive} {χ : ModelCharacter} {w : Phase} {η : Circle}
    (hpret : ApproximationSpec.IsExactPretence (canonicalPhase f ^ (e : ℕ)) χ w 0)
    (hη : Tendsto (centreRotation w) atTop (𝓝 η))
    (N : ℕ → Positive) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hℓ : Tendsto (fun j => correctionCentre (canonicalLogWeight f) (N j)) atTop (𝓝 ℓ)) :
    IsAdmissiblePowerCorrectionModel (fixedModel f ℓ e χ w η) := by
  have hgood (p : {p : Nat.Primes // p ∉ badPrimes f}) :
      canonicalLogWeight f p.val = Real.log ‖f ⟨p.val.val, p.val.property.pos⟩‖ :=
    ite_eq_right p.property
  have hc : Tendsto (fun j => PhaseModelSpec.fixedPhaseCentre w 0 (N j)) atTop (𝓝 η) := by
    simpa [PhaseModelSpec.fixedPhaseCentre, zero_twist, Function.comp_def] using hη.comp hN
  exact ⟨ha.1, by simpa only [fixedModel, hgood] using ha.2, canonicalLogWeightBad f,
    canonicalCorrectionConditions f hf, ⟨hpret.1, N, hN, hc⟩,
    N, hN, hℓ.prodMk_nhds hc⟩


local instance : PolishSpace Circle :=
  (Metric.isClosed_sphere : IsClosed (Metric.sphere (0 : ℂ) 1)).polishSpace

private abbrev PhasePath := Path Circle
private abbrev CorrectionPath := Path (ℂ × ℝ)
private abbrev CorrectedPhaseSample := (PhasePath × CorrectionPath) × ProfiniteInt
private abbrev RadiusPath := Path (ℝ × ℝ)

private theorem fixedModel_limit (f : Positive → ℂ) (hf : f 1 = 1)
    (hm : IsMultiplicative f) (ha : GeneralModulusSpec.admissibleModulus f)
    (N : ℕ → Positive) (ℓ : ℝ) (e : Positive) (χ : ModelCharacter) (w : Phase) (η : Circle)
    (hμ : IsMarkedShiftLimitAlong (fun _ => (canonicalPhase f).circleExtend) N
      (PhaseModelSpec.phaseModelMarkedLaw (.fixed e χ w 0 η)))
    (hℓ : Tendsto (fun j => correctionCentre (canonicalLogWeight f) (N j)) atTop (𝓝 ℓ)) :
    IsOrdinaryShiftLimitAlong f N (powerCorrectionLaw (fixedModel f ℓ e χ w η)) := by
  let g := canonicalPhase f
  let a := canonicalLogWeight f
  let J := canonicalCorrection f
  let B := badPrimes f
  let c (j : ℕ) := correctionCentre a (N j)
  let μ := PhaseModelSpec.phaseModelMarkedLaw (.fixed e χ w 0 η)
  let x (_ n : ℕ) : PhasePath := ShiftLimits.ProcessSpec.shiftedRow g.circleExtend n
  let swap (v : PhaseModelSpec.MarkedPhaseSample) : PhasePath × ProfiniteInt := (v.2.2, v.1)
  have hswap : Continuous swap := continuous_snd.snd.prodMk continuous_fst
  have hphase : Tendsto (fun j => (uniformPrefix (N j)).map
      (fun n => (x j n, (n : ProfiniteInt)))) atTop (𝓝 (μ.map swap)) := by
    have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ.2 hswap
    simpa only [ShiftSpec.markedEmpiricalLaw,
      probability_map_comp _ (measurable_of_countable _) hswap.measurable,
      x, swap, Function.comp_def] using hh
  -- Adjoin the correction and the radius to the same sampled residue.
  let cₙ (n : ℕ) : CorrectionPath := fun h => correctionValue (CorrectionLimitSpec.shiftedCorrection J h n)
  let cZ (z : ProfiniteInt) : CorrectionPath := fun h => correctionValue (residueCorrection J (translate h z))
  let regroup (p : (PhasePath × ProfiniteInt) × CorrectionPath) : CorrectedPhaseSample := ((p.1.1, p.2), p.1.2)
  let addJ (p : PhasePath × ProfiniteInt) : CorrectedPhaseSample := ((p.1, cZ p.2), p.2)
  have hregroup : Continuous regroup :=
    (continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd
  have hJmeas : Measurable (fun p : PhasePath × ProfiniteInt => (p, cZ p.2)) :=
    measurable_id.prodMk ((correctionPath_measurable J).comp measurable_snd)
  have haddJ : Measurable addJ := hregroup.measurable.comp hJmeas
  have hJ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (adjoin_correction N x (μ.map swap) B J (canonicalCorrectionConditions f hf)
      ha.1 hμ.1 hphase) hregroup
  simp_rw [probability_map_comp _ (measurable_of_countable _) hregroup.measurable] at hJ
  rw [probability_map_comp _ hJmeas hregroup.measurable] at hJ
  change Tendsto (fun j => (uniformPrefix (N j)).map
    (fun n => ((x j n, cₙ n), (n : ProfiniteInt)))) atTop
    (𝓝 ((μ.map swap).map addJ)) at hJ
  have haB : RadialSpec.AdmissibleRadial B (fun p => a p.val) := by
    refine ⟨ha.1, ?_⟩
    have hgood (p : {p : Nat.Primes // p ∉ B}) :
        a p.val = Real.log ‖f ⟨p.val.val, p.val.property.pos⟩‖ := ite_eq_right p.property
    simpa only [hgood] using ha.2
  let obs (z : ProfiniteInt) : RadiusPath := RadialLimitSpec.radialObservation ∅ (allPrimeLogWeights a) z
  let addR (p : CorrectedPhaseSample) : CorrectedPhaseSample × RadiusPath := (p, obs p.2)
  have haddR : Measurable addR := by
    have ho : Measurable obs := by
      apply Measurable.of_eval
      intro h
      exact ((measurableRadialMask ∅).prodMk (measurableRadialRadius ∅ (allPrimeLogWeights a))).comp
        (continuous_id.add continuous_const : Continuous (translate h)).measurable
    exact measurable_id.prodMk (ho.comp measurable_snd)
  let : OpensMeasurableSpace (CorrectedPhaseSample × RadiusPath) := inferInstance
  let r (j n : ℕ) : RadiusPath := fun h => RadialLimitSpec.normalizedObservation (arithmeticRadius a) ∅
    (allPrimeLogWeights a) (N j) ((n : ℤ) + h)
  have hR : Tendsto (fun j => (uniformPrefix (N j)).map
      (fun n => (((x j n, cₙ n), (n : ProfiniteInt)), r j n))) atTop
      (𝓝 (((μ.map swap).map addJ).map addR)) :=
    RadialLimit.adjoinRadial N (fun j n => (x j n, cₙ n)) ((μ.map swap).map addJ)
      (arithmeticRadius a) ∅ (allPrimeLogWeights a) (arithmeticRadius_mul a)
      (arithmeticRadius_data a) (admissible_unmasked (canonicalLogWeightBad f) haB) hμ.1 hJ
  let read (p : ℝ × (CorrectedPhaseSample × RadiusPath)) : Path ℂ := fun h =>
    (p.2.1.1.2 h).1 * (Real.exp p.1 : ℂ) * ((p.2.2 h).2 : ℂ) * (p.2.1.1.1 h : ℂ)
  have hread : Continuous read := by
    apply continuous_pi
    intro h
    dsimp [read]
    fun_prop
  have ht := tendsto_map_parameter hR hℓ hread
  -- This endpoint convention is compatible with the inverse normalization.
  let rows (j : ℕ) (i : ℤ) : ℂ := if 0 < i then extend f i else (Real.exp (c j) : ℂ)
  have hrow (j n : ℕ) :
      read (c j, (((x j n, cₙ n), (n : ProfiniteInt)), r j n)) =
        ShiftLimits.ProcessSpec.shiftedRow (rows j) n := by
    funext h
    let i := (n : ℤ) + h
    change CorrectionLimitSpec.shiftedCorrection J h n * (Real.exp (c j) : ℂ) *
      ((r j n h).2 : ℂ) * (g.circleExtend i : ℂ) = rows j i
    by_cases hi : 0 < i
    · let m : Positive := ⟨i.toNat, by omega⟩
      simp only [rows, ite_eq_left hi, CorrectionLimitSpec.shiftedCorrection,
        RadialLimitSpec.normalizedObservation, r, ShiftSpec.extend, i, dite_eq_left hi,
        ShiftLimits.Phase.circleExtend]
      rw [arithmetic_factorization f hf hm m]
      have hcancel : Real.exp (c j) * (Real.exp (-c j) * arithmeticRadius a m) =
          arithmeticRadius a m := by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      change extendPrimePowers J m * (Real.exp (c j) : ℂ) *
        ((Real.exp (-c j) * arithmeticRadius a m : ℝ) : ℂ) * (g m.val : ℂ) =
        extendPrimePowers J m * (arithmeticRadius a m : ℂ) * (g m.val : ℂ)
      rw [mul_assoc (extendPrimePowers J m), ← Complex.ofReal_mul, hcancel]
    · rw [circleExtend_of_nonpos g (le_of_not_gt hi)]
      simp [rows, r, RadialLimitSpec.normalizedObservation,
        CorrectionLimitSpec.shiftedCorrection, ShiftSpec.extend, i, hi]
  have hlimit : ((((μ.map swap).map addJ).map addR).map (fun p => read (ℓ, p))) =
      powerCorrectionLaw (fixedModel f ℓ e χ w η) := by
    have hF : Measurable (fun p => read (ℓ, p)) :=
      (hread.comp (continuous_const.prodMk continuous_id)).measurable
    rw [probability_map_comp _ haddR hF, probability_map_comp _ haddJ (hF.comp haddR),
      probability_map_comp _ hswap.measurable ((hF.comp haddR).comp haddJ)]
    let d := fixedModel f ℓ e χ w η
    change μ.map _ = (μ.map (fun x =>
      (x.1, x.2.1, powerCorrectionWord d x.1 x.2.2))).map (fun x => x.2.2)
    rw [probability_map_comp _ (measurablePowerCorrectionSample d) measurable_snd.snd]
    congr 1
    funext v h
    let z := translate h v.1
    change residueCorrection J z * (Real.exp ℓ : ℂ) *
      (RadialSpec.radialRadius ∅ (allPrimeLogWeights a) z : ℂ) * (v.2.2 h : ℂ) =
      residueCorrection J z * (Real.exp ℓ : ℂ) *
        (RadialSpec.unmaskedRadius ∅ (allPrimeLogWeights a) z : ℂ) * (v.2.2 h : ℂ)
    exact congrArg (fun r : ℝ => residueCorrection J z * (Real.exp ℓ : ℂ) *
      (r : ℂ) * (v.2.2 h : ℂ)) (unmasked_eq a z)
  rw [hlimit] at ht
  have hrows : IsShiftLimitAlong rows N (powerCorrectionLaw (fixedModel f ℓ e χ w η)) := by
    refine ⟨hμ.1, ?_⟩
    apply ht.congr
    intro j
    change ((uniformPrefix (N j)).map _).map (fun p => read (c j, p)) =
      (uniformPrefix (N j)).map (ShiftLimits.ProcessSpec.shiftedRow (rows j))
    have hfmap : Measurable (fun p : CorrectedPhaseSample × RadiusPath => read (c j, p)) :=
      (hread.comp (continuous_const.prodMk continuous_id)).measurable
    rw [probability_map_comp _ (measurable_of_countable _) hfmap]
    congr 1
    exact funext (hrow j)
  exact (ShiftLimits.isShiftLimitAlong_iff_agree_on_prefix (fun _ => extend f) rows N _
    (fun j i hi => by simp [rows, Int.zero_lt_one.trans_le hi.1])).mpr hrows

open AbstractMaskSpec MaskPredictionSpec EntropySpec GeneralPredictionSpec
open private observed_le_completion from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel

private theorem real_observations (f : Positive → ℂ) (hf : IsReal f) (N : ℕ → Positive)
    (ν : ProcessLaw ℂ) (hlim : IsOrdinaryShiftLimitAlong f N ν) (h : ℤ) :
    (ν : Measure (Path ℂ)) {x | (x h).im ≠ 0} = 0 := by
  let U : Set (Path ℂ) := {x | (x h).im ≠ 0}
  have hU : IsOpen U :=
    (isClosed_eq (Complex.continuous_im.comp (continuous_apply h)) continuous_const).isOpen_compl
  have hz (j : ℕ) : (empiricalLaw (extend f) (N j) : Measure (Path ℂ)) U = 0 := by
    change Measure.map (ShiftLimits.ProcessSpec.shiftedRow (extend f))
      (uniformPrefix (N j) : Measure ℕ) U = 0
    rw [Measure.map_apply (measurable_of_countable _) hU.measurableSet]
    have he : (ShiftLimits.ProcessSpec.shiftedRow (extend f)) ⁻¹' U = ∅ := by
      ext n
      simp only [U, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_ne_iff, ShiftLimits.ProcessSpec.shiftedRow, ShiftSpec.extend]
      split
      · exact hf _
      · exact Complex.one_im
    rw [he, measure_empty]
  have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim.2 hU
  simpa only [hz, liminf_const, nonpos_iff_eq_zero, U] using hl

private theorem real_conditional {D : Type} [MeasurableSpace D]
    (joint : ProcessLaw (D × ℂ)) (K : Path (D × ℂ) → Path (ProbabilityMeasure ℂ))
    (ν : ProcessLaw ℂ) (hp : Conclusions joint K ν)
    (hreal : ∀ h : ℤ, (ν : Measure (Path ℂ)) {x | (x h).im ≠ 0} = 0) :
    ∀ᵐ x ∂(joint : Measure (Path (D × ℂ))), ∀ h : ℤ,
      (K x h : Measure ℂ) {z | z.im ≠ 0} = 0 := by
  classical
  apply ae_all_iff.mpr
  intro h
  let P : Measure (Path (D × ℂ)) := joint
  let X (x : Path (D × ℂ)) : Path ℂ := fun i => (x i).2
  have hX : Measurable X := Measurable.of_eval fun i => (measurable_pi_apply i).snd
  let S : Set ℂ := {z | z.im ≠ 0}
  have hS : MeasurableSet S := (isClosed_eq Complex.continuous_im continuous_const).measurableSet.compl
  let J : Finset ℤ := {h}
  let i : J := ⟨h, Finset.mem_singleton_self _⟩
  let T : Set (J → ℂ) := Function.eval i ⁻¹' S
  have hT : MeasurableSet T := (measurable_pi_apply i) hS
  have hcond := hp.2.2.2.2.2.1 J
  have hprob (x : Path (D × ℂ)) :
      (finiteKernelProduct K J x : Measure (J → ℂ)) T = (K x h : Measure ℂ) S := by
    exact (measurePreserving_eval (fun j : J => (K x j : Measure ℂ)) i).measure_preimage hS.nullMeasurableSet
  have hzero : P {x | (X x h).im ≠ 0} = 0 := by
    have he := hreal h
    rw [← hp.1] at he
    change Measure.map X P ((fun x : Path ℂ => x h) ⁻¹' S) = 0 at he
    rwa [Measure.map_apply hX ((measurable_pi_apply h) hS)] at he
  have hint := hcond.2 T hT Set.univ MeasurableSet.univ
  change (∫⁻ ω : NullMeasurableSpace (Path (D × ℂ)) P in
      (Set.univ : Set (NullMeasurableSpace (Path (D × ℂ)) P)),
      (finiteKernelProduct K J ω : Measure (J → ℂ)) T ∂P.completion) =
      P.completion (Set.univ ∩ {x | (X x h).im ≠ 0}) at hint
  rw [Measure.restrict_univ, Set.univ_inter] at hint
  change _ = P {x | (X x h).im ≠ 0} at hint
  rw [hzero] at hint
  have hmass : Measurable (fun x : NullMeasurableSpace (Path (D × ℂ)) P =>
      (finiteKernelProduct K J x : Measure (J → ℂ)) T) := by
    have hK := hcond.1.mono (observed_le_completion hX (↑J : Set ℤ)ᶜ) le_rfl
    exact (Measure.measurable_coe hT).comp (measurable_subtype_coe.comp hK)
  have hae : ∀ᵐ x ∂P, (finiteKernelProduct K J x : Measure (J → ℂ)) T = 0 :=
    (lintegral_eq_zero_iff (μ := P.completion) hmass).mp hint
  exact hae.mono fun x hx => (hprob x).symm.trans hx

private theorem mask_uniform (M : ResidueMask) (e : Positive) (ρ : MaskNoise)
    (hρ : ρ.val = LiveKernelSpec.pointOne)
    (x : Path ((ProfiniteInt × Circle) × ℂ)) (h : ℤ)
    (hl : 0 < M.radius (translate h (x 0).1.1)) :
    ∃ v : Fin (e : ℕ) → ℂ, Function.Injective v ∧
      (∀ i, ‖v i‖ = (M.radius (translate h (x 0).1.1) : ℝ)) ∧
      (rootedK M e ρ x h : Measure ℂ) =
        (uniformOn (Set.univ : Set (Fin (e : ℕ)))).map v := by
  let z := (x 0).1.1
  let d := maskPhase M (translate h z) * (x h).1.2
  let A := scaleMasked M h z
  let s := ShiftLimits.rootSection e d
  let v := fun i => A (s * ShiftLimits.rootOfUnity e i)
  have hA : 0 < (M.radius (translate h z) : ℝ) := hl
  have hn : ((M.radius (translate h z) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  refine ⟨v, ?_, ?_, ?_⟩
  · intro i j hij
    apply ShiftLimits.rootOfUnity_injective e
    apply mul_left_cancel (a := s)
    apply Subtype.ext
    exact mul_left_cancel₀ hn hij
  · intro i
    change ‖((M.radius (translate h z) : ℝ) : ℂ) *
      (↑(s * ShiftLimits.rootOfUnity e i) : ℂ)‖ = _
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA]
  have hAm : Measurable A := measurable_const.mul measurable_subtype_coe
  change AbstractMaskSpec.maskSiteKernel M e ρ h (z, fun i => (x i).1.2) = _
  rw [ComplexShiftLimits.maskSiteKernelApply]
  change ((ShiftLimits.liftLaw e (NoiseSpec.rotateLaw d ρ.val)) : Measure Circle).map A = _
  have hd : (NoiseSpec.rotateLaw d ρ.val : Measure Circle) = Measure.dirac d := by
    rw [hρ]
    change (Measure.dirac (1 : Circle)).map (fun u => d * u) = _
    rw [Measure.map_dirac' (by fun_prop), mul_one]
  change ((ShiftLimits.rootKernel e) ∘ₘ
    (NoiseSpec.rotateLaw d ρ.val : Measure Circle)).map A = _
  rw [hd, Measure.dirac_bind (ShiftLimits.rootKernel e).measurable, ShiftLimits.rootKernel_apply]
  change ((ShiftLimits.ProcessSpec.rotateLaw s (ShiftLimits.uniformRoots e)) : Measure Circle).map A = _
  simp only [ShiftLimits.ProcessSpec.rotateLaw, ProbabilityMeasure.toMeasure_map]
  have hb : Measurable (fun u : Circle => s * u) := measurable_const.mul measurable_id
  rw [Measure.map_map hAm hb]
  change (((uniformOn (Set.univ : Set (Fin (e : ℕ)))).map (ShiftLimits.rootOfUnity e))).map
    (A ∘ fun u : Circle => s * u) = _
  rw [Measure.map_map (hAm.comp hb) (measurable_of_countable _)]
  rfl

private theorem uniform_mem_real {e : Positive} (v : Fin (e : ℕ) → ℂ)
    (h : ((uniformOn (Set.univ : Set (Fin (e : ℕ)))).map v) {z | z.im ≠ 0} = 0)
    (i : Fin (e : ℕ)) : (v i).im = 0 := by
  classical
  by_contra hi
  have hs : MeasurableSet {z : ℂ | z.im ≠ 0} :=
    (isClosed_eq Complex.continuous_im continuous_const).measurableSet.compl
  rw [Measure.map_apply (measurable_of_countable _) hs] at h
  have hle := measure_mono (μ := uniformOn (Set.univ : Set (Fin (e : ℕ))))
    (show {i} ⊆ v ⁻¹' {z | z.im ≠ 0} from by simpa using hi)
  rw [h, ← Finset.coe_singleton, ← Finset.coe_univ, uniformOn_apply_finset] at hle
  simp at hle

open private uniformOn_fin_eq from MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.LiftProperties

private theorem uniform_real_signs (n : ℕ) (hn : n = 1 ∨ n = 2)
    (v : Fin n → ℂ) (hv : Function.Injective v) {A : ℝ} (hA : 0 < A)
    (hvals : ∀ i, (v i).im = 0 ∧ ‖v i‖ = A) :
    let μ := (uniformOn (Set.univ : Set (Fin n))).map v
    if n = 1 then
      ∃ s : ℂ, (s = (A : ℂ) ∨ s = -(A : ℂ)) ∧ μ = Measure.dirac s
    else
      μ = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (A : ℂ) + Measure.dirac (-(A : ℂ))) := by
  classical
  dsimp only
  have hsign (i : Fin n) : v i = (A : ℂ) ∨ v i = -(A : ℂ) := by
    have hreal : ((v i).re : ℂ) = v i :=
      Complex.ext (by simp) (by simpa using (hvals i).1.symm)
    have hnorm := (hvals i).2
    rw [← hreal, Complex.norm_real, Real.norm_eq_abs] at hnorm
    rcases (abs_eq hA.le).mp hnorm with h | h
    · exact Or.inl (by rw [← hreal, h])
    · exact Or.inr (by rw [← hreal, h, Complex.ofReal_neg])
  have hm : Measurable v := measurable_of_countable v
  have hvmap : (uniformOn (Set.univ : Set (Fin n))).map v =
      (n : ℝ≥0∞)⁻¹ • ∑ j : Fin n, Measure.dirac (v j) := by
    rw [uniformOn_fin_eq, Measure.map_smul _ hm.aemeasurable,
      Measure.map_finset_sum hm.aemeasurable]
    simp only [Measure.map_dirac' hm]
  rw [hvmap]
  rcases hn with rfl | rfl
  · refine ⟨v 0, hsign 0, ?_⟩
    simp
  · have hne : v 0 ≠ v 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (hv h)
    simp only [Nat.reduceEqDiff, ite_false, Nat.cast_ofNat, Fin.sum_univ_two]
    rcases hsign 0 with h0 | h0
    · have h1 := (hsign 1).resolve_left fun h1 => hne (h0.trans h1.symm)
      rw [h0, h1]
    · have h1 := (hsign 1).resolve_right fun h1 => hne (h0.trans h1.symm)
      rw [h0, h1, add_comm]

open private measurableTwoNoisePaths maskPath_sample from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.GeneralPrediction
open private measurable_rootedBackground translate_zero from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskPrediction

private theorem masked_observation_norm (M : ResidueMask) (e : Positive) (ρ : MaskNoise)
    (k : ℕ) (τ : ProbabilityMeasure Circle) :
    ∀ᵐ x ∂((maskJointLaw M e ρ k τ).map (rootedPath ∘ Prod.snd) :
      Measure (Path ((ProfiniteInt × Circle) × ℂ))), ∀ h : ℤ,
      ‖(x h).2‖ = (M.radius (translate h (x 0).1.1) : ℝ) := by
  apply ae_all_iff.mpr
  intro h
  let W := Path ((ProfiniteInt × Circle) × ℂ)
  let p (x : W) := ‖(x h).2‖ = (M.radius (translate h (x 0).1.1) : ℝ)
  have htr : Continuous (translate h) := continuous_id.add continuous_const
  have hp : MeasurableSet {x | p x} := measurableSet_eq_fun (measurable_pi_apply h).snd.norm
    (NNReal.continuous_coe.measurable.comp
      (M.measurable_radius.comp (htr.measurable.comp (measurable_pi_apply (0 : ℤ)).fst.fst)))
  have hroot : Measurable rootedPath := Measurable.of_eval fun j =>
    ((measurable_pi_apply j).comp (measurable_rootedBackground.comp measurable_fst)).prodMk
      ((measurable_pi_apply j).comp measurable_snd)
  have hQ := ((maskDisintegration M e ρ k).2.1 τ).2.2.2
  change ∀ᵐ x ∂(ProbabilityMeasure.toMeasure
    ((maskJointLaw M e ρ k τ).map (rootedPath ∘ Prod.snd))), p x
  rw [ProbabilityMeasure.toMeasure_map, ← Measure.map_map hroot measurable_snd]
  change ∀ᵐ x ∂((maskJointLaw M e ρ k τ : Measure (Circle × (MaskBackground × Path ℂ))).snd.map rootedPath), p x
  rw [hQ, ae_map_iff hroot.aemeasurable hp]
  apply Measure.ae_compProd_of_ae_ae (hroot hp)
  refine Eventually.of_forall fun b => ?_
  rw [maskPath_sample]
  have hs : MeasurableSet {w : Path ℂ | p (rootedPath (b, w))} :=
    (hroot.comp measurable_prodMk_left) hp
  apply (ae_map_iff (measurableTwoNoisePaths M e b).aemeasurable hs).mpr
  refine Eventually.of_forall fun G => ?_
  change ‖AbstractMaskSpec.maskedSite M e h b (G.1 h) (G.2 h)‖ =
    (M.radius (translate h (translate 0 b.1)) : ℝ)
  rw [translate_zero]
  unfold AbstractMaskSpec.maskedSite AbstractMaskSpec.scaleMasked
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact NNReal.coe_nonneg _

theorem limits : limitsStatement := by
  intro f N ν hm hf hlim
  by_cases hz : ν = BadPrimesSpec.zeroLaw
  · subst ν
    exact ⟨(GeneralPrediction.zero).2.2.1, fun h => (h rfl).elim⟩
  obtain ⟨hf1, ha⟩ := GeneralRadius.admissibility f N ν hm hlim hz
  obtain ⟨ℓ, hℓ, _⟩ := GeneralRadius.finiteDrift f N ν hm hlim hz
  obtain ⟨e, χ, w, η, he, hpret, hη, hmark⟩ := phase_data f hf
  let d := fixedModel f ℓ e χ w η
  have hd := admissible_fixedModel f hf1 ha hpret hη N hlim.1 hℓ
  have hμ := fixedModel_limit f hf1 hm ha N ℓ e χ w η (hmark N hlim.1) hℓ
  have heq : powerCorrectionLaw d = ν := tendsto_nhds_unique hμ.2 hlim.2
  have hpred : RootedConclusions d e χ w (.fixed 0 η) LiveKernelSpec.pointOne :=
    GeneralPrediction.prediction d hd
  obtain ⟨M, ρ, hρ, hM, _, H⟩ := hpred
  have herg := H.2.2.1.mpr ⟨η, rfl⟩
  let joint := (maskJointLaw M e ρ 0 (MaskNecessitySpec.classifiedTop (.fixed 0 η))).map
    (rootedPath ∘ Prod.snd)
  have hcon : Conclusions joint (rootedK M e ρ) ν := heq ▸ H.1
  refine ⟨heq ▸ herg, fun _ => ⟨ℓ, e, joint, rootedK M e ρ, hℓ, he, hcon, ?_⟩⟩
  have hmod : ∀ᵐ x ∂(joint : Measure (Path ((ProfiniteInt × Circle) × ℂ))), ∀ h : ℤ,
      ‖(x h).2‖ = (M.radius (translate h (x 0).1.1) : ℝ) :=
    masked_observation_norm M e ρ 0 _
  filter_upwards [real_conditional joint (rootedK M e ρ) ν hcon
    (real_observations f hf N ν hlim), hmod] with x hx hnorm h
  dsimp only
  have hrad := hM (translate h (x 0).1.1)
  refine ⟨(hnorm h).trans hrad, ?_⟩
  intro hl
  obtain ⟨v, hv, hvnorm, hvK⟩ := mask_uniform M e ρ hρ x h (by exact_mod_cast hrad.symm ▸ hl)
  rw [hvK]
  exact uniform_real_signs e.val he v hv hl
    (fun i => ⟨uniform_mem_real v (hvK ▸ hx h) i, (hvnorm i).trans hrad⟩)

open private mem_primesThrough from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CorrectionLimit

private theorem centre_antitone (f : Positive → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) :
    Antitone (correctionCentre (canonicalLogWeight f)) := by
  classical
  intro N M hNM
  change RadialSpec.radialCentre ∅ (allPrimeLogWeights (canonicalLogWeight f)) M.val ≤
    RadialSpec.radialCentre ∅ (allPrimeLogWeights (canonicalLogWeight f)) N.val
  unfold RadialSpec.radialCentre
  apply Finset.sum_le_sum_of_subset_of_nonpos
  · intro p hp
    exact (mem_primesThrough M.val p).mpr (((mem_primesThrough N.val p).mp hp).trans hNM)
  · intro p _ _
    apply mul_nonpos_of_nonpos_of_nonneg
    · unfold RadialSpec.smallRadialWeight
      let a := PowerCorrectionSpec.canonicalLogWeight f
      have ha : a p ≤ 0 := by
        unfold a PowerCorrectionSpec.canonicalLogWeight
        split
        · exact le_rfl
        · exact Real.log_nonpos (norm_nonneg _) (hf _)
      split
      · split
        · exact ha
        · exact le_rfl
      · exact le_rfl
    · unfold ResidueSpec.valuationMean
      have hp : (1 : ℝ) ≤ p.val := by exact_mod_cast p.property.one_le
      positivity

private theorem compact_bounded_laws (f : Positive → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) :
    IsCompact (closure (Set.range (empiricalLaw (extend f)))) := by
  apply isCompact_closure_of_isTightMeasureSet
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  let B : Set (Path ℂ) := Set.univ.pi (fun _ : ℤ => Metric.closedBall 0 1)
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine ⟨B, hB, ?_⟩
  rintro _ ⟨_, ⟨N, rfl⟩, rfl⟩
  change Measure.map (ShiftLimits.ProcessSpec.shiftedRow (extend f))
    (uniformPrefix N : Measure ℕ) Bᶜ ≤ ε
  rw [Measure.map_apply (measurable_of_countable _) hB.isClosed.measurableSet.compl]
  have hz : (ShiftLimits.ProcessSpec.shiftedRow (extend f)) ⁻¹' Bᶜ = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro n hn
    apply hn
    intro h _
    simp only [Metric.mem_closedBall, dist_zero_right, ShiftLimits.ProcessSpec.shiftedRow,
      ShiftSpec.extend]
    split
    · exact hf _
    · simp
  rw [hz, measure_empty]
  exact bot_le

theorem fullConvergence : fullConvergenceStatement := by
  classical
  intro f hm hr hb
  by_cases h : ∃ (N : ℕ → Positive) (ν : ProcessLaw ℂ),
      IsOrdinaryShiftLimitAlong f N ν ∧ ν ≠ BadPrimesSpec.zeroLaw
  · obtain ⟨N, ν, hN, hnν⟩ := h
    obtain ⟨hf, ha⟩ := GeneralRadius.admissibility f N ν hm hN hnν
    obtain ⟨ℓ, hℓ, _⟩ := GeneralRadius.finiteDrift f N ν hm hN hnν
    have hN' : Tendsto N atTop atTop :=
      tendsto_atTop.mpr fun b => (tendsto_atTop.mp hN.1 b.val).mono fun _ hj => hj
    have hc := (tendsto_iff_tendsto_subseq_of_antitone (centre_antitone f hb) hN').mpr hℓ
    obtain ⟨e, χ, w, η, _, _, _, hmarked⟩ := phase_data f hr
    refine ⟨powerCorrectionLaw (fixedModel f ℓ e χ w η), ?_⟩
    apply tendsto_iff_seq_tendsto.mpr
    intro M hM
    exact (fixedModel_limit f hf hm ha M ℓ e χ w η
      (hmarked M (tendsto_PNat_val_atTop_atTop.comp hM)) (hc.comp hM)).2
  · refine ⟨BadPrimesSpec.zeroLaw, ?_⟩
    apply tendsto_iff_seq_tendsto.mpr
    intro N hN
    by_contra hn
    obtain ⟨U, hU, hf⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
    obtain ⟨φ, hφ, hφU⟩ := extraction_of_frequently_atTop hf
    let F := empiricalLaw (extend f)
    obtain ⟨ν, _, ψ, hψ, hv⟩ := (compact_bounded_laws f hb).tendsto_subseq
      (x := F ∘ N ∘ φ) (fun j => subset_closure (Set.mem_range_self _))
    let M := N ∘ φ ∘ ψ
    have hM : Tendsto M atTop atTop := hN.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
    have hv' : IsOrdinaryShiftLimitAlong f M ν :=
      ⟨tendsto_PNat_val_atTop_atTop.comp hM, hv⟩
    have he : ν = BadPrimesSpec.zeroLaw := by
      by_contra hne
      exact h ⟨M, ν, hv', hne⟩
    rw [he] at hv
    have hev : ∀ᶠ j in atTop, F (M j) ∈ U := hv.eventually_mem hU
    obtain ⟨j, hj⟩ := hev.exists
    exact hφU (ψ j) hj

end
end ComplexShiftLimits.RealSigns
