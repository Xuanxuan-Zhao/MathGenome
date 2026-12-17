import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.GeneralModulus
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CorrectionLimit
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RadialLimit
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped Topology

namespace ComplexShiftLimits.GeneralModulus

noncomputable section
open Classical
open GeneralModulusSpec CorrectionLimitSpec

open private probability_map_comp residue_marginal from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open private weak_of_truncations residue_prefix_unit remove_unit_observation
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CentredLocal
open private radialPhasePower_ne_zero from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PowerCorrection

private abbrev CorrectionValue := ℂ × ℝ

private def correctionValue (z : ℂ) : CorrectionValue :=
  (z, if z = 0 then 0 else 1)

private theorem correctionValue_measurable : Measurable correctionValue :=
  measurable_id.prodMk (Measurable.ite (measurableSet_singleton (0 : ℂ))
    measurable_const measurable_const)

private theorem correctionPath_measurable (J : PrimePowerTable) :
    Measurable (fun z : ProfiniteInt => fun h : ℤ =>
      correctionValue (residueCorrection J (translate h z))) :=
  Measurable.of_eval fun _ => correctionValue_measurable.comp
    ((measurableResidueCorrection J).comp (continuous_id.add continuous_const).measurable)

private theorem capped_continuous (J : PrimePowerTable) (D K : ℕ) (h : ℤ) :
    Continuous (fun z : ProfiniteInt => correctionValue (cappedCorrection J D K (translate h z))) := by
  obtain ⟨F, hF⟩ := CorrectionLimit.cappedCorrectionReading J D K
  let (p : primesThrough D) : NeZero (p.val.val ^ K) :=
    ⟨pow_ne_zero _ p.val.property.ne_zero⟩
  let R (z : ProfiniteInt) (p : primesThrough D) := residue (p.val.val ^ K) (translate h z)
  have hR : Continuous R := continuous_pi fun p =>
    (OrdinaryV89.ProfiniteInt.continuous_residue (p.val.val ^ K)).comp
      (continuous_id.add continuous_const)
  have hFC : Continuous (fun v => correctionValue (F v)) := continuous_of_discreteTopology
  simpa only [Function.comp_def, R, hF] using hFC.comp hR

private theorem adjoin_correction {A : Type} [TopologicalSpace A] [PolishSpace A]
    [MeasurableSpace A] [BorelSpace A]
    (N : ℕ → Positive) (x : ℕ → ℕ → A) (μ : ProbabilityMeasure (A × ProfiniteInt))
    (B : Set Nat.Primes) (J : PrimePowerTable) (hJ : IsPowerCorrection B J)
    (hB : Summable (fun p : B => 1 / (p.val.val : ℝ)))
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hx : Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ => (x j n, (n : ProfiniteInt))))
      atTop (𝓝 μ)) :
    Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ =>
      ((x j n, (n : ProfiniteInt)), fun h : ℤ => correctionValue (shiftedCorrection J h n))))
      atTop (𝓝 (μ.map fun y => (y, fun h : ℤ =>
        correctionValue (residueCorrection J (translate h y.2))))) := by
  apply (WindowConvergence.weakConverges_markedPath_iff _ _).mpr
  intro H
  let P := A × ProfiniteInt
  let X (j n : ℕ) : P := (x j n, (n : ProfiniteInt))
  let Y (_ n : ℕ) (h : H) := correctionValue (shiftedCorrection J h.val n)
  let Y₀ (p : P) (h : H) := correctionValue (residueCorrection J (translate h.val p.2))
  have hm : Measurable (fun y : P => (y, fun h : ℤ =>
      correctionValue (residueCorrection J (translate h y.2)))) :=
    measurable_id.prodMk ((correctionPath_measurable J).comp measurable_snd)
  have hp : Continuous (fun y : P × Path CorrectionValue =>
      (y.1, ShiftLimits.ProcessSpec.finiteProjection H y.2)) :=
    continuous_fst.prodMk ((Finset.continuous_restrict H).comp continuous_snd)
  let T (y : P × Path CorrectionValue) := (y.1, ShiftLimits.ProcessSpec.finiteProjection H y.2)
  have he (j : ℕ) :
      ((uniformPrefix (N j)).map (fun n : ℕ => (X j n, fun h : ℤ =>
        correctionValue (shiftedCorrection J h n)))).map T =
      (uniformPrefix (N j)).map (fun n => (X j n, Y j n)) :=
    probability_map_comp _ (measurable_of_countable _) hp.measurable
  have he₀ : ((μ.map fun p : P => (p, fun h : ℤ =>
      correctionValue (residueCorrection J (translate h p.2)))).map T) =
      μ.map (fun p => (p, Y₀ p)) :=
    probability_map_comp _ hm hp.measurable
  change Tendsto (fun j => ((uniformPrefix (N j)).map (fun n : ℕ => (X j n, fun h : ℤ =>
    correctionValue (shiftedCorrection J h n)))).map T) atTop
    (𝓝 (((μ.map fun p : P => (p, fun h : ℤ =>
      correctionValue (residueCorrection J (translate h p.2)))).map T)))
  simp only [he, he₀]
  let δ (b : ℕ) : ℝ := 1 / ((b : ℝ) + 1)
  have hδpos (b : ℕ) : 0 < δ b := by dsimp [δ]; positivity
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex (b : ℕ) : ∃ D K : ℕ,
      (∀ᶠ j in atTop, (uniformPrefix (N j) : Measure ℕ).real
        {n | ∃ h ∈ H, observation (shiftedCorrection J h n) ≠
          observation (cappedCorrection J D K (translate h (n : ProfiniteInt)))} < δ b) ∧
      residueHaar.real {z | ∃ h ∈ H, observation (residueCorrection J (translate h z)) ≠
        observation (cappedCorrection J D K (translate h z))} < δ b := by
    obtain ⟨D, hD⟩ := CorrectionLimit.jointApproximation B J hJ hB H (hδpos b)
    obtain ⟨K, hK⟩ := hD D le_rfl
    obtain ⟨hn, hz⟩ := hK K le_rfl
    refine ⟨D, K, ?_, hz⟩
    filter_upwards [hN.eventually hn] with j hj
    exact hj (N j).pos
  choose D K hn hz using hex
  let W (b : ℕ) (z : ProfiniteInt) (h : H) :=
    correctionValue (cappedCorrection J (D b) (K b) (translate h.val z))
  have hc (b : ℕ) : Continuous (W b) :=
    continuous_pi fun h => capped_continuous J (D b) (K b) h.val
  have hY₀ : Measurable Y₀ := Measurable.of_eval fun h =>
    ((measurable_pi_apply h.val).comp (correctionPath_measurable J)).comp measurable_snd
  have hmarg := residue_marginal N x μ hN hx
  have eq_of_observation {u v : ℂ} (e : observation u = observation v) :
      correctionValue u = correctionValue v :=
    congrArg correctionValue (congrArg Prod.fst e)
  refine weak_of_truncations (fun j => uniformPrefix (N j)) μ X Y Y₀
    (fun b _ n => W b (n : ProfiniteInt)) (fun b p => W b p.2) hY₀
    (fun b => (hc b).measurable.comp measurable_snd) ?_ ?_ ?_
  · intro b
    have hg : Continuous (fun p : P => (p, W b p.2)) :=
      continuous_id.prodMk ((hc b).comp continuous_snd)
    have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hx hg
    simpa only [probability_map_comp _ (measurable_of_countable _) hg.measurable,
      Function.comp_def] using ht
  · rw [tendstoInMeasure_iff_measureReal_dist]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hδ
      (.of_forall fun _ => measureReal_nonneg) (.of_forall fun b => ?_)
    let E := {z : ProfiniteInt | ∃ h ∈ H,
      observation (residueCorrection J (translate h z)) ≠
        observation (cappedCorrection J (D b) (K b) (translate h z))}
    have hEm : MeasurableSet E := by
      rw [show E = ⋃ h : H, {z | residueCorrection J (translate h.val z) ≠
            cappedCorrection J (D b) (K b) (translate h.val z)} by
        ext z
        dsimp [E]
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, exists_prop]
        constructor
        · rintro ⟨h, hh, hn⟩
          exact ⟨h, hh, fun e => hn (congrArg observation e)⟩
        · rintro ⟨h, hh, hn⟩
          exact ⟨h, hh, fun e => hn (congrArg Prod.fst e)⟩]
      refine MeasurableSet.iUnion fun h => (measurableSet_eq_fun ?_ ?_).compl
      · exact (measurableResidueCorrection J).comp (continuous_id.add continuous_const).measurable
      · exact ((capped_continuous J (D b) (K b) h.val).measurable.fst)
    calc
      _ ≤ (μ : Measure P).real (Prod.snd ⁻¹' E) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro p hfar
        by_contra hno
        have he : W b p.2 = Y₀ p := by
          funext h
          exact (eq_of_observation (not_not.mp (fun hn => hno ⟨h, h.property, hn⟩))).symm
        exact (not_le_of_gt hε) (by simpa [he] using hfar)
      _ = residueHaar.real E := by
        rw [← map_measureReal_apply measurable_snd hEm, hmarg]
      _ ≤ δ b := (hz b).le
  · intro ε hε η hη
    filter_upwards [hδ.eventually (gt_mem_nhds hη)] with b hb
    filter_upwards [hn b] with j hj
    refine lt_trans (lt_of_le_of_lt (measureReal_mono ?_) hj) hb
    intro n hfar
    by_contra hno
    have he : Y j n = W b (n : ProfiniteInt) := by
      funext h
      exact eq_of_observation (not_not.mp (fun hn => hno ⟨h, h.property, hn⟩))
    exact (not_lt_of_ge hε.le) (by simpa [he] using hfar)

private def primeRadius (a : Nat.Primes → ℝ) (p k : ℕ) : ℝ :=
  if hp : p.Prime then Real.exp ((k : ℝ) * a ⟨p, hp⟩) else 1

private def arithmeticRadius (a : Nat.Primes → ℝ) (m : Positive) : ℝ :=
  m.val.factorization.prod (primeRadius a)

private theorem primeRadius_pos (a : Nat.Primes → ℝ) (p k : ℕ) :
    0 < primeRadius a p k := by
  unfold primeRadius
  split <;> positivity

private theorem arithmeticRadius_pos (a : Nat.Primes → ℝ) (m : Positive) :
    0 < arithmeticRadius a m := by
  unfold arithmeticRadius Finsupp.prod
  exact Finset.prod_pos (fun p _ => primeRadius_pos a p _)

private theorem arithmeticRadius_mul (a : Nat.Primes → ℝ) :
    IsCompletelyMultiplicative (arithmeticRadius a) := by
  intro m n
  simp only [arithmeticRadius, PNat.mul_coe,
    Nat.factorization_mul m.ne_zero n.ne_zero]
  apply Finsupp.prod_add_index'
  · intro p
    by_cases hp : p.Prime <;> simp [primeRadius, hp]
  · intro p k l
    by_cases hp : p.Prime <;> simp [primeRadius, hp, Nat.cast_add, add_mul, Real.exp_add]

private theorem arithmeticRadius_data (a : Nat.Primes → ℝ) :
    RadialLimitSpec.HasRadialData (arithmeticRadius a) ∅ (allPrimeLogWeights a) := by
  intro p
  change ((p.val.factorization).prod (primeRadius a)) = _
  rw [p.property.factorization, Finsupp.prod_single_index]
  · simp [primeRadius, p.property, PowerCorrectionSpec.allPrimeLogWeights]; rfl
  · simp [primeRadius, p.property]

private theorem radialPower_norm (a : Nat.Primes → ℝ) (g : Phase) (p : Nat.Primes) (k : ℕ) :
    ‖radialPhasePower a g p k‖ = Real.exp ((k : ℝ) * a p) := by
  change ‖(Real.exp ((k : ℝ) * a p) : ℂ) * (g p.val : ℂ) ^ k‖ = _
  rw [norm_mul, Complex.norm_real, norm_pow,
    Circle.norm_coe, one_pow, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]

private theorem constructed_norm (J : PrimePowerTable) (a : Nat.Primes → ℝ) (g : Phase)
    (m : Positive) :
    ‖fromCorrection J a g m‖ = ‖extendPrimePowers J m‖ * arithmeticRadius a m := by
  simp only [fromCorrection, PowerCorrectionSpec.extendPrimePowers, arithmeticRadius,
    Finsupp.prod, norm_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  by_cases hp : p.Prime
  · simp only [dite_eq_left hp, primeRadius, norm_mul]
    rw [show ‖PowerCorrectionSpec.radialPhasePower a g ⟨p, hp⟩ (m.val.factorization p)‖ = _
      from radialPower_norm a g _ _]
  · simp [primeRadius, hp]

private theorem admissible_unmasked {B : Set Nat.Primes} {a : Nat.Primes → ℝ}
    (ha₀ : ∀ p ∈ B, a p = 0) (ha : AdmissibleRadial B (fun p => a p.val)) :
    AdmissibleRadial ∅ (allPrimeLogWeights a) := by
  refine ⟨hasSum_empty.summable, ?_⟩
  have hs := (summable_subtype_iff_indicator (s := Bᶜ)
    (f := fun p : Nat.Primes => min 1 ((a p) ^ 2) / (p.val : ℝ))).mp ha.2
  have hall : Summable (fun p : Nat.Primes => min 1 ((a p) ^ 2) / (p.val : ℝ)) := by
    refine hs.congr fun p => ?_
    by_cases hp : p ∈ B <;> simp [Set.indicator, hp, ha₀ p]
  exact hall.comp_injective Subtype.val_injective

private theorem unmasked_eq (a : Nat.Primes → ℝ) (z : ProfiniteInt) :
    radialRadius ∅ (allPrimeLogWeights a) z = unmaskedRadius ∅ (allPrimeLogWeights a) z := by
  simp [RadialSpec.radialRadius, RadialSpec.radialMask, RadialSpec.radialLiveSet]

private theorem residueObservation_measurable (J : PrimePowerTable) (a : Nat.Primes → ℝ) :
    Measurable (residueObservation J a) := by
  refine Measurable.of_eval fun h => ?_
  have hc := (measurable_pi_apply h).comp (correctionPath_measurable J)
  have hr := (measurable_pi_apply h).comp (measurableUnmaskedRadiusPath ∅ (allPrimeLogWeights a))
  exact hc.fst.prodMk ((hc.fst.norm.mul hr).prodMk hc.snd)

theorem adjoinConstructed : adjoinConstructedStatement := by
  intro A _ _ _ _ N x μ B J a g hJ ha₀ ha hN hx
  let C := Path CorrectionValue
  let E := Path (ℝ × ℝ)
  let P := A × ProfiniteInt
  let c (n : ℕ) : C := fun h => correctionValue (shiftedCorrection J h n)
  let c₀ (z : ProfiniteInt) : C := fun h => correctionValue (residueCorrection J (translate h z))
  let S (y : P × C) : (A × C) × ProfiniteInt := ((y.1.1, y.2), y.1.2)
  let G (y : P) : (A × C) × ProfiniteInt := ((y.1, c₀ y.2), y.2)
  have hS : Continuous S :=
    (continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd
  have hm : Measurable (fun y : P => (y, c₀ y.2)) :=
    measurable_id.prodMk ((correctionPath_measurable J).comp measurable_snd)
  have hG : Measurable G := hS.measurable.comp hm
  have hc := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (adjoin_correction N x μ B J hJ ha.1 hN hx) hS
  simp_rw [probability_map_comp _ (measurable_of_countable _) hS.measurable] at hc
  rw [probability_map_comp _ hm hS.measurable] at hc
  have hc' : Tendsto (fun j => (uniformPrefix (N j)).map
       (fun n : ℕ => ((x j n, c n), (n : ProfiniteInt)))) atTop (𝓝 (μ.map G)) := hc
  have hr := RadialLimit.adjoinRadial N (fun j n => (x j n, c n)) (μ.map G)
    (arithmeticRadius a) ∅ (allPrimeLogWeights a) (arithmeticRadius_mul a) (arithmeticRadius_data a)
    (admissible_unmasked ha₀ ha) hN hc'
  let F (y : ((A × C) × ProfiniteInt) × E) : P × Path Alphabet :=
    ((y.1.1.1, y.1.2), fun h =>
      ((y.1.1.2 h).1, ‖(y.1.1.2 h).1‖ * (y.2 h).2, (y.1.1.2 h).2))
  have hF : Continuous F := by
    refine (continuous_fst.fst.fst.prodMk continuous_fst.snd).prodMk (continuous_pi fun h => ?_)
    have hC : Continuous (fun y : ((A × C) × ProfiniteInt) × E => y.1.1.2 h) :=
      (continuous_apply h).comp continuous_fst.fst.snd
    have hR : Continuous (fun y : ((A × C) × ProfiniteInt) × E => (y.2 h).2) :=
      ((continuous_apply h).comp continuous_snd).snd
    exact hC.fst.prodMk ((hC.fst.norm.mul hR).prodMk hC.snd)
  have hl := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hr hF
  have hmR : Measurable (fun y : (A × C) × ProfiniteInt =>
      (y, RadialLimitSpec.radialObservation ∅ (allPrimeLogWeights a) y.2)) :=
    measurable_id.prodMk <| ((Measurable.of_eval fun h =>
      ((measurableRadialMask ∅).prodMk (measurableRadialRadius ∅ (allPrimeLogWeights a))).comp
        (continuous_id.add continuous_const : Continuous (translate h)).measurable)).comp measurable_snd
  simp_rw [probability_map_comp _ (measurable_of_countable _) hF.measurable] at hl
  rw [probability_map_comp _ hmR hF.measurable,
    probability_map_comp _ hG (hF.measurable.comp hmR)] at hl
  have hlimit (p : P) : F (G p, RadialLimitSpec.radialObservation ∅ (allPrimeLogWeights a) (G p).2) =
      (p, residueObservation J a p.2) := by
    rcases p with ⟨x, z⟩
    refine Prod.ext rfl (funext fun h => ?_)
    change (_, _ * radialRadius ∅ (allPrimeLogWeights a) (translate h z), _) = _
    rw [unmasked_eq]
    rfl
  have hrow (j n : ℕ) :
      F (((x j n, c n), (n : ProfiniteInt)), fun h =>
        RadialLimitSpec.normalizedObservation (arithmeticRadius a) ∅
          (allPrimeLogWeights a) (N j) ((n : ℤ) + h)) =
      ((x j n, (n : ProfiniteInt)), integerObservation (fromCorrection J a g) J a (N j) n) := by
    refine Prod.ext rfl (funext fun h => ?_)
    let i : ℤ := (n : ℤ) + h
    change (shiftedCorrection J h n,
      ‖shiftedCorrection J h n‖ *
        (RadialLimitSpec.normalizedObservation (arithmeticRadius a) ∅
          (allPrimeLogWeights a) (N j) i).2,
      if shiftedCorrection J h n = 0 then 0 else 1) = _
    by_cases hi : 0 < i
    · let m : Positive := ⟨i.toNat, by omega⟩
      have heq := constructed_norm J a g m
      have hzero : fromCorrection J a g m = 0 ↔ extendPrimePowers J m = 0 := by
        rw [← norm_eq_zero, heq, mul_eq_zero,
          or_iff_left (arithmeticRadius_pos a m).ne', norm_eq_zero]
      simp [integerObservation, shiftedCorrection, RadialLimitSpec.normalizedObservation,
        ShiftSpec.extend, i, hi, m, PowerCorrectionSpec.correctionCentre, heq, hzero,
        mul_left_comm]
    · simp [integerObservation, shiftedCorrection, RadialLimitSpec.normalizedObservation,
        ShiftSpec.extend, i, hi]
  simpa only [Function.comp_def, hlimit, hrow] using hl

private theorem canonical_phase_apply (f : Positive → ℂ) (p : Nat.Primes) :
    canonicalPhase f p.val = canonicalPrimePhase f ⟨p.val, p.property.pos⟩ := by
  change ShiftSpec.ofPrimeValues (fun n =>
    if hn : 0 < n then canonicalPrimePhase f ⟨n, hn⟩ else 1) p.val = _
  rw [ShiftLimits.Phase.ofPrimeValues_apply_prime _ _ p.property, dite_eq_left p.property.pos]

private theorem correctionForPhase_conditions (f : Positive → ℂ) (g : Phase)
    (hf : f 1 = 1) (hg : PhaseAgrees f g) :
    IsPowerCorrection (badPrimes f) (correctionForPhase f g) := by
  have hc := canonicalCorrectionConditions f hf
  constructor
  · intro p
    change f ((⟨p.val, p.property.pos⟩ : Positive) ^ (0 : ℕ)) /
      radialPhasePower (canonicalLogWeight f) g p 0 = 1
    simp only [PowerCorrectionSpec.radialPhasePower, pow_zero, Nat.cast_zero,
      zero_mul, Real.exp_zero, Complex.ofReal_one, mul_one, div_one]
    exact hf
  · intro p
    have he : correctionForPhase f g p 1 = canonicalCorrection f p 1 := by
      by_cases hp : p ∈ badPrimes f
      · have hz : f ⟨p.val, p.property.pos⟩ = 0 := hp
        change f ((⟨p.val, p.property.pos⟩ : Positive) ^ (1 : ℕ)) /
          radialPhasePower (canonicalLogWeight f) g p 1 =
          f ((⟨p.val, p.property.pos⟩ : Positive) ^ (1 : ℕ)) /
            radialPhasePower (canonicalLogWeight f) (canonicalPhase f) p 1
        rw [pow_one, hz, zero_div, zero_div]
      · have hgp := (hg p hp).trans (canonical_phase_apply f p).symm
        simp only [correctionForPhase, PowerCorrectionSpec.canonicalCorrection,
          PowerCorrectionSpec.radialPhasePower, hgp]
    exact he.trans (hc.2 p)

private theorem fixed_reconstruction (f : Positive → ℂ) (g : Phase) (hf : f 1 = 1)
    (hm : IsMultiplicative f) :
    fromCorrection (correctionForPhase f g) (canonicalLogWeight f) g = f := by
  have h (g' : Phase) : fromCorrection (correctionForPhase f g') (canonicalLogWeight f) g' =
      extendPrimePowers (fun p ν => f (⟨p.val, p.property.pos⟩ ^ ν)) := by
    simp only [fromCorrection, correctionForPhase, div_mul_cancel₀ _ (radialPhasePower_ne_zero _ _ _ _)]
  calc
    _ = fromCorrection (correctionForPhase f (canonicalPhase f)) (canonicalLogWeight f)
        (canonicalPhase f) := (h g).trans (h _).symm
    _ = f := (primePowerReconstruction f hf hm).symm

theorem adjoin : adjoinStatement := by
  intro A _ _ _ _ N x μ f g hf hm ha hg hN hx
  have hgood (p : {p : Nat.Primes // p ∉ badPrimes f}) :
      canonicalLogWeight f p.val = Real.log ‖f ⟨p.val.val, p.val.property.pos⟩‖ := by
    exact ite_eq_right p.property
  have ha' : AdmissibleRadial (badPrimes f) (fun p => canonicalLogWeight f p.val) :=
    ⟨ha.1, by simpa only [hgood] using ha.2⟩
  have hh := adjoinConstructed N x μ (badPrimes f) (correctionForPhase f g)
    (canonicalLogWeight f) g (correctionForPhase_conditions f g hf hg)
    (canonicalLogWeightBad f) ha' hN hx
  rwa [fixed_reconstruction f g hf hm] at hh

theorem identify : identifyStatement := by
  intro A _ _ _ _ N x ν f g hf hm ha hg hN hν
  have hp := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν
    (continuous_fst : Continuous (Prod.fst :
      (A × ProfiniteInt) × Path Alphabet → A × ProfiniteInt))
  simp_rw [probability_map_comp _ (measurable_of_countable _) measurable_fst] at hp
  exact tendsto_nhds_unique hν (adjoin N x (ν.map Prod.fst) f g hf hm ha hg hN hp)

theorem fullLimit : fullLimitStatement := by
  intro f g hf hm ha hg
  let N (j : ℕ) : Positive := Nat.succPNat j
  have hN : Tendsto (fun j => (N j : ℕ)) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_succ j) tendsto_id
  have hh := remove_unit_observation N _ _ (residueObservation_measurable _ _)
    (adjoin N (fun _ _ => ()) _ f g hf hm ha hg hN (residue_prefix_unit N hN))
  have hcofinal : Tendsto (fun n : ℕ+ => n.natPred) atTop atTop := by
    refine tendsto_atTop_atTop_of_monotone (fun m n h => Nat.sub_le_sub_right h 1) ?_
    intro b
    exact ⟨Nat.succPNat b, by simp⟩
  exact (hh.comp hcofinal).congr' (.of_forall fun n => by
    simp only [Function.comp_apply, N, PNat.succPNat_natPred])

theorem canonicalLimit : canonicalLimitStatement := by
  intro f hf hm ha
  exact fullLimit f (canonicalPhase f) hf hm ha (fun p _ => canonical_phase_apply f p)

private theorem correctionForPhase_norm (f : Positive → ℂ) (g₁ g₂ : Phase)
    (p : Nat.Primes) (ν : ℕ) :
    ‖correctionForPhase f g₁ p ν‖ = ‖correctionForPhase f g₂ p ν‖ := by
  simp only [correctionForPhase, norm_div, radialPower_norm]

theorem phaseIndependence : phaseIndependenceStatement := by
  intro f g₁ g₂ N n hf ha hg₁ hg₂
  refine ⟨fun _ => rfl, ?_⟩
  have h₁ := CorrectionLimit.finiteProduct _ _ (correctionForPhase_conditions f g₁ hf hg₁) ha.1
  have h₂ := CorrectionLimit.finiteProduct _ _ (correctionForPhase_conditions f g₂ hf hg₂) ha.1
  filter_upwards [h₁, h₂] with z hz₁ hz₂
  intro h
  obtain ⟨s₁, hs₁, he₁⟩ := hz₁ h
  obtain ⟨s₂, hs₂, he₂⟩ := hz₂ h
  let s := s₁ ∪ s₂
  have hnorm : ‖residueCorrection (correctionForPhase f g₁) (translate h z)‖ =
      ‖residueCorrection (correctionForPhase f g₂) (translate h z)‖ := by
    change ‖PowerCorrectionSpec.residueCorrection (correctionForPhase f g₁)
      (ResidueSpec.translate h z)‖ =
      ‖PowerCorrectionSpec.residueCorrection (correctionForPhase f g₂) (ResidueSpec.translate h z)‖
    rw [he₁, he₂]
    rw [Finset.prod_subset (Finset.subset_union_left (s₁ := s₁) (s₂ := s₂))
      (fun p _ hp => hs₁ p hp),
      Finset.prod_subset (Finset.subset_union_right (s₁ := s₁) (s₂ := s₂))
      (fun p _ hp => hs₂ p hp)]
    simp only [norm_prod]
    exact Finset.prod_congr rfl (fun p _ => correctionForPhase_norm f g₁ g₂ p _)
  have hzero : residueCorrection (correctionForPhase f g₁) (translate h z) = 0 ↔
      residueCorrection (correctionForPhase f g₂) (translate h z) = 0 := by
    rw [← norm_eq_zero (a := residueCorrection (correctionForPhase f g₁) (translate h z)),
      hnorm, norm_eq_zero]
  simp only [residueObservation, hnorm, hzero]

end
end ComplexShiftLimits.GeneralModulus
