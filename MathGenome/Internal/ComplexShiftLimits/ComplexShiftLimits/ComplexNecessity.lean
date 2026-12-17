import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ComplexNecessity
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexModel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BadPrimes
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Concentration
import Mathlib.MeasureTheory.Measure.Portmanteau
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RadialLimit
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Drift
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ShiftLaws
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseNecessity
import Mathlib.Data.Nat.Factorization.Induction
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology ENNReal BigOperators

namespace ComplexShiftLimits

open ShiftSpec ResidueSpec RadialSpec PhaseModelSpec ComplexModelSpec ComplexNecessitySpec
open ConcentrationFrequenciesSpec (additiveValue)
open ShiftLimits.ProcessSpec (shiftedRow Stationary)

noncomputable section

set_option backward.isDefEq.respectTransparency false

open private additiveValue_mul additiveValue_prime from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConcentrationFrequencies
open private tendsto_map_parameter continuous_normalizedModulus continuous_modulusPath
  map_normalized_cancel from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Drift
open private observation_measurable from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RadialLimit
open private ae_residue_nonzero_iff_valuation_zero from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RadialSeries

private theorem map_map_proba {A D C : Type*} [MeasurableSpace A] [MeasurableSpace D]
    [MeasurableSpace C] (μ : ProbabilityMeasure A) {g : A → D} {k : D → C}
    (hg : Measurable g) (hk : Measurable k) :
    (μ.map g).map k = μ.map (k ∘ g) := by
  apply Subtype.ext
  exact Measure.map_map hk hg

private theorem map_id_proba {A : Type*} [MeasurableSpace A] (μ : ProbabilityMeasure A) :
    μ.map id = μ := Subtype.ext Measure.map_id

private theorem live_origin {X : ProcessLaw ℂ} (hs : Stationary X)
    (hX : X ≠ zeroComplexLaw) : (X : Measure (Path ℂ)) {x | x 0 ≠ 0} ≠ 0 := by
  let A (i : ℤ) : Set (Path ℂ) := {x | x i ≠ 0}
  have hA (i : ℤ) : MeasurableSet (A i) :=
    (isOpen_ne_fun (continuous_apply i) continuous_const).measurableSet
  have he (i : ℤ) : (X : Measure (Path ℂ)) (A (i + 1)) = (X : Measure (Path ℂ)) (A i) := by
    have h := congrArg (fun μ : ProcessLaw ℂ => (μ : Measure (Path ℂ)) (A i)) hs
    rw [ProbabilityMeasure.map_apply' _ ShiftLimits.continuous_shift.measurable.aemeasurable
      (hA i)] at h
    exact h
  intro hz
  have hzall (i : ℤ) : (X : Measure (Path ℂ)) (A i) = 0 := by
    induction i using Int.induction_on with
    | zero => exact hz
    | succ i ih => rw [he, ih]
    | pred i ih => simpa only [sub_add_cancel, ih] using (he (-(i : ℤ) - 1)).symm
  have hzero : (fun x : Path ℂ => x) =ᵐ[(X : Measure (Path ℂ))] fun _ => 0 := by
    have h := ae_all_iff.2 (fun i : ℤ => show ∀ᵐ x ∂(X : Measure (Path ℂ)), x i = 0 from by
      simpa [ae_iff, A] using hzall i)
    filter_upwards [h] with x hx using funext hx
  apply hX
  apply Subtype.ext
  exact (Measure.map_id.symm.trans (Measure.map_congr hzero)).trans (by simp; rfl)

private theorem mul_support_and_log (f : Positive → ℂ) (hf : IsCompletelyMultiplicative f)
    (hnz : ∃ n, f n ≠ 0) (n : Positive) :
    f n = (‖f n‖ : ℂ) * ((supportPhase f) n.val : ℂ) ∧
      (f n ≠ 0 → Real.log ‖f n‖ = additiveValue (fun p => Real.log ‖extend f p‖) n.val) := by
  classical
  obtain ⟨m, hm⟩ := hnz
  have h1 : f 1 = 1 := mul_right_cancel₀ hm (by simpa using (hf 1 m).symm)
  refine Nat.recOnMul (motive := fun k => ∀ hk : 0 < k,
    f ⟨k, hk⟩ = (‖f ⟨k, hk⟩‖ : ℂ) * ((supportPhase f) k : ℂ) ∧
    (f ⟨k, hk⟩ ≠ 0 → Real.log ‖f ⟨k, hk⟩‖ =
      additiveValue (fun p => Real.log ‖extend f p‖) k)) ?_ ?_ ?_ ?_ n.val n.pos
  · intro h
    omega
  · intro h
    change f 1 = _ ∧ (_ → _)
    simp [h1, additiveValue, ShiftLimits.Phase.one_apply]
  · intro p hp h
    have hpn : extend f (p : ℤ) = f ⟨p, h⟩ := by simp [ShiftSpec.extend, h]
    refine ⟨?_, fun _ => by rw [additiveValue_prime _ hp, hpn]⟩
    rw [supportPhase, ShiftLimits.Phase.ofPrimeValues_apply_prime _ _ hp, dite_eq_left h]
    by_cases hz : f ⟨p, h⟩ = 0
    · simp [hz]
    · split_ifs
      change f ⟨p, h⟩ = (‖f ⟨p, h⟩‖ : ℂ) * (f ⟨p, h⟩ / (‖f ⟨p, h⟩‖ : ℂ))
      have hnorm : (‖f (⟨p, h⟩ : Positive)‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      field_simp
  · intro p q ihp ihq hpq
    have hp := Nat.pos_of_ne_zero (Nat.ne_zero_of_mul_ne_zero_left hpq.ne')
    have hq := Nat.pos_of_ne_zero (Nat.ne_zero_of_mul_ne_zero_right hpq.ne')
    rw [show f ⟨p * q, hpq⟩ = f ⟨p, hp⟩ * f ⟨q, hq⟩ from hf (⟨p, hp⟩ : Positive) (⟨q, hq⟩ : Positive),
      norm_mul, Complex.ofReal_mul, ShiftLimits.Phase.map_mul _ hp hq, Circle.coe_mul]
    refine ⟨?_, ?_⟩
    · nth_rw 1 [(ihp hp).1, (ihq hq).1]
      ring
    · intro hz
      rw [additiveValue_mul _ hp.ne' hq.ne',
        Real.log_mul (norm_ne_zero_iff.mpr (left_ne_zero_of_mul hz))
          (norm_ne_zero_iff.mpr (right_ne_zero_of_mul hz)),
        (ihp hp).2 (left_ne_zero_of_mul hz), (ihq hq).2 (right_ne_zero_of_mul hz)]

private theorem radial_admissible (f : Positive → ℂ) (N : ℕ → Positive) (X : ProcessLaw ℂ)
    (hf : IsCompletelyMultiplicative f) (hlim : IsOrdinaryShiftLimitAlong f N X)
    (hX : X ≠ zeroComplexLaw) : AdmissibleRadial (badPrimeSet f) (goodPrimeLogs f) := by
  classical
  have hN : Tendsto N atTop atTop := tendsto_atTop.2 fun ⟨b, hb⟩ =>
    hlim.1.eventually_ge_atTop b
  have hbad : ¬ BadPrimesSpec.DivergentBadPrimes f := by
    intro hd
    exact hX (tendsto_nhds_unique hlim.2
      ((BadPrimes.fullZeroLimit f (fun m n _ => hf m n) hd).comp hN))
  have hs := ShiftLaws.stationary (fun _ => ShiftSpec.extend f) N X hlim
  have hmass := live_origin hs hX
  let A (k : ℕ) : Set (Path ℂ) :=
    {x | Real.exp (-((k : ℝ) + 1)) < ‖x 0‖ ∧ ‖x 0‖ < Real.exp ((k : ℝ) + 1)}
  have hA (k : ℕ) : IsOpen (A k) :=
    (isOpen_lt continuous_const (continuous_apply (0 : ℤ)).norm).inter
      (isOpen_lt (continuous_apply (0 : ℤ)).norm continuous_const)
  have hcover : {x : Path ℂ | x 0 ≠ 0} = ⋃ k, A k := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro hx
      have hx' := norm_pos_iff.mpr hx
      obtain ⟨k, hk⟩ := exists_nat_gt |Real.log ‖x 0‖|
      have h₁ : -((k : ℝ) + 1) < Real.log ‖x 0‖ := by
        linarith [neg_abs_le (Real.log ‖x 0‖)]
      have h₂ : Real.log ‖x 0‖ < (k : ℝ) + 1 := by
        linarith [le_abs_self (Real.log ‖x 0‖)]
      exact ⟨k, (Real.exp_lt_exp.mpr h₁).trans_eq (Real.exp_log hx'),
        (Real.exp_log hx').symm.trans_lt (Real.exp_lt_exp.mpr h₂)⟩
    · rintro ⟨k, hk⟩
      exact norm_pos_iff.mp ((Real.exp_pos _).trans hk.1)
  rw [hcover] at hmass
  obtain ⟨k, hk⟩ := not_forall.mp (fun h => hmass (measure_iUnion_null h))
  have hk' : 0 < (X : Measure (Path ℂ)) (A k) := pos_iff_ne_zero.mpr hk
  let R : ℝ := (k : ℝ) + 1
  let δ : ℝ := ((X : Measure (Path ℂ)) (A k)).toReal / 2
  have hδ : 0 < δ := half_pos (ENNReal.toReal_pos hk (measure_ne_top _ _))
  have hdlt : ENNReal.ofReal δ < (X : Measure (Path ℂ)) (A k) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hk (measure_ne_top _ _)) |>.2
      (half_lt_self (ENNReal.toReal_pos hk (measure_ne_top _ _)))
  have hevent : ∀ᶠ j in atTop,
      ENNReal.ofReal δ ≤ (empiricalLaw (ShiftSpec.extend f) (N j) : Measure (Path ℂ)) (A k) :=
    (eventually_lt_of_lt_liminf (hdlt.trans_le
      (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim.2 (hA k)))).mono
        fun _ h => h.le
  have hex : ∃ n, f n ≠ 0 := by
    by_contra! h
    have heq : f = fun _ => 0 := funext h
    subst f
    exact hX (tendsto_nhds_unique hlim.2 (BadPrimes.identicallyZeroLimit.2.comp hN))
  have hsum := concentration (fun p => Real.log ‖ShiftSpec.extend f p‖) R δ
    (by dsimp [R]; positivity) hδ (by
      intro M
      obtain ⟨j, hjM, hj⟩ := ((hlim.1.eventually_ge_atTop M).and hevent).exists
      refine ⟨N j, hjM, hj.trans ?_⟩
      change (((uniformPrefix (N j)).map (shiftedRow (ShiftSpec.extend f))) : Measure _) (A k) ≤ _
      rw [ProbabilityMeasure.map_apply' _ (measurable_of_countable _).aemeasurable (hA k).measurableSet]
      apply measure_mono_ae
      have hn : ∀ᵐ n ∂(uniformPrefix (N j) : Measure ℕ), 0 < n := by
        -- The prefix measure is supported on positive integers.
        apply ae_iff.mpr
        change ProbabilityTheory.uniformOn (Icc 1 ((N j : Positive) : ℕ)) _ = 0
        rw [ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply MeasurableSet.of_discrete]
        simp
      filter_upwards [hn] with n hn hnA
      have he : ShiftSpec.extend f (n : ℤ) = f ⟨n, hn⟩ := by simp [ShiftSpec.extend, hn]
      have hbounds : Real.exp (-R) < ‖f ⟨n, hn⟩‖ ∧ ‖f ⟨n, hn⟩‖ < Real.exp R := by
        simpa [A, shiftedRow, he, R] using hnA
      have hpos : 0 < ‖f ⟨n, hn⟩‖ := (Real.exp_pos _).trans hbounds.1
      have hlog : Real.log ‖f ⟨n, hn⟩‖ =
          additiveValue (fun p => Real.log ‖ShiftSpec.extend f p‖) n :=
        (mul_support_and_log f hf hex ⟨n, hn⟩).2 (norm_pos_iff.mp hpos)
      rw [← hlog]
      exact abs_le.mpr ⟨(Real.lt_log_iff_exp_lt hpos).2 hbounds.1 |>.le,
        (Real.log_lt_iff_lt_exp hpos).2 hbounds.2 |>.le⟩)
  constructor
  · apply (summable_subtype_iff_indicator (s := badPrimeSet f)
      (f := fun p : Nat.Primes => 1 / (p.val : ℝ))).2
    have h := not_not.mp hbad
    refine h.congr fun p => ?_
    by_cases hp : p ∈ badPrimeSet f
    · have hpf : f ⟨p.val, p.property.pos⟩ = 0 := hp
      simp [Set.indicator_of_mem hp, hpf, one_div]
    · have hpf : f ⟨p.val, p.property.pos⟩ ≠ 0 := hp
      simp [Set.indicator_of_notMem hp, hpf]
  · refine (hsum.subtype _).congr fun p => ?_
    have hp : 0 < p.val.val := p.val.property.pos
    simp [goodPrimeLogs, ShiftSpec.extend, hp]

private abbrev haarResidues : ProbabilityMeasure ProfiniteInt := ⟨residueHaar, inferInstance⟩

private theorem norm_radius_limit (f : Positive → ℂ) (N : ℕ → Positive)
    (hf : IsCompletelyMultiplicative f)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (ha : AdmissibleRadial (badPrimeSet f) (goodPrimeLogs f)) :
    let B := badPrimeSet f
    let a := goodPrimeLogs f
    Tendsto (fun j => (empiricalLaw (ShiftSpec.extend f) (N j)).map
      (DriftSpec.normalizedModulus (radialCentre B a (N j)))) atTop
        (𝓝 (haarResidues.map (radialRadiusPath B a))) := by
  dsimp only
  let B := badPrimeSet f
  let a := goodPrimeLogs f
  let ψ : ProfiniteInt × Path (ℝ × ℝ) → Path ℝ := fun x h => (x.2 h).2
  have hψ : Continuous ψ := continuous_pi fun h => ((continuous_apply h).comp continuous_snd).snd
  have hN' : Tendsto N atTop atTop := tendsto_atTop.2 fun ⟨b, hb⟩ =>
    hN.eventually_ge_atTop b
  obtain ⟨hm, hp⟩ := RadialLimit.normRadialData f hf
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    ((RadialLimit.radialLimit (fun n => ‖f n‖) B a hm hp ha).comp hN') hψ
  let u (j : ℕ) (k : ℤ) := (RadialLimitSpec.normalizedObservation (fun n => ‖f n‖) B a (N j) k).2
  have hu : IsShiftLimitAlong u N (haarResidues.map (radialRadiusPath B a)) := by
    refine ⟨hN, ?_⟩
    change Tendsto _ _ (𝓝 ((haarResidues.map fun z => (z, RadialLimitSpec.radialObservation B a z)).map ψ)) at h
    rw [map_map_proba _ (show Measurable (fun z => (z, RadialLimitSpec.radialObservation B a z))
      from measurable_id.prodMk (observation_measurable B a)) hψ.measurable] at h
    simp only [Function.comp_apply] at h
    simp_rw [map_map_proba _ (measurable_of_countable _) hψ.measurable] at h
    exact h
  let v (j : ℕ) := DriftSpec.normalizedModulus (radialCentre B a (N j)) (ShiftSpec.extend f)
  have hv := (ShiftLaws.nonpositiveConvention u v N _ (fun j k hk => by
    simp [u, v, RadialLimitSpec.normalizedObservation, ShiftSpec.extend,
      DriftSpec.normalizedModulus, hk])).mp hu
  refine hv.2.congr' (.of_forall fun j => ?_)
  exact (map_map_proba _ (measurable_of_countable _)
    ((continuous_normalizedModulus.comp (continuous_const.prodMk continuous_id)).measurable)).symm


private theorem radius_mass (B : Set Nat.Primes) (a : RadialLogWeights B) (c : ℝ) :
    ((haarResidues.map (fun z h => Real.exp c * radialRadiusPath B a z h)) :
      Measure (Path ℝ)) {x | 0 < x 0} = residueHaar (radialLiveSet B) := by
  have hm : Measurable (fun z h => Real.exp c * radialRadiusPath B a z h) :=
    Measurable.of_eval (fun h => measurable_const.mul
      ((measurable_pi_apply h).comp (measurableRadialRadiusPath B a)))
  rw [ProbabilityMeasure.map_apply' _ hm.aemeasurable
    ((isOpen_lt continuous_const (continuous_apply (0 : ℤ))).measurableSet)]
  congr 1
  ext z
  change 0 < Real.exp c * radialRadius B a (translate 0 z) ↔ z ∈ radialLiveSet B
  rw [mul_pos_iff_of_pos_left (Real.exp_pos c), radialRadiusPosIff]
  simp [ResidueSpec.translate, ResidueSpec.diagonal]

theorem radialNecessity : radialNecessityStatement := by
  intro f N X hf hlim hX
  dsimp only
  let B := badPrimeSet f
  let a := goodPrimeLogs f
  have ha := radial_admissible f N X hf hlim hX
  have hrad := norm_radius_limit f N hf hlim.1 ha
  obtain ⟨hd, hdpos⟩ := RadialSeries.liveDensity B ha.1
  have hm : (haarResidues.map (radialRadiusPath B a) : Measure (Path ℝ)) {x | 0 < x 0} ≠ 0 := by
    rw [show (radialRadiusPath B a) = (fun z h => Real.exp 0 * radialRadiusPath B a z h) by simp,
      radius_mass]
    intro hz
    simp [Measure.real, hz] at hd
    linarith
  let c (j : ℕ) := radialCentre B a (N j)
  obtain ⟨ℓ, hℓ, _⟩ := finiteCentreLimit _ c _ X hrad hm hlim.2 hX
  refine ⟨ha, ?_, hdpos, ℓ, hℓ⟩
  let F : ℝ × Path ℝ → Path ℝ := fun p h => Real.exp p.1 * p.2 h
  have hF : Continuous F := continuous_pi fun h =>
    (Real.continuous_exp.comp continuous_fst).mul ((continuous_apply h).comp continuous_snd)
  have hscaled := tendsto_map_parameter hrad hℓ hF
  have hx := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim.2 continuous_modulusPath
  have heq : X.map (fun x h => ‖x h‖) =
      haarResidues.map (fun z h => Real.exp ℓ * radialRadiusPath B a z h) := by
    have hscaled' := hscaled.congr' (.of_forall fun j => map_normalized_cancel
      (empiricalLaw (ShiftSpec.extend f) (N j)) (c j))
    change Tendsto _ _ (𝓝 ((haarResidues.map (radialRadiusPath B a)).map (fun x => F (ℓ, x)))) at hscaled'
    rw [map_map_proba _ (measurableRadialRadiusPath B a)
        (show Measurable (fun x : Path ℝ => F (ℓ, x)) from
          (hF.comp (continuous_const.prodMk continuous_id)).measurable)] at hscaled'
    exact tendsto_nhds_unique hx hscaled'
  have he := congrArg (fun μ : ProcessLaw ℝ => (μ : Measure (Path ℝ)).real {x | 0 < x 0}) heq
  simp only [Measure.real, radius_mass] at he
  have hmod : Continuous (fun (x : Path ℂ) (h : ℤ) => ‖x h‖) := continuous_modulusPath
  rw [ProbabilityMeasure.map_apply' _ hmod.measurable.aemeasurable
    ((isOpen_lt continuous_const (continuous_apply (0 : ℤ))).measurableSet)] at he
  simpa only [Set.preimage_ofPred_eq, norm_pos_iff, Measure.real] using he.trans hd

open private primesThroughTendsto centredSeriesUnshifted translatePreserving from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalSeries

open Classical in
private theorem erase_bad_eval (B : Set Nat.Primes) (w : Phase) (p : Nat.Primes) :
    eraseBadPhase B w p.val = if p ∈ B then 1 else w p.val := by
  classical
  rw [eraseBadPhase, ShiftLimits.Phase.ofPrimeValues_apply_prime _ _ p.property]
  by_cases hp : p ∈ B
  · simp [hp, show ∃ q : B, q.val.val = p.val from ⟨⟨p, hp⟩, rfl⟩]
  · have hn : ¬ ∃ q : B, q.val.val = p.val := by
      rintro ⟨q, hq⟩
      exact hp ((Subtype.ext hq : q.val = p) ▸ q.property)
    simp [hp, hn]

open Classical in
private theorem erase_bad_angle (B : Set Nat.Primes) (w : Phase) (p : Nat.Primes) :
    principalAngle (eraseBadPhase B w) p = if p ∈ B then 0 else principalAngle w p := by
  classical
  change Complex.arg (eraseBadPhase B w p.val : ℂ) = _
  show _ = if p ∈ B then 0 else Complex.arg (w p.val : ℂ)
  rw [erase_bad_eval]
  split <;> simp [Complex.arg_one]

theorem badPhaseCorrection : badPhaseCorrectionStatement := by
  classical
  intro B w hB hw
  dsimp only
  let w' := eraseBadPhase B w
  let b := badAngleWeight B w
  let c := badAngleCentre B w
  have hw' : AdmissiblePhase w' := by
    apply hw.of_nonneg_of_le
    · intro p
      positivity
    · intro p
      change principalAngle (eraseBadPhase B w) p ^ 2 / (p.val : ℝ) ≤ _
      rw [erase_bad_angle]
      split
      · simp; positivity
      · rfl
  have hB' : Summable (B.indicator fun p : Nat.Primes => 1 / (p.val : ℝ)) :=
    (summable_subtype_iff_indicator (s := B)).1 hB
  have habs : Summable (fun p => |b p|) := by
    apply (hB'.mul_left (2 * Real.pi)).of_nonneg_of_le (fun _ => abs_nonneg _)
    intro p
    by_cases hp : p ∈ B
    · simp only [b, badAngleWeight, ite_eq_left hp, Set.indicator_of_mem hp, abs_mul,
        one_div, ResidueSpec.valuationMean]
      have hπ : |principalAngle w p| ≤ Real.pi := by
        have h := (principalAngleSpec w p).1
        exact abs_le.2 ⟨h.1.le, h.2⟩
      have hp₂ : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
      rw [abs_of_pos (inv_pos.mpr (by linarith) : 0 < ((p.val : ℝ) - 1)⁻¹)]
      have hn : (p.val : ℝ) - 1 ≠ 0 := by linarith
      have hp0 : (0 : ℝ) < p.val := by linarith
      calc
        |principalAngle w p| * ((p.val : ℝ) - 1)⁻¹ ≤ Real.pi * ((p.val : ℝ) - 1)⁻¹ :=
          mul_le_mul_of_nonneg_right hπ (inv_nonneg.mpr (by linarith))
        _ ≤ (2 * Real.pi) * (p.val : ℝ)⁻¹ := by
          field_simp [hp0, show (0 : ℝ) < (p.val : ℝ) - 1 by linarith]
          nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hp₂)]
    · simp [b, badAngleWeight, hp]
  have hb : Tendsto (fun N => ∑ p ∈ primesThrough N, b p) atTop (𝓝 c) :=
    habs.of_abs.hasSum.comp primesThroughTendsto
  have hadd (N : ℕ) : ∑ p ∈ primesThrough N, principalAngle w p * valuationMean p =
      (∑ p ∈ primesThrough N, principalAngle w' p * valuationMean p) +
        ∑ p ∈ primesThrough N, b p := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p ∈ B <;> simp [w', b, erase_bad_angle, badAngleWeight, hp]
  refine ⟨fun p hp => by simp [erase_bad_eval, hp], hw', habs, ?_, ?_⟩
  · intro χ
    have hzero : ∀ᵐ z ∂residueHaar, ∀ p : Nat.Primes,
        residue p.val z ≠ 0 → valuation p z = 0 :=
      ae_all_iff.2 fun p => (ae_residue_nonzero_iff_valuation_zero p).mono fun _ h => by
        simpa [ResidueSpec.translate, ResidueSpec.diagonal] using h.mp
    have hin (v : Phase) (hv : AdmissiblePhase v) :
        TendstoInMeasure residueHaar (centredPrimeSum (principalAngle v)) atTop
          (centredSeries (principalAngle v)) :=
      tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
        (centredSeriesUnshifted hv).2
    obtain ⟨s, hs, h₁⟩ := (hin w hw).exists_seq_tendsto_ae
    obtain ⟨t, ht, h₂⟩ := ((hin w' hw').comp hs.tendsto_atTop).exists_seq_tendsto_ae
    filter_upwards [hzero, h₁, h₂] with z hz hz₁ hz₂ hlive
    have he (N : ℕ) : centredPrimeSum (principalAngle w) N z =
        centredPrimeSum (principalAngle w') N z - ∑ p ∈ primesThrough N, b p := by
      simp only [centredPrimeSum, ResidueSpec.centredPrimeSum]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : p ∈ B
      · simp [w', b, erase_bad_angle, badAngleWeight, hp, hz p (hlive ⟨p, hp⟩)]
      · simp [w', b, erase_bad_angle, badAngleWeight, hp]
    have hser : centredSeries (principalAngle w) z = centredSeries (principalAngle w') z - c :=
      tendsto_nhds_unique (hz₁.comp ht.tendsto_atTop)
        ((hz₂.sub (hb.comp (hs.tendsto_atTop.comp ht.tendsto_atTop))).congr'
          (.of_forall fun j => (he (s (t j))).symm))
    change localCharacter χ z * Circle.exp (centredSeries (principalAngle w) z) =
      (localCharacter χ z * Circle.exp (centredSeries (principalAngle w') z)) * Circle.exp (-c)
    rw [hser, sub_eq_add_neg, Circle.exp_add, mul_assoc]
  · refine ((Circle.exp.continuous.continuousAt.tendsto).comp hb.neg).congr' (.of_forall fun N => ?_)
    change Circle.exp (-(∑ p ∈ primesThrough N, b p)) = _
    simp only [ResidueSpec.centreRotation]
    rw [hadd, Circle.exp_add,
      Circle.exp_neg]
    change _ = Circle.exp (∑ p ∈ primesThrough N, principalAngle w' p * valuationMean p) / _
    simp [div_eq_mul_inv, mul_comm, mul_left_comm]

open private tendsto_of_prefix_test_bound from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PrefixLimits

private theorem marked_boundary {E : Type} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] (N : ℕ → Positive) (a a' : ℕ → Path E)
    (μ : MarkedLaw E) (h : IsMarkedShiftLimitAlong a N μ)
    (he : ∀ j i, 0 < i → a j i = a' j i) : IsMarkedShiftLimitAlong a' N μ := by
  let M := ProfiniteInt × ℝ
  let reorder : ProfiniteInt × ℝ × Path E → M × Path E := fun x => ((x.1, x.2.1), x.2.2)
  let restore : M × Path E → ProfiniteInt × ℝ × Path E := fun x => (x.1.1, x.1.2, x.2)
  have hr : Continuous reorder := (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
  have hs : Continuous restore := continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
  have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h.2 hr
  refine ⟨h.1, ?_⟩
  suffices ht : Tendsto (fun j => (markedEmpiricalLaw (a' j) (N j)).map reorder)
      atTop (𝓝 (μ.map reorder)) by
    simpa only [map_map_proba _ hr.measurable hs.measurable,
      show restore ∘ reorder = id from rfl, map_id_proba] using
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht hs
  apply (WindowConvergence.weakConverges_markedPath_iff _ _).2
  intro H
  have hH := (WindowConvergence.weakConverges_markedPath_iff _ _).1 hlim H
  apply (ShiftLimits.weakConverges_iff _ _ _).2
  intro g
  apply tendsto_of_prefix_test_bound h.1 ((ShiftLimits.weakConverges_iff _ _ _).1 hH g)
    (C := 2 * ‖g‖ * (2 * ∑ i ∈ H, (i.natAbs : ℝ)))
  intro j
  let ν := (uniformPrefix (N j) : Measure ℕ)
  let Q (r : Path E) (n : ℕ) :=
    (((n : ProfiniteInt), (n : ℝ) / ((N j : ℕ) : ℝ)),
      ShiftLimits.ProcessSpec.finiteProjection H (shiftedRow r n))
  have hint (r : Path E) :
      (∫ x, g x ∂(((markedEmpiricalLaw r (N j)).map reorder).map
        (fun x => (x.1, ShiftLimits.ProcessSpec.finiteProjection H x.2)) : Measure _)) =
          ∫ n, g (Q r n) ∂ν := by
    change (∫ x, g x ∂((((uniformPrefix (N j)).map (fun n : ℕ =>
      ((n : ProfiniteInt), (n : ℝ) / ((N j : ℕ) : ℝ), shiftedRow r n))).map reorder).map
        (fun x => (x.1, ShiftLimits.ProcessSpec.finiteProjection H x.2)) : Measure _)) = _
    have hproj : Measurable (fun x : M × Path E => (x.1, ShiftLimits.ProcessSpec.finiteProjection H x.2)) :=
      measurable_fst.prodMk ((Measurable.of_eval fun (i : H) => measurable_pi_apply i.val).comp measurable_snd)
    rw [map_map_proba _ (measurable_of_countable _) hr.measurable,
      map_map_proba _ (measurable_of_countable _) hproj]
    exact integral_map (measurable_of_countable _).aemeasurable g.continuous.aestronglyMeasurable
  rw [hint, hint]
  have hi (r : Path E) : Integrable (fun n => g (Q r n)) ν :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable ‖g‖
      (.of_forall fun _ => g.norm_coe_le_norm _)
  let D := {n | ShiftLimits.ProcessSpec.finiteProjection H (shiftedRow (a j) n) ≠
    ShiftLimits.ProcessSpec.finiteProjection H (shiftedRow (a' j) n)}
  have hD : MeasurableSet D := MeasurableSet.of_discrete
  have hdiff : (fun n => g (Q (a' j) n) - g (Q (a j) n)) =
      D.indicator (fun n => g (Q (a' j) n) - g (Q (a j) n)) := by
    funext n
    by_cases hn : n ∈ D
    · rw [Set.indicator_of_mem hn]
    · rw [Set.indicator_of_notMem hn]
      have hd := not_ne_iff.mp hn
      simp [Q, hd]
  rw [← integral_sub (hi _) (hi _), hdiff, integral_indicator hD]
  have hnorm : ‖∫ n in D, g (Q (a' j) n) - g (Q (a j) n) ∂ν‖ ≤ 2 * ‖g‖ * ν.real D := by
    simpa only [measureReal_def, Measure.restrict_apply_univ] using
      (norm_integral_le_of_norm_le_const (μ := ν.restrict D) (.of_forall fun n =>
        (norm_sub_le _ _).trans (by
          linarith [g.norm_coe_le_norm (Q (a' j) n), g.norm_coe_le_norm (Q (a j) n)])))
  refine hnorm.trans ?_
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hp := ShiftLimits.uniformPrefix_boundary_bound (a j) (a' j) (N j) H
    (fun i hi => he j i (by have := hi.1; omega))
  have ht : (((2 * (∑ i ∈ H, i.natAbs) : ℕ) : ℝ≥0∞) / ((N j : ℕ) : ℝ≥0∞)) ≠ ∞ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by exact_mod_cast (N j).ne_zero)
  simpa only [measureReal_def, ENNReal.toReal_div, ENNReal.toReal_natCast, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_sum, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_sum (fun _ _ => ENNReal.natCast_ne_top _)] using ENNReal.toReal_mono ht hp

private theorem adjoin_complex (f : Positive → ℂ) (N : ℕ → Positive) (μ : MarkedLaw Circle)
    (hf : IsCompletelyMultiplicative f) (hnz : ∃ n, f n ≠ 0)
    (hφ : IsMarkedShiftLimitAlong (fun _ => (supportPhase f).circleExtend) N μ)
    (ha : AdmissibleRadial (badPrimeSet f) (goodPrimeLogs f))
    (ℓ : ℝ) (hc : Tendsto (fun j => radialCentre (badPrimeSet f) (goodPrimeLogs f) (N j))
      atTop (𝓝 ℓ)) :
    IsMarkedShiftLimitAlong (fun _ => ShiftSpec.extend f) N
      (radialPhaseMarkedLaw (badPrimeSet f) (goodPrimeLogs f) ℓ μ) := by
  let B := badPrimeSet f
  let a := goodPrimeLogs f
  let g := (supportPhase f).circleExtend
  let A := ℝ × Path Circle
  letI : PolishSpace A := inferInstanceAs (PolishSpace (ℝ × Path Circle))
  let R := (A × ProfiniteInt) × Path (ℝ × ℝ)
  let swap : MarkedPhaseSample → A × ProfiniteInt := fun x => (x.2, x.1)
  let x (j n : ℕ) : A := ((n : ℝ) / ((N j : ℕ) : ℝ), shiftedRow g n)
  have hs : Continuous swap := continuous_snd.prodMk continuous_fst
  have hx : Tendsto (fun j => (uniformPrefix (N j)).map (fun n => (x j n, (n : ProfiniteInt))))
      atTop (𝓝 (μ.map swap)) := by
    have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hφ.2 hs
    change Tendsto (fun j => ((uniformPrefix (N j)).map (fun n : ℕ =>
      ((n : ProfiniteInt), x j n))).map swap) atTop _ at ht
    simp_rw [map_map_proba _ (measurable_of_countable _) hs.measurable] at ht
    exact ht
  obtain ⟨hm, hp⟩ := RadialLimit.normRadialData f hf
  have hj := RadialLimit.adjoinRadial N x (μ.map swap) (fun n => ‖f n‖) B a hm hp ha hφ.1 hx
  let F : ℝ × R → ProfiniteInt × ℝ × Path ℂ :=
    fun p => (p.2.1.2, p.2.1.1.1, fun h =>
      ((Real.exp p.1 * (p.2.2 h).2 : ℝ) : ℂ) * (p.2.1.1.2 h : ℂ))
  have hF : Continuous F := by
    refine continuous_snd.fst.snd.prodMk (continuous_snd.fst.fst.fst.prodMk
      (continuous_pi fun h => ?_))
    exact (Complex.continuous_ofReal.comp ((Real.continuous_exp.comp continuous_fst).mul
      ((continuous_apply h).comp continuous_snd.snd).snd)).mul
      (continuous_subtype_val.comp ((continuous_apply h).comp continuous_snd.fst.fst.snd))
  have hmap := tendsto_map_parameter hj hc hF
  let row (j : ℕ) (i : ℤ) : ℂ :=
    ((Real.exp (radialCentre B a (N j)) *
      (RadialLimitSpec.normalizedObservation (fun n => ‖f n‖) B a (N j) i).2 : ℝ) : ℂ) * (g i : ℂ)
  have hrow : IsMarkedShiftLimitAlong row N (radialPhaseMarkedLaw B a ℓ μ) := by
    refine ⟨hφ.1, ?_⟩
    have hFm (r : ℝ) : Measurable (fun x : R => F (r, x)) :=
      (hF.comp (continuous_const.prodMk continuous_id)).measurable
    have hobs : Measurable (fun y : A × ProfiniteInt => (y, RadialLimitSpec.radialObservation B a y.2)) :=
      measurable_id.prodMk ((observation_measurable B a).comp measurable_snd)
    rw [map_map_proba _ hobs (hFm ℓ), map_map_proba _ hs.measurable ((hFm ℓ).comp hobs)] at hmap
    have hstep (j : ℕ) : ((uniformPrefix (N j)).map (fun n : ℕ =>
        ((x j n, (n : ProfiniteInt)), fun h => RadialLimitSpec.normalizedObservation
          (fun n => ‖f n‖) B a (N j) ((n : ℤ) + h)))).map
        (fun p => F (radialCentre B a (N j), p)) = ShiftSpec.markedEmpiricalLaw (row j) (N j) :=
      map_map_proba _ (measurable_of_countable _) (hFm _)
    exact hmap.congr' (.of_forall hstep)
  refine marked_boundary N row _ _ hrow (fun j i hi => ?_)
  let m : Positive := ⟨i.toNat, by omega⟩
  have hgi : g i = supportPhase f m.val := rfl
  dsimp only [row]
  rw [hgi]
  simp only [RadialLimitSpec.normalizedObservation, ShiftSpec.extend, dite_eq_left hi]
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  exact (mul_support_and_log f hf hnz m).1.symm

open private liftMarkedPhase_eq_assemble assembleMarked measurable_assembleMarked tagMeasure
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiftWithResidues
open private lowerAnglesExp measurable_evaluateLowerPhases from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PolynomialStationary

private def rotatePosition (v : Circle) (x : ℝ × Path Circle) : ℝ × Path Circle :=
  (x.1, fun h => v * x.2 h)

private theorem measurable_rotatePosition (v : Circle) : Measurable (rotatePosition v) :=
  measurable_fst.prodMk (Measurable.of_eval fun h =>
    measurable_const.mul ((measurable_pi_apply h).comp measurable_snd))

private theorem rotate_fixedPosition (v : Circle) (t : ℝ) (η : Circle) :
    (PolynomialSpec.fixedPhasePositionLaw t η).map (rotatePosition v) =
      PolynomialSpec.fixedPhasePositionLaw t (η * v) := by
  unfold PolynomialSpec.fixedPhasePositionLaw
  have hm : Measurable (fun u => (u, PolynomialSpec.fixedPhasePath t η u)) :=
    measurable_id.prodMk (measurable_fixedPhasePath t η)
  rw [map_map_proba _ hm (measurable_rotatePosition v)]
  congr 1
  funext u
  exact Prod.ext rfl (funext fun h => by
    simp only [Function.comp_apply, rotatePosition, PolynomialSpec.fixedPhasePath]
    ac_rfl)

private theorem rotate_polynomialPosition (v : Circle) (d : Positive) (β : ℝ) :
    (PolynomialSpec.polynomialPhasePositionLaw d β).map (rotatePosition v) =
      PolynomialSpec.polynomialPhasePositionLaw d β := by
  let S := Fin (d : ℕ) → Circle
  let L := PolynomialStationarySpec.lowerPhaseHaar d
  letI : SFinite L := inferInstanceAs (SFinite (Measure.pi
    (fun _ : Fin (d : ℕ) => (PolynomialStationarySpec.circleHaar : Measure Circle))))
  let E (x : ℝ × S) : ℝ × Path Circle :=
    (x.1, PolynomialStationarySpec.evaluateLowerPhases d β x.1 x.2)
  have hE : Measurable E := measurable_fst.prodMk (measurable_evaluateLowerPhases d β)
  let μ := (PolynomialSpec.unitIntervalUniform : Measure ℝ).prod L
  have hμ : Measure.map E μ =
      (PolynomialSpec.polynomialPhasePositionLaw d β : Measure (ℝ × Path Circle)) := by
    have hp := (MeasurePreserving.id (PolynomialSpec.unitIntervalUniform : Measure ℝ)).prod
      (lowerAnglesExp d)
    rw [show μ = _ from hp.map_eq.symm, Measure.map_map hE hp.measurable]
    congr 1
    funext x
    exact Prod.ext rfl (funext fun h => evaluateLowerPhasesExp d β x.1 x.2 h)
  let j : Fin (d : ℕ) := ⟨0, d.pos⟩
  let R (z : S) (i : Fin (d : ℕ)) : Circle := (if i = j then v else 1) * z i
  letI : Measure.IsMulLeftInvariant (PolynomialStationarySpec.circleHaar : Measure Circle) := by
    change OrdinaryV89.AffineRecords.circleLaw.IsMulLeftInvariant
    unfold OrdinaryV89.AffineRecords.circleLaw
    infer_instance
  have hR : MeasurePreserving R L L := by
    exact measurePreserving_pi _ _ fun i =>
      measurePreserving_mul_left _ (if i = j then v else 1)
  have hprod := (MeasurePreserving.id (PolynomialSpec.unitIntervalUniform : Measure ℝ)).prod hR
  have he : rotatePosition v ∘ E = E ∘ Prod.map id R := by
    funext x
    refine Prod.ext rfl (funext fun h => ?_)
    change v * PolynomialStationarySpec.evaluateLowerPhases d β x.1 x.2 h =
      PolynomialStationarySpec.evaluateLowerPhases d β x.1 (R x.2) h
    have hfactor : (∏ i : Fin (d : ℕ), (if i = j then v else 1) ^ (h ^ (i : ℕ))) = v := by
      rw [Finset.prod_eq_single j]
      · simp [j]
      · intro i hi hij
        simp [hij]
      · simp
    simp only [PolynomialStationarySpec.evaluateLowerPhases, R, mul_zpow,
      Finset.prod_mul_distrib, hfactor, mul_assoc]
  apply Subtype.ext
  change Measure.map (rotatePosition v) (PolynomialSpec.polynomialPhasePositionLaw d β).toMeasure = _
  rw [← hμ, Measure.map_map (measurable_rotatePosition v) hE, he,
    ← Measure.map_map hE hprod.measurable, hprod.map_eq]
  exact hμ

private theorem complexMarkedWord_eq_on_live (B : Set Nat.Primes) (a : RadialLogWeights B)
    (ℓ : ℝ) {x y : MarkedPhaseSample} (hz : x.1 = y.1) (hu : x.2.1 = y.2.1)
    (hword : ∀ h, translate h x.1 ∈ radialLiveSet B → x.2.2 h = y.2.2 h) :
    complexMarkedWord B a ℓ x = complexMarkedWord B a ℓ y := by
  refine Prod.ext hz (Prod.ext hu (funext fun h => ?_))
  change ((Real.exp ℓ * radialRadiusPath B a x.1 h : ℝ) : ℂ) * (x.2.2 h : ℂ) =
    ((Real.exp ℓ * radialRadiusPath B a y.1 h : ℝ) : ℂ) * (y.2.2 h : ℂ)
  by_cases hl : translate h x.1 ∈ radialLiveSet B
  · rw [← hz, hword h hl]
  · have hr : radialRadiusPath B a x.1 h = 0 := by
      simp [RadialSpec.radialRadiusPath, RadialSpec.radialRadius, RadialSpec.radialMask, hl]
    rw [← hz, hr]
    simp

private abbrev PoweredInput := ProfiniteInt × ((ℝ × Path Circle) × Path Circle)

private def poweredInputMeasure (ν : ProbabilityMeasure (ℝ × Path Circle))
    (ρ : ProbabilityMeasure Circle) : Measure PoweredInput :=
  residueHaar.prod ((ν : Measure _).prod (ShiftLimits.ProcessSpec.iid ρ : Measure (Path Circle)))

private def poweredSample (χ : ModelCharacter) (w : Phase) (x : PoweredInput) : MarkedPhaseSample :=
  (x.1, x.2.1.1, poweredPhaseWord χ w x.1 x.2.1.2 x.2.2)

private def rootedComplexSample (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (r : Positive) (χ : ModelCharacter) (w : Phase) (x : PoweredInput × Path Circle) :
    ProfiniteInt × ℝ × Path ℂ :=
  complexMarkedWord B a ℓ (assembleMarked r (poweredSample χ w x.1, x.2))

private theorem measurable_rootedComplexSample (B : Set Nat.Primes) (a : RadialLogWeights B)
    (ℓ : ℝ) (r : Positive) (χ : ModelCharacter) (w : Phase) :
    Measurable (rootedComplexSample B a ℓ r χ w) :=
  (measurableComplexMarkedWord B a ℓ).comp
    ((measurable_assembleMarked r).comp ((measurablePoweredPhaseSample χ w).prodMap measurable_id))

private theorem complexLaw_eq_rootSample (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (r : Positive) (χ : ModelCharacter) (w : Phase)
    (ν : ProbabilityMeasure (ℝ × Path Circle)) (ρ : ProbabilityMeasure Circle) :
    (radialPhaseMarkedLaw B a ℓ (liftMarkedPhase r (poweredPhaseMarkedLaw χ w ν ρ))).toMeasure =
      ((poweredInputMeasure ν ρ).prod (tagMeasure r)).map (rootedComplexSample B a ℓ r χ w) := by
  let F (x : MarkedPhaseSample × Path Circle) :=
    complexMarkedWord B a ℓ (assembleMarked r x)
  have hF : Measurable F :=
    (measurableComplexMarkedWord B a ℓ).comp (measurable_assembleMarked r)
  have hg : Measurable (poweredSample χ w) := measurablePoweredPhaseSample χ w
  have hprod : ((poweredInputMeasure ν ρ).map (poweredSample χ w)).prod (tagMeasure r) =
      ((poweredInputMeasure ν ρ).prod (tagMeasure r)).map (Prod.map (poweredSample χ w) id) := by
    simpa only [Measure.map_id] using
      Measure.map_prod_map (poweredInputMeasure ν ρ) (tagMeasure r) hg measurable_id
  change Measure.map (complexMarkedWord B a ℓ) (liftMarkedPhase r
    (poweredPhaseMarkedLaw χ w ν ρ)).toMeasure = _
  rw [liftMarkedPhase_eq_assemble, Measure.map_map (measurableComplexMarkedWord B a ℓ)
    (measurable_assembleMarked r)]
  change Measure.map F (((poweredInputMeasure ν ρ).map (poweredSample χ w)).prod (tagMeasure r)) = _
  rw [hprod, Measure.map_map hF (hg.prodMap measurable_id)]
  rfl

private def rotateRootInput (v : Circle) : PoweredInput × Path Circle → PoweredInput × Path Circle :=
  Prod.map (Prod.map id (Prod.map (rotatePosition v) id)) id

private theorem measurable_rotateRootInput (v : Circle) : Measurable (rotateRootInput v) :=
  (measurable_id.prodMap ((measurable_rotatePosition v).prodMap measurable_id)).prodMap measurable_id

private theorem map_rotateRootInput (v : Circle) (r : Positive)
    (ν : ProbabilityMeasure (ℝ × Path Circle)) (ρ : ProbabilityMeasure Circle) :
    ((poweredInputMeasure ν ρ).prod (tagMeasure r)).map (rotateRootInput v) =
      (poweredInputMeasure (ν.map (rotatePosition v)) ρ).prod (tagMeasure r) := by
  let iidρ := (ShiftLimits.ProcessSpec.iid ρ : Measure (Path Circle))
  let rot : PoweredInput → PoweredInput := Prod.map id (Prod.map (rotatePosition v) id)
  have hr : Measurable rot := measurable_id.prodMap ((measurable_rotatePosition v).prodMap measurable_id)
  have h₁ := Measure.map_prod_map (ν : Measure _) iidρ
    (measurable_rotatePosition v) (measurable_id (α := Path Circle))
  have h₂ := Measure.map_prod_map residueHaar ((ν : Measure _).prod iidρ)
    (measurable_id (α := ProfiniteInt)) ((measurable_rotatePosition v).prodMap measurable_id)
  have hrot : poweredInputMeasure (ν.map (rotatePosition v)) ρ =
      (poweredInputMeasure ν ρ).map rot := by
    simpa only [ProbabilityMeasure.val_eq_to_measure, ProbabilityMeasure.toMeasure_map,
      poweredInputMeasure, Measure.map_id, iidρ, rot, ← h₁] using h₂
  rw [hrot]
  symm
  simpa only [Measure.map_id, rotateRootInput, rot] using
    Measure.map_prod_map (poweredInputMeasure ν ρ) (tagMeasure r) hr measurable_id

private theorem complex_assemble_eq_on_live (B : Set Nat.Primes) (a : RadialLogWeights B)
    (ℓ : ℝ) (r : Positive) (tags : Path Circle) (x y : MarkedPhaseSample)
    (hz : x.1 = y.1) (hu : x.2.1 = y.2.1)
    (hword : ∀ h, translate h x.1 ∈ radialLiveSet B → x.2.2 h = y.2.2 h) :
    complexMarkedWord B a ℓ (assembleMarked r (x, tags)) =
      complexMarkedWord B a ℓ (assembleMarked r (y, tags)) :=
  complexMarkedWord_eq_on_live B a ℓ
    (x := assembleMarked r (x, tags)) (y := assembleMarked r (y, tags)) hz hu
    (fun h hl => congrArg (fun u => ShiftLimits.LiftingSpec.rootSection r u * tags h) (hword h hl))

private theorem poweredPhaseWord_eq_on_live (B : Set Nat.Primes) (χ : ModelCharacter)
    (w w' : Phase) (v : Circle) (z : ProfiniteInt) (P G : Path Circle)
    (hx : ∀ h : ℤ, translate h z ∈ radialLiveSet B →
      localFactor χ w (translate h z) = localFactor χ w' (translate h z) * v) :
    ∀ h, translate h z ∈ radialLiveSet B → poweredPhaseWord χ w z P G h =
      poweredPhaseWord χ w' z (fun i => v * P i) G h := by
  intro h hl
  change localFactor χ w (translate h z) * P h * G h =
    localFactor χ w' (translate h z) * (v * P h) * G h
  rw [hx h hl, mul_assoc (localFactor χ w' _)]

private theorem rootedComplexSample_eq (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (r : Positive) (χ : ModelCharacter) (w w' : Phase) (v : Circle)
    (x : PoweredInput × Path Circle)
    (hx : ∀ h : ℤ, translate h x.1.1 ∈ radialLiveSet B →
      localFactor χ w (translate h x.1.1) = localFactor χ w' (translate h x.1.1) * v) :
    rootedComplexSample B a ℓ r χ w x =
      rootedComplexSample B a ℓ r χ w' (rotateRootInput v x) := by
  rcases x with ⟨⟨z, ⟨u, P⟩, G⟩, tags⟩
  let x : MarkedPhaseSample := (z, u, poweredPhaseWord χ w z P G)
  let y : MarkedPhaseSample := (z, u, poweredPhaseWord χ w' z (fun i => v * P i) G)
  change complexMarkedWord B a ℓ (assembleMarked r (x, tags)) =
    complexMarkedWord B a ℓ (assembleMarked r (y, tags))
  exact complex_assemble_eq_on_live B a ℓ r tags x y rfl rfl
    (poweredPhaseWord_eq_on_live B χ w w' v z P G hx)


private theorem correction_after_roots (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (r : Positive) (χ : ModelCharacter) (w w' : Phase) (v : Circle)
    (ν : ProbabilityMeasure (ℝ × Path Circle)) (ρ : ProbabilityMeasure Circle)
    (hc : ∀ᵐ z ∂residueHaar, z ∈ radialLiveSet B →
      localFactor χ w z = localFactor χ w' z * v) :
    radialPhaseMarkedLaw B a ℓ (liftMarkedPhase r (poweredPhaseMarkedLaw χ w ν ρ)) =
      radialPhaseMarkedLaw B a ℓ (liftMarkedPhase r
        (poweredPhaseMarkedLaw χ w' (ν.map (rotatePosition v)) ρ)) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [complexLaw_eq_rootSample, complexLaw_eq_rootSample, ← map_rotateRootInput v r ν ρ,
    Measure.map_map (measurable_rootedComplexSample _ _ _ _ _ _) (measurable_rotateRootInput v)]
  apply Measure.map_congr
  have hcAll : ∀ᵐ z ∂residueHaar, ∀ h : ℤ, translate h z ∈ radialLiveSet B →
      localFactor χ w (translate h z) = localFactor χ w' (translate h z) * v :=
    ae_all_iff.2 fun h => (translatePreserving h).quasiMeasurePreserving.ae hc
  let μ := poweredInputMeasure ν ρ
  letI : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (residueHaar.prod (ν.toMeasure.prod (ShiftLimits.ProcessSpec.iid ρ).toMeasure))
    infer_instance
  have hproj₁ : MeasurePreserving (Prod.fst : PoweredInput → ProfiniteInt) μ residueHaar :=
    measurePreserving_fst
  have hproj₂ : MeasurePreserving (Prod.fst : PoweredInput × Path Circle → PoweredInput)
      (μ.prod (tagMeasure r)) μ := measurePreserving_fst
  filter_upwards [(hproj₁.comp hproj₂).quasiMeasurePreserving.ae hcAll] with x hx
  exact rootedComplexSample_eq B a ℓ r χ w w' v x hx

theorem normalizeComplexPhase : normalizeComplexPhaseStatement := by
  intro B a ℓ N phase ha hp hN hℓ hphase
  have hcluster : ℓ ∈ cutoffClusterSet (fun N : Positive => radialCentre B a N) := ⟨N, hN, hℓ⟩
  cases phase with
  | haar => exact ⟨.haar, hcluster, rfl, rfl⟩
  | fixed r χ w t η =>
    let v := Circle.exp (-badAngleCentre B w)
    obtain ⟨hnorm, hw', _, hf, hc⟩ := badPhaseCorrection B w ha.1 hp.1
    have hrot : Tendsto (fun j => fixedPhaseCentre (eraseBadPhase B w) t (N j)) atTop (𝓝 (η * v)) := by
      refine (hphase.mul (hc.comp hN)).congr' (.of_forall fun j => ?_)
      simp [PhaseModelSpec.fixedPhaseCentre, div_eq_mul_inv, mul_assoc, mul_left_comm]
    refine ⟨.fixed r χ (eraseBadPhase B w) t (η * v), ⟨hw', ⟨N, hN, hℓ.prodMk_nhds hrot⟩, hnorm⟩, ?_, rfl⟩
    rw [PhaseModelSpec.phaseModelMarkedLaw, PhaseModelSpec.phaseModelMarkedLaw,
      ← rotate_fixedPosition v t η]
    exact correction_after_roots B a ℓ r χ w _ v _ _ (hf χ)
  | moving r χ w d β ρ =>
    let v := Circle.exp (-badAngleCentre B w)
    obtain ⟨hnorm, hw', _, hf, _⟩ := badPhaseCorrection B w ha.1 hp.1
    refine ⟨.moving r χ (eraseBadPhase B w) d β ρ, ⟨⟨hw', hp.2⟩, hcluster, hnorm⟩, ?_, rfl⟩
    have he := correction_after_roots B a ℓ r χ w _ v (PolynomialSpec.polynomialPhasePositionLaw d β) ρ (hf χ)
    rw [rotate_polynomialPosition] at he
    exact he


theorem complexNecessity : complexNecessityStatement := by
  intro f N X hf hlim hX
  dsimp only
  let B := badPrimeSet f
  let a := goodPrimeLogs f
  obtain ⟨ha, hmass, hpositive, ℓ, hℓ⟩ := radialNecessity f N X hf hlim hX
  have hnz : ∃ n, f n ≠ 0 := by
    by_contra! h
    have hN : Tendsto N atTop atTop := tendsto_atTop.2 fun ⟨b, hb⟩ =>
      hlim.1.eventually_ge_atTop b
    have heq : f = fun _ => 0 := funext h
    subst f
    exact hX (tendsto_nhds_unique hlim.2 (BadPrimes.identicallyZeroLimit.2.comp hN))
  let g := supportPhase f
  obtain ⟨S, Y, hS, hY, _⟩ := ShiftLimits.exists_shiftLimit_subsequence
    (fun _ => g.circleExtend) N hlim.1
  have hY' : IsShiftLimitAlong (fun _ => g.circleExtend) (N ∘ S) Y := hY
  obtain ⟨T, raw, hT, _, hadm, _, hmark, harith⟩ :=
    phaseNecessity g (N ∘ S) Y hY'
  let σ := S ∘ T
  have hσ : StrictMono σ := hS.comp hT
  let CentreConverges : PhaseModelData → Prop
    | .fixed _ _ w t η => Tendsto (fun j => fixedPhaseCentre w t (N (σ j))) atTop (𝓝 η)
    | _ => True
  have hphase : CentreConverges raw := by
    cases raw with
    | haar => trivial
    | fixed r χ w t η => exact harith.2
    | moving r χ w d β ρ => trivial
  have hc := hℓ.comp hσ.tendsto_atTop
  obtain ⟨phase, hparam, hnorm, _⟩ :=
    normalizeComplexPhase B a ℓ (N ∘ σ) raw ha hadm hmark.1 hc hphase
  have hmarked := adjoin_complex f (N ∘ σ) (phaseModelMarkedLaw raw) hf hnz hmark ha ℓ hc
  change IsMarkedShiftLimitAlong (fun _ => ShiftSpec.extend f) (N ∘ σ)
    (ComplexModelSpec.radialPhaseMarkedLaw B a ℓ (PhaseModelSpec.phaseModelMarkedLaw raw)) at hmarked
  rw [hnorm] at hmarked
  refine ⟨ha, hmass, hpositive, ℓ, phase, raw, σ, hℓ, hσ, hparam, hmark, hnorm, hmarked, ?_⟩
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hmarked.2 continuous_snd.snd
  change X = (radialPhaseMarkedLaw B a ℓ (phaseModelMarkedLaw phase)).map (fun x => x.2.2)
  have hproj (j : ℕ) :
      (ShiftSpec.markedEmpiricalLaw (ShiftSpec.extend f) (N (σ j))).map (fun x => x.2.2) =
        ShiftSpec.empiricalLaw (ShiftSpec.extend f) (N (σ j)) :=
    ComplexShiftLimits.markedMarginal _ _
  exact tendsto_nhds_unique (hlim.2.comp hσ.tendsto_atTop) (h.congr' (.of_forall hproj))

end
end ComplexShiftLimits
