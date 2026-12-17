import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FixedMarginal
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseModel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalSeries
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueBasics
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TopMoments
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.NoiseSymmetry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace ComplexShiftLimits.FixedMarginal

noncomputable section

abbrev primeFactor := FixedMarginalSpec.primeFactor

open private valuation_geometric success success_ne_zero from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueBasics
open private varianceSummable primesThroughTendsto from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalSeries

private theorem norm_exp_angle (x : ℝ) : ‖Complex.exp ((x : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

private theorem exp_angle_remainder (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I‖ ≤ x ^ 2 / 2 := by
  let c := (x : ℂ) * Complex.I
  let f (u : ℝ) := Complex.exp ((u : ℂ) * c) - 1 - (u : ℂ) * c
  let g (u : ℝ) := (Complex.exp ((u : ℂ) * c) - 1) * c
  have hlin (u : ℝ) : HasDerivAt (fun v : ℝ => (v : ℂ) * c) c u := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const c
  have hd (u : ℝ) : HasDerivAt f (g u) u := by
    have h := ((Complex.hasDerivAt_exp ((u : ℂ) * c)).comp u (hlin u)).sub_const 1
    simpa only [f, g, Function.comp_apply, one_mul, sub_mul, Pi.sub_def] using h.sub (hlin u)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun u _ => hd u) (hg.intervalIntegrable 0 1)
  have hn : ‖∫ u in (0 : ℝ)..1, g u‖ ≤ ∫ u in (0 : ℝ)..1, x ^ 2 * u := by
    apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
      _ (Continuous.intervalIntegrable (by fun_prop) 0 1)
    filter_upwards [] with u hu
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := u * x)
    rw [Complex.ofReal_mul, show Complex.I * ((u : ℂ) * (x : ℂ)) = (u : ℂ) * c by
      dsimp [c]; ring] at h
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu.1.le] at h
    dsimp only [g]
    rw [norm_mul, show ‖c‖ = |x| by simp [c]]
    calc
      _ ≤ u * |x| * |x| := mul_le_mul_of_nonneg_right h (abs_nonneg _)
      _ = x ^ 2 * u := by rw [← sq_abs x]; ring
  rw [he, intervalIntegral.integral_const_mul, integral_id] at hn
  simpa [f, c, div_eq_mul_inv, mul_comm] using hn

private theorem primeFactor_ne_zero (w : ShiftSpec.Phase) (m : ℕ) (p : Nat.Primes) :
    primeFactor w m p ≠ 0 := by
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  let a : ℝ := (m : ℝ) * ResidueSpec.principalAngle w p
  have hp' : (p.val : ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have hq : ‖Complex.exp (Complex.I * (a : ℂ)) / (p.val : ℂ)‖ < 1 := by
    rw [norm_div, mul_comm Complex.I, norm_exp_angle, Complex.norm_natCast]
    simpa using one_div_lt_one_div_of_lt (by norm_num) hp
  unfold primeFactor FixedMarginalSpec.primeFactor
  refine div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) ?_) ?_
  · intro he
    have he' := (div_eq_iff hp').1 (sub_eq_zero.mp he).symm
    have : (1 : ℂ) ≠ (p.val : ℂ) := by exact_mod_cast p.property.one_lt.ne
    exact this (by simpa using he')
  · intro he
    have he' : Complex.exp (Complex.I * (a : ℂ)) / (p.val : ℂ) = 1 := by
      simpa [a, Complex.ofReal_mul, mul_assoc] using (sub_eq_zero.mp he).symm
    rw [he', norm_one] at hq
    exact (lt_irrefl _ hq)

private theorem primeFactor_integral (w : ShiftSpec.Phase) (m : ℕ) (p : Nat.Primes) :
    (∫ z, Complex.exp (((m : ℝ) * ResidueSpec.principalAngle w p *
      ((ResidueSpec.valuation p z : ℝ) - ResidueSpec.valuationMean p) : ℝ) * Complex.I)
        ∂ResidueSpec.residueHaar) = primeFactor w m p := by
  let a : ℝ := (m : ℝ) * ResidueSpec.principalAngle w p
  let c : ℂ := (a : ℂ) * Complex.I
  let q : ℂ := (p.val : ℂ)⁻¹
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have hq : ‖Complex.exp c * q‖ < 1 := by
    rw [norm_mul, norm_exp_angle, one_mul, norm_inv, Complex.norm_natCast]
    exact inv_lt_one_of_one_lt₀ hp
  let F (n : ℕ) := Complex.exp (c * ((n : ℂ) - (ResidueSpec.valuationMean p : ℂ)))
  have he (n : ℕ) : F n = Complex.exp (-c * (ResidueSpec.valuationMean p : ℂ)) *
      (Complex.exp c) ^ n := by
    dsimp [F]
    rw [mul_sub, sub_eq_neg_add, Complex.exp_add, ← Complex.exp_nat_mul]
    congr 2 <;> ring
  have hV : MeasurePreserving (ResidueSpec.valuation p) ResidueSpec.residueHaar
      (geometricMeasure (success p)) := by
    refine ⟨ComplexShiftLimits.measurableValuation p, ?_⟩
    simpa [ResidueSpec.translate, ResidueSpec.diagonal] using valuation_geometric p 0
  calc
    _ = ∫ n, F n ∂geometricMeasure (success p) := by
      rw [← hV.map_eq, integral_map hV.aemeasurable (measurable_of_countable F).aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [] with z
      push_cast
      congr 1
      simp [c, a]
      ring
    _ = _ := by
      rw [integral_geometricMeasure (success_ne_zero p)]
      simp only [he]
      have hs : (success p : ℝ) = 1 - (p.val : ℝ)⁻¹ := rfl
      have ht (n : ℕ) :
          ((1 - (success p : ℝ)) ^ n * (success p : ℝ)) •
            (Complex.exp (-c * (ResidueSpec.valuationMean p : ℂ)) * (Complex.exp c) ^ n) =
          (Complex.exp c * q) ^ n *
            (Complex.exp (-c * (ResidueSpec.valuationMean p : ℂ)) * (1 - q)) := by
        rw [hs, sub_sub_cancel, Complex.real_smul, mul_pow]
        push_cast
        dsimp [q]
        ring
      simp_rw [ht]
      rw [tsum_mul_right, tsum_geometric_of_norm_lt_one hq]
      unfold primeFactor FixedMarginalSpec.primeFactor ResidueSpec.valuationMean
      push_cast
      simp only [c, a, q, Complex.ofReal_mul, Complex.ofReal_natCast, div_eq_mul_inv, one_mul]
      rw [show (m : ℂ) * (ResidueSpec.principalAngle w p : ℂ) * Complex.I =
        Complex.I * (m : ℂ) * (ResidueSpec.principalAngle w p : ℂ) by ring, neg_mul]
      ring

theorem primeFactorBound : FixedMarginalSpec.primeFactorBound := by
  intro w m p
  refine ⟨primeFactor_ne_zero w m p, ?_⟩
  let V (z : ResidueSpec.ProfiniteInt) : ℝ := ResidueSpec.valuation p z
  let b := ResidueSpec.valuationMean p
  let a := (m : ℝ) * ResidueSpec.principalAngle w p
  let X (z : ResidueSpec.ProfiniteInt) := a * (V z - b)
  let E (z : ResidueSpec.ProfiniteInt) := Complex.exp ((X z : ℂ) * Complex.I)
  let C (z : ResidueSpec.ProfiniteInt) := (X z : ℂ) * Complex.I
  have h0 : ResidueSpec.translate 0 = id := by
    funext z
    simp [ResidueSpec.translate, ResidueSpec.diagonal]
  have hv := ComplexShiftLimits.ResidueBasics.valuationMoments p 0
  simp only [h0, id_eq] at hv
  change MemLp V 2 _ ∧ (∫ z, V z ∂ResidueSpec.residueHaar) = b ∧ _ at hv
  have hX : MemLp X 2 ResidueSpec.residueHaar :=
    ((hv.1.sub (memLp_const b)).const_mul a)
  have hmean : (∫ z, X z ∂ResidueSpec.residueHaar) = 0 := by
    rw [show X = fun z => a * (V z - b) by rfl, integral_const_mul,
      integral_sub (hv.1.integrable one_le_two) (integrable_const _), hv.2.1]
    simp
  have hC : Integrable C ResidueSpec.residueHaar :=
    ((hX.integrable one_le_two).ofReal).mul_const _
  have hCm : (∫ z, C z ∂ResidueSpec.residueHaar) = 0 := by
    rw [show C = fun z => (X z : ℂ) * Complex.I by rfl, integral_mul_const,
      integral_complex_ofReal]
    simp [hmean]
  have hE : Integrable E ResidueSpec.residueHaar := by
    refine Integrable.of_bound ?_ 1 ?_
    · exact (Complex.continuous_exp.measurable.comp_aemeasurable
        ((Complex.continuous_ofReal.measurable.comp_aemeasurable hX.aemeasurable).mul_const _)).aestronglyMeasurable
    · exact ae_of_all _ fun z => (norm_exp_angle (X z)).le
  have hsq : Integrable (fun z => X z ^ 2)
      ResidueSpec.residueHaar := (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mp hX
  calc
    ‖primeFactor w m p - 1‖ =
        ‖∫ z, E z - 1 - C z ∂ResidueSpec.residueHaar‖ := by
      rw [integral_sub (f := fun z => E z - 1) (hE.sub (integrable_const _)) hC,
        integral_sub hE (integrable_const _), hCm, sub_zero]
      simp only [integral_const, probReal_univ, one_smul]
      rw [← primeFactor_integral w m p]
    _ ≤ ∫ z, X z ^ 2 / 2 ∂ResidueSpec.residueHaar :=
      norm_integral_le_of_norm_le (hsq.div_const 2) (ae_of_all _ fun z => exp_angle_remainder (X z))
    _ = _ := by
      rw [variance_eq_integral hv.1.aemeasurable, hv.2.1]
      simp_rw [X, mul_pow]
      rw [integral_div, integral_const_mul]
      dsimp [a]
      ring

private theorem primeFactorSummable (w : ShiftSpec.Phase) (m : ℕ)
    (hw : ResidueSpec.AdmissiblePhase w) : Summable (fun p => ‖primeFactor w m p - 1‖) := by
  refine Summable.of_nonneg_of_le (fun p => norm_nonneg _) ?_
    (((varianceSummable hw).mul_left ((m : ℝ)^2)).div_const 2)
  intro p
  have h := (primeFactorBound w m p).2
  have hv := (ComplexShiftLimits.ResidueBasics.valuationMoments p 0).2.2
  simp [ResidueSpec.translate, ResidueSpec.diagonal] at hv
  rw [hv] at h
  convert h using 1
  dsimp [LocalSeriesSpec.varianceWeight]
  ring

private theorem centredMoment (w : ShiftSpec.Phase) (m : ℕ)
    (hw : ResidueSpec.AdmissiblePhase w) :
    (∫ z, Complex.exp (((m : ℝ) * ResidueSpec.centredSeries
      (ResidueSpec.principalAngle w) z : ℝ) * Complex.I) ∂ResidueSpec.residueHaar) =
      ∏' p, primeFactor w m p := by
  let a := ResidueSpec.principalAngle w
  let U (p : Nat.Primes) (n : ℕ) :=
    Complex.exp (((m : ℝ) * a p * ((n : ℝ) - ResidueSpec.valuationMean p) : ℝ) * Complex.I)
  let F (N : ℕ) (z : ResidueSpec.ProfiniteInt) :=
    Complex.exp (((m : ℝ) * ResidueSpec.centredPrimeSum a N z : ℝ) * Complex.I)
  let G (z : ResidueSpec.ProfiniteInt) :=
    Complex.exp (((m : ℝ) * ResidueSpec.centredSeries a z : ℝ) * Complex.I)
  have hP (N : ℕ) : (∫ z, F N z ∂ResidueSpec.residueHaar) =
      ∏ p ∈ ResidueSpec.primesThrough N, primeFactor w m p := by
    have h0 : ResidueSpec.translate 0 = id := by
      funext z
      simp [ResidueSpec.translate, ResidueSpec.diagonal]
    have hI := ComplexShiftLimits.ResidueBasics.valuationsIndependent 0
    simp only [h0, id_eq] at hI
    let s := ResidueSpec.primesThrough N
    rw [← Finset.prod_attach]
    have hi := (iIndepFun.precomp (g := fun p : s => p.val) Subtype.val_injective hI).integral_fun_prod_comp
      (f := fun p : s => U p.val)
      (fun p => (ComplexShiftLimits.measurableValuation p.val).aemeasurable)
      (fun p => (measurable_of_countable (U p.val)).aestronglyMeasurable)
    rw [← Finset.attach_eq_univ] at hi
    simp_rw [U, a, primeFactor_integral] at hi
    rw [← hi]
    apply integral_congr_ae
    filter_upwards [] with z
    dsimp [F, ResidueSpec.centredPrimeSum, U]
    rw [← Complex.exp_sum]
    congr 1
    calc
      _ = ∑ p ∈ s, (((m : ℝ) * a p * ((ResidueSpec.valuation p z : ℝ) -
          ResidueSpec.valuationMean p) : ℝ) : ℂ) * Complex.I := by
        push_cast
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro p _
        ring
      _ = _ := (Finset.sum_attach s _).symm
  have hm : TendstoInMeasure ResidueSpec.residueHaar
      (ResidueSpec.centredPrimeSum a) atTop (ResidueSpec.centredSeries a) := by
    have hL := (ComplexShiftLimits.LocalSeries.centredSeriesL2 a hw 0).2.2
    have h0 : ResidueSpec.translate 0 = id := by
      funext z
      simp [ResidueSpec.translate, ResidueSpec.diagonal]
    simp only [h0, id_eq] at hL
    exact tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ENNReal) ≠ 0) hL
  obtain ⟨u, hu, hAE⟩ := hm.exists_seq_tendsto_ae
  have hD : Tendsto (fun n => ∫ z, F (u n) z ∂ResidueSpec.residueHaar) atTop
      (𝓝 (∫ z, G z ∂ResidueSpec.residueHaar)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · intro n
      apply Measurable.aestronglyMeasurable
      exact Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp
          ((ComplexShiftLimits.measurableCentredPrimeSum a (u n)).const_mul _)).mul_const _)
    · exact integrable_const _
    · intro n
      exact ae_of_all _ (fun z => (norm_exp_angle _).le)
    · filter_upwards [hAE] with z hz
      exact ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
          continuous_const)).continuousAt.tendsto).comp hz
  have hs := primeFactorSummable w m hw
  have hp : Multipliable (primeFactor w m) := by
    simpa using multipliable_one_add_of_summable hs
  have hT := hp.hasProd.comp (primesThroughTendsto.comp hu.tendsto_atTop)
  rw [show (fun n => ∫ z, F (u n) z ∂ResidueSpec.residueHaar) =
    fun n => ∏ p ∈ ResidueSpec.primesThrough (u n), primeFactor w m p from funext fun n => hP _] at hD
  exact tendsto_nhds_unique hD hT

set_option backward.isDefEq.respectTransparency false in
private theorem localCharacter_order (χ : ResidueSpec.ModelCharacter) (z : ResidueSpec.ProfiniteInt) :
    (ResidueSpec.localCharacter χ z : ℂ) ^ orderOf χ.character = 1 := by
  classical
  let : NeZero (χ.level : ℕ) := ⟨χ.level.ne_zero⟩
  unfold ResidueSpec.localCharacter
  dsimp only
  by_cases h : IsUnit (ResidueSpec.residue (χ.level : ℕ) (ResidueSpec.stripConductor χ z))
  · rw [dite_eq_left h]
    change χ.character _ ^ orderOf χ.character = 1
    rw [← χ.character.pow_apply' χ.character.orderOf_pos.ne', pow_orderOf_eq_one,
      MulChar.one_apply h]
  · rw [dite_eq_right h]
    simp

set_option backward.isDefEq.respectTransparency false in
private theorem fixedPoweredMoment (χ : ResidueSpec.ModelCharacter) (w : ShiftSpec.Phase)
    (t : ℝ) (η : Circle) :
    let m := orderOf χ.character
    let ρ : ProbabilityMeasure Circle := ⟨Measure.dirac 1, inferInstance⟩
    let ν := (PhaseModelSpec.poweredPhaseMarkedLaw χ w
      (PolynomialSpec.fixedPhasePositionLaw t η) ρ).map (fun x => x.2.2)
    (∫ x : ShiftSpec.Path Circle, (x 0 : ℂ) ^ m ∂(ν : Measure _)) =
      ((η : ℂ) ^ m / (1 + Complex.I * (m : ℂ) * (t : ℂ))) *
        (∫ z, Complex.exp (((m : ℝ) * ResidueSpec.centredSeries
          (ResidueSpec.principalAngle w) z : ℝ) * Complex.I) ∂ResidueSpec.residueHaar) := by
  intro m ρ ν
  let A (z : ResidueSpec.ProfiniteInt) := (ResidueSpec.localFactorPath χ w z 0 : ℂ) ^ m
  let B (x : ℝ × ShiftSpec.Path Circle) := (x.2 0 : ℂ) ^ m
  let C (x : ShiftSpec.Path Circle) := (x 0 : ℂ) ^ m
  let τ := PolynomialSpec.fixedPhasePositionLaw t η
  let noiseLaw := ShiftLimits.ProcessSpec.iid ρ
  have hObs : Measurable (fun x : PhaseModelSpec.MarkedPhaseSample => x.2.2) :=
    measurable_snd.comp measurable_snd
  have hCoe : Measurable (fun z : Circle => (z : ℂ)) :=
    (continuous_subtype_val : Continuous (fun z : Circle => (z : ℂ))).measurable
  have hC : Measurable C := (hCoe.comp (measurable_pi_apply 0)).pow_const _
  have hBC : Measurable B := hC.comp measurable_snd
  have hTop : Measurable (TopMomentsSpec.fixedTop η t) :=
    measurable_const.mul
      (Circle.exp.continuous.measurable.comp (measurable_const.mul Real.measurable_log))
  have hPos : Measurable (fun u : ℝ => (u, PolynomialSpec.fixedPhasePath t η u)) :=
    measurable_id.prodMk (Measurable.of_eval fun _ => hTop)
  have hPow := ComplexShiftLimits.measurablePoweredPhaseSample χ w
  change (∫ x, C x ∂(ν : Measure _)) = _
  rw [show ν = _ from rfl, ProbabilityMeasure.toMeasure_map,
    integral_map hObs.aemeasurable hC.aestronglyMeasurable]
  let ξ : ProbabilityMeasure (ResidueSpec.ProfiniteInt × ((ℝ × ShiftSpec.Path Circle) × ShiftSpec.Path Circle)) :=
    ⟨ResidueSpec.residueHaar.prod ((τ : Measure _).prod (noiseLaw : Measure _)), inferInstance⟩
  change (∫ x, C x.2.2 ∂((ξ.map (fun x => (x.1, x.2.1.1,
    PhaseModelSpec.poweredPhaseWord χ w x.1 x.2.1.2 x.2.2))).toMeasure)) = _
  rw [ProbabilityMeasure.toMeasure_map, integral_map
    (f := fun x : PhaseModelSpec.MarkedPhaseSample => C x.2.2) hPow.aemeasurable
    (hC.comp hObs).aestronglyMeasurable]
  change (∫ x : ResidueSpec.ProfiniteInt × ((ℝ × ShiftSpec.Path Circle) × ShiftSpec.Path Circle),
    (PhaseModelSpec.poweredPhaseWord χ w x.1 x.2.1.2 x.2.2 0 : ℂ) ^ m
      ∂(ResidueSpec.residueHaar.prod ((τ : Measure _).prod (noiseLaw : Measure _)))) = _
  simp only [PhaseModelSpec.poweredPhaseWord, Circle.coe_mul, mul_pow, mul_assoc]
  change (∫ x, A x.1 * (B x.2.1 * C x.2.2)
    ∂(ResidueSpec.residueHaar.prod ((τ : Measure _).prod (noiseLaw : Measure _)))) = _
  rw [integral_prod_mul A (fun x : (ℝ × ShiftSpec.Path Circle) × ShiftSpec.Path Circle => B x.1 * C x.2), integral_prod_mul B C]
  have hA (z : ResidueSpec.ProfiniteInt) :
      A z = Complex.exp (((m : ℝ) * ResidueSpec.centredSeries
          (ResidueSpec.principalAngle w) z : ℝ) * Complex.I) := by
    dsimp [A, ResidueSpec.localFactorPath, ResidueSpec.localFactor]
    rw [show ResidueSpec.translate 0 z = z by simp [ResidueSpec.translate, ResidueSpec.diagonal],
      mul_pow, localCharacter_order, one_mul, ← Complex.exp_nat_mul]
    push_cast
    rw [mul_assoc]
  have hCC : (∫ x, C x ∂(noiseLaw : Measure (ShiftSpec.Path Circle))) = 1 := by
    have he : Measure.map (fun x : ShiftSpec.Path Circle => x 0)
        (noiseLaw : Measure _) = (ρ : Measure Circle) := Measure.infinitePi_map_eval _ 0
    calc
      _ = ∫ z : Circle, (z : ℂ) ^ m ∂(Measure.map (fun x : ShiftSpec.Path Circle => x 0)
          (noiseLaw : Measure _)) :=
        (integral_map (measurable_pi_apply (0 : ℤ)).aemeasurable
          ((hCoe.pow_const m).aestronglyMeasurable)).symm
      _ = _ := by
        rw [he]
        change (∫ z : Circle, (z : ℂ) ^ m ∂Measure.dirac 1) = _
        simp [integral_dirac]
  have hBB : (∫ x, B x ∂(τ : Measure (ℝ × ShiftSpec.Path Circle))) =
      (η : ℂ) ^ m / (1 + Complex.I * (m : ℂ) * (t : ℂ)) := by
    have ht := ComplexShiftLimits.fixedTopMoment η t (m : ℤ)
    change (∫ z : Circle, (z : ℂ) ^ (m : ℤ) ∂(TopMomentsSpec.fixedTopLaw η t : Measure _)) = _ at ht
    simp only [zpow_natCast, Int.cast_natCast] at ht
    rw [TopMomentsSpec.fixedTopLaw, ProbabilityMeasure.toMeasure_map, integral_map hTop.aemeasurable
      (hCoe.pow_const m).aestronglyMeasurable] at ht
    change (∫ x, B x ∂((PolynomialSpec.unitIntervalUniform.map
      (fun u => (u, PolynomialSpec.fixedPhasePath t η u))) : Measure _)) = _
    rw [ProbabilityMeasure.toMeasure_map, integral_map hPos.aemeasurable hBC.aestronglyMeasurable]
    simpa only [B, TopMomentsSpec.fixedTop, PolynomialSpec.fixedPhasePath] using ht
  rw [hBB, hCC, mul_one, mul_comm]
  simp_rw [hA, mul_assoc]

theorem fixedMarginalMoment : FixedMarginalSpec.fixedMarginalMoment := by
  classical
  intro r χ w t η hadm m μ M
  have hm : 0 < m := χ.character.orderOf_pos
  have hs := primeFactorSummable w m hadm.1
  have hp : Multipliable (primeFactor w m) := by
    simpa using multipliable_one_add_of_summable hs
  have hn : (∏' p, primeFactor w m p) ≠ 0 := by
    simpa using tprod_one_add_ne_zero_of_summable
      (fun p => by simpa using primeFactor_ne_zero w m p) hs
  let ρ : ProbabilityMeasure Circle := ⟨Measure.dirac 1, inferInstance⟩
  let μ₀ := PhaseModelSpec.poweredPhaseMarkedLaw χ w (PolynomialSpec.fixedPhasePositionLaw t η) ρ
  let ν := μ₀.map (fun x => x.2.2)
  have hl : μ = NoiseSpec.liftProcessLaw r ν := ComplexShiftLimits.liftMarkedPhaseObserved r μ₀
  have hM : M = (∫ x : ShiftSpec.Path Circle, (x 0 : ℂ) ^ m ∂(ν : Measure _)) := by
    have h := ComplexShiftLimits.NoiseSymmetry.processMoment_liftProcessLaw r ν {0}
      (fun _ => ((r : ℕ) : ℤ) * (m : ℤ))
    have hdiv : ∀ h ∈ ({0} : Finset ℤ), (r : ℤ) ∣ (r : ℤ) * (m : ℤ) :=
      fun _ _ => dvd_mul_right _ _
    have hr : (r : ℤ) ≠ 0 := by exact_mod_cast r.ne_zero
    rw [show ((r : ℕ) : ℤ) = (r : ℤ) by rfl, ite_eq_left hdiv] at h
    have hcancel : (r : ℤ) * (m : ℤ) / (r : ℤ) = (m : ℤ) := Int.mul_ediv_cancel_left _ hr
    have hcancel' : (((r : ℕ) * m : ℕ) : ℤ) / (r : ℤ) = (m : ℤ) := by
      simpa only [Nat.cast_mul] using hcancel
    simp only [ShiftLimits.MomentsSpec.processMoment,
      ShiftLimits.MomentsSpec.circleMonomial, Finset.prod_singleton, ← Nat.cast_mul, hcancel', zpow_natCast] at h
    change (∫ x : ShiftSpec.Path Circle, (x 0 : ℂ) ^ ((r : ℕ) * m) ∂(μ : Measure _)) = _
    rw [hl]
    exact h
  have he := (fixedPoweredMoment χ w t η).trans
    (congrArg (((η : ℂ) ^ m / (1 + Complex.I * (m : ℂ) * (t : ℂ))) * ·)
      (centredMoment w m hadm.1))
  have hD : 1 + Complex.I * (m : ℂ) * (t : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [Complex.mul_re] at this
  exact ⟨hm, hp, hM.trans he, by
    rw [hM, he]
    exact mul_ne_zero (div_ne_zero (pow_ne_zero _ (Circle.coe_ne_zero η)) hD) hn⟩

end
end ComplexShiftLimits.FixedMarginal
