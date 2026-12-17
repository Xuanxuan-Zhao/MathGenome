import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.GeneralFull
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FixedPhase
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.TowerHaar
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.GeneralRadius
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskComparison
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CentreRotation
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ApproximationAlgebra
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PrefixLimits
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FixedPhase
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TowerHaar
open Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory

namespace ComplexShiftLimits.GeneralFull

open ShiftSpec ResidueSpec PhaseModelSpec PowerCorrectionSpec
open GeneralModulusSpec ApproximationSpec
open ShiftLimits.ProcessSpec (shiftedRow iid circleHaar)
open private probability_map_comp from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open private fixed_reconstruction primeRadius arithmeticRadius
  arithmeticRadius_mul arithmeticRadius_data admissible_unmasked adjoin_correction correctionValue
  correctionPath_measurable unmasked_eq from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.GeneralModulus

noncomputable section

private theorem fromCorrection_eq (J : PrimePowerTable) (a : Nat.Primes → ℝ) (g : Phase)
    (m : Positive) :
    fromCorrection J a g m =
      extendPrimePowers J m * (arithmeticRadius a m : ℂ) * (g (m : ℕ) : ℂ) := by
  have hg : g = ShiftLimits.Phase.ofPrimeValues (fun p => g p) :=
    ShiftLimits.Phase.ext_on_primes fun p hp =>
      (ShiftLimits.Phase.ofPrimeValues_apply_prime _ p hp).symm
  have hgm : g (m : ℕ) = m.val.factorization.prod (fun p k => g p ^ k) :=
    congrArg (fun k : Phase => k (m : ℕ)) hg
  rw [show (g (m : ℕ) : ℂ) = _ from congrArg (fun z : Circle => (z : ℂ)) hgm]
  simp only [fromCorrection, extendPrimePowers, PowerCorrectionSpec.extendPrimePowers,
    arithmeticRadius, Finsupp.prod, Complex.ofReal_prod]
  have hc := map_prod Circle.coeHom (fun p => g p ^ m.val.factorization p) m.val.factorization.support
  change ((∏ p ∈ m.val.factorization.support, g p ^ m.val.factorization p : Circle) : ℂ) =
    ∏ p ∈ m.val.factorization.support, ((g p ^ m.val.factorization p : Circle) : ℂ) at hc
  rw [hc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  simp only [primeRadius, dite_eq_left hprime, PowerCorrectionSpec.radialPhasePower, Circle.coe_pow, mul_assoc]

private theorem limitWithCorrection (f : Positive → ℂ) (μ : ProcessLaw ℂ)
    (hf : IsMultiplicative f) (hfull : IsFullShiftLimit (extend f) μ)
    (h1 : f 1 = 1) (ha : admissibleModulus f)
    (N : ℕ → Positive) (p : PhaseModelData)
    (hphase : IsMarkedShiftLimitAlong (fun _ => (canonicalPhase f).circleExtend) N
      (phaseModelMarkedLaw p)) (ℓ : ℝ)
    (hℓ : Tendsto (fun j => correctionCentre (canonicalLogWeight f) (N j)) atTop (𝓝 ℓ)) :
    μ = powerCorrectionLaw ⟨badPrimes f, canonicalLogWeight f, canonicalCorrection f, ℓ, p⟩ := by
  classical
  let : PolishSpace Circle := (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace
  let J := canonicalCorrection f
  let a := canonicalLogWeight f
  let g := canonicalPhase f
  let x (j n : ℕ) : ℝ × Path Circle :=
    (correctionCentre a (N j), shiftedRow g.circleExtend n)
  let S (y : MarkedPhaseSample × ℝ) : (ℝ × Path Circle) × ProfiniteInt :=
    ((y.2, y.1.2.2), y.1.1)
  let s (y : MarkedPhaseSample) := S (y, ℓ)
  let V := phaseModelMarkedLaw p
  have hS : Continuous S := (continuous_snd.prodMk continuous_fst.snd.snd).prodMk continuous_fst.fst
  have hs : Continuous s := hS.comp (continuous_id.prodMk continuous_const)
  have hdirac := continuous_diracProba.continuousAt.tendsto.comp hℓ
  have hprod := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    (hphase.2.prodMk_nhds hdirac)
  have hstart := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hprod hS
  have hprod_map (v : MarkedLaw Circle) (c : ℝ) :
      (v.prod (diracProba c)).map S = v.map (fun y => S (y, c)) := by
    rw [show v.prod (diracProba c) = v.map (fun y => (y, c)) from
      Subtype.ext (Measure.prod_dirac c)]
    exact probability_map_comp v (measurable_id.prodMk measurable_const) hS.measurable
  change Tendsto (fun j => (((markedEmpiricalLaw g.circleExtend (N j)).prod
    (diracProba (correctionCentre a (N j)))).map S)) atTop (𝓝 ((V.prod (diracProba ℓ)).map S)) at hstart
  simp only [hprod_map] at hstart
  change Tendsto (fun j => (markedEmpiricalLaw g.circleExtend (N j)).map
    (fun y => S (y, correctionCentre a (N j)))) atTop (𝓝 (V.map s)) at hstart
  have hx : Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ => (x j n, (n : ProfiniteInt))))
      atTop (𝓝 (V.map s)) := by
    have hm (j : ℕ) : Measurable (fun y : MarkedPhaseSample => S (y, correctionCentre a (N j))) :=
      hS.measurable.comp (measurable_id.prodMk measurable_const)
    simp only [ShiftSpec.markedEmpiricalLaw] at hstart
    simp_rw [probability_map_comp _ (measurable_of_countable _) (hm _)] at hstart
    exact hstart
  let c (n : ℕ) (h : ℤ) := correctionValue (CorrectionLimitSpec.shiftedCorrection J h n)
  let c₀ (z : ProfiniteInt) (h : ℤ) := correctionValue (residueCorrection J (translate h z))
  let P := (ℝ × Path Circle) × ProfiniteInt
  let T (y : P × Path (ℂ × ℝ)) : ((ℝ × Path Circle) × Path (ℂ × ℝ)) × ProfiniteInt :=
    ((y.1.1, y.2), y.1.2)
  let G (y : P) := T (y, c₀ y.2)
  have hT : Continuous T := (continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd
  have hc₀ : Measurable c₀ := correctionPath_measurable J
  have hG : Measurable G := hT.measurable.comp (measurable_id.prodMk (hc₀.comp measurable_snd))
  have hc := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (adjoin_correction N x (V.map s) (badPrimes f) J (canonicalCorrectionConditions f h1)
      ha.1 hphase.1 hx) hT
  simp_rw [probability_map_comp _ (measurable_of_countable _) hT.measurable] at hc
  have hcmap : Measurable (fun y : P => (y, c₀ y.2)) :=
    measurable_id.prodMk (hc₀.comp measurable_snd)
  rw [probability_map_comp _ hcmap hT.measurable] at hc
  have hc' : Tendsto (fun j => (uniformPrefix (N j)).map
      (fun n : ℕ => ((x j n, c n), (n : ProfiniteInt)))) atTop (𝓝 ((V.map s).map G)) := hc
  have ha' : RadialSpec.AdmissibleRadial (badPrimes f) (fun q => a q.val) :=
    ⟨ha.1, by
      have hgood (q : {q : Nat.Primes // q ∉ badPrimes f}) :
          a q.val = Real.log ‖f ⟨q.val.val, q.val.property.pos⟩‖ := ite_eq_right q.property
      simpa only [hgood] using ha.2⟩
  have hr := RadialLimit.adjoinRadial N (fun j n => (x j n, c n)) ((V.map s).map G)
    (arithmeticRadius a) ∅ (allPrimeLogWeights a) (arithmeticRadius_mul a)
    (arithmeticRadius_data a)
    (admissible_unmasked (canonicalLogWeightBad f) ha') hphase.1 hc'
  let Q := (((ℝ × Path Circle) × Path (ℂ × ℝ)) × ProfiniteInt) × Path (ℝ × ℝ)
  let F (y : Q) : Path ℂ := fun h =>
    (y.1.1.2 h).1 * (Real.exp y.1.1.1.1 : ℂ) * ((y.2 h).2 : ℂ) * (y.1.1.1.2 h : ℂ)
  have hF : Continuous F := by
    apply continuous_pi
    intro h
    exact ((((continuous_apply h).comp continuous_fst.fst.snd).fst.mul
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_fst.fst.fst.fst))).mul
      (Complex.continuous_ofReal.comp ((continuous_apply h).comp continuous_snd).snd)).mul
      (continuous_subtype_val.comp ((continuous_apply h).comp continuous_fst.fst.fst.snd))
  let R (q : ((ℝ × Path Circle) × Path (ℂ × ℝ)) × ProfiniteInt) :=
    (q, RadialLimitSpec.radialObservation ∅ (allPrimeLogWeights a) q.2)
  have hR : Measurable R :=
    measurable_id.prodMk ((Measurable.of_eval fun h =>
      ((measurableRadialMask ∅).prodMk (measurableRadialRadius ∅ (allPrimeLogWeights a))).comp
        (continuous_id.add continuous_const : Continuous (translate h)).measurable).comp measurable_snd)
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hr hF
  simp_rw [probability_map_comp _ (measurable_of_countable _) hF.measurable] at ht
  rw [probability_map_comp _ hR hF.measurable,
    probability_map_comp _ hG (hF.measurable.comp hR),
    probability_map_comp _ hs.measurable ((hF.measurable.comp hR).comp hG)] at ht
  let d : PowerCorrectionModelData := ⟨badPrimes f, a, J, ℓ, p⟩
  have hout : ((F ∘ R) ∘ G) ∘ s = fun y => powerCorrectionWord d y.1 y.2.2 := by
    funext y h
    change residueCorrection J (translate h y.1) * (Real.exp ℓ : ℂ) *
        (RadialSpec.radialRadius ∅ (allPrimeLogWeights a) (translate h y.1) : ℂ) * (y.2.2 h : ℂ) =
      residueCorrection J (translate h y.1) * (Real.exp ℓ : ℂ) *
        (RadialSpec.unmaskedRadius ∅ (allPrimeLogWeights a) (translate h y.1) : ℂ) * (y.2.2 h : ℂ)
    exact congrArg (fun v : ℝ =>
      residueCorrection J (translate h y.1) * (Real.exp ℓ : ℂ) * (v : ℂ) * (y.2.2 h : ℂ))
      (unmasked_eq a (translate h y.1))
  rw [hout] at ht
  let rows (j : ℕ) (i : ℤ) : ℂ :=
    if 0 < i then extend f i else (Real.exp (correctionCentre a (N j)) : ℂ)
  have hrow (j n : ℕ) :
      F (((x j n, c n), (n : ProfiniteInt)), fun h : ℤ =>
        RadialLimitSpec.normalizedObservation (arithmeticRadius a) ∅
          (allPrimeLogWeights a) (N j) ((n : ℤ) + h)) = shiftedRow (rows j) n := by
    funext h
    let i : ℤ := (n : ℤ) + h
    have he : g.circleExtend = extend (fun m : Positive => g (m : ℕ)) := (phaseExtension g).symm
    change (_ : ℂ) = rows j i
    dsimp [F, x, c, correctionValue, CorrectionLimitSpec.shiftedCorrection, shiftedRow]
    change (extend (extendPrimePowers J) i : ℂ) * (Real.exp (correctionCentre a (N j)) : ℂ) *
      ((RadialLimitSpec.normalizedObservation (arithmeticRadius a) ∅
        (allPrimeLogWeights a) (N j) i).2 : ℂ) * (g.circleExtend i : ℂ) = _
    rw [he]
    by_cases hi : 0 < i
    · let m : Positive := ⟨i.toNat, by omega⟩
      have hrec : fromCorrection J a g = f := fixed_reconstruction f g h1 hf
      simp only [rows, hi, ite_true, RadialLimitSpec.normalizedObservation, ShiftSpec.extend, dite_true,
        ← hrec, Complex.ofReal_mul]
      change _ * (Real.exp (correctionCentre a (N j)) : ℂ) *
        ((Real.exp (-correctionCentre a (N j)) : ℂ) * _) * _ = _
      rw [mul_assoc (extendPrimePowers J m : ℂ), ← mul_assoc (Real.exp _ : ℂ),
        ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one,
        one_mul]
      exact (fromCorrection_eq J a g m).symm
    · simp [rows, hi, RadialLimitSpec.normalizedObservation, ShiftSpec.extend]
  have hmap : V.map (fun y => powerCorrectionWord d y.1 y.2.2) = powerCorrectionLaw d := by
    change V.map (fun y => powerCorrectionWord d y.1 y.2.2) =
      (V.map (fun y => (y.1, y.2.1, powerCorrectionWord d y.1 y.2.2))).map (fun y => y.2.2)
    exact (probability_map_comp V (measurablePowerCorrectionSample d) measurable_snd.snd).symm
  simp only [Function.comp_def, hrow, hmap] at ht
  have hN : Tendsto N atTop atTop :=
    tendsto_atTop.mpr fun b => (tendsto_atTop.mp hphase.1 (b : ℕ)).mono fun _ h => h
  have hl : IsOrdinaryShiftLimitAlong f N μ := ⟨hphase.1, hfull.comp hN⟩
  have hrows := (ShiftLimits.isShiftLimitAlong_iff_agree_on_prefix (fun _ => extend f) rows N μ
    (fun j i hi => by simp [rows, Int.zero_lt_one.trans_le hi.1])).mp hl
  exact tendsto_nhds_unique hrows.2 ht




open AbstractMaskSpec
set_option backward.isDefEq.respectTransparency false

private def multiplierPhase (a : Nat.Primes → ℝ) (J : PrimePowerTable) (ℓ : ℝ)
    (z : ProfiniteInt) : Circle :=
  Circle.exp (Complex.arg (correctionMultiplier a J ℓ z))

private theorem measurable_multiplier (a : Nat.Primes → ℝ) (J : PrimePowerTable) (ℓ : ℝ) :
    Measurable (correctionMultiplier a J ℓ) :=
  ((measurableResidueCorrection J).mul_const _).mul
    (Complex.continuous_ofReal.measurable.comp (measurableUnmaskedRadius ∅ (allPrimeLogWeights a)))

private theorem multiplier_polar (a : Nat.Primes → ℝ) (J : PrimePowerTable) (ℓ : ℝ)
    (z : ProfiniteInt) :
    (‖correctionMultiplier a J ℓ z‖ : ℂ) * (multiplierPhase a J ℓ z : ℂ) =
      correctionMultiplier a J ℓ z :=
  Complex.norm_mul_exp_arg_mul_I _

private def correctionMask (B : Set Nat.Primes) (J : PrimePowerTable)
    (a : Nat.Primes → ℝ) (ℓ : ℝ) (D : ProfiniteInt → Circle) (hD : Measurable D)
    (hJ : IsPowerCorrection B J) (hB : Summable (fun q : B => 1 / (q.val.val : ℝ))) :
    ResidueMask where
  radius z := ‖correctionMultiplier a J ℓ z‖₊
  measurable_radius := (measurable_multiplier a J ℓ).nnnorm
  live_pos := by
    have hzero (z : ProfiniteInt) : translate 0 z = z := by
      change z + ((0 : ℤ) : ProfiniteInt) = z
      simp
    have he : {z | 0 < ‖correctionMultiplier a J ℓ z‖₊} =
        {z | residueCorrection J (translate 0 z) ≠ 0} := by
      ext z
      simp [PowerCorrectionSpec.correctionMultiplier, hzero,
        (unmaskedRadiusPos ∅ (allPrimeLogWeights a) z).ne']
    rw [he]
    have hd := CorrectionLimit.liveDensity B J hJ hB
    by_contra! hn
    rw [le_zero_iff] at hn
    have h := (hd.2 0).1
    rw [Measure.real, hn, ENNReal.toReal_zero] at h
    exact hd.1.ne' h.symm
  livePhase z := D z.val
  measurable_livePhase := hD.comp measurable_subtype_coe

private theorem measurableCorrectionWord (d : PowerCorrectionModelData) (z : ProfiniteInt) :
    Measurable (powerCorrectionWord d z) := by
  change Measurable (fun Y : Path Circle => fun h : ℤ =>
    correctionMultiplier d.logWeight d.correction d.drift (translate h z) * (Y h : ℂ))
  refine Measurable.of_eval fun h => ?_
  have hm : Measurable (fun Y : Path Circle => (Y h : ℂ)) :=
    (measurable_subtype_coe : Measurable (fun v : Circle => (v : ℂ))).comp
      (measurable_pi_apply h : Measurable (fun Y : Path Circle => Y h))
  exact measurable_const.mul hm

private theorem observedCorrection (d : PowerCorrectionModelData) :
    (powerCorrectionLaw d : Measure (Path ℂ)) =
      (phaseModelMarkedLaw d.phase : Measure MarkedPhaseSample).map
        (fun x => powerCorrectionWord d x.1 x.2.2) := by
  have h := measurablePowerCorrectionSample d
  exact congrArg ProbabilityMeasure.toMeasure
    (probability_map_comp (phaseModelMarkedLaw d.phase) h measurable_snd.snd)

private theorem haarCorrectionKernel (B : Set Nat.Primes) (J : PrimePowerTable)
    (a : Nat.Primes → ℝ) (ℓ : ℝ)
    (hJ : IsPowerCorrection B J) (hB : Summable (fun q : B => 1 / (q.val.val : ℝ)))
    (z : ProfiniteInt) :
    (iid circleHaar : Measure (Path Circle)).map
      (fun Y : Path Circle => fun h => correctionMultiplier a J ℓ (translate h z) * (Y h : ℂ)) =
      haarMaskPathKernel (correctionMask B J a ℓ (fun _ => 1) measurable_const hJ hB) z := by
  let M := correctionMask B J a ℓ (fun _ => 1) measurable_const hJ hB
  let C (h : ℤ) := correctionMultiplier a J ℓ (translate h z)
  let F (h : ℤ) (u : Circle) := C h * (u : ℂ)
  have hsite (h : ℤ) : Measurable (F h) := measurable_const.mul measurable_subtype_coe
  change ((Measure.infinitePi (fun _ : ℤ => (circleHaar : Measure Circle))).map
    (fun Y h => F h (Y h))) = haarMaskPathKernel M z
  rw [Measure.infinitePi_map_pi _ hsite, ComplexShiftLimits.haarMaskPathKernelProduct M z]
  apply congrArg Measure.infinitePi
  funext h
  rw [ComplexShiftLimits.haarMaskSiteKernelApply M h z]
  let θ := multiplierPhase a J ℓ (translate h z)
  have hrot : Measurable (fun u : Circle => θ * u) := measurable_const.mul measurable_id
  have hscale : Measurable (scaleMasked M h z) := measurable_const.mul measurable_subtype_coe
  have hp : (‖C h‖ : ℂ) * (θ : ℂ) = C h := multiplier_polar a J ℓ _
  let : (circleHaar : Measure Circle).IsMulLeftInvariant := by
    change (Measure.haarMeasure _).IsMulLeftInvariant
    infer_instance
  have he : F h = (scaleMasked M h z) ∘ (fun u : Circle => θ * u) := by
    funext u
    change C h * (u : ℂ) = (‖C h‖ : ℂ) * ((θ * u : Circle) : ℂ)
    calc
      _ = ((‖C h‖ : ℂ) * (θ : ℂ)) * (u : ℂ) := congrArg (· * (u : ℂ)) hp.symm
      _ = _ := (mul_assoc _ _ _).trans (congrArg (fun x : ℂ => (‖C h‖ : ℂ) * x)
        (Circle.coe_mul θ u).symm)
  rw [he, ← Measure.map_map hscale hrot, Measure.IsMulLeftInvariant.map_mul_left_eq_self]

private theorem haarCorrection (B : Set Nat.Primes) (J : PrimePowerTable)
    (a : Nat.Primes → ℝ) (ℓ : ℝ)
    (hJ : IsPowerCorrection B J) (hB : Summable (fun q : B => 1 / (q.val.val : ℝ))) :
    powerCorrectionLaw ⟨B, a, J, ℓ, .haar⟩ =
      haarMaskLaw (correctionMask B J a ℓ (fun _ => 1) measurable_const hJ hB) := by
  let M := correctionMask B J a ℓ (fun _ => 1) measurable_const hJ hB
  let d : PowerCorrectionModelData := ⟨B, a, J, ℓ, .haar⟩
  let W (x : MarkedPhaseSample) := powerCorrectionWord d x.1 x.2.2
  have hW : Measurable W := measurable_snd.snd.comp (measurablePowerCorrectionSample d)
  apply Subtype.ext
  change (powerCorrectionLaw d : Measure (Path ℂ)) = (haarMaskLaw M : Measure (Path ℂ))
  rw [observedCorrection d]
  refine Measure.ext (fun s hs => ?_)
  change ((residueHaar.prod ((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod
    (iid circleHaar : Measure (Path Circle)))).map W) s = (haarMaskPathKernel M ∘ₘ residueHaar) s
  rw [Measure.map_apply hW hs, Measure.prod_apply (hW hs),
    Measure.bind_apply hs (Kernel.aemeasurable _)]
  have hz (z : ProfiniteInt) :
      ((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod (iid circleHaar : Measure (Path Circle)))
          (Prod.mk z ⁻¹' (W ⁻¹' s)) = haarMaskPathKernel M z s := by
    let Wz (Y : Path Circle) := powerCorrectionWord d z Y
    have hw : Measurable Wz := measurableCorrectionWord d z
    have hpre : Prod.mk z ⁻¹' (W ⁻¹' s) = Prod.snd ⁻¹' (Wz ⁻¹' s) := rfl
    rw [hpre, ← Measure.map_apply measurable_snd (hw hs), Measure.map_snd_prod,
      measure_univ, one_smul, ← Measure.map_apply hw hs]
    exact congrArg (fun m : Measure (Path ℂ) => m s) (haarCorrectionKernel B J a ℓ hJ hB z)
  exact lintegral_congr (μ := residueHaar) hz

private def fixedMask (B : Set Nat.Primes) (J : PrimePowerTable) (a : Nat.Primes → ℝ)
    (ℓ : ℝ) (r : Positive) (χ : ModelCharacter) (w : Phase)
    (hJ : IsPowerCorrection B J) (hB : Summable (fun q : B => 1 / (q.val.val : ℝ))) :
    ResidueMask :=
  correctionMask B J a ℓ (fun z => multiplierPhase a J ℓ z ^ (r : ℕ) * localFactor χ w z)
    (((Circle.exp.continuous.measurable.comp (Complex.measurable_arg.comp
      (measurable_multiplier a J ℓ))).pow_const _).mul
      (by
        have H := (measurable_pi_apply (0 : ℤ)).comp (measurableLocalFactorPath χ w)
        have hz (z : ProfiniteInt) : translate 0 z = z := by
          change z + ((0 : ℤ) : ProfiniteInt) = z
          simp
        simpa [Function.comp_def, ResidueSpec.localFactorPath, hz] using H)) hJ hB


open LiveKernelSpec (pointOne)
open MaskNecessitySpec (classifiedTop)
open ShiftLimits.LiftingSpec (rootSection uniformRoots)
open ShiftLimits (rootSection_pow)

private theorem rotatePointOne (q : Circle) :
    (NoiseSpec.rotateLaw q pointOne : Measure Circle) = Measure.dirac q := by
  change (Measure.dirac (1 : Circle)).map (fun x => q * x) = _
  have hm : Measurable (fun x : Circle => q * x) := measurable_const.mul measurable_id
  rw [Measure.map_dirac' hm, mul_one]

private def fixedMaskNoise : MaskNoise :=
  ⟨pointOne, by
    ext q
    change NoiseSpec.rotateLaw q pointOne = pointOne ↔ q = 1
    constructor
    · intro h
      have hq : Measure.dirac q = Measure.dirac (1 : Circle) :=
        (rotatePointOne q).symm.trans (congrArg ProbabilityMeasure.toMeasure h)
      by_contra hn
      have hs := congrArg (fun m : Measure Circle => m {q}) hq
      simp [Ne.symm hn] at hs
    · intro h
      subst q
      exact Subtype.ext (rotatePointOne 1)⟩

private theorem fixedRootSite (B : Set Nat.Primes) (J : PrimePowerTable)
    (a : Nat.Primes → ℝ) (ℓ : ℝ) (r : Positive) (χ : ModelCharacter) (w : Phase)
    (hJ : IsPowerCorrection B J) (hB : Summable (fun q : B => 1 / (q.val.val : ℝ)))
    (z : ProfiniteInt) (v : Circle) (h : ℤ) :
    (NoiseSpec.rootKernel r (localFactorPath χ w z h * v)).map
      (fun u : Circle => correctionMultiplier a J ℓ (translate h z) * (u : ℂ)) =
      maskSiteKernel (fixedMask B J a ℓ r χ w hJ hB) r fixedMaskNoise h (z, fun _ => v) := by
  let M := fixedMask B J a ℓ r χ w hJ hB
  let C := correctionMultiplier a J ℓ (translate h z)
  let θ := multiplierPhase a J ℓ (translate h z)
  let u₀ := localFactorPath χ w z h * v
  have hm : Measurable (fun u : Circle => C * (u : ℂ)) :=
    measurable_const.mul measurable_subtype_coe
  by_cases hlive : 0 < M.radius (translate h z)
  · have hphase : maskPhase M (translate h z) * v = θ ^ (r : ℕ) * u₀ := by
      have hmp : AbstractMaskSpec.maskPhase M (translate h z) =
          M.livePhase ⟨translate h z, hlive⟩ :=
        dite_eq_left hlive
      change AbstractMaskSpec.maskPhase M (translate h z) * v = _
      rw [hmp]
      change (θ ^ (r : ℕ) * localFactor χ w (translate h z)) * v = _
      rw [mul_assoc]
      rfl
    rw [ComplexShiftLimits.maskSiteKernelApply]
    change _ = (NoiseSpec.liftLaw r (NoiseSpec.rotateLaw (maskPhase M (translate h z) * v)
      pointOne) : Measure Circle).map (scaleMasked M h z)
    change _ = (NoiseSpec.rootKernel r ∘ₘ
      (NoiseSpec.rotateLaw (maskPhase M (translate h z) * v) pointOne : Measure Circle)).map _
    rw [rotatePointOne, Measure.dirac_bind (Kernel.measurable _), hphase,
      ShiftLimits.rootKernel_uniform r u₀ (rootSection r u₀) (rootSection_pow r u₀),
      ShiftLimits.rootKernel_uniform r (θ ^ (r : ℕ) * u₀) (θ * rootSection r u₀)
        (by rw [mul_pow, rootSection_pow])]
    have hm' : Measurable (scaleMasked M h z) := measurable_const.mul measurable_subtype_coe
    rw [Measure.map_smul _ hm.aemeasurable, Measure.map_smul _ hm'.aemeasurable,
      Measure.map_finset_sum hm.aemeasurable, Measure.map_finset_sum hm'.aemeasurable]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Measure.map_dirac' hm, Measure.map_dirac' hm']
    congr 1
    change C * ((rootSection r u₀ * ShiftLimits.LiftingSpec.rootOfUnity r i : Circle) : ℂ) =
      (‖C‖ : ℂ) * (((θ * rootSection r u₀) * ShiftLimits.LiftingSpec.rootOfUnity r i : Circle) : ℂ)
    have hp : (‖C‖ : ℂ) * (θ : ℂ) = C := multiplier_polar a J ℓ _
    let k := rootSection r u₀ * ShiftLimits.LiftingSpec.rootOfUnity r i
    calc
      C * (k : ℂ) = ((‖C‖ : ℂ) * (θ : ℂ)) * (k : ℂ) := congrArg (· * (k : ℂ)) hp.symm
      _ = (‖C‖ : ℂ) * ((θ * k : Circle) : ℂ) :=
        (mul_assoc _ _ _).trans (congrArg ((‖C‖ : ℂ) * ·) (Circle.coe_mul θ k).symm)
      _ = _ := congrArg (fun q : Circle => (‖C‖ : ℂ) * (q : ℂ)) (mul_assoc _ _ _).symm
  · have hz : M.radius (translate h z) = 0 := le_zero_iff.mp (not_lt.mp hlive)
    have hC : C = 0 := (nnnorm_eq_zero).mp hz
    rw [ComplexShiftLimits.maskSiteErasure M r fixedMaskNoise h (z, fun _ => v) hz]
    simp [C] at hC ⊢
    simp [hC, Measure.map_const]

private theorem frozenMaskZeroIntegral (M : ResidueMask) (r : Positive) (ρ : MaskNoise)
    (v : Circle) {s : Set (Path ℂ)} (hs : MeasurableSet s) :
    frozenMaskKernel M r ρ 0 v s =
      ∫⁻ z, maskPathKernel M r ρ (z, fun _ => v) s ∂residueHaar := by
  let L := Measure.pi (fun _ : Fin 0 => (circleHaar : Measure Circle))
  let E (p : ProfiniteInt × (Fin 0 → Circle)) := (p.1, maskedPolynomial v p.2)
  let b (z : ProfiniteInt) : MaskBackground := (z, fun _ => v)
  have hb : Measurable b := measurable_id.prodMk measurable_const
  have he : E = b ∘ Prod.fst := by
    funext p
    exact Prod.ext rfl (ComplexShiftLimits.maskedPolynomialZero _ _)
  have hmap : (residueHaar.prod L).map E = residueHaar.map b := by
    rw [he, ← Measure.map_map hb measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  calc
    frozenMaskKernel M r ρ 0 v s =
        ∫⁻ x, maskPathKernel M r ρ x s ∂(maskBackgroundKernel 0 v) :=
      Kernel.comp_apply' (maskPathKernel M r ρ) (maskBackgroundKernel 0) v hs
    _ = ∫⁻ x, maskPathKernel M r ρ x s ∂((residueHaar.prod L).map E) :=
      congrArg (fun m : Measure MaskBackground => ∫⁻ x, maskPathKernel M r ρ x s ∂m)
        (ComplexShiftLimits.maskBackgroundKernelApply 0 v)
    _ = _ := by
      rw [hmap]
      exact lintegral_map ((maskPathKernel M r ρ).measurable_coe hs) hb

set_option maxHeartbeats 800000 in
private theorem fixedCorrection (B : Set Nat.Primes) (J : PrimePowerTable)
    (a : Nat.Primes → ℝ) (ℓ : ℝ) (r : Positive) (χ : ModelCharacter) (w : Phase)
    (hJ : IsPowerCorrection B J) (hB : Summable (fun q : B => 1 / (q.val.val : ℝ)))
    (t : ℝ) (η : Circle) :
    powerCorrectionLaw ⟨B, a, J, ℓ, .fixed r χ w t η⟩ =
      maskLaw (fixedMask B J a ℓ r χ w hJ hB) r fixedMaskNoise 0 (classifiedTop (.fixed t η)) := by
  let d : PowerCorrectionModelData := ⟨B, a, J, ℓ, .fixed r χ w t η⟩
  let M := fixedMask B J a ℓ r χ w hJ hB
  let U := (PolynomialSpec.unitIntervalUniform : Measure ℝ)
  let top (u : ℝ) := η * Circle.exp (t * Real.log u)
  let b (z : ProfiniteInt) (v : Circle) : MaskBackground := (z, fun _ => v)
  have htop : Measurable top :=
    measurable_const.mul (Circle.exp.continuous.measurable.comp (measurable_const.mul Real.measurable_log))
  have hb : Measurable (fun x : ProfiniteInt × Circle => b x.1 x.2) :=
    measurable_fst.prodMk (Measurable.of_eval fun _ => measurable_snd)
  let V := poweredPhaseMarkedLaw χ w (PolynomialSpec.fixedPhasePositionLaw t η) pointOne
  let F (q : ProfiniteInt × ℝ) : MarkedPhaseSample :=
    (q.1, q.2, fun h => localFactorPath χ w q.1 h * top q.2)
  have hF : Measurable F := measurable_fst.prodMk (measurable_snd.prodMk
    (Measurable.of_eval fun h =>
      (((measurable_pi_apply h).comp (measurableLocalFactorPath χ w)).comp measurable_fst).mul
        (htop.comp measurable_snd)))
  have hV : (V : Measure MarkedPhaseSample) = (residueHaar.prod U).map F := by
    let P (u : ℝ) : ℝ × Path Circle := (u, fun _ => top u)
    have hP : Measurable P := measurable_id.prodMk (Measurable.of_eval fun _ => htop)
    let onePath : Path Circle := 1
    have hI : (iid pointOne : Measure (Path Circle)) = Measure.dirac onePath := by
      exact Measure.infinitePi_dirac (fun _ : ℤ => (1 : Circle))
    change ((residueHaar.prod ((U.map P).prod (iid pointOne : Measure (Path Circle)))).map
      (fun x : ProfiniteInt × ((ℝ × Path Circle) × Path Circle) =>
        (x.1, x.2.1.1, poweredPhaseWord χ w x.1 x.2.1.2 x.2.2))) = _
    let W (x : ℝ × Path Circle) := (x, onePath)
    have hW : Measurable W := measurable_id.prodMk measurable_const
    have hprod : residueHaar.prod (U.map (W ∘ P)) =
        (residueHaar.prod U).map (Prod.map id (W ∘ P)) := by
      rw [← Measure.map_prod_map _ _ measurable_id (hW.comp hP), Measure.map_id]
    rw [hI, Measure.prod_dirac]
    change ((residueHaar.prod ((U.map P).map W)).map _) = _
    rw [Measure.map_map hW hP, hprod, Measure.map_map (measurablePoweredPhaseSample χ w)
      (measurable_id.prodMap (hW.comp hP))]
    congr 1
    funext x
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change (fun h => (localFactorPath χ w x.1 h * top x.2) * (1 : Circle)) =
      (fun h => localFactorPath χ w x.1 h * top x.2)
    exact funext fun h => mul_one _
  let O (x : MarkedPhaseSample) := powerCorrectionWord d x.1 x.2.2
  have hO : Measurable O := measurable_snd.snd.comp (measurablePowerCorrectionSample d)
  let marks (x : MarkedPhaseSample) := (x.1, x.2.1)
  let reshape (x : (ProfiniteInt × ℝ) × Path Circle) : MarkedPhaseSample := (x.1.1, x.1.2, x.2)
  have hm : Measurable marks := measurable_fst.prodMk measurable_snd.fst
  have hreshape : Measurable reshape :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  let roots : Kernel MarkedPhaseSample (Path Circle) := (NoiseSpec.rootProcessKernel r).comap
    (fun x : MarkedPhaseSample => x.2.2) measurable_snd.snd
  let attach : Kernel MarkedPhaseSample MarkedPhaseSample := (Kernel.deterministic marks hm ×ₖ roots).map reshape
  have hkernel (z : ProfiniteInt) (u : ℝ) :
      (NoiseSpec.rootProcessKernel r ((F (z, u)).2.2)).map (powerCorrectionWord d z) =
        maskPathKernel M r fixedMaskNoise (b z (top u)) := by
    rw [ShiftLimits.rootProcessKernel_eq_infinitePi, ComplexShiftLimits.maskPathKernelProduct]
    let S (h : ℤ) (x : Circle) : ℂ := correctionMultiplier a J ℓ (translate h z) * (x : ℂ)
    have hS (h : ℤ) : Measurable (S h) := measurable_const.mul measurable_subtype_coe
    let K (h : ℤ) : Measure Circle := NoiseSpec.rootKernel r (localFactorPath χ w z h * top u)
    let (h : ℤ) : IsProbabilityMeasure (K h) :=
      inferInstanceAs (IsProbabilityMeasure (NoiseSpec.rootKernel r (localFactorPath χ w z h * top u)))
    change (Measure.infinitePi K).map (fun Y h => S h (Y h)) = _
    rw [Measure.infinitePi_map_pi K hS]
    apply congrArg Measure.infinitePi
    funext h
    exact fixedRootSite B J a ℓ r χ w hJ hB z (top u) h
  apply Subtype.ext
  change (powerCorrectionLaw d : Measure (Path ℂ)) = (maskLaw M r fixedMaskNoise 0
    (classifiedTop (.fixed t η)) : Measure (Path ℂ))
  rw [observedCorrection d]
  refine Measure.ext (fun s hs => ?_)
  change ((attach ∘ₘ (V : Measure MarkedPhaseSample)).map O) s =
    ((frozenMaskKernel M r fixedMaskNoise 0) ∘ₘ (classifiedTop (.fixed t η) : Measure Circle)) s
  rw [Measure.map_apply hO hs, Measure.bind_apply (hO hs) (Kernel.aemeasurable _), hV,
    lintegral_map (attach.measurable_coe (hO hs)) hF,
    Measure.bind_apply hs (Kernel.aemeasurable _)]
  have hattach (q : ProfiniteInt × ℝ) :
      attach (F q) (O ⁻¹' s) = maskPathKernel M r fixedMaskNoise (b q.1 (top q.2)) s := by
    unfold attach
    rw [Kernel.map_apply' _ hreshape _ (hO hs),
      Kernel.deterministic_prod_apply' hm _ _ (hreshape (hO hs)), Kernel.comap_apply]
    change (NoiseSpec.rootProcessKernel r (F q).2.2) (powerCorrectionWord d q.1 ⁻¹' s) = _
    have hw : Measurable (powerCorrectionWord d q.1) := measurableCorrectionWord d q.1
    exact (Measure.map_apply (μ := NoiseSpec.rootProcessKernel r (F q).2.2) hw hs).symm.trans
      (congrArg (fun m : Measure (Path ℂ) => m s) (hkernel q.1 q.2))
  simp_rw [hattach]
  have hco : Measurable (fun q : ProfiniteInt × ℝ =>
      maskPathKernel M r fixedMaskNoise (b q.1 (top q.2)) s) :=
    ((maskPathKernel M r fixedMaskNoise).measurable_coe hs).comp
      (hb.comp (measurable_fst.prodMk (htop.comp measurable_snd)))
  rw [lintegral_prod_symm' _ hco]
  change _ = ∫⁻ v, frozenMaskKernel M r fixedMaskNoise 0 v s ∂(U.map top)
  rw [lintegral_map ((frozenMaskKernel M r fixedMaskNoise 0).measurable_coe hs) htop]
  exact lintegral_congr (μ := U) (fun u => (frozenMaskZeroIntegral M r fixedMaskNoise (top u) hs).symm)



private theorem zeroErgodic : Ergodic shift (BadPrimesSpec.zeroLaw : Measure (Path ℂ)) := by
  change Ergodic shift (Measure.dirac (0 : Path ℂ))
  constructor
  · exact ⟨ShiftLimits.measurable_shift,
      by rw [Measure.map_dirac' ShiftLimits.measurable_shift]; rfl⟩
  · constructor
    intro s _ _
    simp [MeasureTheory.ae_dirac_eq, Filter.eventuallyEmptyOrUniv_iff]
    exact em _

private theorem positiveExactPowers (g : Phase) (hg : ApproximationSpec.exactPowers g ≠ {0}) :
    ∃ (e : Positive) (χ : ModelCharacter) (w : Phase) (t : ℝ),
      ApproximationSpec.exactPowers g = (AddSubgroup.zmultiples ((e : ℕ) : ℤ) : Set ℤ) ∧
      IsExactPretence (g ^ (e : ℕ)) χ w t := by
  obtain ⟨H, hH⟩ := ApproximationAlgebra.exactPowersSubgroup g
  obtain ⟨i, hi⟩ := AddSubgroup.exists_zmultiples_eq_of_zmultiples_eq_top Int.zmultiples_one H
  rw [zsmul_one, ← Int.zmultiples_natAbs] at hi
  have he : 0 < i.natAbs := by
    by_contra! h
    have hh : i.natAbs = 0 := by omega
    apply hg
    have hhi : AddSubgroup.zmultiples (i.natAbs : ℤ) = H := hi
    rw [← hH, ← hhi, hh]
    simp
  let e : Positive := ⟨i.natAbs, he⟩
  have heq : ApproximationSpec.exactPowers g = (AddSubgroup.zmultiples ((e : ℕ) : ℤ) : Set ℤ) :=
    hH.symm.trans (congrArg (fun K : AddSubgroup ℤ => (K : Set ℤ)) hi.symm)
  have hmem : ((e : ℕ) : ℤ) ∈ ApproximationSpec.exactPowers g := heq.symm ▸ (AddSubgroup.mem_zmultiples _)
  obtain ⟨χ, w, t, ht⟩ := hmem
  exact ⟨e, χ, w, t, heq, by simpa only [zpow_natCast] using ht⟩

private theorem fixedTopCentresDiffer (M : ResidueMask) (r : Positive) (t : ℝ) :
    ∃ η : Circle,
      maskLaw M r fixedMaskNoise 0 (classifiedTop (.fixed t 1)) ≠
        maskLaw M r fixedMaskNoise 0 (classifiedTop (.fixed t η)) := by
  obtain ⟨H, hH, hfin⟩ := MaskCoset.finiteSelfLeadingSet 0 M
  let m := (MaskAdmissibilitySpec.maskLeadingSet 0 M M).ncard
  have hmem : (1 : Circle) ∈ MaskAdmissibilitySpec.maskLeadingSet 0 M M := by rw [← hH]; exact H.one_mem
  have hfin' : (MaskAdmissibilitySpec.maskLeadingSet 0 M M).Finite := by rw [← hH]; exact hfin
  have hm : 0 < m := (Set.ncard_pos hfin').mpr ⟨1, hmem⟩
  let η := Circle.exp (Real.pi / (m : ℝ))
  have hη : η ^ m ≠ 1 := by
    change Circle.exp (Real.pi / (m : ℝ)) ^ m ≠ 1
    rw [← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hm.ne')]
    exact Circle.exp_pi_ne_one
  refine ⟨η, fun h => hη ?_⟩
  have he := (MaskComparison.rootedEquality M M r r fixedMaskNoise fixedMaskNoise
    (.fixed t 1) (.fixed t η) rfl rfl).mp h
  have hp := he.2.2.2.2 1 hmem
  change (TopMomentsSpec.fixedTopLaw η t).map (fun z => z ^ m) =
    (TopMomentsSpec.fixedTopLaw 1 t).map (fun z => (1 : Circle) ^ m * z ^ m) at hp
  have hp' : TopMomentsSpec.fixedTopPowerLaw η t m = TopMomentsSpec.fixedTopPowerLaw 1 t m := by
    change (TopMomentsSpec.fixedTopLaw η t).map (fun z => z ^ m) =
      (TopMomentsSpec.fixedTopLaw 1 t).map (fun z => z ^ m)
    simpa only [one_pow, one_mul] using hp
  simpa only [one_pow] using ((ComplexShiftLimits.fixedTopPowerEqIff η 1 t t m hm).mp hp').2

/-- Conditional on the two marked phase theorems, full finite complex limits are ergodic. -/
theorem fullErgodic_conditional (hfixed : FixedPhaseSpec.positiveGeneratorStatement)
    (hhaar : TowerHaarSpec.towerHaarStatement) : GeneralFullSpec.fullErgodicStatement := by
  intro f μ hf hfull
  by_cases hz : μ = BadPrimesSpec.zeroLaw
  · rw [hz]
    exact zeroErgodic
  let S := Nat.succPNat
  have hS : Tendsto (fun j => (S j : ℕ)) atTop atTop :=
    tendsto_atTop.mpr fun b => (eventually_ge_atTop b).mono fun j hj =>
      Nat.le_trans hj (Nat.le_succ j)
  have hSt : Tendsto S atTop atTop :=
    tendsto_atTop.mpr fun b => (tendsto_atTop.mp hS (b : ℕ)).mono fun _ h => h
  have hlim : IsOrdinaryShiftLimitAlong f S μ := ⟨hS, hfull.comp hSt⟩
  obtain ⟨h1, ha⟩ := GeneralRadius.admissibility f S μ hf hlim hz
  obtain ⟨ℓ, hℓ, _⟩ := GeneralRadius.finiteDrift f S μ hf hlim hz
  have hc : Tendsto (correctionCentre (canonicalLogWeight f)) atTop (𝓝 ℓ) := by
    have hp : Tendsto PNat.natPred atTop atTop := by
      apply tendsto_atTop.mpr
      intro b
      filter_upwards [eventually_ge_atTop (S b)] with n hn
      have hn' : (b + 1 : ℕ) ≤ n.val := hn
      have hnp := PNat.natPred_add_one n
      omega
    simpa only [Function.comp_def, S, PNat.succPNat_natPred] using hℓ.comp hp
  let B := badPrimes f
  let J := canonicalCorrection f
  let a := canonicalLogWeight f
  let g := canonicalPhase f
  have hJ : IsPowerCorrection B J := canonicalCorrectionConditions f h1
  have hB : Summable (fun q : B => 1 / (q.val.val : ℝ)) := ha.1
  have hidentify (p : PhaseModelData) (N : ℕ → Positive)
      (h : IsMarkedShiftLimitAlong (fun _ => g.circleExtend) N (phaseModelMarkedLaw p)) :
      μ = powerCorrectionLaw ⟨B, a, J, ℓ, p⟩ :=
    limitWithCorrection f μ hf hfull h1 ha N p h ℓ
      (hc.comp (tendsto_atTop.mpr fun b => (tendsto_atTop.mp h.1 (b : ℕ)).mono fun _ hn => hn))
  by_cases hg : ApproximationSpec.exactPowers g = {0}
  · obtain ⟨N, hN⟩ := ((hhaar g).2.2 hg).1
    rw [hidentify .haar N hN, haarCorrection B J a ℓ hJ hB]
    exact MaskComparison.dichotomy.1 _
  obtain ⟨r, χ, w, t, hr, hw⟩ := positiveExactPowers g hg
  let M := fixedMask B J a ℓ r χ w hJ hB
  have hfrozen (η : Circle) (hη : η ∈ cutoffClusterSet (fixedPhaseCentre w t)) :
      μ = maskLaw M r fixedMaskNoise 0 (classifiedTop (.fixed t η)) := by
    obtain ⟨N, hN, hηN⟩ := hη
    rw [hidentify (.fixed r χ w t η) N (hfixed.2.1 g r χ w t hr hw N η hN hηN),
      fixedCorrection B J a ℓ r χ w hJ hB]
  have ht : t = 0 := by
    by_contra hne
    have hcluster : cutoffClusterSet (fixedPhaseCentre w t) = Set.univ :=
      ComplexShiftLimits.twistedCentreCluster w hw.1 t hne
    obtain ⟨η, hη⟩ := fixedTopCentresDiffer M r t
    apply hη
    exact (hfrozen 1 (hcluster.symm ▸ Set.mem_univ _)).symm.trans
      (hfrozen η (hcluster.symm ▸ Set.mem_univ _))
  obtain ⟨η, _, σ, hσ, hlimη⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set Circle)).isSeqCompact
      (fun n => Set.mem_univ (fixedPhaseCentre w t (S n)))
  have hη : η ∈ cutoffClusterSet (fixedPhaseCentre w t) :=
    ⟨S ∘ σ, hS.comp hσ.tendsto_atTop, hlimη⟩
  rw [hfrozen η hη, ht]
  exact (MaskComparison.dichotomy.2.1 M r fixedMaskNoise (.fixed 0 η) rfl).mpr ⟨η, rfl⟩

end
end ComplexShiftLimits.GeneralFull

theorem _root_.«ComplexShiftLimits».«GeneralFull».«fullErgodic» : _root_.«ComplexShiftLimits».«GeneralFullSpec».«fullErgodicStatement» :=
  @_root_.«ComplexShiftLimits».«GeneralFull».«fullErgodic_conditional» (@_root_.«ComplexShiftLimits».«FixedPhase».«positiveGenerator») (@_root_.«ComplexShiftLimits».«TowerHaar».«towerHaar»)
