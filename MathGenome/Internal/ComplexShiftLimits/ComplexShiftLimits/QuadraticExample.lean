import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.QuadraticExample
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.EvenErasure
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JumpRealization
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RadialLimit
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Prediction
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.StepApproximation
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace ComplexShiftLimits.QuadraticExample

open QuadraticExampleSpec
open ShiftSpec ResidueSpec RadialSpec ComplexModelSpec ComplexAsMaskSpec EvenErasureSpec
open PhaseModelSpec NoiseSpec NoiseDataSpec JumpRealizationSpec
open Set

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

local instance : PolishSpace Circle :=
  Metric.isClosed_sphere.polishSpace

theorem phaseDifference : phaseDifferenceStatement := by
  intro u θ h
  have hp (t : ℤ) : PolynomialSpec.polynomialPhasePath 2 1 u θ t =
      Circle.exp (θ 0 + θ 1 * (t : ℝ) + (-1 / (2 * u ^ 2)) * (t : ℝ) ^ 2) := by
    change Circle.exp ((∑ a : Fin 2, θ a * (t : ℝ) ^ (a : ℕ)) + _) = _
    simp [Fin.sum_univ_two, PolynomialSpec.leadingPhaseCoefficient]
  unfold stepTwo
  simp only [hp, ← Circle.exp_nsmul, ← Circle.exp_add, ← Circle.exp_sub]
  congr 1
  push_cast
  ring

private theorem admissiblePhaseOne : ResidueSpec.AdmissiblePhase (1 : ShiftSpec.Phase) := by
  simp [ResidueSpec.AdmissiblePhase, ResidueSpec.SquareSummablePrimeWeights, ResidueSpec.principalAngle]

private theorem smallWeightZero : RadialSpec.smallRadialWeight evenMask weights = 0 := by
  funext p
  by_cases hp : p ∈ evenMask <;> simp [weights, RadialSpec.smallRadialWeight, hp]

private theorem radialAdmissible : AdmissibleRadial evenMask weights := by
  classical
  haveI : Finite (↥evenMask) := (Set.finite_singleton _).to_subtype
  exact ⟨Summable.of_finite, by simp [weights]⟩

private theorem admissible {ρ : ProbabilityMeasure Circle}
    (hn : ρ ∈ NoiseSpec.circleNoise) (hs : NoiseSpec.stabilizer ρ = {1}) :
    ComplexModelSpec.IsAdmissibleComplexModel (parameters ρ) := by
  refine ⟨radialAdmissible, ⟨admissiblePhaseOne, hn, hs⟩, ?_, ?_⟩
  · refine ⟨fun j => ⟨j+1, Nat.succ_pos j⟩, ?_, ?_⟩
    · exact tendsto_atTop_mono (fun j => Nat.le_succ j) tendsto_id
    · simpa [RadialSpec.radialCentre, smallWeightZero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · intro p hp
    simp

private theorem trivialStabilizer (ρ : ProbabilityMeasure Circle)
    (h : NoiseSpec.fourierMoment ρ 1 ≠ 0) : NoiseSpec.stabilizer ρ = {1} := by
  ext v
  change NoiseSpec.rotateLaw v ρ = ρ ↔ v = 1
  constructor
  · intro hv
    have he := NoiseSymmetry.fourierMoment_rotateLaw ρ v 1
    rw [hv, zpow_one] at he
    exact Subtype.ext ((mul_eq_right₀ h).mp he.symm)
  · rintro rfl
    apply ProbabilityMeasure.toMeasure_injective
    simp [NoiseSpec.rotateLaw, ShiftLimits.ProcessSpec.rotateLaw, ProbabilityMeasure.toMeasure_map]

private theorem pointMoment : NoiseSpec.fourierMoment ComplexAsMaskSpec.fixedNoise 1 = 1 := by
  simp [NoiseSpec.fourierMoment, ShiftLimits.MomentsSpec.fourierMoment, ComplexAsMaskSpec.fixedNoise]

private theorem signCoefficient (b : ℤ) :
    NoiseSpec.fourierMoment signNoise b = (3 / 4 : ℂ) + (1 / 4 : ℂ) * (-1 : ℂ) ^ b := by
  change ∫ z : Circle, (z : ℂ) ^ b ∂((3 / 4 : ℝ≥0∞) • Measure.dirac 1 +
    (1 / 4 : ℝ≥0∞) • Measure.dirac (-1)) = _

  rw [integral_add_measure]
  · norm_num [integral_smul_measure, integral_dirac, ENNReal.toReal_div, Complex.real_smul]
  all_goals
    exact (integrable_dirac (by simp)).smul_measure (ENNReal.div_ne_top (by norm_num) (by norm_num))

private theorem signMoment : NoiseSpec.fourierMoment signNoise 1 = 1 / 2 := by
  rw [signCoefficient]
  norm_num

open private compoundPoisson_moment finiteJumpLaw_moment from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JumpRealization

private theorem signPoisson : signNoise =
    compoundPoisson signRate ⟨Measure.dirac (-1 : Circle), inferInstance⟩ := by
  apply (ShiftLimits.circleLaw_eq_iff_fourierMoments _ _).mpr
  intro b
  change NoiseSpec.fourierMoment signNoise b =
    NoiseSpec.fourierMoment (compoundPoisson signRate ⟨Measure.dirac (-1 : Circle), inferInstance⟩) b
  have hc := compoundPoisson_moment signRate ⟨Measure.dirac (-1 : Circle), inferInstance⟩ b
  change NoiseSpec.fourierMoment _ b =
    Complex.exp ((signRate : ℂ) *
      (NoiseSpec.fourierMoment ⟨Measure.dirac (-1 : Circle), inferInstance⟩ b - 1)) at hc
  rw [signCoefficient, hc]
  have hm : NoiseSpec.fourierMoment ⟨Measure.dirac (-1 : Circle), inferInstance⟩ b =
      (-1 : ℂ) ^ b := by
    simp [NoiseSpec.fourierMoment, ShiftLimits.MomentsSpec.fourierMoment]
  rw [hm]
  have hsq : ((-1 : ℂ) ^ b) ^ (2 : ℕ) = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
    norm_num
  rcases sq_eq_one_iff.mp hsq with hb | hb
  · rw [hb]
    norm_num
  · rw [hb]
    have he : (signRate : ℂ) * (-1 - 1) = ((-Real.log 2 : ℝ) : ℂ) := by
      change (((Real.log 2 / 2 : ℝ) : ℂ)) * (-1 - 1) = _
      push_cast
      ring
    rw [he, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num

private theorem pointInNoise : ComplexAsMaskSpec.fixedNoise ∈ NoiseSpec.circleNoise := by
  apply subset_closure
  refine ⟨fun _ => 1, ⟨⟨∅, by simp⟩, ⟨1, one_pos, by simp⟩⟩, ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  have he : NoiseSpec.stepProduct (fun _ : PartSize => (1 : Circle)) = fun _ => 1 := by
    funext a
    simp [NoiseSpec.stepProduct, NoiseSpec.extendMark]
  simp [NoiseSpec.stepNoiseLaw, he, ComplexAsMaskSpec.fixedNoise, ProbabilityMeasure.toMeasure_map, Measure.map_const]

private def zeroAngle : Angle := ⟨0, by constructor <;> linarith [Real.pi_pos]⟩

private def piAngle : Angle := ⟨Real.pi, by constructor <;> linarith [Real.pi_pos]⟩

private def zeroMarks : Kernel PartSize Angle := Kernel.const _ (Measure.dirac zeroAngle)

private instance : IsMarkovKernel zeroMarks := by
  unfold zeroMarks
  infer_instance

local instance : IsFiniteMeasure ((volume : Measure ℝ).comap
    (Subtype.val : PartSize → ℝ)) where
  measure_univ_lt_top := by
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioc).comap_apply,
      Set.image_univ, Subtype.range_coe]
    simp

local instance : SigmaFinite NoiseDataSpec.sizeIntensity :=
  SigmaFinite.withDensity_of_ne_top' fun _ => ENNReal.ofReal_ne_top

private def zeroIntensity : Measure MarkedPart := NoiseDataSpec.sizeIntensity.prod (Measure.dirac zeroAngle)

private theorem zeroIntensity_valid : IsNoiseIntensity zeroIntensity := by
  refine ⟨by simp [zeroIntensity], ?_⟩
  have hf : Measurable (fun u : MarkedPart => ENNReal.ofReal ((u.2 : ℝ)^2)) := by fun_prop
  rw [NoiseDataSpec.angleEnergy, zeroIntensity, Measure.prod_dirac,
    lintegral_map hf (show Measurable (fun x : PartSize => (x, zeroAngle)) from measurable_id.prodMk measurable_const)]
  simp [zeroAngle]

private theorem zeroIntensity_strip (δ : ℝ) :
    zeroIntensity.restrict (NoiseDataSpec.markStrip δ) =
      (NoiseDataSpec.sizeIntensity.restrict (NoiseDataSpec.sizeStrip δ)) ⊗ₘ zeroMarks := by
  rw [zeroMarks, Measure.compProd_const]
  rw [show NoiseDataSpec.markStrip δ = NoiseDataSpec.sizeStrip δ ×ˢ (Set.univ : Set Angle) by
    ext x
    simp [NoiseDataSpec.markStrip]]
  exact (Measure.restrict_prod_eq_prod_univ (NoiseDataSpec.sizeStrip δ)).symm

private theorem zeroIntensity_disintegrates : IsNoiseDisintegration zeroIntensity zeroMarks :=
  fun δ _ => zeroIntensity_strip δ

private theorem zeroIntensity_compensated :
    IsCompensatedPartitionSum zeroIntensity 1 zeroMarks (fun _ => 0) := by
  have hmark (a : ShiftLimits.ListsSpec.LengthSequence) :
      partitionMarkKernel 1 zeroMarks a =
        Measure.dirac (fun _ : ℕ => zeroAngle) := by
    rw [ComplexShiftLimits.partitionMarkKernelApply]
    have hp : NoiseDataSpec.principalAngle (1 : Circle) = zeroAngle := by
      apply Subtype.ext
      simp [NoiseDataSpec.principalAngle, zeroAngle]
    simp [zeroMarks, hp, Measure.infinitePi_dirac]
  have hae : ∀ᵐ a ∂(markedPartitionLaw 1 zeroMarks : Measure MarkedPartition),
      a.2 = fun _ : ℕ => zeroAngle := by
    change ∀ᵐ a ∂((poissonDirichletOne : Measure _) ⊗ₘ partitionMarkKernel 1 zeroMarks), _
    rw [Measure.ae_compProd_iff]
    · exact Eventually.of_forall fun a => by rw [hmark]; simp
    · exact measurableSet_eq_fun measurable_snd measurable_const
  have hcent (δ : ℝ) : NoiseDataSpec.angleCentre (zeroIntensity.restrict (NoiseDataSpec.markStrip δ)) = 0 := by
    rw [zeroIntensity_strip δ, zeroMarks, Measure.compProd_const]
    rw [NoiseDataSpec.angleCentre, Measure.prod_dirac,
      integral_map (show Measurable (fun x : PartSize => (x, zeroAngle)) from
        measurable_id.prodMk measurable_const).aemeasurable
        (show Continuous (fun u : MarkedPart => (u.2 : ℝ)) from
          continuous_subtype_val.comp continuous_snd).aestronglyMeasurable]
    simp [zeroAngle]
  refine ⟨MemLp.zero, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards with δ
  apply Eq.symm
  apply eLpNorm_eq_zero_of_ae_zero
  filter_upwards [hae] with a ha
  simp [NoiseDataSpec.centredAngleSum, NoiseDataSpec.truncatedAngleSum, hcent, ha, zeroAngle]

private def jumpAtom : JumpMeasure :=
  Real.toNNReal ((signRate : ℝ) * Real.pi ^ 2) • JumpLawSpec.angleDirac piAngle

private def compensation : Circle := Circle.exp (-(signRate : ℝ) * Real.pi)

open private jumpExponent_atom from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JumpLaw

private theorem signRepresented : IsRepresentedNoise signNoise := by
  let J := NoiseSpec.rotateLaw compensation signNoise
  refine ⟨zeroIntensity, jumpAtom, compensation⁻¹, zeroMarks, inferInstance, (fun _ => 0),
    J, zeroIntensity_valid, zeroIntensity_disintegrates, zeroIntensity_compensated, ?_, ?_⟩
  · intro b
    have hc := compoundPoisson_moment signRate ⟨Measure.dirac (-1 : Circle), inferInstance⟩ b
    change NoiseSpec.fourierMoment _ b =
    Complex.exp ((signRate : ℂ) *
      (NoiseSpec.fourierMoment ⟨Measure.dirac (-1 : Circle), inferInstance⟩ b - 1)) at hc
    rw [show J = NoiseSpec.rotateLaw compensation signNoise from rfl,
      NoiseSymmetry.fourierMoment_rotateLaw, signPoisson, hc]
    have hm : NoiseSpec.fourierMoment ⟨Measure.dirac (-1 : Circle), inferInstance⟩ b =
        (-1 : ℂ) ^ b := by
      simp [NoiseSpec.fourierMoment, ShiftLimits.MomentsSpec.fourierMoment]
    rw [hm]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hA := jumpExponent_atom (Real.toNNReal ((signRate : ℝ) * Real.pi^2))
      piAngle (Complex.I * (b : ℂ))
    change NoiseDataSpec.jumpExponent jumpAtom (Complex.I * (b : ℂ)) = _ at hA
    rw [hA]
    have hr : 0 ≤ (signRate : ℝ) * Real.pi ^ 2 := mul_nonneg signRate.property (sq_nonneg _)
    simp only [Real.coe_toNNReal _ hr, NoiseDataSpec.jumpIntegrand, piAngle,
      Real.pi_ne_zero, ite_false, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [← Circle.coe_zpow, compensation, ← Circle.exp_zsmul, Circle.coe_exp, ← Complex.exp_add]
    have hpar : (-1 : ℂ) ^ b = Complex.exp (Complex.I * (b : ℂ) * (Real.pi : ℂ)) := by
      have hp : Circle.exp Real.pi = (-1 : Circle) := by
        apply Subtype.ext
        simp [Circle.coe_exp, Complex.exp_pi_mul_I]
      rw [show (-1 : ℂ) = ((-1 : Circle) : ℂ) by simp, ← hp, ← Circle.coe_zpow,
        ← Circle.exp_zsmul, Circle.coe_exp]
      push_cast
      congr 1
      ring
    rw [hpar]
    congr 1
    push_cast
    field_simp
    <;> ring
  · apply ProbabilityMeasure.toMeasure_injective
    change (signNoise : Measure Circle) =
      ((J : Measure Circle).prod (markedPartitionLaw 1 zeroMarks : Measure _)).map
        (fun a : Circle × MarkedPartition => compensation⁻¹ * a.1 * Circle.exp (0 : ℝ))
    simp only [Circle.exp_zero, mul_one]
    rw [show (fun a : Circle × MarkedPartition => compensation⁻¹ * a.1) =
      (fun z : Circle => compensation⁻¹ * z) ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_const_mul compensation⁻¹) measurable_fst, Measure.map_fst_prod]
    simp only [measure_univ, one_smul, J, NoiseSpec.rotateLaw, ShiftLimits.ProcessSpec.rotateLaw,
      ProbabilityMeasure.toMeasure_map, Measure.map_map (measurable_const_mul compensation⁻¹)
        (measurable_const_mul compensation), Function.comp_def, inv_mul_cancel_left, Measure.map_id']

theorem noise : noiseStatement := by
  refine ⟨signPoisson, signRepresented, pointMoment, signMoment, ?_, ?_⟩
  · exact admissible pointInNoise (trivialStabilizer _ (by rw [pointMoment]; norm_num))
  · exact admissible (representedNoiseMemCircleNoise _ signRepresented)
      (trivialStabilizer _ (by rw [signMoment]; norm_num))

private theorem halfDensity : RadialSpec.radialDensity evenMask = 1 / 2 := by
  unfold RadialSpec.radialDensity evenMask
  simpa using ((tprod_singleton (⟨2, Nat.prime_two⟩ : Nat.Primes)
    (fun p : Nat.Primes => 1 - 1 / (p.val : ℝ))).trans
    (show 1 - 1 / (2 : ℝ) = 1 / 2 by norm_num))

private theorem signEntropy : EntropySpec.atomicEntropy signNoise = ENNReal.ofReal (h₂ (1/4)) := by
  unfold EntropySpec.atomicEntropy
  have hn : (-1 : Circle) ≠ 1 := by
    intro h
    have he := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at he
  change ∫⁻ x, EntropySpec.pointInformation signNoise x ∂
    ((3 / 4 : ℝ≥0∞) • Measure.dirac (1 : Circle) + (1 / 4 : ℝ≥0∞) • Measure.dirac (-1)) = _
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac]
  have h1 : (signNoise : Measure Circle) {1} = 3 / 4 := by
    norm_num [signNoise, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply', hn]
  have h2 : (signNoise : Measure Circle) {-1} = 1 / 4 := by
    norm_num [signNoise, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply', hn.symm]
  have hq1 : 0 ≤ -Real.logb 2 (3/4) := by
    exact neg_nonneg.mpr (Real.logb_nonpos (by norm_num) (by norm_num) (by norm_num))
  have hq2 : 0 ≤ -Real.logb 2 (1/4) := by
    exact neg_nonneg.mpr (Real.logb_nonpos (by norm_num) (by norm_num) (by norm_num))
  have e1 : (3/4 : ℝ≥0∞) = ENNReal.ofReal (3/4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have e2 : (1/4 : ℝ≥0∞) = ENNReal.ofReal (1/4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  simp only [EntropySpec.pointInformation, h1, h2, show (3/4 : ℝ≥0∞) ≠ 0 by norm_num,
    show (1/4 : ℝ≥0∞) ≠ 0 by norm_num, if_false, smul_eq_mul]
  rw [e1, e2, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) hq1) (mul_nonneg (by norm_num) hq2)]
  congr 1
  unfold h₂
  rw [show (1 : ℝ) - 1/4 = 3/4 by norm_num]
  ring

theorem entropy : entropyStatement := by
  have hp : PredictionSpec.RootedPrediction evenMask weights 0 character 1 1 ComplexAsMaskSpec.fixedNoise quadratic
      (law ComplexAsMaskSpec.fixedNoise) := prediction (parameters ComplexAsMaskSpec.fixedNoise) noise.2.2.2.2.1
  have hs : PredictionSpec.RootedPrediction evenMask weights 0 character 1 1 signNoise quadratic
      (law signNoise) := prediction (parameters signNoise) noise.2.2.2.2.2
  refine ⟨hp.2.2.mpr ⟨rfl, 1, rfl⟩, ?_⟩
  rw [hs.2.1, halfDensity, signEntropy]
  norm_num only [PNat.val_ofNat, Nat.cast_one, Real.logb_one, ENNReal.ofReal_zero, zero_add]
  rw [← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

private theorem pointJump : ComplexAsMaskSpec.fixedNoise ∈ closure finiteJumpNoise := by
  apply subset_closure
  refine ⟨0, fun _ => 0, fun _ => 0, ?_⟩
  apply (ShiftLimits.circleLaw_eq_iff_fourierMoments _ _).mpr
  intro b
  change NoiseSpec.fourierMoment ComplexAsMaskSpec.fixedNoise b = NoiseSpec.fourierMoment _ b
  have hc := finiteJumpLaw_moment (fun _ : Fin 0 => 0) (fun _ => 0) b
  calc
    NoiseSpec.fourierMoment ComplexAsMaskSpec.fixedNoise b = 1 := by
      simp [NoiseSpec.fourierMoment, ShiftLimits.MomentsSpec.fourierMoment, ComplexAsMaskSpec.fixedNoise]
    _ = _ := by
      have h := hc.symm
      simpa using h

private theorem availableNoise (ρ : ProbabilityMeasure Circle)
    (hρ : ρ ∈ ({ComplexAsMaskSpec.fixedNoise, signNoise} : Set (ProbabilityMeasure Circle))) :
    ρ ∈ closure finiteJumpNoise := by
  rcases hρ with h | h
  · exact h ▸ pointJump
  · have he : ρ = signNoise := h
    apply compoundPoissonApproximation
    exact ⟨signRate, ⟨Measure.dirac (-1 : Circle), inferInstance⟩, he.trans signPoisson⟩

open private probability_map_comp from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open private observation_measurable from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RadialLimit

private theorem restore (ρ : ProbabilityMeasure Circle) (v : ShiftSpec.Phase) (N : ℕ → Positive)
    (hv : ShiftSpec.IsMarkedShiftLimitAlong (fun _ => v.circleExtend) N
      (phaseModelMarkedLaw (phaseParameters ρ))) :
    let g : Positive → ℂ := fun n => if Odd n.val then (v n.val : ℂ) else 0
    ShiftSpec.IsCompletelyMultiplicative g ∧ ShiftSpec.IsOrdinaryShiftLimitAlong g N (law ρ) := by
  let g : Positive → ℂ := fun n => if Odd n.val then (v n.val : ℂ) else 0
  let r : Positive → ℝ := fun n => if Odd n.val then 1 else 0
  have hmul : ShiftSpec.IsCompletelyMultiplicative g := by
    intro m n
    change (if Odd (m.val * n.val) then (v (m.val*n.val) : ℂ) else 0) = g m * g n
    by_cases hm : Odd m.val <;> by_cases hn : Odd n.val <;>
      simp [Nat.odd_mul, g, hm, hn]
    exact congrArg (fun z : Circle => (z : ℂ)) (ShiftLimits.Phase.map_mul v m.property n.property)
  refine ⟨hmul, hv.1, ?_⟩
  have hr : ∀ n, ‖g n‖ = r n := by
    intro n
    by_cases hn : Odd n.val <;> simp [g, r, hn]
  have hrmul : ShiftSpec.IsCompletelyMultiplicative r := by
    intro m n
    rw [← hr, hmul m n, norm_mul, hr, hr]
  have hrdata : RadialLimitSpec.HasRadialData r evenMask weights := by
    intro p
    by_cases hp : p ∈ evenMask
    · have he : p.val = 2 := congrArg Subtype.val (show p = ⟨2, Nat.prime_two⟩ from hp)
      simp [r, hp, he, show ¬ Odd (2 : ℕ) by decide]
    · have he : p.val ≠ 2 := fun h => hp (Subtype.ext h)
      simp [r, hp, weights, p.property.odd_of_ne_two he]
  let A := ℝ × Path Circle
  letI : PolishSpace A := inferInstanceAs (PolishSpace (ℝ × Path Circle))
  let swap : MarkedPhaseSample → A × ProfiniteInt := fun x => (x.2, x.1)
  have hswap : Continuous swap := continuous_snd.prodMk continuous_fst
  let X (j n : ℕ) : A :=
    ((n : ℝ) / (N j : ℕ), ShiftLimits.ProcessSpec.shiftedRow v.circleExtend n)
  have hbase : Tendsto (fun j => (ShiftSpec.uniformPrefix (N j)).map
      (fun n : ℕ => (X j n, (n : ProfiniteInt)))) atTop
      (𝓝 ((phaseModelMarkedLaw (phaseParameters ρ)).map swap)) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hv.2 hswap
    simpa only [ShiftSpec.markedEmpiricalLaw, probability_map_comp _ (measurable_of_countable _)
      hswap.measurable, Function.comp_def, X, swap] using h
  have hrad := RadialLimit.adjoinRadial N X _ r evenMask weights hrmul hrdata radialAdmissible hv.1 hbase
  let out : (A × ProfiniteInt) × Path (ℝ × ℝ) → Path ℂ :=
    fun x h => ((x.2 h).2 : ℂ) * (x.1.1.2 h : ℂ)
  have hout : Continuous out := by
    apply continuous_pi
    intro h
    exact (Complex.continuous_ofReal.comp ((continuous_apply h).comp continuous_snd).snd).mul
      (continuous_subtype_val.comp ((continuous_apply h).comp continuous_fst.fst.snd))
  have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hrad hout
  have hobs : Measurable (fun y : A × ProfiniteInt =>
      (y, RadialLimitSpec.radialObservation evenMask weights y.2)) :=
    measurable_id.prodMk ((observation_measurable evenMask weights).comp measurable_snd)
  simp_rw [probability_map_comp _ (measurable_of_countable _) hout.measurable] at hlim
  rw [probability_map_comp _ hobs hout.measurable,
    probability_map_comp _ hswap.measurable (hout.measurable.comp hobs)] at hlim
  have htarget : ((phaseModelMarkedLaw (phaseParameters ρ)).map
      ((out ∘ (fun y : A × ProfiniteInt => (y, RadialLimitSpec.radialObservation evenMask weights y.2))) ∘ swap)) =
        law ρ := by
    change _ = ((phaseModelMarkedLaw (phaseParameters ρ)).map
      (ComplexModelSpec.complexMarkedWord evenMask weights 0)).map (fun x => x.2.2)
    rw [probability_map_comp _ (measurableComplexMarkedWord evenMask weights 0) measurable_snd.snd]
    congr 1
    funext x h
    simp [Function.comp_def, out, swap, ComplexModelSpec.complexMarkedWord, ComplexModelSpec.complexWord,
      RadialLimitSpec.radialObservation, RadialSpec.radialRadiusPath]
  change Tendsto (fun j => ShiftSpec.empiricalLaw (ShiftSpec.extend g) (N j)) atTop (𝓝 (law ρ))
  rw [htarget] at hlim
  refine hlim.congr' (Eventually.of_forall fun j => ?_)
  change (ShiftSpec.uniformPrefix (N j)).map _ =
    (ShiftSpec.uniformPrefix (N j)).map (ShiftLimits.ProcessSpec.shiftedRow (ShiftSpec.extend g))
  congr 1
  funext n h
  symm
  change ShiftSpec.extend g ((n : ℤ) + h) =
      (((RadialLimitSpec.normalizedObservation r evenMask weights (N j) ((n : ℤ) + h)).2 : ℝ) : ℂ) *
        (v.circleExtend ((n : ℤ) + h) : ℂ)
  unfold RadialLimitSpec.normalizedObservation
  rw [show RadialSpec.radialCentre evenMask weights (N j).val = 0 by simp [RadialSpec.radialCentre, smallWeightZero]]
  unfold ShiftSpec.extend
  split
  · rename_i hm
    by_cases hn : Odd (((n : ℤ) + h).toNat) <;>
      simp [r, g, hn, ShiftLimits.Phase.circleExtend]
  · have hzero : ((n : ℤ) + h).toNat = 0 := by omega
    simp [ShiftLimits.Phase.circleExtend, hzero, ShiftLimits.Phase.zero_apply]

theorem realization : realizationStatement := by
  intro ρ hρ
  have h := finiteJumpRealization ρ (availableNoise ρ hρ) 1 2 1 character 1 admissiblePhaseOne
    0 (fun _ => 1) univ (fun B => ⟨Nat.succPNat B, trivial, Nat.lt_succ_self B⟩)
  obtain ⟨v, N, _, _, hm, hv⟩ := h
  exact ⟨v, N, hm, hv, restore ρ v N hv⟩

private theorem admissibleExample (ρ : ProbabilityMeasure Circle)
    (hρ : ρ ∈ ({ComplexAsMaskSpec.fixedNoise, signNoise} : Set (ProbabilityMeasure Circle))) :
    ComplexModelSpec.IsAdmissibleComplexModel (parameters ρ) := by
  rcases hρ with h | h
  · exact h ▸ noise.2.2.2.2.1
  · exact (show ρ = signNoise from h) ▸ noise.2.2.2.2.2

theorem invariantFactor : QuadraticExampleSpec.invariantFactorStatement := by
  intro ρ hρ
  have h := EvenErasure.invariantFactor 2 weights 0 (phaseParameters ρ) (by decide)
    (admissibleExample ρ hρ) character 1 quadratic ρ rfl (by norm_num [quadratic, TopLawSpec.PhaseModel.degree])
    rfl 1 rfl
  obtain ⟨g, hg, he, hgen⟩ := h
  exact ⟨g, hg, he.symm, hgen⟩

private theorem centreZeroAE (h : ℤ) :
    (fun z => ResidueSpec.centredSeries (0 : Nat.Primes → ℝ) (ResidueSpec.translate h z)) =ᵐ[ResidueSpec.residueHaar] 0 := by
  obtain ⟨_, _, ht⟩ := LocalSeries.centredSeriesL2 0 (by simp [ResidueSpec.SquareSummablePrimeWeights]) h
  have hz := tendsto_nhds_unique
    (by
      have he (N : ℕ) : (fun z => ResidueSpec.centredPrimeSum 0 N (ResidueSpec.translate h z) -
          ResidueSpec.centredSeries 0 (ResidueSpec.translate h z)) =
          -(fun z => ResidueSpec.centredSeries 0 (ResidueSpec.translate h z)) := by
        funext z
        simp [ResidueSpec.centredPrimeSum]
      simp_rw [he, eLpNorm_neg] at ht
      exact ht)
    (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => eLpNorm (fun z => ResidueSpec.centredSeries (0 : Nat.Primes → ℝ)
        (ResidueSpec.translate h z)) 2 ResidueSpec.residueHaar) atTop _)
  exact (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hz.symm

private theorem localOneAE (h : ℤ) :
    (fun z => ResidueSpec.localFactorPath character 1 z h) =ᵐ[ResidueSpec.residueHaar] 1 := by
  have hp : ResidueSpec.principalAngle (1 : ShiftSpec.Phase) = (0 : Nat.Primes → ℝ) := by
    funext p
    simp [ResidueSpec.principalAngle]
  filter_upwards [centreZeroAE h] with z hz
  have hchar (y : ProfiniteInt) : ResidueSpec.localCharacter character y = 1 := by
    unfold ResidueSpec.localCharacter
    dsimp only
    split
    · apply Subtype.ext
      change (1 : DirichletCharacter ℂ 1)
        (ResidueSpec.residue 1 (ResidueSpec.stripConductor character y)) = 1
      rw [Subsingleton.elim (ResidueSpec.residue 1 (ResidueSpec.stripConductor character y)) 1, map_one]
    · rfl
  simp [ResidueSpec.localFactorPath, ResidueSpec.localFactor, hchar, hp, show ResidueSpec.centredSeries 0 (ResidueSpec.translate h z) = 0 from hz]

private theorem radiusAE (h : ℤ) :
    (fun z => RadialSpec.radialRadiusPath evenMask weights z h) =ᵐ[ResidueSpec.residueHaar]
      fun z => RadialSpec.radialMask evenMask (ResidueSpec.translate h z) := by
  have hl : RadialSpec.largeRadialWeight evenMask weights = 0 := by
    funext p
    by_cases hp : p ∈ evenMask <;> simp [RadialSpec.largeRadialWeight, weights, hp]
  filter_upwards [centreZeroAE h] with z hz
  simp [RadialSpec.radialRadiusPath, RadialSpec.radialRadius, RadialSpec.unmaskedRadius, smallWeightZero, RadialSpec.largeRadialSeries,
    hl, show ResidueSpec.centredSeries 0 (ResidueSpec.translate h z) = 0 from hz]

private theorem rootOne (z : Circle) : ShiftLimits.LiftingSpec.rootSection 1 z = z := by
  simpa using ShiftLimits.rootSection_pow 1 z

private theorem rootsOne :
    (ShiftLimits.LiftingSpec.uniformRoots 1 : Measure Circle) = Measure.dirac 1 := by
  unfold ShiftLimits.LiftingSpec.uniformRoots
  have he : ShiftLimits.LiftingSpec.rootOfUnity 1 = fun _ => 1 := by
    funext j
    have h : j.val = 0 := by have := j.isLt; change j.val < 1 at this; omega
    simp [ShiftLimits.LiftingSpec.rootOfUnity, h]
  rw [he, ProbabilityMeasure.toMeasure_map, Measure.map_const, measure_univ, one_smul]

private theorem liftOne (ρ : ProbabilityMeasure Circle) : NoiseSpec.liftLaw 1 ρ = ρ := by
  have h (z : Circle) : NoiseSpec.rootKernel 1 z = Measure.dirac z := by
    rw [ShiftLimits.rootKernel_uniform 1 z z (by simp)]
    simp only [PNat.val_ofNat, Nat.cast_one, inv_one, one_smul]
    change ∑ j : Fin 1, Measure.dirac (z * ShiftLimits.rootOfUnity 1 j) = _
    rw [Fin.sum_univ_one]
    simp [ShiftLimits.rootOfUnity, ShiftLimits.LiftingSpec.rootOfUnity]
  apply ProbabilityMeasure.toMeasure_injective
  change NoiseSpec.rootKernel 1 ∘ₘ (ρ : Measure Circle) = _
  have hk : NoiseSpec.rootKernel 1 = Kernel.id := by
    ext z s hs
    rw [h, Kernel.id_apply]
  rw [hk, Measure.id_comp]

private def signalMean (μ : ProbabilityMeasure ℂ) : ℂ := ∫ y, y ∂(μ : Measure ℂ)

private theorem measurableSignalMean : Measurable signalMean := by
  let K : Kernel (ProbabilityMeasure ℂ) ℂ :=
    ⟨fun μ => (μ : Measure ℂ), measurable_subtype_coe⟩
  exact (stronglyMeasurable_id.integral_kernel (κ := K)).measurable

private theorem measurableRootedPath :
    Measurable (MaskPredictionSpec.rootedPath :
      AbstractMaskSpec.MaskBackground × Path ℂ → Path ((ProfiniteInt × Circle) × ℂ)) := by
  apply Measurable.of_eval
  intro h
  exact (((continuous_id.add continuous_const : Continuous (ResidueSpec.translate h)).measurable.comp
    measurable_fst.fst).prodMk ((measurable_pi_apply h).comp measurable_fst.snd)).prodMk
      ((measurable_pi_apply h).comp measurable_snd)

private theorem recoveredMean (ρ : ProbabilityMeasure Circle)
    (hρ : ρ ∈ ({ComplexAsMaskSpec.fixedNoise, signNoise} : Set (ProbabilityMeasure Circle))) :
    ∃ (signal : Path ℂ → Path ℂ), Measurable signal ∧
      ∀ᵐ x ∂jointLaw ρ, ∀ h : ℤ, signal (x.2.2) h =
        signalMean (PredictionSpec.rootedK evenMask weights 0 character 1 1 ρ
          (MaskPredictionSpec.rootedPath x.2) h) := by
  have hpred : PredictionSpec.RootedPrediction evenMask weights 0 character 1 1 ρ quadratic
      (law ρ) := prediction (parameters ρ) (admissibleExample ρ hρ)
  obtain ⟨⟨μ, hμ, hC⟩, _⟩ := hpred
  let K := PredictionSpec.rootedK evenMask weights 0 character 1 1 ρ
  let X (x : Path ((ProfiniteInt × Circle) × ℂ)) : Path ℂ := fun h => (x h).2
  have hsub : EntropySpec.kernelField μ K ≤
      EntropySpec.completedField μ (MeasurableSpace.comap X inferInstance) :=
    hC.2.2.2.2.1.1.1
  have hcoord (h : ℤ) : Measurable[EntropySpec.kernelField μ K] (fun x => K x h) := by
    let ev (k : Set.univ (α := ℤ) → ProbabilityMeasure ℂ) := k ⟨h, trivial⟩
    have he : Measurable ev := measurable_pi_apply _
    have hc : Measurable[MeasurableSpace.comap
        (fun x (i : Set.univ (α := ℤ)) => K x i) inferInstance]
        (fun x (i : Set.univ (α := ℤ)) => K x i) := Measurable.of_comap_le le_rfl
    exact (he.comp hc).mono le_eventuallyMeasurableSpace le_rfl
  have hex (h : ℤ) : ∃ g : Path ℂ → ℂ, Measurable g ∧
      (fun x => signalMean (K x h)) =ᵐ[(μ : Measure _)] fun x => g (X x) := by
    apply (CountableFactors.factorization (μ : Measure _) X _).mp
    exact (measurableSignalMean.comp (hcoord h)).mono hsub le_rfl
  choose g hg he using hex
  refine ⟨fun x h => g h x, Measurable.of_eval hg, ?_⟩
  have ha (h : ℤ) : ∀ᵐ x ∂jointLaw ρ,
      signalMean (K (MaskPredictionSpec.rootedPath x.2) h) = g h x.2.2 := by
    have hh := he h
    rw [hμ] at hh
    exact ae_of_ae_map (measurableRootedPath.comp measurable_snd).aemeasurable hh
  filter_upwards [ae_all_iff.mpr ha] with x hx h
  exact (hx h).symm

open private sampleKernel from MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AbstractMask
open private sampleKernel_apply from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AbstractMask
open private map_compProd_sample measurable_radialLiftWord measurable_complexWord
  sourceBackground_marginal positionPathLaw sourceObservationAsSample
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexAsMask
open private moving_top measurable_modelCoordinates measurable_modelPath_eval
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TopLaw

private def innovations (ρ : ProbabilityMeasure Circle) :
    ProcessLaw (Circle × Circle) :=
  ShiftLimits.ProcessSpec.iid
    ⟨(ρ : Measure Circle).prod (ShiftLimits.LiftingSpec.uniformRoots 1 : Measure Circle),
      inferInstance⟩

private abbrev Sample := (Circle × AbstractMaskSpec.MaskBackground) × ShiftSpec.Path (Circle × Circle)
private abbrev Joint := Circle × AbstractMaskSpec.MaskBackground × ShiftSpec.Path ℂ

private def readSample : Sample → ShiftSpec.Path ℂ :=
  (fun p : AbstractMaskSpec.MaskBackground × ShiftSpec.Path (Circle × Circle) =>
    ComplexAsMaskSpec.radialLiftWord evenMask weights 0 character 1 1 p.1 p.2) ∘
      (fun x : Sample => (x.1.2, x.2))

set_option backward.isDefEq.respectTransparency true in
private theorem measurableReadSample : Measurable readSample := by
  unfold readSample
  exact (measurable_radialLiftWord evenMask weights 0 character 1 1).comp
    (show Measurable (fun x : Sample => (x.1.2, x.2)) from measurable_fst.snd.prodMk measurable_snd)

private def jointSample : Sample → Joint :=
  (MeasurableEquiv.prodAssoc :
    (Circle × AbstractMaskSpec.MaskBackground) × ShiftSpec.Path ℂ ≃ᵐ Joint) ∘
      (fun x => (x.1, readSample x))

private theorem jointSample_measurable : Measurable jointSample :=
  (MeasurableEquiv.measurable _).comp (measurable_fst.prodMk measurableReadSample)

private theorem jointSample_law (ρ : ProbabilityMeasure Circle) :
    jointLaw ρ = ((ComplexAsMaskSpec.sourceBackground quadratic : Measure (Circle × AbstractMaskSpec.MaskBackground)).prod
      (innovations ρ : Measure (Path (Circle × Circle)))).map jointSample := by
  let f (p : AbstractMaskSpec.MaskBackground × Path (Circle × Circle)) :=
    ComplexAsMaskSpec.radialLiftWord evenMask weights 0 character 1 1 p.1 p.2
  let g (p : (Circle × AbstractMaskSpec.MaskBackground) × Path (Circle × Circle)) :=
    f (p.1.2, p.2)
  have hf : Measurable f := measurable_radialLiftWord evenMask weights 0 character 1 1
  have hg : Measurable g := hf.comp (measurable_fst.snd.prodMk measurable_snd)
  have hk : (ComplexAsMaskSpec.radialLiftKernel evenMask weights 0 character 1 1 ρ).comap Prod.snd measurable_snd =
      sampleKernel (innovations ρ) g := by
    ext p s hs
    change sampleKernel (innovations ρ) f p.2 s = sampleKernel (innovations ρ) g p s
    rw [sampleKernel_apply _ hf, sampleKernel_apply _ hg]
  change (((ComplexAsMaskSpec.sourceBackground quadratic : Measure (Circle × AbstractMaskSpec.MaskBackground)) ⊗ₘ
    (ComplexAsMaskSpec.radialLiftKernel evenMask weights 0 character 1 1 ρ).comap Prod.snd measurable_snd)).map
      (MeasurableEquiv.prodAssoc : (Circle × AbstractMaskSpec.MaskBackground) × Path ℂ ≃ᵐ _) = _
  rw [hk, map_compProd_sample _ _ _ hg,
    Measure.map_map (MeasurableEquiv.measurable _) (measurable_fst.prodMk hg)]
  rfl

private theorem sourceResidue :
    (ComplexAsMaskSpec.sourceBackground quadratic :
      Measure (Circle × AbstractMaskSpec.MaskBackground)).map (Prod.fst ∘ Prod.snd) =
        ResidueSpec.residueHaar := by
  rw [← Measure.map_map measurable_fst measurable_snd, sourceBackground_marginal, Measure.map_fst_prod]
  rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, measure_univ, one_smul]

private theorem jointResidue (ρ : ProbabilityMeasure Circle) :
    (jointLaw ρ).map (fun x => x.2.1.1) = ResidueSpec.residueHaar := by
  rw [jointSample_law, Measure.map_map measurable_snd.fst.fst jointSample_measurable]
  change (((ComplexAsMaskSpec.sourceBackground quadratic : Measure (Circle × AbstractMaskSpec.MaskBackground)).prod (innovations ρ : Measure (Path (Circle × Circle)))).map
    ((Prod.fst ∘ Prod.snd) ∘ Prod.fst)) = _
  rw [← Measure.map_map (measurable_fst.comp measurable_snd) measurable_fst,
    Measure.map_fst_prod, measure_univ, one_smul,
    sourceResidue]

private theorem rootedMean_eq (ρ : ProbabilityMeasure Circle)
    (b : AbstractMaskSpec.MaskBackground × Path ℂ) (h : ℤ) :
    signalMean (PredictionSpec.rootedK evenMask weights 0 character 1 1 ρ
      (MaskPredictionSpec.rootedPath b) h) =
    ComplexModelSpec.complexWord evenMask weights 0 b.1.1 b.1.2 h *
      (ResidueSpec.localFactorPath character 1 b.1.1 h : ℂ) * NoiseSpec.fourierMoment ρ 1 := by
  let D := ResidueSpec.localFactorPath character 1 b.1.1 h
  let P := b.1.2 h
  let r : ℂ := (PredictionSpec.scale evenMask weights 0 b.1.1 h 1)
  have hzero : ResidueSpec.translate 0 b.1.1 = b.1.1 := by
    change b.1.1 + (0 : ℤ) = b.1.1
    simp
  have hs : Measurable (PredictionSpec.scale evenMask weights 0 b.1.1 h) :=
    measurable_const.mul measurable_subtype_coe
  change ∫ y, y ∂((NoiseSpec.liftLaw 1
    (NoiseSpec.rotateLaw (ResidueSpec.localFactorPath character 1 (ResidueSpec.translate 0 b.1.1) h * P) ρ)).map
      (PredictionSpec.scale evenMask weights 0 (ResidueSpec.translate 0 b.1.1) h) : Measure ℂ) = _
  rw [hzero, liftOne, ProbabilityMeasure.toMeasure_map]
  change (∫ y : ℂ, (fun z : ℂ => z) y ∂
    ((NoiseSpec.rotateLaw (D * P) ρ : Measure Circle).map
      (PredictionSpec.scale evenMask weights 0 b.1.1 h))) = _
  have he : (∫ y : ℂ, y ∂
    ((NoiseSpec.rotateLaw (D * P) ρ : Measure Circle).map
      (PredictionSpec.scale evenMask weights 0 b.1.1 h))) =
      ∫ z : Circle, r * (z : ℂ) ∂(NoiseSpec.rotateLaw (D * P) ρ : Measure Circle) :=
    by
      have hh := integral_map (μ := (NoiseSpec.rotateLaw (D * P) ρ : Measure Circle))
        hs.aemeasurable (f := fun z : ℂ => z) continuous_id.aestronglyMeasurable
      simpa only [r, PredictionSpec.scale, Circle.coe_one, mul_one] using hh
  rw [he]
  rw [integral_const_mul]
  have hf := NoiseSymmetry.fourierMoment_rotateLaw ρ (D * P) 1
  simp only [NoiseSpec.fourierMoment, ShiftLimits.MomentsSpec.fourierMoment, zpow_one] at hf
  rw [hf]
  simp only [r, D, P, PredictionSpec.scale, ComplexModelSpec.complexWord,
    ComplexAsMaskSpec.radialAmplitude, RadialSpec.radialRadiusPath, Circle.coe_one,
    Circle.coe_mul, mul_one, NoiseSpec.fourierMoment, ShiftLimits.MomentsSpec.fourierMoment, zpow_one]
  ring

private theorem pointObservation :
    ∀ᵐ x ∂jointLaw ComplexAsMaskSpec.fixedNoise,
      x.2.2 = ComplexModelSpec.complexWord evenMask weights 0 x.2.1.1 x.2.1.2 := by
  have hν : (innovations ComplexAsMaskSpec.fixedNoise : Measure _) =
      Measure.dirac (fun _ : ℤ => ((1 : Circle), (1 : Circle))) := by
    change Measure.infinitePi (fun _ : ℤ =>
      (Measure.dirac (1 : Circle)).prod (ShiftLimits.LiftingSpec.uniformRoots 1 : Measure Circle)) = _
    simp [rootsOne, Measure.dirac_prod_dirac]
  let e (x : Circle × AbstractMaskSpec.MaskBackground) :=
    (x, fun _ : ℤ => ((1 : Circle), (1 : Circle)))
  have hm : Measurable e := measurable_id.prodMk measurable_const
  rw [jointSample_law, hν, Measure.prod_dirac]
  change ∀ᵐ x ∂((ComplexAsMaskSpec.sourceBackground quadratic : Measure
    (Circle × AbstractMaskSpec.MaskBackground)).map e).map jointSample, _
  rw [Measure.map_map jointSample_measurable hm]
  have hl (h : ℤ) : ∀ᵐ b ∂(ComplexAsMaskSpec.sourceBackground quadratic :
      Measure (Circle × AbstractMaskSpec.MaskBackground)),
      ResidueSpec.localFactorPath character 1 b.2.1 h = 1 := by
    have hh : ∀ᵐ z ∂(ComplexAsMaskSpec.sourceBackground quadratic :
        Measure (Circle × AbstractMaskSpec.MaskBackground)).map (Prod.fst ∘ Prod.snd),
        ResidueSpec.localFactorPath character 1 z h = 1 := by
      rw [sourceResidue]
      exact localOneAE h
    exact ae_of_ae_map (measurable_fst.comp measurable_snd).aemeasurable hh
  apply (ae_map_iff (jointSample_measurable.comp hm).aemeasurable
    (measurableSet_eq_fun measurable_snd.snd
      ((measurable_complexWord evenMask weights 0).comp measurable_snd.fst))).mpr
  filter_upwards [ae_all_iff.mpr hl] with b hb
  funext h
  change ComplexAsMaskSpec.radialLiftWord evenMask weights 0 character 1 1 b.2
    (fun _ => (1, 1)) h = ComplexModelSpec.complexWord evenMask weights 0 b.2.1 b.2.2 h
  simp [ComplexAsMaskSpec.radialLiftWord, rootOne, hb h, ComplexModelSpec.complexWord]

private theorem stepTwoTopAE (ρ : ProbabilityMeasure Circle) :
    ∀ᵐ x ∂jointLaw ρ, ∀ h : ℤ, stepTwo x.2.1.2 h = x.1 ^ (4 : ℕ) := by
  have measDiff (h : ℤ) : Measurable (fun p : Path Circle => stepTwo p h) :=
    (((measurable_pi_apply (h + 4)).mul (measurable_pi_apply h)).div
      ((measurable_pi_apply (h + 2)).pow_const _))
  have he (h : ℤ) : MeasurableSet {x : Circle × AbstractMaskSpec.MaskBackground |
    stepTwo x.2.2 h = x.1 ^ (4 : ℕ)} :=
    measurableSet_eq_fun ((measDiff h).comp measurable_snd.snd) (measurable_fst.pow_const _)
  have ha (h : ℤ) : ∀ᵐ x ∂(ComplexAsMaskSpec.sourceBackground quadratic :
      Measure (Circle × AbstractMaskSpec.MaskBackground)), stepTwo x.2.2 h = x.1 ^ (4 : ℕ) := by
    let f (x : (ℝ × (Fin quadratic.angleCount → ℝ)) × ProfiniteInt) :=
      ((quadratic.coordinates x.1.1 x.1.2).1, x.2, quadratic.path x.1.1 x.1.2)
    have hf : Measurable f := ((measurable_modelCoordinates quadratic).comp measurable_fst).fst.prodMk
      (measurable_snd.prodMk ((Measurable.of_eval (measurable_modelPath_eval quadratic)).comp measurable_fst))
    change ∀ᵐ x ∂(((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod quadratic.angleMeasure).prod
      ResidueSpec.residueHaar).map f, _
    apply (ae_map_iff hf.aemeasurable (he h)).mpr
    filter_upwards with p
    have hd : quadratic.degree = 2 := by norm_num [quadratic, TopLawSpec.PhaseModel.degree]
    change stepTwo (PolynomialSpec.polynomialPhasePath 2 1 p.1.1 p.1.2) h =
      TopCoordinatesSpec.leadingDifference quadratic.degree (quadratic.path p.1.1 p.1.2) ^ (4 : ℕ)
    rw [phaseDifference, hd]
    change _ = TopCoordinatesSpec.leadingDifference ((2 : Positive) : ℕ)
      ((TopLawSpec.PhaseModel.moving 2 1).path p.1.1 p.1.2) ^ (4 : ℕ)
    rw [moving_top, ← Circle.exp_nsmul]
    congr 1
    norm_num
    ring
  have hb (h : ℤ) : ∀ᵐ x ∂jointLaw ρ, stepTwo x.2.1.2 h = x.1 ^ (4 : ℕ) := by
    rw [jointSample_law]
    apply (ae_map_iff jointSample_measurable.aemeasurable
      (measurableSet_eq_fun ((measDiff h).comp measurable_snd.fst.snd)
        (measurable_fst.pow_const _))).mpr
    exact (measurePreserving_fst (μ := (ComplexAsMaskSpec.sourceBackground quadratic : Measure (Circle × AbstractMaskSpec.MaskBackground)))
      (ν := (innovations ρ : Measure (Path (Circle × Circle))))).quasiMeasurePreserving.ae (ha h)
  exact ae_all_iff.mpr hb

private theorem evenMask_live (z : ProfiniteInt) :
    z ∈ RadialSpec.radialLiveSet evenMask ↔ ResidueSpec.residue 2 z ≠ 0 := by
  constructor
  · intro h
    exact h ⟨⟨2, Nat.prime_two⟩, rfl⟩
  · intro h p
    have hp : p.val = ⟨2, Nat.prime_two⟩ := p.property
    change ResidueSpec.residue p.val.val z ≠ 0
    rw [hp]
    exact h

private theorem mask_step (z : ProfiniteInt) :
    let h : ℤ := if ResidueSpec.residue 2 z = 0 then 1 else 0
    ∀ j ∈ ({h, h + 2, h + 4} : Set ℤ), RadialSpec.radialMask evenMask (ResidueSpec.translate j z) = 1 := by
  have hr (j : ℤ) : ResidueSpec.residue 2 (ResidueSpec.translate j z) = ResidueSpec.residue 2 z + (j : ZMod 2) := by
    change ResidueSpec.residue 2 (z + (j : ProfiniteInt)) = _
    rw [map_add, map_intCast]
  have hm (j : ℤ) (hj : ResidueSpec.residue 2 z + (j : ZMod 2) ≠ 0) :
      RadialSpec.radialMask evenMask (ResidueSpec.translate j z) = 1 := by
    have hv := (evenMask_live (ResidueSpec.translate j z)).mpr (hr j ▸ hj)
    exact Set.indicator_of_mem hv _
  dsimp only
  intro j hj
  by_cases hz : ResidueSpec.residue 2 z = 0
  · simp only [if_pos hz, Set.mem_insert_iff, Set.mem_singleton_iff] at hj
    rcases hj with rfl | rfl | rfl <;> apply hm <;> simp [hz] <;> decide
  · simp only [if_neg hz, Set.mem_insert_iff, Set.mem_singleton_iff] at hj
    rcases hj with rfl | rfl | rfl <;> apply hm <;>
      simp [show (2 : ZMod 2) = 0 by decide, show (4 : ZMod 2) = 0 by decide, hz]

theorem invariant : invariantStatement := by
  classical
  intro ρ hρ
  obtain ⟨mean, hmean, he⟩ := recoveredMean ρ hρ
  obtain ⟨g, hg, htop, hgen⟩ := invariantFactor ρ hρ
  let c := NoiseSpec.fourierMoment ρ 1
  let signal (x : Path ℂ) (h : ℤ) := mean x h / c
  have hc : c ≠ 0 := by
    rcases hρ with hh | hh
    · change ρ = ComplexAsMaskSpec.fixedNoise at hh
      simp [c, hh, pointMoment]
    · change ρ = signNoise at hh
      norm_num [c, hh, signMoment]
  have hl (h : ℤ) : ∀ᵐ x ∂jointLaw ρ, ResidueSpec.localFactorPath character 1 x.2.1.1 h = 1 :=
    ae_of_ae_map measurable_snd.fst.fst.aemeasurable (jointResidue ρ ▸ localOneAE h)
  have hsignal : ∀ᵐ x ∂jointLaw ρ, signal x.2.2 =
      ComplexModelSpec.complexWord evenMask weights 0 x.2.1.1 x.2.1.2 := by
    filter_upwards [he, ae_all_iff.mpr hl] with x hx hx'
    funext h
    simp [signal, hx h, rootedMean_eq, hx' h, c, hc]
  refine ⟨signal, g, Measurable.of_eval fun h =>
    ((measurable_pi_apply h).comp hmean).div_const _, hg, hsignal, ?_, ?_, hgen⟩
  · rintro rfl
    filter_upwards [hsignal, pointObservation] with x ha hb
    exact ha.trans hb.symm
  have hr (h : ℤ) : ∀ᵐ x ∂jointLaw ρ,
      RadialSpec.radialRadiusPath evenMask weights x.2.1.1 h =
        RadialSpec.radialMask evenMask (ResidueSpec.translate h x.2.1.1) :=
    by
      have hp : ∀ᵐ z ∂(jointLaw ρ).map (fun x => x.2.1.1),
          RadialSpec.radialRadiusPath evenMask weights z h =
            RadialSpec.radialMask evenMask (ResidueSpec.translate h z) := by
        rw [jointResidue ρ]
        exact radiusAE h
      exact ae_of_ae_map measurable_snd.fst.fst.aemeasurable hp
  filter_upwards [hsignal, ae_all_iff.mpr hr, htop, stepTwoTopAE ρ] with x hs hrx ht hstep
  have hword (j : ℤ) : signal x.2.2 j =
      (RadialSpec.radialMask evenMask (ResidueSpec.translate j x.2.1.1) : ℂ) * (x.2.1.2 j : ℂ) := by
    rw [hs, ComplexModelSpec.complexWord, Real.exp_zero, one_mul, hrx]
  have hz : signal x.2.2 0 = 0 ↔ ResidueSpec.residue 2 x.2.1.1 = 0 := by
    rw [hword, mul_eq_zero, or_iff_left (Circle.coe_ne_zero _)]
    have h0 : ResidueSpec.translate 0 x.2.1.1 = x.2.1.1 := by
      change x.2.1.1 + (0 : ℤ) = x.2.1.1
      simp
    rw [h0, Complex.ofReal_eq_zero]
    by_cases H : ResidueSpec.residue 2 x.2.1.1 = 0
    · simp [H, RadialSpec.radialMask, evenMask_live]
    · simp [H, RadialSpec.radialMask, evenMask_live]
  simp only [hz]
  let h : ℤ := if ResidueSpec.residue 2 x.2.1.1 = 0 then 1 else 0
  have hm := mask_step x.2.1.1
  have hW (j : ℤ) (hj : j ∈ ({h, h+2, h+4} : Set ℤ)) :
      signal x.2.2 j = (x.2.1.2 j : ℂ) := by
    rw [hword, hm j hj]
    simp
  refine ⟨?_, ht⟩
  change (g x.2.2 : ℂ) = stepTwo (signal x.2.2) h
  rw [ht, ← hstep h]
  simp [stepTwo, hW h (by simp), hW (h+2) (by simp), hW (h+4) (by simp), Circle.coe_div]

open private angleExp_preserving measurable_modelPath_eval from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TopLaw
open private joinInnovations from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexAsMask

private local instance : TopLawSpec.haar.IsHaarMeasure := by
  change OrdinaryV89.AffineRecords.circleLaw.IsHaarMeasure
  unfold OrdinaryV89.AffineRecords.circleLaw
  infer_instance

private theorem map_product_sections {A B X : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace X] (μ : Measure A) (ν : Measure B)
    [IsProbabilityMeasure μ] [SFinite ν] (f : A × B → X) (hf : Measurable f)
    (ξ : Measure X) (h : ∀ᵐ a ∂μ, ν.map (fun b => f (a, b)) = ξ) :
    (μ.prod ν).map f = ξ := by
  ext s hs
  rw [Measure.map_apply hf hs, Measure.prod_apply (hf hs)]
  have hts : (fun a => ν (Prod.mk a ⁻¹' (f ⁻¹' s))) =ᵐ[μ] fun _ => ξ s := by
    filter_upwards [h] with a ha
    rw [← ha, Measure.map_apply (show Measurable (fun b => f (a, b)) from
      hf.comp measurable_prodMk_left) hs]
    rfl
  rw [lintegral_congr_ae hts, lintegral_const, measure_univ, mul_one]

private theorem angleHaar (u : ℝ) (h : ℤ) :
    quadratic.angleMeasure.map (fun θ => quadratic.path u θ h) = TopLawSpec.haar := by
  let e := MeasurableEquiv.piFinTwo (fun _ => ℝ)
  have hm : MeasurePreserving e quadratic.angleMeasure
      ((PolynomialSpec.uniformAngle : Measure ℝ).prod (PolynomialSpec.uniformAngle : Measure ℝ)) :=
    measurePreserving_piFinTwo _
  let f (p : ℝ × ℝ) := Circle.exp (p.1 +
    (p.2 * (h : ℝ) + PolynomialSpec.leadingPhaseCoefficient 2 1 u * (h : ℝ)^2))
  have hf : Measurable f := Circle.exp.continuous.measurable.comp (by fun_prop)
  have hformula : (fun θ => quadratic.path u θ h) = f ∘ e := by
    funext θ
    change Circle.exp ((∑ i : Fin 2, θ i * (h : ℝ) ^ (i : ℕ)) + _) = _
    simp [Fin.sum_univ_two, f, e, MeasurableEquiv.piFinTwo_apply, add_assoc]
  rw [hformula, ← Measure.map_map hf e.measurable, hm.map_eq]
  rw [← Measure.prod_swap, Measure.map_map hf measurable_swap]
  apply map_product_sections _ _ _ (hf.comp measurable_swap)
  apply Eventually.of_forall
  intro b
  let t := Circle.exp (b * (h : ℝ) + PolynomialSpec.leadingPhaseCoefficient 2 1 u * (h : ℝ)^2)
  change (PolynomialSpec.uniformAngle : Measure ℝ).map
    (fun a => Circle.exp (a + (b * (h : ℝ) +
      PolynomialSpec.leadingPhaseCoefficient 2 1 u * (h : ℝ)^2))) = TopLawSpec.haar
  have hsplit (a : ℝ) : Circle.exp (a +
      (b * (h : ℝ) + PolynomialSpec.leadingPhaseCoefficient 2 1 u * (h : ℝ)^2)) = Circle.exp a * t :=
    Circle.exp_add _ _
  simp only [hsplit]
  change (PolynomialSpec.uniformAngle : Measure ℝ).map ((fun x => x * t) ∘ Circle.exp) = _
  rw [← Measure.map_map (measurable_mul_const t) Circle.exp.continuous.measurable,
    angleExp_preserving.map_eq, map_mul_right_eq_self]

private theorem pathHaar (h : ℤ) :
    ((positionPathLaw quadratic : Measure (ℝ × Path Circle)).map Prod.snd).map (fun x => x h) =
      TopLawSpec.haar := by
  rw [Measure.map_map (measurable_pi_apply h) measurable_snd]
  change (((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod quadratic.angleMeasure).map
    (fun x => (x.1, quadratic.path x.1 x.2))).map (fun x : ℝ × Path Circle => x.2 h) = _
  have hm : Measurable (fun x : ℝ × (Fin quadratic.angleCount → ℝ) =>
      (x.1, quadratic.path x.1 x.2)) :=
    measurable_fst.prodMk (Measurable.of_eval (measurable_modelPath_eval quadratic))
  rw [Measure.map_map (show Measurable (fun x : ℝ × Path Circle => x.2 h) from
    (measurable_pi_apply h).comp measurable_snd) hm]
  haveI : IsProbabilityMeasure quadratic.angleMeasure :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  exact map_product_sections _ _ _ (measurable_modelPath_eval quadratic h) _
    (Eventually.of_forall (fun u => angleHaar u h))

private theorem maskProb (h : ℤ) :
    ResidueSpec.residueHaar {z | ResidueSpec.translate h z ∈ RadialSpec.radialLiveSet evenMask} = 1 / 2 ∧
    ResidueSpec.residueHaar {z | ResidueSpec.translate h z ∉ RadialSpec.radialLiveSet evenMask} = 1 / 2 := by
  have hm := (ResidueHaar.translationInvariant (ResidueSpec.diagonal h)).map_eq
  rw [show (fun z : ProfiniteInt => ResidueSpec.diagonal h + z) = ResidueSpec.translate h by
    funext z; exact add_comm _ _] at hm
  have hmeas : Measurable (ResidueSpec.translate h) := (continuous_id.add continuous_const).measurable
  have hset : MeasurableSet {z : ProfiniteInt | ResidueSpec.residue 2 z = 0} :=
    (OrdinaryV89.ProfiniteInt.continuous_residue 2).measurable (measurableSet_singleton 0)
  have hbase := (ResidueHaar.haarCharacterization.2.2 ResidueSpec.residueHaar).mp rfl 2 (0 : ZMod 2)
  have hhalf : ResidueSpec.residueHaar {z : ProfiniteInt | ResidueSpec.residue 2 z = 0} = 1 / 2 := by
    simpa [one_div] using hbase
  have hnot : ResidueSpec.residueHaar {z : ProfiniteInt | ResidueSpec.residue 2 z ≠ 0} = 1 / 2 := by
    rw [show {z : ProfiniteInt | ResidueSpec.residue 2 z ≠ 0} = {z | ResidueSpec.residue 2 z = 0}ᶜ from rfl,
      measure_compl hset (measure_ne_top _ _), hhalf, measure_univ]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_sub_of_le (by norm_num) (by norm_num)]
    norm_num [ENNReal.toReal_div]
  simp_rw [evenMask_live, not_ne_iff]
  change ResidueSpec.residueHaar (ResidueSpec.translate h ⁻¹' {z | ResidueSpec.residue 2 z ≠ 0}) = _ ∧
    ResidueSpec.residueHaar (ResidueSpec.translate h ⁻¹' {z | ResidueSpec.residue 2 z = 0}) = _
  have hset' : MeasurableSet {z : ProfiniteInt | ResidueSpec.residue 2 z ≠ 0} := hset.compl
  rw [← Measure.map_apply hmeas hset', ← Measure.map_apply hmeas hset, hm]
  exact ⟨hnot, hhalf⟩

private def maskedSite (h : ℤ) (p : ProfiniteInt × Circle) : ℂ :=
  (RadialSpec.radialRadiusPath evenMask weights p.1 h : ℂ) *
    ((ResidueSpec.localFactorPath character 1 p.1 h * p.2 : Circle) : ℂ)

private theorem measurableMaskedSite (h : ℤ) : Measurable (maskedSite h) := by
  unfold maskedSite
  have hr : Measurable (fun p : ProfiniteInt × Circle => RadialSpec.radialRadiusPath evenMask weights p.1 h) :=
    (measurable_pi_apply h).comp ((measurableRadialRadiusPath evenMask weights).comp measurable_fst)
  have hl : Measurable (fun p : ProfiniteInt × Circle => ResidueSpec.localFactorPath character 1 p.1 h) :=
    (measurable_pi_apply h).comp ((measurableLocalFactorPath character 1).comp measurable_fst)
  exact (Complex.continuous_ofReal.measurable.comp hr).mul
    (measurable_subtype_coe.comp (hl.mul measurable_snd))

private theorem mixedPhaseHaar (ρ : ProbabilityMeasure Circle) :
    (TopLawSpec.haar.prod (ρ : Measure Circle)).map
      (fun p : Circle × Circle => p.1 * p.2) = TopLawSpec.haar := by
  let f (x : Circle × Circle) := x.1 * x.2
  have hf : Measurable f := measurable_fst.mul measurable_snd
  change _ = _
  rw [show (fun p : Circle × Circle => p.1 * p.2) = f from rfl,
    ← Measure.prod_swap, Measure.map_map hf measurable_swap]
  exact map_product_sections _ _ _ (hf.comp measurable_swap) _
    (Eventually.of_forall fun b => map_mul_right_eq_self TopLawSpec.haar b)

open private measurable_joinInnovations from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexAsMask

set_option maxHeartbeats 1200000 in
private theorem observedSite (ρ : ProbabilityMeasure Circle) (h : ℤ) :
    (law ρ : Measure (Path ℂ)).map (fun x => x h) =
      (ResidueSpec.residueHaar.prod TopLawSpec.haar).map (maskedSite h) := by
  let C := Path Circle
  let W := (((ProfiniteInt × C) × C) × C)
  let P : Measure C := (positionPathLaw quadratic : Measure (ℝ × Path Circle)).map Prod.snd
  let G : Measure C := ShiftLimits.ProcessSpec.iid ρ
  let E : Measure C := ShiftLimits.ProcessSpec.iid (ShiftLimits.LiftingSpec.uniformRoots 1)
  let Z := ResidueSpec.residueHaar
  let read (p : AbstractMaskSpec.MaskBackground × ShiftSpec.Path (Circle × Circle)) :=
    ComplexAsMaskSpec.radialLiftWord evenMask weights 0 character 1 1 p.1 p.2
  let inputs (x : W) : AbstractMaskSpec.MaskBackground × ShiftSpec.Path (Circle × Circle) :=
    (x.1.1, joinInnovations (x.1.2, x.2))
  let F := read ∘ inputs
  have hpair : Measurable (fun x : W => (x.1.2, x.2)) := measurable_fst.snd.prodMk measurable_snd
  have hinputs : Measurable inputs :=
    (show Measurable (fun x : W => x.1.1) from measurable_fst.fst).prodMk
      (measurable_joinInnovations.comp hpair)
  have hread : Measurable read := measurable_radialLiftWord evenMask weights 0 character 1 1
  have hF : Measurable F := hread.comp hinputs
  have he : (law ρ : Measure (Path ℂ)) = (jointLaw ρ).map (fun x => x.2.2) :=
    ((complexMaskObservation evenMask weights 0 character 1 1).2 2 1 ρ).symm
  rw [he]
  change ((ComplexAsMaskSpec.radialLiftJoint evenMask weights 0 character 1 1 ρ quadratic).map
    (fun x => x.2.2)).map (fun x => x h) = _
  rw [sourceObservationAsSample]
  change ((((Z.prod P).prod G).prod E).map F).map (fun x => x h) = _
  rw [Measure.map_map (measurable_pi_apply h) hF]
  let T : W → ((ProfiniteInt × Circle) × Circle) × Circle :=
    Prod.map (Prod.map (Prod.map id (fun x : C => x h)) (fun x : C => x h)) (fun x : C => x h)
  have eval : Measurable (fun x : C => x h) := measurable_pi_apply h
  have hT : Measurable T :=
    ((measurable_id.prodMap eval).prodMap eval).prodMap eval
  let U := ((ProfiniteInt × Circle) × Circle) × Circle
  let q (x : U) := maskedSite h (x.1.1.1, x.1.1.2 * x.1.2 * x.2)
  have hq : Measurable q := (measurableMaskedSite h).comp
    (measurable_fst.fst.fst.prodMk ((measurable_fst.fst.snd.mul measurable_fst.snd).mul measurable_snd))
  have hcomp : (fun x : Path ℂ => x h) ∘ F = q ∘ T := by
    funext x
    simp [F, q, T, read, inputs, maskedSite, Function.comp_def, ComplexAsMaskSpec.radialLiftWord, rootOne,
      ComplexModelSpec.complexWord, joinInnovations, mul_assoc]
  rw [hcomp, ← Measure.map_map hq hT]
  have ht : (((Z.prod P).prod G).prod E).map T =
      (((Z.prod TopLawSpec.haar).prod (ρ : Measure Circle)).prod (Measure.dirac 1)) := by
    unfold T
    rw [← Measure.map_prod_map _ _ ((measurable_id.prodMap eval).prodMap eval) eval,
      ← Measure.map_prod_map _ _ (measurable_id.prodMap eval) eval,
      ← Measure.map_prod_map _ _ measurable_id eval, Measure.map_id, pathHaar]
    change (((Z.prod TopLawSpec.haar).prod (Measure.infinitePi
      (fun _ : ℤ => (ρ : Measure Circle)) |>.map (fun x => x h))).prod
      (Measure.infinitePi (fun _ : ℤ => (ShiftLimits.LiftingSpec.uniformRoots 1 : Measure Circle)) |>.map
        (fun x => x h))) = _
    rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval, rootsOne]
  rw [ht, Measure.prod_dirac]
  let e (x : (ProfiniteInt × Circle) × Circle) := (x, (1 : Circle))
  have he' : Measurable e := measurable_id.prodMk measurable_const
  change ((((Z.prod TopLawSpec.haar).prod (ρ : Measure Circle)).map e).map q) = _
  rw [Measure.map_map hq he']
  let mul (x : Circle × Circle) := x.1 * x.2
  have hm : Measurable mul := measurable_fst.mul measurable_snd
  let a : (ProfiniteInt × Circle) × Circle ≃ᵐ ProfiniteInt × Circle × Circle :=
    MeasurableEquiv.prodAssoc
  have heq : q ∘ e = (maskedSite h ∘ (Prod.map id mul)) ∘ a := by
    funext x
    simp [q, e, mul, a, MeasurableEquiv.prodAssoc, Function.comp_def]
  rw [heq, ← Measure.map_map ((measurableMaskedSite h).comp (measurable_id.prodMap hm)) a.measurable]
  change (((Z.prod TopLawSpec.haar).prod (ρ : Measure Circle)).map (a : _ → _)).map
      (maskedSite h ∘ Prod.map id mul) = _
  rw [show a = MeasurableEquiv.prodAssoc from rfl, Measure.prodAssoc_prod,
    ← Measure.map_map (measurableMaskedSite h) (measurable_id.prodMap hm),
    ← Measure.map_prod_map _ _ measurable_id hm, Measure.map_id, mixedPhaseHaar]

theorem marginal : marginalStatement := by
  classical
  intro ρ _ h
  rw [observedSite]
  let o := maskedSite h
  have ho : Measurable o := measurableMaskedSite h
  change (ResidueSpec.residueHaar.prod TopLawSpec.haar).map o = _
  ext s hs
  rw [Measure.map_apply ho hs, Measure.prod_apply (ho hs),
    Measure.add_apply _ _ s, Measure.smul_apply, Measure.smul_apply]
  let live := {z | ResidueSpec.translate h z ∈ RadialSpec.radialLiveSet evenMask}
  have hm : MeasurableSet live := (continuous_id.add continuous_const :
    Continuous (ResidueSpec.translate h)).measurable (measurableRadialLiveSet _)
  have hlin : (fun z => TopLawSpec.haar (Prod.mk z ⁻¹' (o ⁻¹' s))) =ᵐ[ResidueSpec.residueHaar]
      fun z => if z ∈ live then (TopLawSpec.haar.map (fun q : Circle => (q : ℂ))) s else
        Measure.dirac (0 : ℂ) s := by
    filter_upwards [radiusAE h] with z hz
    change TopLawSpec.haar ((fun b : Circle => o (z, b)) ⁻¹' s) = _
    rw [← Measure.map_apply (show Measurable (fun b => o (z, b)) from
      ho.comp measurable_prodMk_left) hs]
    by_cases hl : z ∈ live
    · rw [if_pos hl]
      have hv : ResidueSpec.translate h z ∈ RadialSpec.radialLiveSet evenMask := hl
      have heq : (fun b : Circle => o (z, b)) = (fun b : Circle => (b : ℂ)) ∘
          (fun b : Circle => ResidueSpec.localFactorPath character 1 z h * b) := by
        funext b
        simp [o, maskedSite, hz, RadialSpec.radialMask, hv]
      have hc : Measurable (fun b : Circle => (b : ℂ)) := measurable_subtype_coe
      have hm' : Measurable (fun b : Circle => ResidueSpec.localFactorPath character 1 z h * b) :=
        measurable_const_mul _
      rw [heq, ← Measure.map_map hc hm', map_mul_left_eq_self]
    · rw [if_neg hl]
      have hv : ResidueSpec.translate h z ∉ RadialSpec.radialLiveSet evenMask := hl
      have heq : (fun b : Circle => o (z, b)) = fun _ => 0 := by
        funext b
        simp [o, maskedSite, hz, RadialSpec.radialMask, hv]
      simp [heq, Measure.map_const]
  rw [lintegral_congr_ae hlin]
  change (∫⁻ z, live.piecewise (fun _ => (TopLawSpec.haar.map (fun q : Circle => (q : ℂ))) s)
    (fun _ => Measure.dirac (0 : ℂ) s) z ∂ResidueSpec.residueHaar) = _
  rw [lintegral_piecewise hm.nullMeasurableSet, setLIntegral_const, setLIntegral_const]
  change _ * ResidueSpec.residueHaar {z | ResidueSpec.translate h z ∈ RadialSpec.radialLiveSet evenMask} +
    _ * ResidueSpec.residueHaar {z | ResidueSpec.translate h z ∉ RadialSpec.radialLiveSet evenMask} = _
  rw [(maskProb h).1, (maskProb h).2]
  rw [smul_eq_mul, smul_eq_mul, mul_comm (_ : ℝ≥0∞) (1/2), mul_comm (_ : ℝ≥0∞) (1/2), add_comm]

end
end ComplexShiftLimits.QuadraticExample
