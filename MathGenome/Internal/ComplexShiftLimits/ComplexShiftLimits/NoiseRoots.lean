import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.NoiseRoots
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.NoiseRepresentation
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.NoiseSymmetry
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PartitionLaw
import Mathlib.MeasureTheory.Group.Integral
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ComplexShiftLimits.NoiseRoots

noncomputable section

open NoiseSpec NoiseDataSpec
open ShiftLimits.ProcessSpec (circleHaar)
open ShiftLimits.ListsSpec (LengthSequence)

open private tendsto_fourierMoment tendsto_of_fourierMoments fourierMoment_map
  jumpExponent_atom jumpExponent_add from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JumpLaw
open private rotated_moment from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkedLimit
open private boundedStepRepresentation from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.NoiseRepresentation
open private sizeBand sizeBand_mass measurable_sizeBand from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.StepApproximation

private theorem haarMoment (a : ℤ) :
    NoiseSpec.fourierMoment circleHaar a = if a = 0 then 1 else 0 := by
  split_ifs with ha
  · simp [ha, ShiftLimits.fourierMoment_zero]
  · let z := Circle.exp (Real.pi / (a : ℝ))
    let : (circleHaar : Measure Circle).IsMulLeftInvariant := by
      change OrdinaryV89.AffineRecords.circleLaw.IsMulLeftInvariant
      unfold OrdinaryV89.AffineRecords.circleLaw
      infer_instance
    have hz : (z : ℂ) ^ a = -1 := by
      rw [← Circle.coe_zpow, ← Circle.exp_intCast_mul]
      have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
      rw [mul_div_cancel₀ _ ha']
      simp
    have h := integral_mul_left_eq_self (μ := (circleHaar : Measure Circle))
      (fun w : Circle => (w : ℂ) ^ a) z
    simp only [Circle.coe_mul, mul_zpow, integral_const_mul, hz] at h
    unfold NoiseSpec.fourierMoment ShiftLimits.MomentsSpec.fourierMoment
    linear_combination -h / 2

private def powerLaw (m : ℕ+) (ρ : ProbabilityMeasure Circle) : ProbabilityMeasure Circle :=
  ρ.map (fun z => z ^ (m : ℤ))

private theorem powerMoment (m : ℕ+) (ρ : ProbabilityMeasure Circle) (b : ℤ) :
    NoiseSpec.fourierMoment (powerLaw m ρ) b = NoiseSpec.fourierMoment ρ ((m : ℤ) * b) := by
  unfold powerLaw
  rw [fourierMoment_map ρ (f := fun z => z ^ (m : ℤ)) (continuous_id.zpow (m : ℤ)).measurable]
  change (∫ z : Circle, (↑(z ^ (m : ℤ)) : ℂ) ^ b ∂(ρ : Measure Circle)) =
    ∫ z : Circle, (z : ℂ) ^ ((m : ℤ) * b) ∂(ρ : Measure Circle)
  simp only [Circle.coe_zpow, zpow_mul]

private theorem liftContinuous (m : ℕ+) : Continuous (NoiseSpec.liftLaw m) := by
  refine continuous_iff_continuousAt.mpr fun ρ => tendsto_of_fourierMoments fun b => ?_
  have h (η : ProbabilityMeasure Circle) := NoiseSymmetry.fourierMoment_liftLaw m η b
  simp only [h]
  split_ifs
  · exact tendsto_fourierMoment tendsto_id _
  · exact tendsto_const_nhds

private theorem stepRepresented {K : PartSize → Circle} (hK : IsIntervalStepMark K) :
    IsRepresentedNoise (NoiseSpec.stepNoiseLaw K) := by
  obtain ⟨δ, hδ, hnear⟩ := hK.2
  let ε := min δ 1
  have hε : 0 < ε := lt_min hδ zero_lt_one
  have hε₁ : ε ≤ 1 := min_le_right _ _
  have hdom : NoiseDataSpec.stepEnergy K ≤ ENNReal.ofReal (Real.pi ^ 2) * NoiseDataSpec.sizeIntensity (sizeBand ε 1) := by
    rw [ComplexShiftLimits.stepEnergyIntegral hK, ← setLIntegral_const, ← lintegral_indicator (measurable_sizeBand ε 1)]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ sizeBand ε 1
    · rw [indicator_of_mem hx]
      apply ENNReal.ofReal_le_ofReal
      have h := (principalAngle (K x)).property
      have hp : 0 ≤ Real.pi + (principalAngle (K x) : ℝ) := by linarith [h.1]
      nlinarith [mul_nonneg (sub_nonneg.mpr h.2) hp]
    · rw [indicator_of_notMem hx]
      have hle : (x : ℝ) ≤ ε := le_of_not_gt fun h => hx ⟨h, x.property.2⟩
      simp [hnear x (hle.trans (min_le_left _ _)), principalAngle, Complex.arg_one]
  have hf : NoiseDataSpec.stepEnergy K < ∞ := hdom.trans_lt (by
    rw [sizeBand_mass hε hε₁ le_rfl]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  refine boundedStepRepresentation (fun _ => K) _ (fun _ => hK) (NoiseDataSpec.stepEnergy K).toNNReal
    (fun _ => ?_) tendsto_const_nhds
  rw [ENNReal.coe_toNNReal hf.ne]

private theorem stepRoot (m : ℕ+) {K : PartSize → Circle} (hK : IsIntervalStepMark K) :
    ∃ R : PartSize → Circle, IsIntervalStepMark R ∧
      powerLaw m (NoiseSpec.stepNoiseLaw R) = NoiseSpec.stepNoiseLaw K := by
  let R := ShiftLimits.LiftingSpec.rootSection m ∘ K
  have h₁ : ShiftLimits.LiftingSpec.rootSection m 1 = 1 := by
    simp [ShiftLimits.LiftingSpec.rootSection]
  obtain ⟨⟨cuts, hc⟩, δ, hδ, hnear⟩ := hK
  have hR : IsIntervalStepMark R :=
    ⟨⟨cuts, fun x y h => congrArg (ShiftLimits.LiftingSpec.rootSection m) (hc x y h)⟩,
      ⟨δ, hδ, fun x hx => by simp [R, hnear x hx, h₁]⟩⟩
  refine ⟨R, hR, ProbabilityMeasure.toMeasure_injective ?_⟩
  change ((NoiseSpec.poissonDirichletOne : Measure LengthSequence).map (NoiseSpec.stepProduct R)).map
    (fun z => z ^ (m : ℤ)) = (NoiseSpec.poissonDirichletOne : Measure LengthSequence).map (NoiseSpec.stepProduct K)
  have hp : Measurable (fun z : Circle => z ^ (m : ℤ)) := (continuous_id.zpow _).measurable
  rw [Measure.map_map hp (ComplexShiftLimits.measurableStepProduct hR)]
  congr 1
  funext a
  let f : Circle →* Circle := zpowGroupHom (m : ℤ)
  change f (NoiseSpec.stepProduct R a) = NoiseSpec.stepProduct K a
  unfold NoiseSpec.stepProduct
  rw [map_finprod f (ComplexShiftLimits.finiteStepSupport hR a)]
  congr 1
  funext i
  unfold NoiseSpec.extendMark
  split
  · change (ShiftLimits.LiftingSpec.rootSection m (K _) ^ (m : ℤ)) = _
    rw [show (m : ℤ) = ((m : ℕ) : ℤ) by rfl, zpow_natCast]
    exact ShiftLimits.rootSection_pow m _
  · exact map_one f

private theorem powRootAngle (m : ℕ+) :
    IsPrimitiveRoot (Circle.exp (2 * Real.pi / (m : ℕ)) : ℂ) (m : ℕ) := by
  rw [Circle.coe_exp]
  push_cast
  rw [div_mul_eq_mul_div]
  exact Complex.isPrimitiveRoot_exp _ m.pos.ne'

/-- Add the centered Poisson factor in the jump measure and undo its centering
by rotating. The partition component is shared with the original representation. -/
private theorem addPoisson (ρ : ProbabilityMeasure Circle) (hρ : IsRepresentedNoise ρ)
    (u : Angle) (hu : (u : ℝ) ≠ 0) (n : ℕ) :
    ∃ σ ∈ NoiseSpec.circleNoise, ∀ b : ℤ,
      NoiseSpec.fourierMoment σ b = NoiseSpec.fourierMoment ρ b *
        Complex.exp ((n : ℂ) * ((Circle.exp (u : ℝ) : ℂ) ^ b - 1)) := by
  obtain ⟨μ, B, γ, κ, hκ, Q, J, hμ, hd, hQ, hJ, rfl⟩ := hρ
  let := hκ
  let mass : ℝ≥0 := ⟨(n : ℝ) * (u : ℝ)^2, by positivity⟩
  let C : JumpMeasure := mass • JumpLawSpec.angleDirac u
  obtain ⟨S, hS, _⟩ := ComplexShiftLimits.jumpLawExistsUnique (B + C)
  let v := Circle.exp ((n : ℝ) * (u : ℝ))
  let σ := NoiseSpec.rotateLaw v (NoiseDataSpec.rotatedNoiseLaw γ S κ Q)
  refine ⟨σ, ComplexShiftLimits.rotateLawMemCircleNoise v _
    (ComplexShiftLimits.noiseRepresentationMemCircleNoise _
      ⟨μ, B + C, γ, κ, hκ, Q, S, hμ, hd, hQ, hS, rfl⟩), ?_⟩
  intro b
  have hqm := hQ.1.aestronglyMeasurable
  change NoiseSpec.fourierMoment (NoiseSpec.rotateLaw v _) b = _
  rw [NoiseSymmetry.fourierMoment_rotateLaw, rotated_moment γ S hqm, rotated_moment γ J hqm,
    hS b, hJ b]
  have hadd := jumpExponent_add B C (Complex.I * (b : ℂ))
  simp only [ComplexShiftLimits.jumpExponent] at hadd
  rw [hadd, Complex.exp_add]
  have hc : NoiseDataSpec.jumpExponent C (Complex.I * (b : ℂ)) =
      (n : ℂ) * (((Circle.exp (u : ℝ) : ℂ) ^ b - 1) - Complex.I * (b : ℂ) * (u : ℝ)) := by
    have hatom := jumpExponent_atom mass u (Complex.I * (b : ℂ))
    simp only [ComplexShiftLimits.jumpExponent, ComplexShiftLimits.jumpIntegrand] at hatom
    rw [show C = mass • JumpLawSpec.angleDirac u from rfl, hatom]
    unfold NoiseDataSpec.jumpIntegrand
    rw [ite_eq_right hu, Complex.real_smul]
    have huc : ((u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
    have hh : Complex.exp (Complex.I * (b : ℂ) * (u : ℝ)) =
        (Circle.exp (u : ℝ) : ℂ) ^ b := by
      rw [Circle.coe_exp, ← Complex.exp_int_mul]
      congr 1
      ring
    rw [hh]
    change (((n : ℝ) * (u : ℝ)^2 : ℝ) : ℂ) * _ = _
    push_cast
    field_simp
  have hv : (v : ℂ) ^ b = Complex.exp ((n : ℂ) * (Complex.I * (b : ℂ) * (u : ℝ))) := by
    dsimp only [v]
    rw [Circle.coe_exp, ← Complex.exp_int_mul]
    push_cast
    congr 1
    ring
  rw [hc, hv]
  rw [show (n : ℂ) * (((Circle.exp (u : ℝ) : ℂ) ^ b - 1) - Complex.I * (b : ℂ) * (u : ℝ)) =
    (n : ℂ) * ((Circle.exp (u : ℝ) : ℂ) ^ b - 1) -
      (n : ℂ) * (Complex.I * (b : ℂ) * (u : ℝ)) by ring, Complex.exp_sub]
  have he := Complex.exp_ne_zero ((n : ℂ) * (Complex.I * (b : ℂ) * (u : ℝ)))
  field_simp

private theorem liftStepMem (m : ℕ+) {K : PartSize → Circle} (hK : IsIntervalStepMark K) :
    NoiseSpec.liftLaw m (NoiseSpec.stepNoiseLaw K) ∈ NoiseSpec.circleNoise := by
  obtain ⟨R, hR, hr⟩ := stepRoot m hK
  by_cases hm : (m : ℕ) = 1
  · have he : NoiseSpec.liftLaw m (NoiseSpec.stepNoiseLaw K) = NoiseSpec.stepNoiseLaw K := by
      apply (ShiftLimits.circleLaw_eq_iff_fourierMoments _ _).mpr
      intro b
      change NoiseSpec.fourierMoment (NoiseSpec.liftLaw m (NoiseSpec.stepNoiseLaw K)) b = _
      rw [NoiseSymmetry.fourierMoment_liftLaw]
      simp [show (m : ℤ) = 1 by exact_mod_cast hm]
    rw [he]
    exact subset_closure ⟨K, hK, rfl⟩
  have hm₂ : 2 ≤ (m : ℕ) := by have := m.pos; omega
  let u : Angle := ⟨2 * Real.pi / (m : ℕ), by
    have hmpos : (0 : ℝ) < (m : ℕ) := by exact_mod_cast m.pos
    have hm₂' : (2 : ℝ) ≤ (m : ℕ) := by exact_mod_cast hm₂
    constructor
    · linarith [div_pos (by positivity : 0 < 2 * Real.pi) hmpos, Real.pi_pos]
    · exact (div_le_iff₀ hmpos).mpr (by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hm₂')])⟩
  have hu : (u : ℝ) ≠ 0 := (div_pos (by positivity)
    (by exact_mod_cast m.pos : (0 : ℝ) < (m : ℕ))).ne'
  choose σ hσ hmom using fun n => addPoisson _ (stepRepresented hR) u hu n
  apply isClosed_closure.mem_of_tendsto (b := atTop) (f := σ) ?_ (Eventually.of_forall hσ)
  apply tendsto_of_fourierMoments
  intro b
  simp only [hmom, NoiseSymmetry.fourierMoment_liftLaw m (NoiseSpec.stepNoiseLaw K) b]
  have hζ := powRootAngle m
  by_cases hb : (m : ℤ) ∣ b
  · rw [ite_eq_left hb, ← hr, powerMoment, mul_comm (m : ℤ), Int.ediv_mul_cancel hb]
    have hpow : (Circle.exp (u : ℝ) : ℂ) ^ b = 1 := (hζ.zpow_eq_one_iff_dvd b).mpr hb
    simp only [hpow, sub_self, mul_zero, Complex.exp_zero, mul_one]
    exact tendsto_const_nhds
  · rw [ite_eq_right hb]
    let z := (Circle.exp (u : ℝ) : ℂ) ^ b
    have hz : z ≠ 1 := fun h => hb ((hζ.zpow_eq_one_iff_dvd b).mp h)
    have hnorm : ‖z‖ = 1 := by simp [z, ← Circle.coe_zpow]
    have hre : z.re < 1 := by
      have hle := (Complex.re_le_norm z).trans_eq hnorm
      refine lt_of_le_of_ne hle fun he => hz ?_
      have hi := Complex.sq_norm_sub_sq_re z
      rw [hnorm, he, sub_self] at hi
      exact Complex.ext (by simpa using he) (by simpa using hi.symm)
    have hsmall : ‖Complex.exp (z - 1)‖ < 1 := by
      rw [Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp, Complex.sub_re, Complex.one_re]
      exact sub_neg.mpr hre
    have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hsmall
    simp only [← Complex.exp_nat_mul] at ht
    simpa only [z, mul_zero] using ht.const_mul (NoiseSpec.fourierMoment (NoiseSpec.stepNoiseLaw R) b)

/-- The noise class is closed under taking a uniform positive-order root lift. -/
theorem liftMem (m : ℕ+) {ρ : ProbabilityMeasure Circle} (hρ : ρ ∈ NoiseSpec.circleNoise) :
    NoiseSpec.liftLaw m ρ ∈ NoiseSpec.circleNoise := by
  apply closure_minimal (t := NoiseSpec.liftLaw m ⁻¹' NoiseSpec.circleNoise) _ (isClosed_closure.preimage (liftContinuous m)) hρ
  rintro _ ⟨K, hK, rfl⟩
  exact liftStepMem m hK

private theorem haarMem : circleHaar ∈ NoiseSpec.circleNoise := by
  let ρ := NoiseSpec.stepNoiseLaw (fun _ => (1 : Circle))
  have hρ : ρ ∈ NoiseSpec.circleNoise := subset_closure
    ⟨_, ⟨⟨∅, fun _ _ _ => rfl⟩, 1, zero_lt_one, fun _ _ => rfl⟩, rfl⟩
  let m (n : ℕ) : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  apply isClosed_closure.mem_of_tendsto (b := atTop) (f := fun n => NoiseSpec.liftLaw (m n) ρ) ?_
    (Eventually.of_forall fun n => liftMem (m n) hρ)
  apply tendsto_of_fourierMoments
  intro b
  have hl (n : ℕ) := NoiseSymmetry.fourierMoment_liftLaw (m n) ρ b
  simp only [hl, haarMoment]
  by_cases hb : b = 0
  · simp [hb, ShiftLimits.fourierMoment_zero]
  · rw [ite_eq_right hb]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop b.natAbs] with n hn
    rw [ite_eq_right]
    intro h
    have hd : n + 1 ∣ b.natAbs := by
      simpa only [show (m n : ℤ) = ((n + 1 : ℕ) : ℤ) from rfl, Int.natAbs_natCast]
        using Int.natAbs_dvd_natAbs.mpr h
    have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hd
    omega

theorem classification : NoiseRootsSpec.classificationStatement := by
  intro ρ
  constructor
  · intro hρ
    by_cases hh : ρ = circleHaar
    · exact Or.inl hh
    right
    let H := NoiseSymmetry.fourierSupportGroup ρ
    have hgen : AddSubgroup.zmultiples (1 : ℤ) = ⊤ := by ext; simp
    obtain ⟨d, hd⟩ := AddSubgroup.exists_zmultiples_eq_of_zmultiples_eq_top hgen H
    rw [zsmul_eq_mul, mul_one] at hd
    have he : AddSubgroup.zmultiples (d.natAbs : ℤ) = H := (Int.zmultiples_natAbs d).trans hd
    have hm : d.natAbs ≠ 0 := by
      intro hz
      apply hh
      apply (ShiftLimits.circleLaw_eq_iff_fourierMoments _ _).mpr
      intro b
      change NoiseSpec.fourierMoment ρ b = NoiseSpec.fourierMoment circleHaar b
      rw [haarMoment]
      split_ifs with hb
      · simp [hb, ShiftLimits.fourierMoment_zero]
      · by_contra h
        have hm : b ∈ H := AddSubgroup.subset_closure h
        rw [← he, Int.mem_zmultiples_iff, hz, Int.natCast_zero, zero_dvd_iff] at hm
        exact hb hm
    let m : ℕ+ := ⟨d.natAbs, Nat.pos_of_ne_zero hm⟩
    have hdvd {b : ℤ} (hb : NoiseSpec.fourierMoment ρ b ≠ 0) : (m : ℤ) ∣ b :=
      Int.mem_zmultiples_iff.mp (he.symm ▸ (AddSubgroup.subset_closure hb : b ∈ H))
    let ν := powerLaw m ρ
    have hν : ν ∈ NoiseSpec.circleNoise := ComplexShiftLimits.zpowLawMemCircleNoise (m : ℤ) ρ hρ
    have ht : NoiseSpec.stabilizer ν = {1} := by
      rw [NoiseSymmetry.stabilizer_trivial_iff]
      let H' := NoiseSymmetry.fourierSupportGroup ν
      have hle : H ≤ H'.map (AddMonoidHom.mulLeft (m : ℤ)) := by
        apply (AddSubgroup.closure_le _).mpr
        intro b hb
        obtain ⟨a, rfl⟩ := hdvd hb
        refine ⟨a, AddSubgroup.subset_closure ?_, rfl⟩
        change NoiseSpec.fourierMoment (powerLaw m ρ) a ≠ 0
        rwa [powerMoment]
      have hmem : (m : ℤ) ∈ H := by rw [← he, Int.mem_zmultiples_iff]; exact dvd_rfl
      obtain ⟨a, ha, ha'⟩ := hle hmem
      have ha₁ : a = 1 := mul_left_cancel₀ (by exact_mod_cast m.pos.ne' : (m : ℤ) ≠ 0)
        (ha'.trans (mul_one _).symm)
      have h1 : (1 : ℤ) ∈ H' := ha₁ ▸ ha
      apply top_unique
      rw [← hgen]
      exact AddSubgroup.zmultiples_le.mpr h1
    refine ⟨m, ν, ComplexShiftLimits.circleNoiseRepresentation ν hν ht, ht, ?_⟩
    apply (ShiftLimits.circleLaw_eq_iff_fourierMoments _ _).mpr
    intro b
    change NoiseSpec.fourierMoment ρ b = NoiseSpec.fourierMoment (NoiseSpec.liftLaw m ν) b
    rw [NoiseSymmetry.fourierMoment_liftLaw]
    split_ifs with hb
    · rw [powerMoment, mul_comm (m : ℤ), Int.ediv_mul_cancel hb]
    · exact not_ne_iff.mp (fun h => hb (hdvd h))
  · rintro (rfl | ⟨m, ν, hν, _, rfl⟩)
    · exact haarMem
    · exact liftMem m (ComplexShiftLimits.noiseRepresentationMemCircleNoise ν hν)

end

end ComplexShiftLimits.NoiseRoots
