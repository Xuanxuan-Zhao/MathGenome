import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Noise
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace ComplexShiftLimits.NoiseDataSpec

noncomputable section

abbrev Angle := Set.Icc (-Real.pi) Real.pi
abbrev MarkedPart := NoiseSpec.PartSize × Angle
abbrev MarkedPartition := ShiftLimits.ListsSpec.LengthSequence × (ℕ → Angle)
abbrev JumpMeasure := FiniteMeasure Angle

def principalAngle (z : Circle) : Angle :=
  ⟨Complex.arg (z : ℂ), ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩⟩

/-- The measure dx/x on the positive size interval. -/
def sizeIntensity : Measure NoiseSpec.PartSize :=
  ((volume : Measure ℝ).comap Subtype.val).withDensity
    (fun x => ENNReal.ofReal ((x : ℝ)⁻¹))

def angleEnergy (μ : Measure MarkedPart) : ℝ≥0∞ :=
  ∫⁻ u, ENNReal.ofReal ((u.2 : ℝ) ^ 2) ∂μ

def IsNoiseIntensity (μ : Measure MarkedPart) : Prop :=
  μ.map Prod.fst = sizeIntensity ∧ angleEnergy μ < ∞

def sizeStrip (δ : ℝ) : Set NoiseSpec.PartSize := {x | δ < (x : ℝ)}

def markStrip (δ : ℝ) : Set MarkedPart := Prod.fst ⁻¹' sizeStrip δ

/-- A single probability kernel giving the conditional angle law on every positive strip. -/
def IsNoiseDisintegration (μ : Measure MarkedPart)
    (κ : Kernel NoiseSpec.PartSize Angle) [IsMarkovKernel κ] : Prop :=
  ∀ δ > 0, μ.restrict (markStrip δ) = (sizeIntensity.restrict (sizeStrip δ)) ⊗ₘ κ

private theorem measurable_infinitePi_kernel {X A : Type*} [MeasurableSpace X]
    [MeasurableSpace A] (κ : ℕ → Kernel X A) [∀ i, IsMarkovKernel (κ i)] :
    Measurable (fun x => Measure.infinitePi (fun i => κ i x)) := by
  apply Measure.measurable_of_measurable_coe
  refine MeasurableSpace.induction_on_inter
    (C := fun t _ => Measurable (fun x => Measure.infinitePi (fun i => κ i x) t))
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet) (by simp))
    (by simp) ?_ ?_ ?_
  · rintro _ ⟨I, t, ht, rfl⟩
    have hm i : MeasurableSet (t i) := ht i (mem_univ i)
    simp_rw [Measure.infinitePi_pi _ (fun i _ => hm i)]
    exact I.measurable_fun_prod fun i _ => (κ i).measurable_coe (hm i)
  · intro t ht h
    simpa [measure_compl ht (measure_ne_top _ _)] using Measurable.const_sub h 1
  · intro f hd hm h
    simpa [measure_iUnion hd hm] using Measurable.tsum h

private def partAngleKernel (s : ℝ) (κ : Kernel NoiseSpec.PartSize Angle) (i : ℕ) :
    Kernel ShiftLimits.ListsSpec.LengthSequence Angle :=
  let positivePart : Set ShiftLimits.ListsSpec.LengthSequence :=
    {a | s * a i ∈ Set.Ioc (0 : ℝ) 1}
  have hval : Measurable (fun a : ShiftLimits.ListsSpec.LengthSequence => s * a i) :=
    measurable_const.mul (lp.lipschitzWith_one_eval 1 i).continuous.measurable
  have hset : MeasurableSet positivePart := hval measurableSet_Ioc
  Kernel.piecewise hset
    (κ.comap
      (fun a => if ha : a ∈ positivePart then ⟨s * a i, ha⟩ else ⟨1, zero_lt_one, le_rfl⟩)
      (((hval.comp measurable_subtype_coe).codRestrict (fun a : positivePart => a.property)).dite measurable_const hset))
    (Kernel.const _ (Measure.dirac (principalAngle 1)))

private instance (s : ℝ) (κ : Kernel NoiseSpec.PartSize Angle) [IsMarkovKernel κ] (i : ℕ) :
    IsMarkovKernel (partAngleKernel s κ i) := by
  constructor
  intro a
  simp only [partAngleKernel, Kernel.piecewise_apply, Kernel.comap_apply, Kernel.const_apply]
  split_ifs <;> infer_instance

/-- The joint mark kernel at the sizes s T_i. Zero entries receive angle zero. -/
def partitionMarkKernel (s : ℝ) (κ : Kernel NoiseSpec.PartSize Angle) [IsMarkovKernel κ] :
    Kernel ShiftLimits.ListsSpec.LengthSequence (ℕ → Angle) where
  toFun a := Measure.infinitePi (fun i => partAngleKernel s κ i a)
  measurable' := measurable_infinitePi_kernel (partAngleKernel s κ)

instance (s : ℝ) (κ : Kernel NoiseSpec.PartSize Angle) [IsMarkovKernel κ] :
    IsMarkovKernel (partitionMarkKernel s κ) :=
  ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))⟩

/-- Draw the ranked partition first, and then draw the independent angles given its sizes. -/
def markedPartitionLaw (s : ℝ) (κ : Kernel NoiseSpec.PartSize Angle) [IsMarkovKernel κ] :
    ProbabilityMeasure MarkedPartition :=
  ⟨(NoiseSpec.poissonDirichletOne : Measure _) ⊗ₘ partitionMarkKernel s κ, inferInstance⟩

def angleCentre (μ : Measure MarkedPart) : ℝ :=
  ∫ u, (u.2 : ℝ) ∂μ

def truncatedAngleSum (s δ : ℝ) (a : MarkedPartition) : ℝ :=
  ∑ᶠ i : ℕ, if δ < s * a.1 i then (a.2 i : ℝ) else 0

def centredAngleSum (μ : Measure MarkedPart) (s δ : ℝ) (a : MarkedPartition) : ℝ :=
  truncatedAngleSum s δ a - angleCentre (μ.restrict (markStrip δ))

/-- Q is the mean-square limit of the centered truncations as δ decreases to zero. -/
def IsCompensatedPartitionSum (μ : Measure MarkedPart) (s : ℝ)
    (κ : Kernel NoiseSpec.PartSize Angle) [IsMarkovKernel κ] (Q : MarkedPartition → ℝ) : Prop :=
  let ν := (markedPartitionLaw s κ : Measure MarkedPartition)
  MemLp Q 2 ν ∧
    Tendsto (fun δ => eLpNorm (fun a => centredAngleSum μ s δ a - Q a) 2 ν)
      (𝓝[>] (0 : ℝ)) (𝓝 0)

def jumpIntegrand (z : ℂ) (θ : Angle) : ℂ :=
  if (θ : ℝ) = 0 then z ^ 2 / 2
  else (Complex.exp (z * (θ : ℝ)) - 1 - z * (θ : ℝ)) / ((θ : ℝ) : ℂ) ^ 2

def jumpExponent (B : JumpMeasure) (z : ℂ) : ℂ :=
  ∫ θ, jumpIntegrand z θ ∂(B : Measure Angle)

def IsJumpLaw (B : JumpMeasure) (J : ProbabilityMeasure Circle) : Prop :=
  ∀ b : ℤ, NoiseSpec.fourierMoment J b = Complex.exp (jumpExponent B (Complex.I * (b : ℂ)))

/-- The jump and partition samples are independent and the rotation is deterministic. -/
def rotatedNoiseLaw (γ : Circle) (J : ProbabilityMeasure Circle)
    (κ : Kernel NoiseSpec.PartSize Angle) [IsMarkovKernel κ] (Q : MarkedPartition → ℝ) :
    ProbabilityMeasure Circle :=
  let ν := (markedPartitionLaw 1 κ : Measure MarkedPartition)
  let joint : ProbabilityMeasure (Circle × MarkedPartition) :=
    ⟨(J : Measure Circle).prod ν, inferInstance⟩
  joint.map (fun a => γ * a.1 * Circle.exp (Q a.2))

def IsRepresentedNoise (ρ : ProbabilityMeasure Circle) : Prop :=
  ∃ (μ : Measure MarkedPart) (B : JumpMeasure) (γ : Circle)
    (κ : Kernel NoiseSpec.PartSize Angle) (_ : IsMarkovKernel κ)
    (Q : MarkedPartition → ℝ) (J : ProbabilityMeasure Circle),
    IsNoiseIntensity μ ∧ IsNoiseDisintegration μ κ ∧ IsCompensatedPartitionSum μ 1 κ Q ∧
    IsJumpLaw B J ∧ ρ = rotatedNoiseLaw γ J κ Q

def primePartSize (N p : ℕ) : ℝ := Real.log p / Real.log N

private def primeSize (N p : ℕ) (hp : p.Prime) (hpN : p ≤ N) : NoiseSpec.PartSize := by
  have hN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hp.one_lt.trans_le hpN)
  refine ⟨primePartSize N p, div_pos hp.log_pos hN, (div_le_one hN).mpr ?_⟩
  exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hpN)

/-- Each prime up to N supplies exactly one weighted atom. -/
def primeMarkMeasure (N : ShiftSpec.Positive) (g : ShiftSpec.Phase) : Measure MarkedPart :=
  let primes := (Finset.range ((N : ℕ) + 1)).filter Nat.Prime
  ∑ p ∈ primes.attach,
    ((p.val : ℝ≥0∞)⁻¹) •
      Measure.dirac
        (primeSize (N : ℕ) p (Finset.mem_filter.mp p.property).2
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp p.property).1)),
          principalAngle (g p))

def stepMarkMeasure (K : NoiseSpec.PartSize → Circle) : Measure MarkedPart :=
  sizeIntensity.map (fun x => (x, principalAngle (K x)))

def stepEnergy (K : NoiseSpec.PartSize → Circle) : ℝ≥0∞ :=
  angleEnergy (stepMarkMeasure K)

def noiseRotation (μ : Measure MarkedPart) : Circle :=
  Circle.exp (angleCentre μ)

/-- Each prime divisor is counted once, irrespective of its multiplicity. -/
def distinctPrimeAngleSum (g : ShiftSpec.Phase) (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors, (principalAngle (g p) : ℝ)

/-- Each occurrence of a positive part contributes its mark. -/
def stepAngleSum (K : NoiseSpec.PartSize → Circle)
    (a : ShiftLimits.ListsSpec.LengthSequence) : ℝ :=
  ∑ᶠ i : ℕ, (principalAngle (NoiseSpec.extendMark K (a i)) : ℝ)

def primeAngleLaw (N : ShiftSpec.Positive) (g : ShiftSpec.Phase) : ProbabilityMeasure ℝ :=
  (ShiftSpec.uniformPrefix N).map (distinctPrimeAngleSum g)

def stepAngleLaw (K : NoiseSpec.PartSize → Circle) : ProbabilityMeasure ℝ :=
  NoiseSpec.poissonDirichletOne.map (stepAngleSum K)

def partitionMarkKernelApplyStatement : Prop :=
  ∀ (s : ℝ) (κ : Kernel NoiseSpec.PartSize Angle) [IsMarkovKernel κ]
    (a : ShiftLimits.ListsSpec.LengthSequence),
    partitionMarkKernel s κ a =
      Measure.infinitePi (fun i : ℕ =>
        if h : s * a i ∈ Set.Ioc (0 : ℝ) 1 then κ ⟨s * a i, h⟩
        else Measure.dirac (principalAngle 1))

def stepEnergyIntegralStatement : Prop :=
  ∀ {K : NoiseSpec.PartSize → Circle}, NoiseSpec.IsIntervalStepMark K →
    stepEnergy K = ∫⁻ x, ENNReal.ofReal ((principalAngle (K x) : ℝ) ^ 2) ∂sizeIntensity

abbrev AngleType := type_of% @Angle
abbrev MarkedPartType := type_of% @MarkedPart
abbrev MarkedPartitionType := type_of% @MarkedPartition
abbrev JumpMeasureType := type_of% @JumpMeasure
abbrev principalAngleType := type_of% @principalAngle
abbrev sizeIntensityType := type_of% @sizeIntensity
abbrev angleEnergyType := type_of% @angleEnergy
abbrev IsNoiseIntensityType := type_of% @IsNoiseIntensity
abbrev sizeStripType := type_of% @sizeStrip
abbrev markStripType := type_of% @markStrip
abbrev IsNoiseDisintegrationType := type_of% @IsNoiseDisintegration
abbrev partitionMarkKernelType := type_of% @partitionMarkKernel
abbrev markedPartitionLawType := type_of% @markedPartitionLaw
abbrev angleCentreType := type_of% @angleCentre
abbrev truncatedAngleSumType := type_of% @truncatedAngleSum
abbrev centredAngleSumType := type_of% @centredAngleSum
abbrev IsCompensatedPartitionSumType := type_of% @IsCompensatedPartitionSum
abbrev jumpIntegrandType := type_of% @jumpIntegrand
abbrev jumpExponentType := type_of% @jumpExponent
abbrev IsJumpLawType := type_of% @IsJumpLaw
abbrev rotatedNoiseLawType := type_of% @rotatedNoiseLaw
abbrev IsRepresentedNoiseType := type_of% @IsRepresentedNoise
abbrev primePartSizeType := type_of% @primePartSize
abbrev primeMarkMeasureType := type_of% @primeMarkMeasure
abbrev stepMarkMeasureType := type_of% @stepMarkMeasure
abbrev stepEnergyType := type_of% @stepEnergy
abbrev noiseRotationType := type_of% @noiseRotation
abbrev distinctPrimeAngleSumType := type_of% @distinctPrimeAngleSum
abbrev stepAngleSumType := type_of% @stepAngleSum
abbrev primeAngleLawType := type_of% @primeAngleLaw
abbrev stepAngleLawType := type_of% @stepAngleLaw

end

end ComplexShiftLimits.NoiseDataSpec
