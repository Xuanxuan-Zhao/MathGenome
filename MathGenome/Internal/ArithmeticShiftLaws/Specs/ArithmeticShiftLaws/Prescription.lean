import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.FibreLaw
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ArithmeticExtraction
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ApproxB
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ScaleCriterion
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.KernelFields
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ResidualMeans

open Filter MeasureTheory
open scoped Topology

set_option synthInstance.maxSize 1024

namespace ArithmeticShiftLaws.PrescriptionSpec

open CoreSpec ShiftLawSpec FibreLawSpec ArithmeticExtractionSpec PhaseCorrectionsSpec
open APhaseEstimatesSpec CharacterDataSpec
open ComplexShiftLimits.NoiseSpec (Torus)
open ComplexShiftLimits.LatticeSpec (ExponentVector)
open ComplexShiftLimits.PowerCorrectionSpec (residueCorrection)
open ResidueSpecs (profiniteIntValue translateValue)
open Module (Basis)

noncomputable section

/-- Retain the common residue and position marks when restricting the phase vector. -/
def restrictPhases {ι : Type} {s : ℕ} (e : Fin s → ι)
    (x : profiniteIntValue × ℝ × Path (ι → Circle)) :
    profiniteIntValue × ℝ × Path (Torus s) :=
  (x.1, x.2.1, fun h i => x.2.2 h (e i))

def HasFibrePrescription {s : ℕ} (N : ℕ → ℕ+) (f : ℕ → Fin s → CompletePhase)
    (μ : MarkedLaw (Torus s)) : Prop :=
  ∃ (m : ℕ) (L : Submodule ℤ (ExponentVector s)) (b : Basis (Fin m) ℤ L)
    (d : Fin m → CharacterComparison) (c : Fin m → Circle)
    (β : BackgroundSpec.Law (Fin m)) (ν : ProbabilityMeasure (Torus m)),
    HasBasisData b N f d c β ν ∧ HasFrequencyData N d β ∧
      (prescribedLaw b d c β ν).map (fun p => (p.2.1, p.2.2.1, p.1)) = μ

/-- The finite prescription covers both marked limits and their ordinary path
laws, preserving the residue and position marks in the prescribed joining. -/
def finitePrescriptionStatement : Prop :=
  PhaseInverseEstimate → PhaseResidualFactorization →
  ∀ {s : ℕ} (N : ℕ → ℕ+) (f : ℕ → Fin s → CompletePhase) (d : Torus s),
    (∀ μ : MarkedLaw (Torus s), IsMarkedShiftLimit d (fun j n i => f j i n) N μ →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ HasFibrePrescription (N ∘ σ) (f ∘ σ) μ) ∧
    (∀ η : ProcessLaw (Torus s), IsOrdinaryShiftLimit d (fun j n i => f j i n) N η →
      ∃ (μ : MarkedLaw (Torus s)) (σ : ℕ → ℕ),
        μ.map (fun x => x.2.2) = η ∧ StrictMono σ ∧
        HasFibrePrescription (N ∘ σ) (f ∘ σ) μ)

/-- All finite lists are prescribed on tails of one further extraction. The
marginal of the same limiting law identifies the prescription for each list. -/
def HasCommonPrescriptions {ι : Type} (N : ℕ → ℕ+) (f : ℕ → ι → CompletePhase)
    (μ : MarkedLaw (ι → Circle)) : Prop :=
  ∀ (s : ℕ → ℕ) (e : ∀ k, Fin (s k) → ι),
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ k, HasFibrePrescription (fun j => N (σ (j + k)))
        (fun j i => f (σ (j + k)) (e k i)) (μ.map (restrictPhases (e k)))

/-- Complete phases, with the same restriction on the common sampling law. -/
def commonFibreStatement : Prop :=
  PhaseInverseEstimate → PhaseResidualFactorization →
  ∀ {ι : Type} [Countable ι] (N : ℕ → ℕ+) (f : ℕ → ι → CompletePhase)
    (μ : MarkedLaw (ι → Circle)),
    IsPrefixLimitAlong N
      (fun j => markedEmpiricalLaw (fun _ => 1) (fun n i => f j i n) (N j)) μ →
    HasCommonPrescriptions N f μ

/-- The marked law on the whole phase vector is determined by the laws of
all finite restrictions with the same marks. -/
def phaseLawDeterminationStatement : Prop :=
  ∀ {ι : Type} (μ ν : MarkedLaw (ι → Circle)),
    (∀ (s : ℕ) (e : Fin s → ι), μ.map (restrictPhases e) = ν.map (restrictPhases e)) → μ = ν

/-- The law determined by the fibre data on a common subsequence is independent
of the bases used when the same rows and marks are retained. -/
def fibreUniquenessStatement : Prop :=
  PhaseInverseEstimate → PhaseResidualFactorization →
  ∀ {s : ℕ} (N : ℕ → ℕ+) (f : ℕ → Fin s → CompletePhase) (μ η : MarkedLaw (Torus s)),
    HasFibrePrescription N f μ → HasFibrePrescription N f η → μ = η

abbrev CorrectedJoining (ι : Type) := ((ℝ × Path (ι → Circle)) × profiniteIntValue) × PhaseReadings ι

/-- A marked limit of multiplicative phases is the sitewise residue correction
of the complete phases retained in the same joining. -/
def HasCorrectedPrescription {ι : Type} [Countable ι] (N : ℕ → ℕ+)
    (v : ℕ → ι → Phase) (ν : MarkedLaw (ι → Circle)) : Prop :=
    ∃ (θ : ℕ → ℕ) (V : ι → Nat.Primes → ℕ → Circle)
      (f : ℕ → ι → CompletePhase) (μ : ProbabilityMeasure (CorrectedJoining ι)),
      StrictMono θ ∧ Tendsto (fun j => (N (θ j) : ℕ)) atTop atTop ∧
      (∀ j i n, f j i n = completePart (v (θ j) i) n) ∧
      (∀ i p a, Tendsto (fun j => v (θ j) i (p.val ^ a)) atTop (𝓝 (V i p a))) ∧
      Tendsto (fun j => (uniformPrefix (N (θ j)) (N (θ j)).pos).map (fun n =>
        ((((n : ℝ) / (N (θ j) : ℕ), fun h i =>
          signedExtension 1 (v (θ j) i) ((n : ℤ) + h)), (n : profiniteIntValue)),
          phaseReadings (v (θ j)) n))) atTop (𝓝 μ) ∧
      μ.map (fun x => (x.1.2, x.1.1.1, x.1.1.2)) = ν ∧
      (∀ i, Measurable (residueCorrection (limitingCorrection (V i)))) ∧
      (∀ᵐ x ∂(μ : Measure (CorrectedJoining ι)), ∀ i h,
        (x.1.1.2 h i : ℂ) = (x.2.1 i h : ℂ) *
          residueCorrection (limitingCorrection (V i)) (translateValue h x.1.2)) ∧
      HasCommonPrescriptions (N ∘ θ) f
        (μ.map (fun x => (x.1.2, x.1.1.1, fun h i => x.2.1 i h)))

def correctedPrescriptionStatement : Prop :=
  PhaseInverseEstimate → PhaseResidualFactorization →
  ∀ {ι : Type} [Countable ι] (N : ℕ → ℕ+) (v : ℕ → ι → Phase)
    (d : ι → Circle) (ν : MarkedLaw (ι → Circle)),
    (∀ j i, IsMultiplicative (v j i)) →
    IsMarkedShiftLimit d (fun j n i => v j i n) N ν →
    HasCorrectedPrescription N v ν

def ordinaryCorrectedPrescriptionStatement : Prop :=
  PhaseInverseEstimate → PhaseResidualFactorization →
  ∀ {ι : Type} [Countable ι] (N : ℕ → ℕ+) (v : ℕ → ι → Phase)
    (d : ι → Circle) (η : ProcessLaw (ι → Circle)),
    (∀ j i, IsMultiplicative (v j i)) →
    IsOrdinaryShiftLimit d (fun j n i => v j i n) N η →
    ∃ ν, ν.map (fun x => x.2.2) = η ∧ HasCorrectedPrescription N v ν

/-- Decode the radial tests using the limits of the prescribed approximants. -/
def reconstructedLetter {r : ℕ} {M : Fin r × ℕ → ℕ}
    (V : PhaseIndex M → Nat.Primes → ℕ → Circle) (C : PhaseIndex M → ℂ)
    (z : profiniteIntValue × (PhaseIndex M → Circle)) (i : Fin r) : ℂ :=
  let w := limUnder atTop (fun k => localApproximant (i, k) V C z)
  w / ((1 - ‖w‖ : ℝ) : ℂ)

/-- Apply the reconstruction at each site, keeping the original marks. -/
def reconstructedPath {r : ℕ} {M : Fin r × ℕ → ℕ}
    (V : PhaseIndex M → Nat.Primes → ℕ → Circle) (C : PhaseIndex M → ℂ)
    (x : profiniteIntValue × ℝ × Path (PhaseIndex M → Circle)) :
    profiniteIntValue × ℝ × Path (Fin r → ℂ) :=
  (x.1, x.2.1, fun h => reconstructedLetter V C (translateValue h x.1, x.2.2 h))

/-- The observation and all the phase readings refer to the same centre.
The summable test errors and the sitewise map determine the observation
from the complete phase law and the residue corrections. -/
def HasAlgebraicPrescription {r : ℕ} (d : Fin r → ℂ) (X : ℕ → ℕ → Fin r → ℂ)
    (N : ℕ → ℕ+) (ν : MarkedLaw (Fin r → ℂ)) : Prop :=
  ∃ (M : Fin r × ℕ → ℕ) (v : ℕ → PhaseIndex M → Phase) (c : ℕ → PhaseIndex M → ℂ)
    (f : ℕ → PhaseIndex M → CompletePhase) (θ : ℕ → ℕ)
    (V : PhaseIndex M → Nat.Primes → ℕ → Circle) (C : PhaseIndex M → ℂ)
    (μ : ProbabilityMeasure (Joining M)),
    StrictMono θ ∧ Tendsto (fun j => (N (θ j) : ℕ)) atTop atTop ∧
    (∀ j b, ‖c j b‖ ≤ (M b.1 : ℝ)) ∧ (∀ j b, IsMultiplicative (v j b)) ∧
    (∀ j b n, f j b n = completePart (v (θ j) b) n) ∧
    (∀ b p k, Tendsto (fun j => v (θ j) b (p.val ^ k)) atTop (𝓝 (V b p k))) ∧
    (∀ b, Tendsto (fun j => c (θ j) b) atTop (𝓝 (C b))) ∧
    Tendsto (fun j => (uniformPrefix (N (θ j)) (N (θ j)).pos).map (fun n : ℕ =>
      (((observation d (X (θ j)) (N (θ j)) n, (n : profiniteIntValue)),
        phaseReadings (v (θ j)) n), c (θ j)))) atTop (𝓝 μ) ∧
    μ.map (fun x => (x.1.1.2, x.1.1.1.1, x.1.1.1.2)) = ν ∧
    (∀ a h, (∫ x, ‖coordinateTest a.1 (x.1.1.1.2 h) -
      localApproximant a V C (translateValue h x.1.1.2, fun b => x.1.2.1 b h)‖
      ∂(μ : Measure (Joining M))) ≤ (1 / 2 : ℝ) ^ a.2) ∧
    Measurable (reconstructedLetter V C) ∧
    (∀ᵐ x ∂(μ : Measure (Joining M)), ∀ h,
      x.1.1.1.2 h = reconstructedLetter V C (translateValue h x.1.1.2, fun b => x.1.2.1 b h)) ∧
    let completeLaw := μ.map (fun x => (x.1.1.2, x.1.1.1.1, fun h b => x.1.2.1 b h))
    completeLaw.map (reconstructedPath V C) = ν ∧
      HasCommonPrescriptions (N ∘ θ) f completeLaw


def algebraicPrescriptionStatement.{u} : Prop :=
  PhaseInverseEstimate → PhaseResidualFactorization →
  ∀ {A : Type u} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (V : ℕ → A), IsMultiplicative V →
    ∀ (r : ℕ) (N : ℕ → ℕ+) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
      (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (d : Fin r → ℂ),
      let X := fun j => observe V (L j)
      PhaseClassSpec.IsTight (fun j => (N j : ℕ)) ⟨fun j => (N j).pos, hN⟩ X →
      (∀ ν, IsMarkedShiftLimit d X N ν → HasAlgebraicPrescription d X N ν) ∧
      (∀ η, IsOrdinaryShiftLimit d X N η →
        ∃ ν, ν.map (fun x => x.2.2) = η ∧ HasAlgebraicPrescription d X N ν)

def finiteProductStatement : Prop :=
  PhaseInverseEstimate → PhaseResidualFactorization →
  ∀ {s : ℕ} (N : ℕ → ℕ+) (f : ℕ → Fin s → CompletePhase)
    (d : Torus s) (ν : ProcessLaw (Torus s)),
    IsOrdinaryShiftLimit d (fun j n i => f j i n) N ν →
    ConditionalLawSpec.hasConditionalProductValue.{0,0} ν

def fixedProductStatement : Prop := fixedPhaseProductStatement

def primePowerScaleStatement.{u} : Prop := ScaleCriterionSpec.scaleCriterionStatement.{u}

def finiteOneSiteStatement.{u} : Prop := ScaleCriterionSpec.jointOneSiteStatement.{u}

/-- The residual law of each prescribed basis is the weak limit of its one-site
laws. Its signed moments can also be computed by finite Euler integrals. -/
def residualDataStatement : Prop :=
  ∀ {s m : ℕ} {L : Submodule ℤ (ExponentVector s)} (b : Basis (Fin m) ℤ L)
    (N : ℕ → ℕ+) (f : ℕ → Fin s → CompletePhase)
    (d : Fin m → CharacterComparison) (c : Fin m → Circle)
    (β : BackgroundSpec.Law (Fin m)) (ν : ProbabilityMeasure (Torus m)),
    HasBasisData b N f d c β ν →
    let g := residualRow b f d
    ShiftLimits.ProcessSpec.WeakConverges atTop
      (fun j => CharacterMeansSpec.oneSiteLaw (fun i n => g j i n) (N j) (N j).pos) ν ∧
    ∀ ε : ℝ, 0 < ε →
      ∃ (δ : ℝ) (w : ℝ → ℝ), 0 < δ ∧ δ < 1 / 4 ∧ EulerMeansSpec.IsWindow δ w ∧
        ∀ u : Fin m → ℤ, ∀ᶠ j in atTop,
          ‖EulerMeansSpec.truncatedMean (N j)
              (fun n => ResidualMeansSpec.signedPhaseProduct (g j) u n) w -
            ShiftLimits.FiniteFourierSpec.moment ν u‖ < ε

/-- Recovery uses increasing finite pasts of each quantization. All quantized
marginals determine the intrinsic kernel, whose atomic entropy gives the rate. -/
def kernelRecoveryStatement : Prop :=
  ∀ {E : Type} [MeasurableSpace E] [StandardBorelSpace E] (ν : ProcessLaw E),
    ConditionalLawSpec.hasConditionalProductValue.{0,0} ν →
    ∃ k, KernelFieldsSpecs.ObservedKernel ν k ∧
      ∃ (A : Type) (mA : MeasurableSpace A) (_ : @StandardBorelSpace A mA)
        (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E)),
      ShiftLimits.ProcessSpec.secondProcessMarginal μ = ν ∧
      (K =ᵐ[(μ : Measure (Path (A × E)))] fun x => k (fun h => (x h).2)) ∧
      ∀ {B : Type} [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
        (b : E → B), Measurable b → ∀ (j : ℤ) (a : B),
        let P : Measure (Path (A × E)) := μ
        let Y (x : Path (A × E)) (i : ℤ) := b (x i).2
        let F (n : ℕ) := ComplexShiftLimits.EntropySpec.observedField P Y
          {i | j - (n : ℤ) ≤ i ∧ i < j}
        let W : NullMeasurableSpace (Path (A × E)) P → ℝ :=
          (Y · j) ⁻¹' {a} |>.indicator (fun _ => 1)
        Tendsto (fun n => eLpNorm
          (P.completion[W | F n] - fun x => ((K x j : Measure E) (b ⁻¹' {a})).toReal)
          2 P.completion) atTop (𝓝 0)

end

end ArithmeticShiftLaws.PrescriptionSpec
