import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ClassificationD
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.FixedApplication
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Prescription
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ReductionC

open Filter MeasureTheory
open scoped Topology

namespace ArithmeticShiftLaws.ArithmeticApplicationsSpec

open CoreSpec ShiftLawSpec PhaseClassSpec PrescriptionSpec PhaseCorrectionsSpec
open ComplexShiftLimits.NoiseSpec (Torus)
open GroupDescentSpecs
open ResidueSpecs (profiniteIntValue translateValue)
open ComplexShiftLimits.PowerCorrectionSpec (residueCorrection)
open NecessityDSpec (sampledExtension)

set_option synthInstance.maxSize 1024

/-- Assertion (P) after applying the arithmetic estimates. -/
def fixedPhaseProductStatement : Prop := FixedApplicationSpec.fixedPhaseProductStatement

/-- Every finite marked phase limit is sampled by the fibre rule. Every ordinary
limit of the same rows is the path marginal of such a marked limit. -/
def finiteFibreStatement : Prop :=
  ∀ {s : ℕ} (N : ℕ → ℕ+) (f : ℕ → Fin s → CompletePhase) (d : Torus s),
    let rows := fun j n i => f j i n
    let prescribed := fun μ : MarkedLaw (Torus s) =>
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ HasFibrePrescription (N ∘ φ) (f ∘ φ) μ
    (∀ μ, IsMarkedShiftLimit d rows N μ → prescribed μ) ∧
    (∀ η, IsOrdinaryShiftLimit d rows N η →
      ∃ μ, μ.map (fun x => x.2.2) = η ∧ prescribed μ)

/-- Every countable list has finite fibre prescriptions on one extraction. -/
def commonFibreStatement : Prop :=
  ∀ {ι : Type} [Countable ι] (N : ℕ → ℕ+) (f : ℕ → ι → CompletePhase)
    (μ : MarkedLaw (ι → Circle)),
    IsPrefixLimitAlong N
      (fun j => markedEmpiricalLaw (fun _ => 1) (fun n i => f j i n) (N j)) μ →
    HasCommonPrescriptions N f μ

/-- Prescriptions for the same complete phases and cutoff sequence agree. -/
def fibreUniquenessStatement : Prop :=
  ∀ {s : ℕ} (N : ℕ → ℕ+) (f : ℕ → Fin s → CompletePhase) (μ η : MarkedLaw (Torus s)),
    HasFibrePrescription N f μ → HasFibrePrescription N f η → μ = η

/-- The prescription for multiplicative phases with residue corrections. -/
def correctedPrescriptionStatement : Prop :=
  ∀ {ι : Type} [Countable ι] (N : ℕ → ℕ+) (v : ℕ → ι → Phase)
    (d : ι → Circle) (ν : MarkedLaw (ι → Circle)),
    (∀ j i, IsMultiplicative (v j i)) →
    IsMarkedShiftLimit d (fun j n i => v j i n) N ν →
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

/-- Every ordinary limit of multiplicative phases is the path marginal of a
marked law with a residue-corrected prescription. -/
def ordinaryCorrectedPrescriptionStatement : Prop :=
  ∀ {ι : Type} [Countable ι] (N : ℕ → ℕ+) (v : ℕ → ι → Phase)
    (d : ι → Circle) (η : ProcessLaw (ι → Circle)),
    (∀ j i, IsMultiplicative (v j i)) →
    IsOrdinaryShiftLimit d (fun j n i => v j i n) N η →
    ∃ ν, ν.map (fun x => x.2.2) = η ∧ HasCorrectedPrescription N v ν

/-- The prescription for every marked and ordinary limit of a tight row in B. -/
def algebraicPrescriptionStatement.{u} : Prop :=
  ∀ {A : Type u} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (V : ℕ → A), IsMultiplicative V →
    ∀ (r : ℕ) (N : ℕ → ℕ+) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
      (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (d : Fin r → ℂ),
      let X := fun j => observe V (L j)
      PhaseClassSpec.IsTight (fun j => (N j : ℕ)) ⟨fun j => (N j).pos, hN⟩ X →
      (∀ ν, IsMarkedShiftLimit d X N ν → HasAlgebraicPrescription d X N ν) ∧
      (∀ η, IsOrdinaryShiftLimit d X N η →
        ∃ ν, ν.map (fun x => x.2.2) = η ∧ HasAlgebraicPrescription d X N ν)

/-- Conditional product for every ordinary limit of varying finite phase vectors. -/
def finiteProductStatement : Prop :=
  ∀ {s : ℕ} (N : ℕ → ℕ+) (f : ℕ → Fin s → CompletePhase)
    (d : Torus s) (ν : ProcessLaw (Torus s)),
    IsOrdinaryShiftLimit d (fun j n i => f j i n) N ν →
    ConditionalLawSpec.hasConditionalProductValue.{0,0} ν

/-- Independent sampling for every ordinary limit of a phase-class row. -/
def ordinaryClassificationStatement : Prop :=
  ∀ (r : ℕ) (d : Fin r → ℂ) (X : ℕ → ℕ → Fin r → ℂ) (N : ℕ → ℕ+)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) (ν : ProcessLaw (Fin r → ℂ)),
    PhaseClassSpec.InPhaseApproximationClass (fun j => (N j : ℕ)) ⟨fun j => (N j).pos, hN⟩ X →
    IsOrdinaryShiftLimit d X N ν →
    ∃ ν' : MarkedLaw (Fin r → ℂ), ν'.map (fun x => x.2.2) = ν ∧ sampledExtension d X N ν'

/-- Independent sampling for every marked limit of a phase-class row. -/
def markedClassificationStatement : Prop :=
  ∀ (r : ℕ) (d : Fin r → ℂ) (X : ℕ → ℕ → Fin r → ℂ) (N : ℕ → ℕ+)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) (ν : MarkedLaw (Fin r → ℂ)),
    PhaseClassSpec.InPhaseApproximationClass (fun j => (N j : ℕ)) ⟨fun j => (N j).pos, hN⟩ X →
    IsMarkedShiftLimit d X N ν → sampledExtension d X N ν

/-- The arithmetic form of D, including the deterministic realization of the
specified joint law along a subsequence of the original background cutoffs. -/
def classificationStatement : Prop :=
  ordinaryClassificationStatement ∧ markedClassificationStatement ∧
  ∀ {I : Type} [Countable I] (r : ℕ) (N : ℕ → ℕ+) (t : ℕ → I → ℝ)
    (μ : BackgroundSpec.Law I)
    (κ : BackgroundSpec.Site I → ProbabilityMeasure (Fin r → ℂ))
    (joint : ModelSpec.JointLaw I (Fin r → ℂ)) (d : Fin r → ℂ),
    BackgroundSpec.IsBackgroundLimitAlong N t μ →
    ModelSpec.isModelJoint μ κ joint →
    ∃ (φ : ℕ → ℕ) (X : ℕ → ℕ → Fin r → ℂ),
      StrictMono φ ∧
      ∃ hN : CoreSpec.IsCutoffSequence (fun j => (N (φ j) : ℕ)),
        PhaseClassSpec.InPhaseApproximationClass (fun j => (N (φ j) : ℕ)) hN X ∧
        ShiftLawSpec.IsPrefixLimitAlong (N ∘ φ)
          (fun j => NecessityDSpec.empiricalJoint d (X j) (N (φ j)) (t (φ j))) joint ∧
        ShiftLawSpec.IsOrdinaryShiftLimitAlong d X (N ∘ φ)
          (ModelSpec.observationLaw joint)

/-- Every tight linear observation in B has conditional product in each ordinary limit. -/
def ordinaryProductStatement.{u} : Prop := ReductionCSpec.OrdinaryProduct.{u}

/-- Conditional product for the joint law of the countable family of lifts. -/
def liftedProductStatement.{u} : Prop := ReductionCSpec.LiftedProduct.{u}

/-- Conditional product for the joint law retaining residues and position. -/
def markedLiftedProductStatement.{u} : Prop := ReductionCSpec.MarkedLiftedProduct.{u}

/-- Separate rational groups are independent over the observed Pinsker factor. -/
def affineGroupsStatement.{u} : Prop :=
  ∀ {ι : Type} [Countable ι] {A : ι → Type u}
    [∀ i, CommRing (A i)] [∀ i, Algebra ℂ (A i)] [∀ i, FiniteDimensional ℂ (A i)]
    (V : (i : ι) → ℕ → A i), (∀ i, IsMultiplicative (V i)) →
  ∀ (r : ι → ℕ) (N : ℕ → ℕ+)
    (hN : IsCutoffSequence (fun t => (N t : ℕ)))
    (L : (i : ι) → ℕ → A i →ₗ[ℂ] (Fin (r i) → ℂ)),
    (∀ i, IsTight _ hN (fun t => observe (V i) (L i t))) →
  ∀ (ab : ι → AffineForm) (d : ι → ℕ+) (fallback : (i : ι) → Fin (r i) → ℂ)
    (ν : ProcessLaw ((i : ι) → Fin (r i) → ℂ)),
    IsPrefixLimit N (fun t => ShiftLimits.ProcessSpec.empiricalLaw
      (fun z i => affineReading (fallback i) (observe (V i) (L i t)) (ab i) (d i) z) (N t)) ν →
    ∃ k : Path ((i : ι) → Fin (r i) → ℂ) →
        Path (ProbabilityMeasure ((i : ι) → Fin (r i) → ℂ)),
      KernelRecoverySpecs.RecoveredKernel ν k ∧
        GroupProduct ν (groupProjection (AffineGroupsSpec.fraction ∘ ab)) k

/-- The affine application, with the intercept translation for signed offsets. -/
def affineProductStatement.{u} : Prop :=
  affineGroupsStatement.{u} ∧ AffineGroupsSpec.translateAffineStatement

end ArithmeticShiftLaws.ArithmeticApplicationsSpec
