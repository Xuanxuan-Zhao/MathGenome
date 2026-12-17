import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RestrictedApprox
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RestrictedExclusion
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RestrictedAdmissible
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RotatedScale
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PhaseCorrections

open Filter MeasureTheory
open scoped Topology BigOperators

namespace ArithmeticShiftLaws.RotatedProductSpec

open CoreSpec RetainedModuleSpec RestrictedPhasesSpec CharacterDataSpec
open ComponentFrequencySpec RestrictedApproxSpec RotatedScaleSpec ShiftLawSpec
open ComplexShiftLimits.EntropySpec

noncomputable section

abbrev Coordinates (m r : ℕ) := Fin m → Fin r → ℂ
abbrev Readings (r : ℕ) := ℕ+ → ℕ+ → Fin r → ℂ

/-- Test, accuracy, and summand indices, respectively. -/
abbrev PhaseIndex := ℕ × ℕ × ℕ

structure ApproximationData (m r : ℕ) where
  test : ℕ → BoundedContinuousFunction (Coordinates m r) ℂ
  terms : ℕ → ℕ → ℕ
  coeff : ℕ → PhaseIndex → ℂ
  phase : ℕ → PhaseIndex → Phase

def ApproximationData.Valid {m r : ℕ} (a : ApproximationData m r)
    (N : ℕ → ℕ) (X : ℕ → ℕ → Coordinates m r) : Prop :=
  Function.Injective (fun x k => a.test k x) ∧
  (∀ i, IsRestrictedPhaseRow N (fun j => a.phase j i)) ∧
  (∀ k d i j, ‖a.coeff j (k, d, i)‖ ≤ (a.terms k d : ℝ)) ∧
  ∀ k d, limsup (fun j => prefixAverage (N j) (fun n =>
    ‖a.test k (X j n) - ∑ i ∈ Finset.range (a.terms k d),
      a.coeff j (k, d, i) * (a.phase j (k, d, i) n : ℂ)‖)) atTop
        < (1 / 2 : ℝ) ^ d

abbrev PhaseSite (J : Type) := (J → Circle) × (PhaseIndex → Circle) × (PhaseIndex → Circle)
abbrev ObservationSite (m r : ℕ) := Coordinates m r × Coordinates m r ×
  Coordinates m r × Readings r
abbrev Joint (J : Type) (m r : ℕ) :=
  BackgroundSpec.Point J × Path (PhaseSite J × ObservationSite m r)

set_option synthInstance.maxSize 1024 in
instance {J : Type} [Countable J] {m r : ℕ} : BorelSpace (Joint J m r) := by
  letI : BorelSpace (BackgroundSpec.Point J) := by infer_instance
  letI : BorelSpace (PhaseSite J) := by infer_instance
  letI : BorelSpace (Coordinates m r) := by infer_instance
  letI : BorelSpace (Readings r) := by infer_instance
  letI : BorelSpace (ObservationSite m r) := by infer_instance
  letI : BorelSpace (Path (PhaseSite J × ObservationSite m r)) := by infer_instance
  unfold Joint
  infer_instance

def empirical {J : Type} {m r : ℕ}
    (N : ℕ+) (t : J → ℝ) (w : J → CompletePhase) (p : PhaseIndex → Phase)
    (O : ℕ → ObservationSite m r) (default : Readings r) :
    ProbabilityMeasure (Joint J m r) :=
  (ShiftLimits.ProcessSpec.uniformPrefix N).map fun n : ℕ =>
    (((n : ResidueSpecs.profiniteIntValue), (n : ℝ) / (N : ℕ),
      fun h i => BackgroundSpec.frequencyPhase (t i) ((n : ℤ) + h)),
     fun h =>
      let z := (n : ℤ) + h
      ((fun i => (w i).circleExtend z,
        fun i => signedExtension 1 (PhaseCorrectionsSpec.completePart (p i)) z,
        fun i => signedExtension 1 (p i) z),
       signedExtension (0, 0, 0, default) O z))

abbrev Base := ResidueSpecs.profiniteIntValue × ℝ

def centre {J : Type} (x : BackgroundSpec.Point J) : Base := (x.1, x.2.1)

def localBase {J : Type} (x : BackgroundSpec.Point J) (h : ℤ) : Base :=
  (ResidueSpecs.translateValue h x.1, x.2.1)

/-- On the joint limit, the entire background is available for conditioning.
The common one-site law uses only the translated residue and the position. -/
def HasLocalProduct {J : Type} {m r : ℕ} {F : Type*} [MeasurableSpace F]
    (μ : ProbabilityMeasure (Joint J m r)) (Y : Joint J m r → Path F)
    (ρ : Base → ProbabilityMeasure F) : Prop :=
  let P : Measure (Joint J m r) := μ
  let B := completedField P (MeasurableSpace.comap Prod.fst inferInstance)
  Measurable ρ ∧
  (∀ h : ℤ, @IsConditionalLaw (Joint J m r) F Prod.instMeasurableSpace inferInstance P B (fun x => Y x h) (fun x => ρ (localBase x.1 h))) ∧
  ∀ H : Finset ℤ,
    @IsConditionalLaw (Joint J m r) (H → F) Prod.instMeasurableSpace inferInstance P B (fun x (h : H) => Y x h)
      (finiteKernelProduct (fun x h => ρ (localBase x.1 h)) H)

/-- The one-site kernel of the rotated observation given just residue and
position, as used in the rescaling equation. -/
def IsCentreLaw {J : Type} {m r : ℕ} {F : Type*} [MeasurableSpace F]
    (μ : ProbabilityMeasure (Joint J m r)) (Y : Joint J m r → Path F)
    (ρ : Base → ProbabilityMeasure F) : Prop :=
  let P : Measure (Joint J m r) := μ
  let B := completedField P (MeasurableSpace.comap (centre ∘ Prod.fst) inferInstance)
  @IsConditionalLaw (Joint J m r) F Prod.instMeasurableSpace inferInstance P B (fun x => Y x 0) (fun x => ρ (centre x.1))

abbrev MixedExponent (J : Type) := CharacterExponent J × CharacterExponent PhaseIndex

def mixedCharacter {J : Type} (w : J → CompletePhase) (l : PhaseIndex → CompletePhase)
    (a : MixedExponent J) : CompletePhase :=
  characterMonomial w a.1 * characterMonomial l a.2

def completePhase (p : Phase) : CompletePhase := ShiftLimits.Phase.ofPrimeValues p

set_option synthInstance.maxSize 1024 in
/-- The product step of §18, with the chosen component frequencies held fixed.
The prior limit of the rescalings is preserved. All extracted data and the
recovery of the phase-divided observation use the same sample. -/
def rotatedProductStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (V : ℕ → A) (Q : Finset ℕ) (W : Subalgebra ℂ A)
    (D : LocalFactorDecomposition W) (G : ℕ → W),
    IsMultiplicative V → StableSpanSpec.IsStablePrimeSet V Q →
    W.toSubmodule = StableSpanSpec.primeAvoidingSpan V Q →
    IsMultiplicative G →
    (∀ n : ℕ, 0 < n → (G n : A) = StableSpanSpec.primeReducedMap V Q n) →
    ∀ (r m : ℕ) (b : Module.Basis (Fin m) ℂ (M D G V))
      (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)),
    (H : IsCutoffSequence (fun j => (N j : ℕ))) →
    PhaseClassSpec.IsTight _ H (fun j => observe V (L j)) →
    let J := Fin (Fintype.card (Retained D G))
    let e : Retained D G ≃ J := Fintype.equivFin _
    ∀ (t : ℕ → Retained D G → ℝ) (Γ : Submodule ℤ (CharacterExponent J)),
    let v : J → CompletePhase := fun i => completePhase (phase D G (e.symm i))
    let tFin : ℕ → J → ℝ := fun j i => t j (e.symm i)
    let w : ℕ → J → CompletePhase := removeComponentFrequencies v tFin
    BackgroundSpec.HasPolynomialFrequencyGrowth N t →
    (∀ a ∈ Γ, FixedCharacterDistance N (fun j => characterMonomial (w j) a) (fun _ => 0)) →
    (∀ a ∉ Γ, ∀ C : ℕ, ∀ᶠ j in atTop, ¬ ComparisonSucceeds (N j)
      (characterMonomial (w j) a) C) →
    (APhaseEstimatesSpec.PhaseInverseEstimate ∨ Γ = ⊤) →
    ∀ (default : Readings r) (ν : ProcessLaw (Readings r)),
    IsOrdinaryShiftLimitAlong default (ScaleReadingsSpec.linearScaleReadings V L) N ν →
    let X : ℕ → ℕ → Coordinates m r := fun j n k => rotatedXi D G V L j n (b k)
    let aXi : ℕ → ℕ → Coordinates m r := fun j n k => xi D G V L j n (b k)
    let Y : ℕ → ℕ → Coordinates m r := fun j n k =>
      rotatedObservation D G V L t j n (b k)
    ∃ (a : ApproximationData m r) (φ : ℕ → ℕ)
      (coeff : PhaseIndex → ℂ) (table : PhaseIndex → Nat.Primes → ℕ → Circle)
      (C : Nat.Primes → Torus D G)
      (d : {u : MixedExponent J // u.1 ∈ Γ} → CharacterComparison)
      (μ : ProbabilityMeasure (Joint J m r))
      (recover : (PhaseIndex → Circle) → Coordinates m r)
      (ρ : Base → ProbabilityMeasure (Coordinates m r)),
      a.Valid (fun j => (N j : ℕ)) X ∧ StrictMono φ ∧
      (∀ i, Tendsto (fun j => a.coeff (φ j) i) atTop (𝓝 (coeff i))) ∧
      (∀ i p k, Tendsto (fun j => a.phase (φ j) i (p.val ^ k)) atTop (𝓝 (table i p k))) ∧
      (∀ p : Nat.Primes, Tendsto (fun j => rotationPhase D G t (φ j) p) atTop (𝓝 (C p))) ∧
      (∀ u, IsCharacterComparisonAlong (N ∘ φ)
        (fun j => mixedCharacter (w (φ j))
          (fun i => completePhase (a.phase (φ j) i)) u.val) (d u) ∧
        ∃ R : ℝ, ∀ j, |(d u).frequency j| ≤ R) ∧
      Tendsto (fun j => empirical (N (φ j)) (tFin (φ j)) (w (φ j)) (a.phase (φ j))
        (fun n => (aXi (φ j) n, X (φ j) n, Y (φ j) n,
          ScaleReadingsSpec.linearScaleReadings V L (φ j) n)) default) atTop (𝓝 μ) ∧
      μ.map (fun x h => (x.2 h).2.2.2.2) = ν ∧
      Measurable recover ∧
      (∀ᵐ x ∂μ.toMeasure, ∀ h : ℤ,
        (x.2 h).2.2.1 = recover (x.2 h).1.2.2 ∧
        ∀ i, ((x.2 h).1.2.2 i : ℂ) = ((x.2 h).1.2.1 i : ℂ) *
          ComplexShiftLimits.PowerCorrectionSpec.residueCorrection
            (PhaseCorrectionsSpec.limitingCorrection (table i)) (localBase x.1 h).1) ∧
      IsCentreLaw μ (fun x h => (x.2 h).2.2.2.1) ρ ∧
      ((APhaseEstimatesSpec.PhaseResidualFactorization ∨
        (Γ = ⊤ ∧ ∀ u, ∃ c : Circle, RestrictedAdmissibleSpec.ConcentratesAt (N ∘ φ)
          (residualPhase (d u)
            (fun j => mixedCharacter (w (φ j))
              (fun i => completePhase (a.phase (φ j) i)) u.val)) c)) →
        ∃ σ : Base → ProbabilityMeasure (PhaseSite J),
          HasLocalProduct μ (fun x h => (x.2 h).1) σ ∧
          HasLocalProduct μ (fun x h => (x.2 h).2.2.2.1) ρ)

end
end ArithmeticShiftLaws.RotatedProductSpec
