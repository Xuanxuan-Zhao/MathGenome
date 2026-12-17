import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Stabilize
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Inadmissible
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeCenter
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CharacterMeans
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BackgroundFourier
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.FixedProblem
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.FibreSampling
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LatticeLift

open Filter MeasureTheory
open scoped Topology BigOperators
set_option synthInstance.maxSize 1024

namespace ArithmeticShiftLaws.FibreLawSpec

open CharacterDataSpec
open ComplexShiftLimits.NoiseSpec (Torus torusCharacter)
open ComplexShiftLimits.LatticeSpec
open ComplexShiftLimits.LatticeKernelSpec
open ShiftLimits.ProcessSpec (iid)
open Module (Basis)

noncomputable section

abbrev PhasePath (s : ℕ) := ℤ → Torus s
abbrev Marked (s m : ℕ) := PhasePath s × BackgroundSpec.Point (Fin m)

/-- The integer basis vectors in the finite-support character convention. -/
def basisExponent {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (b : Basis (Fin m) ℤ L) (i : Fin m) : CharacterExponent (Fin s) :=
  Finsupp.equivFunOnFinite.symm (b i : ExponentVector s)

def IsAdmissibleLattice {s : ℕ} (N : ℕ → ℕ+) (f : ℕ → Fin s → CoreSpec.CompletePhase)
    (L : Submodule ℤ (ExponentVector s)) : Prop :=
  ∀ v : ExponentVector s,
    v ∈ L ↔ Finsupp.equivFunOnFinite.symm v ∈ admissibleExponents N f

def residualRow {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (b : Basis (Fin m) ℤ L) (f : ℕ → Fin s → CoreSpec.CompletePhase)
    (d : Fin m → CharacterComparison) (j : ℕ) (i : Fin m) : CoreSpec.CompletePhase :=
  residualPhase (d i) (fun k => characterMonomial (f k) (basisExponent b i)) j

def frequencies {m : ℕ} (d : Fin m → CharacterComparison) (j : ℕ) (i : Fin m) : ℝ :=
  (d i).frequency j

/-- Limits of the Fourier coefficients from the frequency rule, on a single sequence. -/
def HasFrequencyData {m : ℕ} (N : ℕ → ℕ+) (d : Fin m → CharacterComparison)
    (β : BackgroundSpec.Law (Fin m)) : Prop :=
  ∀ a : BackgroundFourierSpec.Test (Fin m),
    ∃ D, BackgroundFourierSpec.FiniteFrequencyBound N (frequencies d) a D ∧
      ∃ c, Tendsto (fun j => BackgroundFourierSpec.constantAngle
        (N j) (frequencies d j) a D) atTop (𝓝 c) ∧
        let bseq := fun j => BackgroundFourierSpec.coefficients (N j) (frequencies d j) a D
        ((∃ b, Tendsto bseq atTop (𝓝 b) ∧ BackgroundFourierSpec.finiteRule β a D c b) ∨
          (Tendsto (fun j => ‖bseq j‖) atTop atTop ∧
            (∃ v, ‖v‖ = 1 ∧ Tendsto (fun j => ‖bseq j‖⁻¹ • bseq j) atTop (𝓝 v)) ∧
            BackgroundFourierSpec.divergentRule β a))

def HasBasisData {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (b : Basis (Fin m) ℤ L) (N : ℕ → ℕ+) (f : ℕ → Fin s → CoreSpec.CompletePhase)
    (d : Fin m → CharacterComparison) (c : Fin m → Circle)
    (β : BackgroundSpec.Law (Fin m)) (ν : ProbabilityMeasure (Torus m)) : Prop :=
  StabilizedComparisonTests N f ∧ IsAdmissibleLattice N f L ∧
  IsCharacterComparisonFamily N f (basisExponent b) d ∧
  (∀ i, HasCharacterCentreLimit N (d i) (c i)) ∧
  BackgroundSpec.IsBackgroundLimitAlong N (frequencies d) β ∧
  ∀ u : ExponentVector m, Tendsto (fun j => CharacterMeansSpec.divisorMean
    (fun i n => residualRow b f d j i n) u (N j)) atTop
    (𝓝 (∫ z, (torusCharacter u z : ℂ) ∂(ν : Measure (Torus m))))

def basisMarkedEmpirical {s m : ℕ} (N : ℕ+) (f : Fin s → CoreSpec.CompletePhase)
    (t : Fin m → ℝ) : ProbabilityMeasure (Marked s m) :=
  (ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw (InadmissibleSpec.jointRow f t) N).map
    (fun p => ((fun h => (p.2.2 h).1), InadmissibleSpec.background p))

/-- Sample the background, the iid residual vectors, and iid independent Haar
tags on the kernel. Translation by the section implements the uniform fibre draw. -/
def prescribedLaw {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (b : Basis (Fin m) ℤ L) (d : Fin m → CharacterComparison) (c : Fin m → Circle)
    (β : BackgroundSpec.Law (Fin m)) (ν : ProbabilityMeasure (Torus m)) :
    ProbabilityMeasure (Marked s m) :=
  let G := iid ν
  let H := iid (torusKernelHaar b)
  let input : ProbabilityMeasure ((BackgroundSpec.Point (Fin m) × PhasePath m) ×
      (ℤ → torusKernel b)) :=
    ⟨((β : Measure _).prod (G : Measure _)).prod (H : Measure _), inferInstance⟩
  MeasureTheory.ProbabilityMeasure.map input
    (fun p => ((fun h => torusSection b (structuredCharacterPath d c p.1.1 h * p.1.2 h) *
      (p.2 h : Torus s)), p.1.1))

/-- The marked law on every sequence carrying the comparison and single-site data. -/
def determinesFibreLawStatement : Prop :=
  APhaseEstimatesSpec.PhaseInverseEstimate → APhaseEstimatesSpec.PhaseResidualFactorization →
  ∀ {s m : ℕ} {L : Submodule ℤ (ExponentVector s)} (b : Basis (Fin m) ℤ L)
    (N : ℕ → ℕ+) (f : ℕ → Fin s → CoreSpec.CompletePhase)
    (d : Fin m → CharacterComparison) (c : Fin m → Circle)
    (β : BackgroundSpec.Law (Fin m)) (ν : ProbabilityMeasure (Torus m)),
    HasBasisData b N f d c β ν →
    Tendsto (fun j => basisMarkedEmpirical (N j) (f j) (frequencies d j))
      atTop (𝓝 (prescribedLaw b d c β ν))

/-- Extraction with any chosen admissible basis, carrying the original marked limit. -/
def extractBasisDataStatement : Prop :=
  ∀ {s m : ℕ} {L : Submodule ℤ (ExponentVector s)} (b : Basis (Fin m) ℤ L)
    (N : ℕ → ℕ+) (f : ℕ → Fin s → CoreSpec.CompletePhase),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    StabilizedComparisonTests N f → IsAdmissibleLattice N f L →
    ∃ (φ : ℕ → ℕ) (d : Fin m → CharacterComparison) (c : Fin m → Circle)
      (β : BackgroundSpec.Law (Fin m)) (ν : ProbabilityMeasure (Torus m)),
      StrictMono φ ∧ HasBasisData b (N ∘ φ) (f ∘ φ) d c β ν ∧
        HasFrequencyData (N ∘ φ) d β

def everyMarkedLimitStatement : Prop :=
  APhaseEstimatesSpec.PhaseInverseEstimate → APhaseEstimatesSpec.PhaseResidualFactorization →
  ∀ {s : ℕ} (N : ℕ → ℕ+) (f : ℕ → Fin s → CoreSpec.CompletePhase) (default : Torus s)
    (μ : ShiftLawSpec.MarkedLaw (Torus s)),
    ShiftLawSpec.IsMarkedShiftLimit default (fun j n i => f j i n) N μ →
    ∃ (φ : ℕ → ℕ) (m : ℕ) (L : Submodule ℤ (ExponentVector s))
      (b : Basis (Fin m) ℤ L) (d : Fin m → CharacterComparison) (c : Fin m → Circle)
      (β : BackgroundSpec.Law (Fin m)) (ν : ProbabilityMeasure (Torus m)),
      StrictMono φ ∧ HasBasisData b (N ∘ φ) (f ∘ φ) d c β ν ∧
        HasFrequencyData (N ∘ φ) d β ∧
        (prescribedLaw b d c β ν).map (fun p => (p.2.1, p.2.2.1, p.1)) = μ

/-- Mixed character moments, tested on arbitrary events of the whole background. -/
def fibreMomentsStatement : Prop :=
  ∀ {s m : ℕ} {L : Submodule ℤ (ExponentVector s)} (b : Basis (Fin m) ℤ L)
    (d : Fin m → CharacterComparison) (c : Fin m → Circle)
    (β : BackgroundSpec.Law (Fin m)) (ν : ProbabilityMeasure (Torus m))
    (F : Finset ℤ) (A : Set (BackgroundSpec.Point (Fin m))), MeasurableSet A →
    let μ : Measure (Marked s m) := prescribedLaw b d c β ν
    (∀ u : ℤ → ExponentVector m,
      (∫ p in Prod.snd ⁻¹' A, ComplexShiftLimits.LatticeLiftSpec.wordCharacter F
        (fun h => latticeRowMap b (u h)) p.1 ∂μ) =
        ∫ x in A, ∏ h ∈ F, ((torusCharacter (u h) (structuredCharacterPath d c x h) : ℂ) *
          ∫ z, (torusCharacter (u h) z : ℂ) ∂(ν : Measure (Torus m))) ∂(β : Measure _)) ∧
    (∀ v : ℤ → ExponentVector s, (∃ h ∈ F, v h ∉ L) →
      (∫ p in Prod.snd ⁻¹' A, ComplexShiftLimits.LatticeLiftSpec.wordCharacter F v p.1 ∂μ) = 0)

def fixedPhaseProductStatement : Prop :=
  APhaseEstimatesSpec.PhaseInverseEstimate → APhaseEstimatesSpec.PhaseResidualFactorization →
    FixedProblemSpec.fixedPhaseProductValue

abbrev prescribedLawType := type_of% @prescribedLaw

end
end ArithmeticShiftLaws.FibreLawSpec
