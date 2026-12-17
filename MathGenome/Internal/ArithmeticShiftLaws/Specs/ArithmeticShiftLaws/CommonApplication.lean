import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CommonF
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.IntegerNoise

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace ArithmeticShiftLaws.CommonApplicationSpec

noncomputable section

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

section Integer

open CoreSpec RetainedModuleSpec ShiftLawSpec RotatedProductSpec
open BackgroundSpec RotatedScaleSpec CharacterDataSpec ComponentFrequencySpec
open IntegerNoiseSpec

/-- Common noise for every joint integer shift limit, with frequencies
chosen by the theorem and with the arithmetic estimates discharged. -/
def integerStatement.{u} : Prop :=
  ∀ {A : Type u} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (V : ℕ → A) (Q : Finset Nat.Primes) (W : Subalgebra ℂ A)
    (D : LocalFactorDecomposition W) (G : ℕ → W),
    IsMultiplicative V → StableSpanSpec.IsStablePrimeSet V (Q.image (fun p : Nat.Primes => p.val)) →
    W.toSubmodule = StableSpanSpec.primeAvoidingSpan V (Q.image (fun p : Nat.Primes => p.val)) →
    IsMultiplicative G →
    (∀ n : ℕ, 0 < n → (G n : A) = StableSpanSpec.primeReducedMap V (Q.image (fun p : Nat.Primes => p.val)) n) →
    ∀ (r m : ℕ) (b : Module.Basis (Fin m) ℂ (M D G V))
      (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)),
    (hN : IsCutoffSequence (fun j => (N j : ℕ))) →
    PhaseClassSpec.IsTight _ hN (fun j => observe V (L j)) →
    ∀ (default : RotatedProductSpec.Readings r) (ν₀ : ProcessLaw (RotatedProductSpec.Readings r)),
    IsOrdinaryShiftLimitAlong default (ScaleReadingsSpec.linearScaleReadings V L) N ν₀ →
    let J := SiteIndex D G
    let e : Retained D G ≃ J := Fintype.equivFin _
    let v : J → CompletePhase := fun i => completePhase (RetainedModuleSpec.phase D G (e.symm i))
    ∃ (φ : ℕ → ℕ) (t : ℕ → Retained D G → ℝ) (C : Nat.Primes → Torus D G)
      (Γ : Submodule ℤ (CharacterExponent J)) (a : ApproximationData m r)
      (d : {u : MixedExponent J // u.1 ∈ Γ} → CharacterComparison)
      (P : ProbabilityMeasure (Sample J m r)),
      StrictMono φ ∧ HasPolynomialFrequencyGrowth (N ∘ φ) t ∧
      (∀ p : Nat.Primes, Tendsto (fun j => rotationPhase D G t j p) atTop (𝓝 (C p))) ∧
      let tFin := fun j i => t j (e.symm i)
      let w := removeComponentFrequencies v tFin
      let X := fun j n k => RestrictedApproxSpec.rotatedXi D G V L (φ j) n (b k)
      let mixed := fun (u : MixedExponent J) j => mixedCharacter (w j)
        (fun i => completePhase (a.phase j i)) u
      a.Valid (fun j => (N (φ j) : ℕ)) X ∧
      (∀ u, IsCharacterComparisonAlong (N ∘ φ) (mixed u.val) (d u) ∧
        ∃ R : ℝ, ∀ j, |(d u).frequency j| ≤ R) ∧
      Tendsto (fun j => RotatedProductSpec.empirical (N (φ j)) (tFin j) (w j) (a.phase j)
        (fun n => ((fun k => xi D G V L (φ j) n (b k)), X j n,
          (fun k => rotatedObservation D G V (L ∘ φ) t j n (b k)),
          ScaleReadingsSpec.linearScaleReadings V L (φ j) n)) default) atTop (𝓝 P) ∧
      P.map IntegerNoiseSpec.readings = ν₀ ∧
      (∀ᵐ x ∂P.toMeasure, ∀ h : ℤ, ∀ c d : ℕ+,
        IntegerNoiseSpec.readings x h c d = ScaleDecodeSpec.decode D G V Q c d (localBase x.1 h).1
          (b.constr ℂ (vector x h))) ∧
      CommonNoise D G V b C P ∧ ObservedConclusion P IntegerNoiseSpec.readings

end Integer

section Rational

open CoreSpec RetainedModuleSpec ScaleReadingsSpec
open PartialDilationsSpec RationalProductsSpec RationalNoiseSpec RotatedScaleSpec ResidueSpecs
open ComplexShiftLimits.EntropySpec ShiftLimits.ProcessSpec

/-- The full rational sampling rule with the arithmetic estimates discharged. -/
def rationalStatement.{u} : Prop :=
  ∀ {A : Type u} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (V : ℕ → A) (Q : Finset Nat.Primes) (W : Subalgebra ℂ A)
    (D : LocalFactorDecomposition W) (G : ℕ → W),
    IsMultiplicative V →
    StableSpanSpec.IsStablePrimeSet V (Q.image (fun p => p.val)) →
    W.toSubmodule = StableSpanSpec.primeAvoidingSpan V (Q.image (fun p => p.val)) →
    IsMultiplicative G →
    (∀ n : ℕ, 0 < n →
      (G n : A) = StableSpanSpec.primeReducedMap V (Q.image (fun p => p.val)) n) →
    ∀ {m r : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
      (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
      (hN : IsCutoffSequence (fun i => (N i : ℕ))),
    PhaseClassSpec.IsTight _ hN (fun i => observe V (L i)) →
    ∀ ν₀ : ProbabilityMeasure (ℚ → Readings r),
    Tendsto (readingsEmpirical V L N) atTop (𝓝 ν₀) →
    ∃ (φ : ℕ → ℕ) (t : ℕ → Retained D G → ℝ) (C : Nat.Primes → Torus D G)
      (P : ProbabilityMeasure (RationalSample D G m r))
      (ρ : Kernel Space (ScaleEquationSpec.Coordinates m r)) (_ : IsMarkovKernel ρ),
      StrictMono φ ∧ BackgroundSpec.HasPolynomialFrequencyGrowth (N ∘ φ) t ∧
      (∀ p : Nat.Primes, Tendsto (fun i => rotationPhase D G t i p) atTop (𝓝 (C p))) ∧
      Tendsto (rationalEmpirical b (N ∘ φ) (L ∘ φ) t 1) atTop (𝓝 P) ∧
      P.map readings = ν₀ ∧
      (∀ᵐ x ∂(P : Measure (RationalSample D G m r)), 0 < x.1.2) ∧
      HasRationalProduct P ρ ∧ CommonRationalNoise V b C P ρ ∧
      (∃ recover : profiniteIntValue × Readings r → ScaleEquationSpec.Coordinates m r,
        Measurable recover ∧
        ∀ᵐ x ∂(P : Measure (RationalSample D G m r)), ∀ s : ℚ,
          (∀ c d : ℕ+, readings x s c d =
            ScaleDecodeSpec.decode D G V Q c d (primitiveResidue s x.1.1)
              (b.constr ℂ (vector x s))) ∧
          vector x s = recover (primitiveResidue s x.1.1, readings x s)) ∧
      Stationary (P.map (fun x => pairPaths (background x) (observed x))) ∧
      processEntropy (P.map background) = 0 ∧
      ∃ K : RationalSample D G m r → Path (ProbabilityMeasure (Fraction → Readings r)),
        RecoveryBridgeSpecs.RealizationProduct (P : Measure (RationalSample D G m r))
          background observed K ∧
        ∃ k : Path (Fraction → Readings r) → Path (ProbabilityMeasure (Fraction → Readings r)),
          KernelRecoverySpecs.RecoveredKernel (P.map observed) k ∧
          K =ᵐ[(P : Measure (RationalSample D G m r))] k ∘ observed ∧
          GroupDescentSpecs.GroupProduct (P.map observed) (fun s a => a s) k

end Rational

/-- Theorem F with the arithmetic inputs discharged in its joint sampling
assertion. The one-site law, dimension, affine readings and zero case
retain their original hypotheses. -/
def commonStatement.{u} : Prop :=
  CommonFSpec.retainedDataStatement.{u} ∧
  CommonFSpec.vectorDimensionStatement.{u} ∧
  CommonFSpec.oneSiteStatement.{u} ∧
  rationalStatement.{u} ∧
  CommonFSpec.affineReadingStatement.{u} ∧
  CommonFSpec.zeroStatement.{u}

end

end ArithmeticShiftLaws.CommonApplicationSpec
