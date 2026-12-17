import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ExtendedOrbit
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RotatedProduct
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.VectorRecovery
import Mathlib.Data.Rat.Cast.CharZero

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace ArithmeticShiftLaws.RationalProductsSpec

open CoreSpec ResidueSpecs PartialDilationsSpec RetainedModuleSpec ScaleReadingsSpec
open ExtendedOrbitSpec RotatedScaleSpec ScaleEquationSpec ComponentFrequencySpec
open CharacterDataSpec ShiftLawSpec ComplexShiftLimits.EntropySpec

noncomputable section

set_option synthInstance.maxSize 2048

def primitiveMultiplier (q : ℕ+) (s : ℚ) : ℕ := (q : ℕ) / s.den

def integerSite (q : ℕ+) (s : ℚ) : ℤ := (primitiveMultiplier q s : ℤ) * s.num

/-- The common multiple identifies distinct rational sites with distinct integer
sites. The Archimedean coordinate uses the original cutoff and omits the fixed
intercept in the limit. -/
def primitiveSitesStatement : Prop :=
  ∀ (q : ℕ+) (S : Finset ℚ), (∀ s ∈ S, s.den ∣ (q : ℕ)) →
    Function.Injective (fun s : S => integerSite q s.val) ∧
    ∀ s ∈ S, 0 < primitiveMultiplier q s ∧
      (∀ n : ℤ, (q.val : ℤ) * n + integerSite q s =
        (primitiveMultiplier q s : ℤ) * primitiveArgument s n) ∧
      (∀ u : ℝ, (q.val : ℝ) * u =
        (primitiveMultiplier q s : ℝ) * primitivePosition s u)

/-- Recover a primitive rotation from the corresponding integer-site rotation.
The positivity condition is on the primitive argument itself. -/
def primitiveRotationStatement : Prop :=
  ∀ (q : ℕ+) (s : ℚ), s.den ∣ (q : ℕ) →
    ∀ (n : ℕ) (t : ℝ), 0 < primitiveArgument s n →
      BackgroundSpec.frequencyPhase t (primitiveArgument s n) =
        (ShiftLimits.Phase.twist t (primitiveMultiplier q s))⁻¹ *
          BackgroundSpec.frequencyPhase t ((q.val : ℤ) * n + integerSite q s)

variable {A : Type*} [CommRing A] [Algebra ℂ A]
variable {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W}

abbrev RationalSample (D : LocalFactorDecomposition W) (G : ℕ → W) (m r : ℕ) :=
  Space × (ℚ → PrimitiveData D G m r)

def rationalEmpirical {V : ℕ → A} {m r : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
    (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (t : ℕ → Retained D G → ℝ)
    (q : ℕ+) (i : ℕ) : ProbabilityMeasure (RationalSample D G m r) :=
  enlargedEmpirical N (primitiveRow b L t) q i

def rationalBackground {m r : ℕ} (x : RationalSample D G m r) :
    Space × (ℚ → Torus D G) :=
  (x.1, fun s => (x.2 s).2.2.2)

def localPrimitiveBase (s : ℚ) (x : Space) : Space :=
  (primitiveResidue s x.1, primitivePosition s x.2)

/-- The kernel is tested over the completed field of the common centre and all
primitive rotations, even when only a finite family of vectors is queried. -/
def HasRationalProduct {m r : ℕ}
    (μ : ProbabilityMeasure (RationalSample D G m r)) (ρ : Kernel Space (Coordinates m r))
    [IsMarkovKernel ρ] : Prop :=
  let P : Measure (RationalSample D G m r) := μ
  let field := completedField P (MeasurableSpace.comap rationalBackground inferInstance)
  ∀ S : Finset ℚ,
    @IsConditionalLaw _ _ Prod.instMeasurableSpace MeasurableSpace.pi P field
      (fun x (s : S) => (x.2 s.val).2.2.1)
      (fun x => ⟨Measure.pi (fun s : S => ρ (localPrimitiveBase s.val x.1)), inferInstance⟩)

/-- The data at the centre of each enlarged interval give the same unnormalized
disintegration on overlaps. Primitive sampling uses that very kernel. Any
prescribed continuous projection of the joint primitive sample can be retained,
including the full family of readings or data already jointly extracted. -/
def rationalProductsStatement.{u,v} : Prop :=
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
      (act : B D G →+* Module.End ℂ (M D G V)),
    (∀ a x, (act a x : A) = (x : A) * (embed D G a : A)) →
    ∀ (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
      (hN : IsCutoffSequence (fun j => (N j : ℕ))),
    PhaseClassSpec.IsTight _ hN (fun j => observe V (L j)) →
    let J := Fin (Fintype.card (Retained D G))
    let e : Retained D G ≃ J := Fintype.equivFin _
    ∀ (t : ℕ → Retained D G → ℝ) (Γ : Submodule ℤ (CharacterExponent J))
      (χ : Nat.Primes → Torus D G),
    (∀ p : Nat.Primes, Tendsto (fun j => rotationPhase D G t j p) atTop (𝓝 (χ p))) →
    let v : J → CompletePhase := fun i =>
      RotatedProductSpec.completePhase (phase D G (e.symm i))
    let w := removeComponentFrequencies v (fun j i => t j (e.symm i))
    (∀ q : ℕ+, let M := fun j => q * N j
      BackgroundSpec.HasPolynomialFrequencyGrowth M t ∧
      (∀ a ∈ Γ, FixedCharacterDistance M (fun j => characterMonomial (w j) a) (fun _ => 0)) ∧
      (∀ a ∉ Γ, ∀ C : ℕ, ∀ᶠ j in atTop, ¬ ComparisonSucceeds (M j)
        (characterMonomial (w j) a) C)) →
    APhaseEstimatesSpec.PhaseInverseEstimate →
    APhaseEstimatesSpec.PhaseResidualFactorization →
    ∀ {F : Type v} [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
      [T2Space (ProbabilityMeasure F)]
      (f : RationalSample D G m r → F) (target : ProbabilityMeasure F),
    Continuous f →
    Tendsto (fun i => (rationalEmpirical b N L t 1 i).map f) atTop (𝓝 target) →
    ∃ (φ : ℕ → ℕ) (μ : ℕ+ → ProbabilityMeasure (RationalSample D G m r))
      (ρ : Kernel Space (Coordinates m r)) (_ : IsMarkovKernel ρ),
      StrictMono φ ∧
      (∀ q, Tendsto (rationalEmpirical b N L t q ∘ φ) atTop (𝓝 (μ q))) ∧
      (μ 1).map f = target ∧
      (∀ q, (ambientMeasure.restrict (window q)) ⊗ₘ ρ =
        ((q : ℕ) : ℝ≥0∞) • ((μ q).map
          (fun x => (x.1, (x.2 0).2.2.1)) : Measure (Space × Coordinates m r))) ∧
      (∃ (hH : ∀ n, IsUnit (H D G n)) (hOne : H D G 1 = 1),
        ∀ (c d : ℕ) [NeZero c] [NeZero d], c.Coprime d →
          ∀ᵐ x ∂(ambientMeasure.restrict (positiveDomain d)),
            ρ (dilation c d x) =
              Measure.map (coordinateAction b act
                (UnitCocycleSpec.rescalingMultiplier
                  (primePowerLabels D G hH hOne χ) c d x.1)) (ρ x)) ∧
      HasRationalProduct (μ 1) ρ

/-- Decoding and recovery hold at every primitive site on one event of full
measure for any joint primitive limit. No independence hypothesis is needed. -/
def primitiveRecoveryStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (V : ℕ → A) (Q : Finset Nat.Primes) (W : Subalgebra ℂ A)
    (D : LocalFactorDecomposition W) (G : ℕ → W),
    IsMultiplicative V →
    StableSpanSpec.IsStablePrimeSet V (Q.image (fun p => p.val)) →
    W.toSubmodule = StableSpanSpec.primeAvoidingSpan V (Q.image (fun p => p.val)) →
    IsMultiplicative G →
    (∀ n : ℕ, 0 < n →
      (G n : A) = StableSpanSpec.primeReducedMap V (Q.image (fun p => p.val)) n) →
    ∀ {m r : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V)),
    ∃ recover : profiniteIntValue × VectorRecoverySpec.Readings r → Coordinates m r,
      Measurable recover ∧
      ∀ (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
        (t : ℕ → Retained D G → ℝ)
        (hN : IsCutoffSequence (fun j => (N j : ℕ)))
        (μ : ProbabilityMeasure (RationalSample D G m r)),
        PhaseClassSpec.IsTight _ hN (fun j => observe V (L j)) →
        Tendsto (rationalEmpirical b N L t 1) atTop (𝓝 μ) →
        ∀ᵐ x ∂(μ : Measure (RationalSample D G m r)), ∀ s : ℚ,
          (∀ c d : ℕ+, (x.2 s).1 c d =
            ScaleDecodeSpec.decode D G V Q c d (primitiveResidue s x.1.1)
              (b.constr ℂ (x.2 s).2.1)) ∧
          (x.2 s).2.1 = recover (primitiveResidue s x.1.1, (x.2 s).1)

end

end ArithmeticShiftLaws.RationalProductsSpec
