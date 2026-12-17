import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RationalNoise
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ScaleReduction

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace ArithmeticShiftLaws.CommonFSpec

open CoreSpec ResidueSpecs RetainedModuleSpec PartialDilationsSpec ExtendedOrbitSpec
open RationalProductsSpec RationalNoiseSpec LawOrbitSpec ScaleReadingsSpec

noncomputable section
set_option synthInstance.maxSize 2048

/-- The auxiliary algebra and prime-reduced multiplicative map can be chosen
for every nonzero original algebra. -/
def retainedDataStatement.{u} : Prop :=
  ∀ {A : Type u} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (V : ℕ → A), IsMultiplicative V →
    Subsingleton A ∨
    ∃ (Q : Finset Nat.Primes) (W : Subalgebra ℂ A)
      (_D : LocalFactorDecomposition W) (G : ℕ → W),
      StableSpanSpec.IsStablePrimeSet V (Q.image (fun p => p.val)) ∧
      W.toSubmodule = StableSpanSpec.primeAvoidingSpan V (Q.image (fun p => p.val)) ∧
      IsMultiplicative G ∧
      (∀ n, 0 < n → (G n : A) = StableSpanSpec.primeReducedMap V (Q.image (fun p => p.val)) n)

/-- The dimension of the single recovered vector. -/
def vectorDimensionStatement.{u} : Prop :=
  ∀ {A : Type u} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W)
    (V : ℕ → A) (r : ℕ),
    Module.finrank ℂ (E D G V r) ≤ r * Module.finrank ℂ A

/-- The law of the unrotated observation is a translate of one fixed law on
the positive line. The zero support case has the zero vector law. -/
def PositiveFixedLaw (B : Type*) [CommRing B] [Algebra ℂ B]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [Module B E]
    [IsScalarTower ℂ B E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    (ρ : Kernel Space E) : Prop :=
  let η := ambientMeasure.restrict (univ ×ˢ Ioi (0 : ℝ))
  ∃ S : Submodule B E,
    (∀ᵐ z ∂η, SupportModuleSpec.supportModule B (ρ z) = S) ∧
    (S = ⊥ → ∀ᵐ z ∂η, ρ z = Measure.dirac 0) ∧
    (S ≠ ⊥ →
      let D := imageAlgebra S
      ∃ (ν : ProbabilityMeasure S) (K : Subgroup Dˣ) (hK : K.Normal),
        letI := hK
        let O := Set.range (fun g : Dˣ => LawOrbitSpec.translate D ν (g : D))
        IsCompact (K : Set Dˣ) ∧
        (∀ g : Dˣ, g ∈ K ↔ LawOrbitSpec.translate D ν (g : D) = ν) ∧
        ∃ (b : Space → Dˣ ⧸ K) (e : Dˣ ⧸ K ≃ O),
          @Measurable _ _ _ (borel _) b ∧
          (∀ g : Dˣ, (e (QuotientGroup.mk g)).val = LawOrbitSpec.translate D ν (g : D)) ∧
          ∀ᵐ z ∂η, ρ z = Measure.map Subtype.val ((e (b z)).val : Measure S))

/-- The macroscopic position and the residues are sampled with the readings. -/
def jointReadingsEmpirical {A : Type u} [CommRing A] [Algebra ℂ A]
    {r : ℕ} (V : ℕ → A) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
    (N : ℕ → ℕ+) (i : ℕ) :
    ProbabilityMeasure (Space × (ℚ → RationalNoiseSpec.Readings r)) :=
  (uniformPrefix (N i).val (N i).pos).map fun n =>
    (((n : profiniteIntValue), (n : ℝ) / (N i : ℕ)),
      fun s c d => primitiveReading 0 (observe V (L i)) s c d (n : ℤ))

/-- In every limit of the full family of readings, retain the actual joint
limit of the unrotated vectors. The kernel at a site is conditioned on
its local residues and its local position, with the centre cutoff as unit. -/
def oneSiteStatement.{u} : Prop :=
  ∀ {A : Type u} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (V : ℕ → A) (Q : Finset Nat.Primes) (W : Subalgebra ℂ A)
    (D : LocalFactorDecomposition W) (G : ℕ → W),
    IsMultiplicative V →
    StableSpanSpec.IsStablePrimeSet V (Q.image (fun p => p.val)) →
    W.toSubmodule = StableSpanSpec.primeAvoidingSpan V (Q.image (fun p => p.val)) →
    IsMultiplicative G →
    (∀ n : ℕ, 0 < n → (G n : A) = StableSpanSpec.primeReducedMap V (Q.image (fun p => p.val)) n) →
    ∀ {r : ℕ} (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
      (hN : CoreSpec.IsCutoffSequence (fun i => (N i : ℕ))),
    PhaseClassSpec.IsTight _ hN (fun i => observe V (L i)) →
    ∀ {F : Type} [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
      [T2Space (ProbabilityMeasure F)]
      (f : Space × (ℚ → RationalNoiseSpec.Readings r) → F),
    Continuous f → ∀ ν₀ : ProbabilityMeasure F,
    Tendsto (fun i => (jointReadingsEmpirical V L N i).map f) atTop (𝓝 ν₀) →
    let m := Module.finrank ℂ (M D G V)
    let b := Module.finBasis ℂ (M D G V)
    let E := ScaleEquationSpec.Coordinates m r
    ∃ (φ : ℕ → ℕ) (P : ProbabilityMeasure (RationalSample D G m r))
      (ρ : Kernel Space E) (_ : IsMarkovKernel ρ),
      StrictMono φ ∧
      Tendsto (rationalEmpirical b (N ∘ φ) (L ∘ φ) 0 1) atTop (𝓝 P) ∧
      P.map (fun x => f (x.1, readings x)) = ν₀ ∧
      Measure.map Prod.fst (P : Measure (RationalSample D G m r)) =
        (residuePositionLawValue : Measure Space) ∧
      (∀ s : ℚ,
        let loc := fun x : RationalSample D G m r => localPrimitiveBase s x.1
        Measure.map loc (P : Measure (RationalSample D G m r)) ⊗ₘ ρ =
          Measure.map (fun x => (loc x, vector x s)) (P : Measure (RationalSample D G m r))) ∧
      (∃ recover : profiniteIntValue × RationalNoiseSpec.Readings r → E,
        Measurable recover ∧
        ∀ᵐ x ∂(P : Measure (RationalSample D G m r)), ∀ s : ℚ,
          (∀ c d : ℕ+, readings x s c d =
            ScaleDecodeSpec.decode D G V Q c d (primitiveResidue s x.1.1)
              (b.constr ℂ (vector x s))) ∧
          vector x s = recover (primitiveResidue s x.1.1, readings x s)) ∧
      ∃ (act : B D G →+* Module.End ℂ (M D G V))
        (_ : ∀ a x, (act a x : A) = (x : A) * (embed D G a : A))
        (modE : Module (B D G) E),
        letI := modE
        ∃ tower : IsScalarTower ℂ (B D G) E,
          letI := tower
          (∀ g : (B D G)ˣ, ∀ y : E,
            (g : B D G) • y = ScaleEquationSpec.coordinateAction b act g y) ∧
          PositiveFixedLaw (B D G) E ρ

/-- The rational sampling law under the two arithmetic inputs. The coordinate
index is a basis of the canonical retained observation domain. -/
def rationalStatement.{u} : Prop := RationalNoiseSpec.rationalNoiseStatement.{u}

/-- An arbitrary affine argument gives a reading of the same primitive site,
with only the common factor of the argument multiplier and the gate removed. -/
def affineReadingStatement.{u} : Prop :=
  ∀ {E : Type u} [Zero E] (default : E) (row : ℕ → E)
    (a c d : ℕ+) (b n : ℤ),
    let s := (b : ℚ) / ((a : ℕ) : ℚ)
    ∃ m : ℕ+, (m : ℕ) = (a : ℕ).gcd b.natAbs ∧
      signedScaleReading default c d row (((a : ℕ) : ℤ) * n + b) =
        primitiveReading default row s (ScaleReductionSpec.reducedScaleNumerator c m d)
          (ScaleReductionSpec.reducedScaleDenominator m d) n

/-- The trivial ambient algebra has identically zero observations, also at
nonpositive arguments with the zero default. -/
def zeroStatement.{u} : Prop :=
  ∀ {A : Type u} [CommRing A] [Algebra ℂ A] [Subsingleton A]
    (V : ℕ → A) {r : ℕ} (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
    (i : ℕ) (s : ℚ) (c d : ℕ+) (n : ℤ),
    primitiveReading 0 (observe V (L i)) s c d n = 0

end
end ArithmeticShiftLaws.CommonFSpec
