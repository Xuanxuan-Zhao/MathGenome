import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Extract
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ScaleTight
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.LawOrbit
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimePowerTranslate
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ScaleReadings
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.Data.Rat.Encodable

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace ArithmeticShiftLaws.ExtendedOrbitSpec

open CoreSpec ResidueSpecs PartialDilationsSpec RetainedModuleSpec RotatedScaleSpec
open ScaleEquationSpec PhaseClassSpec ScaleReadingsSpec LawOrbitSpec
open OrbitCoordinatesSpec UnitCocycleSpec PrimeIncrementsSpec

noncomputable section
set_option synthInstance.maxSize 2048

def enlargedCutoffNat (N q : ℕ+) : ℕ+ := q * N

def window (q : ℕ+) : Set Space := univ ×ˢ Ioo (0 : ℝ) (q : ℕ)

def enlargedEmpirical {E : Type*} [MeasurableSpace E] (N : ℕ → ℕ+)
    (row : ℕ → ℕ → E) (q : ℕ+) (i : ℕ) : ProbabilityMeasure (Space × E) :=
  (uniformPrefix (enlargedCutoffNat (N i) q) (enlargedCutoffNat (N i) q).pos).map fun n =>
    (((n : profiniteIntValue), (n : ℝ) / (N i : ℕ)), row i n)

variable {A : Type*} [CommRing A] [Algebra ℂ A]
variable {W : Subalgebra ℂ A} {D : LocalFactorDecomposition W} {G : ℕ → W}

def rotatedRow {V : ℕ → A} {m r : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
    (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (t : ℕ → Retained D G → ℝ)
    (i n : ℕ) : Coordinates m r :=
  fun j => rotatedObservation D G V L t i n (b j)

abbrev PrimitiveData (D : LocalFactorDecomposition W) (G : ℕ → W) (m r : ℕ) :=
  (ℕ+ → ℕ+ → Fin r → ℂ) × Coordinates m r × Coordinates m r × Torus D G

/-- Readings, original and rotated vectors, and the rotation from a single primitive argument. -/
def primitiveRow {V : ℕ → A} {m r : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
    (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (t : ℕ → Retained D G → ℝ)
    (i n : ℕ) (s : ℚ) : PrimitiveData D G m r :=
  let j := primitiveArgument s n
  (fun c d => primitiveReading 0 (observe V (L i)) s c d n,
    signedExtension 0 (fun k l => xi D G V L i k (b l)) j,
    signedExtension 0 (rotatedRow b L t i) j,
    signedExtension 1 (rotationPhase D G t i) j)

/-- One subsequence works for all positive integral multiples, with every row parameter
unchanged. Extra prescribed tight marks may be carried on the same sample. -/
def simultaneousExtractionStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (V : ℕ → A), IsMultiplicative V →
    ∀ (Q : Finset ℕ), StableSpanSpec.IsStablePrimeSet V Q →
    ∀ (W : Subalgebra ℂ A), W.toSubmodule = StableSpanSpec.primeAvoidingSpan V Q →
    ∀ (D : LocalFactorDecomposition W) (G : ℕ → W), IsMultiplicative G →
    (∀ n : ℕ, 0 < n → (G n : A) = StableSpanSpec.primeReducedMap V Q n) →
    ∀ {m r : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
      (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
      (t : ℕ → Retained D G → ℝ) (χ : Nat.Primes → Torus D G)
      (hN : IsCutoffSequence (fun i => (N i : ℕ))),
      IsTight _ hN (fun i => observe V (L i)) →
      (∀ p : Nat.Primes, Tendsto (fun i => rotationPhase D G t i p) atTop (𝓝 (χ p))) →
      ∀ {F : Type*} [TopologicalSpace F] [PolishSpace F] [MeasurableSpace F] [BorelSpace F]
        (marks : ℕ → ℕ → F),
        (∀ q : ℕ+, ExtractSpec.TightLaws
          (fun i => (enlargedEmpirical N marks q i).map Prod.snd)) →
        let row (i n : ℕ) := (primitiveRow b L t i n, marks i n)
        ∃ (φ : ℕ → ℕ) (μ : ℕ+ → ProbabilityMeasure (Space ×
            ((ℚ → PrimitiveData D G m r) × F))),
          StrictMono φ ∧
          (∀ q, Tendsto (enlargedEmpirical N row q ∘ φ) atTop (𝓝 (μ q))) ∧
          ∀ p : Nat.Primes,
            Tendsto (fun i => rotationPhase D G t (φ i) p) atTop (𝓝 (χ p))

/-- The unnormalized laws agree on overlaps and disintegrate there using one
probability kernel on the positive position line. -/
def commonConditionalLawStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (V : ℕ → A), IsMultiplicative V →
    ∀ (Q : Finset ℕ), StableSpanSpec.IsStablePrimeSet V Q →
    ∀ (W : Subalgebra ℂ A), W.toSubmodule = StableSpanSpec.primeAvoidingSpan V Q →
    ∀ (D : LocalFactorDecomposition W) (G : ℕ → W), IsMultiplicative G →
    (∀ n : ℕ, 0 < n → (G n : A) = StableSpanSpec.primeReducedMap V Q n) →
    ∀ {m r : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
      (act : B D G →+* Module.End ℂ (M D G V)),
      (∀ a x, (act a x : A) = (x : A) * (embed D G a : A)) →
    ∀ (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
      (t : ℕ → Retained D G → ℝ) (χ : Nat.Primes → Torus D G)
      (μ : ℕ+ → ProbabilityMeasure (Space × Coordinates m r)),
      Tendsto (fun i => (N i : ℕ)) atTop atTop →
      (∀ p : Nat.Primes, Tendsto (fun i => rotationPhase D G t i p) atTop (𝓝 (χ p))) →
      (∀ q, Tendsto (enlargedEmpirical N (rotatedRow b L t) q) atTop (𝓝 (μ q))) →
      let mass (q : ℕ+) : Measure (Space × Coordinates m r) :=
        ((q : ℕ) : ℝ≥0∞) • (μ q : Measure (Space × Coordinates m r))
      (∀ q p : ℕ+, q ≤ p →
        (mass p).restrict (Prod.fst ⁻¹' window q) = mass q) ∧
      ∃ (ρ : Kernel Space (Coordinates m r)), IsMarkovKernel ρ ∧
        (∀ q, (ambientMeasure.restrict (window q)) ⊗ₘ ρ = mass q) ∧
        ∃ (hH : ∀ n, IsUnit (H D G n)) (hOne : H D G 1 = 1),
          ∀ (c d : ℕ) [NeZero c] [NeZero d], c.Coprime d →
            ∀ᵐ x ∂(ambientMeasure.restrict (positiveDomain d)),
              ρ (dilation c d x) =
                Measure.map (coordinateAction b act
                  (rescalingMultiplier (primePowerLabels D G hH hOne χ) c d x.1)) (ρ x)

/-- The range of the action of a commutative algebra is commutative. -/
instance imageAlgebraCommRing {B E : Type*} [CommRing B] [Algebra ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Module B E] [IsScalarTower ℂ B E] (S : Submodule B E) :
    CommRing (imageAlgebra S) :=
  { (imageAlgebra S).toRing with
    mul_comm := fun x y => by
      obtain ⟨a, ha⟩ := (AlgHom.mem_range _).mp x.property
      obtain ⟨b, hb⟩ := (AlgHom.mem_range _).mp y.property
      apply Subtype.ext
      change x.val * y.val = y.val * x.val
      rw [← ha, ← hb, ← map_mul, ← map_mul, mul_comm a b] }

/-- The same orbit coordinates and the same additive constant work over the whole
positive position line. The probability measure is viewed in the original ambient space. -/
def positiveOrbitStatement : Prop :=
  ∀ {B E : Type*} [CommRing B] [Algebra ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Module B E] [IsScalarTower ℂ B E] [MeasurableSpace E] [BorelSpace E]
    (A : PrimePowerLabels B) (ρ : Kernel Space E) [IsMarkovKernel ρ],
    (∀ (c d : ℕ) [NeZero c] [NeZero d], c.Coprime d →
      ∀ᵐ x ∂(ambientMeasure.restrict (positiveDomain d)),
        ρ (dilation c d x) = pushLaw (ρ x) (rescalingMultiplier A c d x.1)) →
    ∃ S : Submodule B E,
      (∀ᵐ x ∂(ambientMeasure.restrict (univ ×ˢ Ioi (0 : ℝ))),
        SupportModuleSpec.supportModule B (ρ x) = S) ∧
      (S = ⊥ → ∀ᵐ x ∂(ambientMeasure.restrict (univ ×ˢ Ioi (0 : ℝ))),
        ρ x = Measure.dirac 0) ∧
      (S ≠ ⊥ →
        let D := imageAlgebra S
        let labels := mapLabels (actionHom S).rangeRestrict.toRingHom A
        ∃ (ν : ProbabilityMeasure S) (K : Subgroup Dˣ) (hK : K.Normal),
          letI := hK
          ∃ (a b : ℕ)
          (e : Dˣ ⧸ K ≃ₜ* Multiplicative (GStar a b)),
          Generates D ν ∧ IsCompact (K : Set Dˣ) ∧
          (∀ g : Dˣ, g ∈ K ↔ translate D ν (g : D) = ν) ∧
          ∃ (γ : ℝ →+ GStar a b) (ψ : profiniteIntValueˣ →* Multiplicative (GStar a b))
            (B₀ : profiniteIntValue → GStar a b) (k : GStar a b),
            Continuous γ ∧ FactorsThroughResidue ψ ∧ energy (D := imageAlgebra S) (K := K) e labels γ ψ < ⊤ ∧
            Measurable B₀ ∧ TendstoInMeasure haarValue (compensatedSum (D := imageAlgebra S) (K := K) e labels γ ψ) atTop B₀ ∧
            let f := fun x => CompensatedSeriesSpec.translate γ ψ B₀ x + k
            Measurable f ∧
            (∀ (c d : ℕ) [NeZero c] [NeZero d], c.Coprime d →
              ∀ᵐ x ∂(ambientMeasure.restrict (positiveDomain d)),
                f (dilation c d x) - f x = additiveIncrement (D := imageAlgebra S) (K := K) e labels c d x.1) ∧
            ∀ᵐ x ∂(ambientMeasure.restrict (univ ×ˢ Ioi (0 : ℝ))), ∀ g : Dˣ,
              (e (QuotientGroup.mk g)).toAdd = f x →
                ρ x = Measure.map Subtype.val (translate D ν (g : D) : Measure S))

end
end ArithmeticShiftLaws.ExtendedOrbitSpec
