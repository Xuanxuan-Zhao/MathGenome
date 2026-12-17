import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ScaleTables
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

open Filter MeasureTheory
open scoped Topology
open ArithmeticShiftLaws.ResidueSpecs ArithmeticShiftLaws.ResidueQuotientSpec

namespace ArithmeticShiftLaws.ScaleDecodeSpec

open CoreSpec RetainedModuleSpec ScaleTablesSpec
open scoped Classical

noncomputable section

variable {A : Type*} [CommRing A] [Algebra ℂ A]
  {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W)
  (V : ℕ → A) {r : ℕ}

/-- The argument of the recovered observation, written in the ambient algebra. -/
def coefficient (s : ℕ) (b : B D G) : A :=
  (e D G : A) * V s * (embed D G b : A)

/-- Evaluate on an ambient element of the retained submodule. -/
def evaluate (ξ : E D G V r) (a : A) : Fin r → ℂ :=
  if ha : a ∈ M D G V then ξ ⟨a, ha⟩ else 0

/-- The exact gated reading at a residue and a retained linear observation. -/
def decode (Q : Finset Nat.Primes) (c d : ℕ+) (z : profiniteIntValue)
    (ξ : E D G V r) : Fin r → ℂ :=
  letI : NeZero d.val := ⟨d.ne_zero⟩
  if hz : dividesValue d.val z then
    let t : Divisible d.val := ⟨z, hz⟩
    let z' := rescale c.val d.val t
    evaluate D G V ξ (coefficient D G V (residuePrimePart Q z')
      (residueRemoved D G z' * (scaleRatio D G c.val d.val t : B D G)))
  else 0

variable [FiniteDimensional ℂ A]

/-- Coordinates of the common linear observation in a fixed basis of its domain. -/
abbrev Coordinates := Fin (Module.finrank ℂ (M D G V)) → Fin r → ℂ

def coordinates (ξ : E D G V r) : Coordinates D G V (r := r) :=
  fun j => ξ (Module.finBasis ℂ (M D G V) j)

def ofCoordinates (x : Coordinates D G V (r := r)) : E D G V r :=
  (Module.finBasis ℂ (M D G V)).constr ℂ x

/-- The centre residue and the two paths use the same draw. -/
abbrev JointSpace := profiniteIntValue ×
  (ℤ → Coordinates D G V (r := r)) × (ℤ × ℕ+ × ℕ+ → Fin r → ℂ)

def sample (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
    (xiDefault : E D G V r) (default : ℕ+ → ℕ+ → Fin r → ℂ)
    (i n : ℕ) : JointSpace D G V (r := r) :=
  ((n : profiniteIntValue),
    fun h => coordinates D G V
      (signedExtension xiDefault (xi D G V L i) ((n : ℤ) + h)),
    fun (h, c, d) => ScaleReadingsSpec.signedScaleReading (default c d) c d
      (observe V (L i)) ((n : ℤ) + h))

def empiricalLaw (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
    (xiDefault : E D G V r) (default : ℕ+ → ℕ+ → Fin r → ℂ)
    (N : ℕ → ℕ+) (i : ℕ) : ProbabilityMeasure (JointSpace D G V (r := r)) :=
  (uniformPrefix (N i).val (N i).pos).map (sample D G V L xiDefault default i)

/-- In every weak limit of the common empirical law, the retained vector and
translated centre residue give every gated reading on a single full event. -/
def recoveryStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W)
    (V : ℕ → A) (Q : Finset Nat.Primes) {r : ℕ},
    IsMultiplicative V → IsMultiplicative G →
    StableSpanSpec.IsStablePrimeSet V (Q.image (fun p : Nat.Primes => p.val)) →
    W.toSubmodule = StableSpanSpec.primeAvoidingSpan V (Q.image (fun p : Nat.Primes => p.val)) →
    (∀ n : ℕ, 0 < n → (G n : A) = StableSpanSpec.primeReducedMap V (Q.image (fun p : Nat.Primes => p.val)) n) →
    ∀ (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (xiDefault : E D G V r)
      (default : ℕ+ → ℕ+ → Fin r → ℂ) (N : ℕ → ℕ+)
      (μ : ProbabilityMeasure (JointSpace D G V (r := r))),
      ShiftLawSpec.IsPrefixLimitAlong N (empiricalLaw D G V L xiDefault default N) μ →
      ∀ᵐ x ∂(μ : Measure (JointSpace D G V (r := r))), ∀ (h : ℤ) (c d : ℕ+),
        x.2.2 (h, c, d) = decode D G V Q c d (translateValue h x.1)
          (ofCoordinates D G V (x.2.1 h))

abbrev decodeType := type_of% @decode
abbrev coordinatesType := type_of% @coordinates
abbrev ofCoordinatesType := type_of% @ofCoordinates
abbrev sampleType := type_of% @sample
abbrev empiricalLawType := type_of% @empiricalLaw

end
end ArithmeticShiftLaws.ScaleDecodeSpec
