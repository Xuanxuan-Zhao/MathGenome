import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Chars
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Compatible
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CubeData
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ModelData
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open scoped BigOperators
open MeasureTheory

namespace LocalUniformity.PadicSpec

noncomputable section

/-- The CRT family at the primes dividing the level of the global character. -/
def primeComponents {q : ℕ} (ξ : DirichletCharacter ℂ q) :
    (p : q.primeFactors) → DirichletCharacter ℂ ((p : ℕ) ^ q.factorization p) := by
  letI : Nonempty ((p : q.primeFactors) →
    DirichletCharacter ℂ ((p : ℕ) ^ q.factorization p)) := ⟨fun _ => 1⟩
  exact Classical.epsilon fun ψ =>
    (∀ x : (ZMod q)ˣ, ξ (x : ZMod q) =
      ∏ p : q.primeFactors, ψ p (ZMod.unitsMap (Nat.ordProj_dvd q p) x)) ∧
    ξ.conductor = ∏ p : q.primeFactors, (ψ p).conductor ∧
    (ξ.IsPrimitive → ∀ p, (ψ p).IsPrimitive)

/-- At a prime outside the conductor of a primitive ξ, the local character is at level one. -/
def localCharacter {q : ℕ} (ξ : DirichletCharacter ℂ q) (p : ℕ) :
    DirichletCharacter ℂ (p ^ q.factorization p) :=
  if hp : p ∈ q.primeFactors then primeComponents ξ ⟨p, hp⟩ else 1

/-- The coefficient (z_{p,a}), with the contributions at the other conductor primes removed. -/
def localCoefficient {q : ℕ} (ξ : DirichletCharacter ℂ q) (f : ArithmeticSequence)
    (τ : ℝ) (p a : ℕ) : ℂ :=
  f (p ^ a) * archimedeanTwist (-τ) p ^ a *
    ∏ r ∈ q.primeFactors.erase p,
      conjugate (localCharacter ξ r (p : ZMod (r ^ q.factorization r))) ^ a

/-- The local factor on the p-adic integers, with a free parameter for the value at zero. -/
def localFactor {q : ℕ} (ξ : DirichletCharacter ℂ q) (f : ArithmeticSequence)
    (τ : ℝ) (p : ℕ) [Fact p.Prime] (atZero : ℂ) (x : ℤ_[p]) : ℂ := by
  classical
  exact if hx : x = 0 then atZero else
    localCoefficient ξ f τ p x.valuation *
      localCharacter ξ p
        (Compatible.residue p (q.factorization p) (PadicInt.unitCoeff hx : ℤ_[p]))

/-- The local cube integrand under normalized additive Haar measure. -/
def localCubeIntegrand {j : ℕ} (p : ℕ) [Fact p.Prime] (b : ℤ_[p] → ℂ)
    (c : CubeDataSpec.CubeTuple j) (x : ℤ_[p]) : ℂ :=
  ∏ ω : CubeVertex j, CubeSpec.conjugateAt ω
    (b (x + (CubeSpec.position c.1 c.2 ω : ℤ)))

def localCubeIntegral {j : ℕ} (p : ℕ) [Fact p.Prime] (b : ℤ_[p] → ℂ)
    (c : CubeDataSpec.CubeTuple j) : ℂ :=
  ∫ x, localCubeIntegrand p b c x ∂Compatible.haar p

/-- Cutoff primes equipped with the primality proof needed for their p-adic coordinate. -/
def cutoffPrimes (R : ℝ) : Finset {p : ℕ // p.Prime} :=
  (primesUpTo R).attach.map
    ⟨fun p : ↥(primesUpTo R) => ⟨p.val, (Finset.mem_filter.mp p.property).2⟩,
      fun _ _ h => Subtype.ext (congrArg (fun s : {p : ℕ // p.Prime} => s.val) h)⟩

def primeComponentsType := ∀ {q : ℕ}, DirichletCharacter ℂ q →
  (p : q.primeFactors) → DirichletCharacter ℂ ((p : ℕ) ^ q.factorization p)
def localCharacterType := ∀ {q : ℕ}, DirichletCharacter ℂ q →
  (p : ℕ) → DirichletCharacter ℂ (p ^ q.factorization p)
def localCoefficientType := ∀ {q : ℕ}, DirichletCharacter ℂ q →
  ArithmeticSequence → ℝ → ℕ → ℕ → ℂ
def localFactorType := ∀ {q : ℕ}, DirichletCharacter ℂ q →
  ArithmeticSequence → ℝ → (p : ℕ) → [Fact p.Prime] → ℂ → ℤ_[p] → ℂ
def localCubeIntegrandType := ∀ {j : ℕ} (p : ℕ) [Fact p.Prime],
  (ℤ_[p] → ℂ) → CubeDataSpec.CubeTuple j → ℤ_[p] → ℂ
def localCubeIntegralType := ∀ {j : ℕ} (p : ℕ) [Fact p.Prime],
  (ℤ_[p] → ℂ) → CubeDataSpec.CubeTuple j → ℂ
def cutoffPrimesType := ℝ → Finset {p : ℕ // p.Prime}

def primeComponentsStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q),
    (∀ x : (ZMod q)ˣ, ξ (x : ZMod q) =
      ∏ p : q.primeFactors, primeComponents ξ p (ZMod.unitsMap (Nat.ordProj_dvd q p) x)) ∧
    ξ.conductor = ∏ p : q.primeFactors, (primeComponents ξ p).conductor ∧
    (ξ.IsPrimitive → ∀ p, (primeComponents ξ p).IsPrimitive)

def localCharacterStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q) (_hξ : ξ.IsPrimitive)
    (p : ℕ), (localCharacter ξ p).IsPrimitive ∧
      (q.factorization p = 0 → ∀ u, localCharacter ξ p u = 1)

def localCoefficientZeroStatement : Prop :=
  ∀ {q : ℕ} (ξ : DirichletCharacter ℂ q) (f : ArithmeticSequence),
    CoprimeMultiplicative f → (∃ n : ℕ, 0 < n ∧ f n ≠ 0) →
    ∀ (τ : ℝ) (p : ℕ), localCoefficient ξ f τ p 0 = 1

def localFactorBoundStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q) (f : ArithmeticSequence),
    OneBounded f → ∀ (τ : ℝ) (p : ℕ) [Fact p.Prime] (atZero : ℂ),
    ‖atZero‖ ≤ 1 → ∀ x, ‖localFactor ξ f τ p atZero x‖ ≤ 1

def localFactorMeasurableStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q) (f : ArithmeticSequence)
    (τ : ℝ) (p : ℕ) [Fact p.Prime] (atZero : ℂ),
    Measurable (localFactor ξ f τ p atZero)

def localDecompositionStatement : Prop :=
  ∀ (R : ℝ) {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q),
    ξ.IsPrimitive → (∀ p ∈ q.primeFactors, (p : ℝ) ≤ R) →
    ∀ (f : ArithmeticSequence), OneBounded f → CoprimeMultiplicative f →
    (∃ n : ℕ, 0 < n ∧ f n ≠ 0) →
    ∀ (τ : ℝ) (atZero : ℕ → ℂ), (∀ p ∈ primesUpTo R, ‖atZero p‖ ≤ 1) →
    ∀ n : ℕ, 0 < n →
    modelSequence R f ξ τ n * archimedeanTwist (-τ) n =
      ∏ p ∈ cutoffPrimes R,
        (letI : Fact p.val.Prime := ⟨p.property⟩; localFactor ξ f τ p.val (atZero p) (n : ℤ_[p.val]))

def localCubeStatement : Prop :=
  ∀ {j : ℕ} (p : ℕ) [Fact p.Prime] (b : ℤ_[p] → ℂ),
    Measurable b → (∀ x, ‖b x‖ ≤ 1) → ∀ (c : CubeDataSpec.CubeTuple j),
    Integrable (localCubeIntegrand p b c) (Compatible.haar p) ∧
    ‖localCubeIntegral p b c‖ ≤ 1

end
end LocalUniformity.PadicSpec
