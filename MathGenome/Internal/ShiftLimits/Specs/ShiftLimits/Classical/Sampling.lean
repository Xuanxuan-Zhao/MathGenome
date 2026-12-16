import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApResidueLaws
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApPadicRoots

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Specs.ShiftLimits.Classical.Sampling

open _root_.OrdinaryV89 LocalUniformity.Compatible
open Specs.OrdinaryV89.ApSampling

/-- Lebesgue probability on the half-open unit interval. -/
def uniformInput : Prop := IsProbabilityMeasure unitLaw

def dyadicCells : Prop := Specs.OrdinaryV89.ApSampling.dyadicCells
def dyadicConvention : Prop := Specs.OrdinaryV89.ApSampling.dyadicConvention
def independentFairDigits : Prop := Specs.OrdinaryV89.ApSampling.independentFairDigits
def binaryReconstruction : Prop := Specs.OrdinaryV89.ApSampling.binaryReconstruction

def independentUniformStreams : Prop :=
  Specs.OrdinaryV89.ApSampling.independentUniformStreams

/-- Pairing partitions the positions into one infinite block for each output. -/
def countablyManyUniforms : Prop :=
  (∀ i, Measurable (uniformStream Nat.pairEquiv i)) ∧
  (∀ i x, uniformStream Nat.pairEquiv i x ∈ Ico 0 1) ∧
  iIndepFun (uniformStream Nat.pairEquiv) unitLaw ∧
  ∀ i, unitLaw.map (uniformStream Nat.pairEquiv i) = unitLaw

def countableSampling : Prop := Specs.OrdinaryV89.ApSampling.countableSampling
def finiteSampling : Prop := Specs.OrdinaryV89.ApSampling.finiteSampling
def independentSamples : Prop := Specs.OrdinaryV89.ApSampling.independentSamples
/-- Each draw may use its own finite alphabet and probability vector. -/
def independentFiniteSamples : Prop :=
  ∀ {ι : Type} (positions : ι × ℕ → ℕ), Function.Injective positions →
    ∀ (m : ι → ℕ) (w : (i : ι) → Fin (m i + 1) → ℝ),
      (∀ i a, 0 ≤ w i a) → (∀ i, ∑ a, w i a = 1) →
      let X := fun i x => sampleFinite (w i) (uniformStream positions i x)
      (∀ i, Measurable (X i)) ∧ iIndepFun X unitLaw ∧
      ∀ i a, (unitLaw.map (X i)) {a} = ENNReal.ofReal (w i a)

def independentPrimeDigits : Prop := Specs.OrdinaryV89.ApSampling.independentPrimeDigits

def primeDigitSampling : Prop := ApResidueLawsSpec.digitSamplingStatement

/-- The p-adic outputs of the joint digit construction are independent and
each individual output has the corresponding normalized local Haar law. -/
def primeHaarSamples : Prop :=
  ∃ (X : (i : Nat.Primes × ℕ) → ℝ → Fin i.1.val)
    (e : (p : Nat.Primes) → (ℕ → Fin p.val) ≃ᵐ PrimeIntegers p),
    (∀ i, Measurable (X i)) ∧ iIndepFun X unitLaw ∧
    (∀ i (a : Fin i.1.val), (unitLaw.map (X i)) {a} = (i.1.val : ℝ≥0∞)⁻¹) ∧
    (∀ (p : Nat.Primes) (d : ℕ → Fin p.val) (m : ℕ),
      residue p.val m (e p d) = ApPadicSpec.prefixResidue p.val m (fun i => d i)) ∧
    let Z := fun (p : Nat.Primes) (x : ℝ) => e p (fun n => X (p, n) x)
    (∀ p, Measurable (Z p)) ∧ iIndepFun Z unitLaw ∧
    ∀ p, unitLaw.map (Z p) = haar p.val

def digitLawHaar : Prop := ApPadicSpec.digitLawHaarStatement
def prefixResidueBijective : Prop := ApPadicSpec.prefixResidueBijectiveStatement
def haarProbability : Prop := ApPadicSpec.haarProbabilityStatement
def cylinderMass : Prop := ApPadicSpec.cylinderMassStatement
def haarInvariance : Prop := ApResidueLawsSpec.localInvarianceStatement

/-- The compatible families are exactly the images of unique p-adic integers.
Operations and the embedded integers reduce coordinatewise. -/
def compatibleResidues : Prop :=
  ApPadicSpec.residueCompatibleStatement ∧ ApPadicSpec.residueExistsUniqueStatement ∧
  ApPadicSpec.residueOperationsStatement ∧ ApPadicSpec.integerEmbeddingStatement ∧
  (∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (z : ℤ), residue p m (z : ℤ_[p]) = (z : ZMod (p ^ m))) ∧
  ApPadicSpec.domainStatement

def unitDecomposition : Prop := ApPadicSpec.unitDecompositionStatement

def localValuation : Prop :=
  ApPadicSpec.valuationDigitsStatement ∧ ApPadicSpec.valuationResidueStatement ∧
  ApPadicSpec.valuationMulStatement ∧ ApPadicSpec.valuationZeroStatement ∧
  ApPadicSpec.fractionValuationStatement ∧
  (∀ (p : ℕ) [Fact p.Prime], Padic.addValuation (0 : ℚ_[p]) = ⊤)

def singletonNull : Prop := ApPadicRootsSpec.singletonNullStatement
def finiteRoots : Prop := ApPadicRootsSpec.finiteRootsStatement
def polynomialNull : Prop := ApPadicRootsSpec.polynomialNullStatement
def congruenceMass : Prop := ApPadicRootsSpec.congruenceMassStatement

/-- The limit is in the depth at a fixed prime. Both Haar congruence
probabilities and the corresponding uniform residue counts tend to zero. -/
def congruenceLimit : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (d : ℕ) (P : MvPolynomial (Fin d) ℤ), P ≠ 0 →
    Tendsto (fun m => haarPower p d
      {x | residue p m (P.eval₂ (Int.castRingHom ℤ_[p]) x) = 0}) atTop (𝓝 0) ∧
    Tendsto (rootProportion p d P) atTop (𝓝 0) ∧
    Tendsto (fun m => (rootProportion p d P m).toReal) atTop (𝓝 0)

end Specs.ShiftLimits.Classical.Sampling
