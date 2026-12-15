import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.PrimitiveForms
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.WindowDefs
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Filter
open scoped BigOperators Topology

namespace OrdinaryV89.SquarefreeDensitySpec

noncomputable section
open Classical

/-- Bad residues for at least one of the affine forms, with representatives in [0,p²). -/
def badResidues (J : Finset AffineForm) (p : ℕ) : Finset ℕ :=
  (Finset.range (p ^ 2)).filter fun r => ∃ L ∈ J, ((p : ℤ) ^ 2) ∣ L.eval r

def localFactor (J : Finset AffineForm) (p : ℕ) : ℝ :=
  1 - ((badResidues J p).card : ℝ) / (p : ℝ) ^ 2

/-- The constant term is one at composite indices and primes dividing D. -/
def eulerFactor (J : Finset AffineForm) (D p : ℕ) : ℝ :=
  if p.Prime ∧ ¬ p ∣ D then localFactor J p else 1

def primeTail (P : ℕ) : ℝ :=
  ∑' p : ℕ, if p.Prime ∧ P < p then 1 / (p : ℝ) ^ 2 else 0

def sieveWeight (a : ArithmeticSequence) (J : Finset AffineForm) (S : Finset ℕ) :
    ArithmeticSequence :=
  fun n => a n * ∏ p ∈ S, if ∃ L ∈ J, ((p : ℤ) ^ 2) ∣ L.eval n then 0 else 1

def squarefreeWeight (a : ArithmeticSequence) (J : Finset AffineForm) :
    ArithmeticSequence :=
  fun n => a n * ∏ L ∈ J, zeroExtend moebius (L.eval n) ^ 2

/-- Positive representatives are used because the periodic weight is specified on positive inputs. -/
def densityBase (a : ArithmeticSequence) (J : Finset AffineForm) (D : ℕ) : ℂ :=
  prefixAverage (D ^ 2 : ℕ) (sieveWeight a J D.primeFactors)

def densityMean (a : ArithmeticSequence) (J : Finset AffineForm) (D : ℕ) : ℂ :=
  densityBase a J D * ((∏' p : ℕ, eulerFactor J D p) : ℝ)

def lateExclusions (J : Finset AffineForm) (N P : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun n =>
    ∃ L ∈ J, 0 < L.eval n ∧ ∃ p : ℕ, p.Prime ∧ P < p ∧ ((p : ℤ) ^ 2) ∣ L.eval n

def badResiduesCardStatement : Prop :=
  ∀ (J : Finset AffineForm), (∀ L ∈ J, L.IsPrimitive) →
    ∀ p : ℕ, p.Prime → (badResidues J p).card ≤ J.card

def lateExclusionsBoundStatement : Prop :=
  ∀ (J : Finset AffineForm), (∀ L ∈ J, L.IsPrimitive) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N P : ℕ,
      ((lateExclusions J N P).card : ℝ) ≤
        (J.card : ℝ) * N * primeTail P + C * Real.sqrt N

def finiteSieveMeanStatement : Prop :=
  ∀ (a : ArithmeticSequence) (J : Finset AffineForm) (D : ℕ) (S : Finset ℕ),
    0 < D → (∀ n : ℕ, 0 < n → a (n + D) = a n) →
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ D) →
    let M := D ^ 2 * ∏ p ∈ S, p ^ 2
    let b := sieveWeight a J (D.primeFactors ∪ S)
    let z := densityBase a J D * ((∏ p ∈ S, localFactor J p) : ℝ)
    (∀ n : ℕ, 0 < n → b (n + M) = b n) ∧ prefixAverage (M : ℝ) b = z ∧
      Tendsto (fun N : ℕ => prefixAverage (N : ℝ) b) atTop (𝓝 z)

def squarefreeMeanStatement : Prop :=
  ∀ (a : ArithmeticSequence) (J : Finset AffineForm) (D : ℕ),
    0 < D → (∀ n : ℕ, 0 < n → a (n + D) = a n) →
    (∀ L ∈ J, L.IsPrimitive) →
    Multipliable (eulerFactor J D) ∧
      Tendsto (fun N : ℕ => prefixAverage (N : ℝ) (squarefreeWeight a J))
        atTop (𝓝 (densityMean a J D)) ∧
      UniformLogConvergence (squarefreeWeight a J) (densityMean a J D)

def evenAffineMeanStatement : Prop :=
  ∀ {k : ℕ} (L : Fin k → AffineForm) (f : Fin k → ClassicalFactor) (e : Fin k → ℕ)
    (a : ArithmeticSequence) (D : ℕ),
    BoundedPeriodic a → 0 < D → (∀ n : ℕ, 0 < n → a (n + D) = a n) →
    (∀ i, (L i).content ∣ D) → (∀ i, 0 < e i) →
    (∀ P ∈ primitiveGroups L, Even (groupedExponent L e P)) →
    let b : ArithmeticSequence := fun n =>
      a n * ∏ i, zeroExtend (f i).sequence ((L i).eval n) ^ e i
    let z := contentCoefficient L f e *
      densityMean (fun n => a n * contentWeight L f n) (moebiusGroups L f) D
    Tendsto (fun N : ℕ => prefixAverage (N : ℝ) b) atTop (𝓝 z) ∧
      UniformLogConvergence b z

def liouvilleDoubleStatement : Prop :=
  (∀ n : ℕ, 0 < n → liouville n * liouville (2 * n) = -1) ∧
  Tendsto (fun N : ℕ => prefixAverage (N : ℝ) (fun n => liouville n * liouville (2 * n)))
    atTop (𝓝 (-1)) ∧
  UniformLogConvergence (fun n => liouville n * liouville (2 * n)) (-1)

def moebiusDoubleStatement : Prop :=
  let b : ArithmeticSequence := fun n => moebius n * moebius (2 * n)
  let z : ℂ := ((-(1 : ℝ) / 2) *
    ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / (p : ℝ) ^ 2 else 1 : ℝ)
  (∀ n : ℕ, 0 < n → b n = -(if 2 ∣ n then 0 else 1) * moebius n ^ 2) ∧
    Tendsto (fun N : ℕ => prefixAverage (N : ℝ) b) atTop (𝓝 z) ∧
    UniformLogConvergence b z

end
end OrdinaryV89.SquarefreeDensitySpec
