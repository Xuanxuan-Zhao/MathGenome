import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SignPatterns

open Filter
open scoped BigOperators Topology

namespace ShiftLimits.Classical.AffineMomentsSpec

open OrdinaryV89 SquarefreeDensitySpec

noncomputable section
open _root_.Classical

universe v

/-- Positive-content decomposition, with unique primitive representatives of the
proportionality classes. -/
def primitiveDecompositionStatement : Prop :=
  (∀ L : AffineForm, L.primitivePart.IsPrimitive ∧
    ∃ hd : 0 < L.content, L.primitivePart.scale L.content hd = L) ∧
  (∀ (L P : AffineForm) (d : ℕ) (hd : 0 < d), P.IsPrimitive →
    P.scale d hd = L → d = L.content ∧ P = L.primitivePart) ∧
  ∀ L M : AffineForm, L.primitivePart = M.primitivePart ↔ L.ratio = M.ratio

/-- The content weight has any positive common multiple of the contents as a period. -/
def contentWeightPeriodicStatement : Prop :=
  ∀ {k : ℕ} (L : Fin k → AffineForm) (f : Fin k → ClassicalFactor),
    BoundedPeriodic (fun n : ℕ => contentWeight L f n) ∧
    ∀ D : ℕ, 0 < D → (∀ i, (L i).content ∣ D) →
      Function.Periodic (contentWeight L f) (D : ℤ)

/-- Removal of content at every integer where all original arguments are positive. -/
def removeContentStatement : Prop :=
  ∀ {k : ℕ} (L : Fin k → AffineForm) (f : Fin k → ClassicalFactor)
    (e : Fin k → ℕ) (n : ℤ), (∀ i, 0 < e i) → (∀ i, 0 < (L i).eval n) →
    (∏ i, zeroExtend (f i).sequence ((L i).eval n) ^ e i) =
      contentCoefficient L f e * contentWeight L f n *
        (∏ P ∈ moebiusGroups L f, zeroExtend moebius (P.eval n) ^ 2) *
        (∏ P ∈ (primitiveGroups L).filter (fun P => Odd (groupedExponent L e P)),
          zeroExtend liouville (P.eval n))

/-- The positive representatives 1 through D² give one complete residue system.
At primes dividing D, the indicator is one exactly when no form in J
has value divisible by p². -/
def evenMomentValue {k : ℕ} (L : Fin k → AffineForm) (f : Fin k → ClassicalFactor)
    (e : Fin k → ℕ) (a : ArithmeticSequence) (D : ℕ) : ℂ :=
  let J := moebiusGroups L f
  contentCoefficient L f e *
    (prefixAverage (D ^ 2 : ℕ) (fun n => (a n * contentWeight L f n) *
        ∏ p ∈ D.primeFactors, if ∃ P ∈ J, ((p : ℤ) ^ 2) ∣ P.eval n then 0 else 1) *
      ((∏' p : ℕ, if p.Prime ∧ ¬ p ∣ D then
          1 - ((badResidues J p).card : ℝ) / (p : ℝ) ^ 2 else 1 : ℝ) : ℂ))

/-- Corollary 7.3 for all positive-slope forms, including proportional forms.
The odd case includes the full piecewise estimate (J), with the quantifiers of (M). -/
def affineMomentsStatement : Prop :=
  ∀ {k : ℕ} (L : Fin k → AffineForm) (f : Fin k → ClassicalFactor) (e : Fin k → ℕ),
    (∀ i, 0 < e i) →
    let B : ArithmeticSequence := fun n =>
      ∏ i, zeroExtend (f i).sequence ((L i).eval n) ^ e i
    let oddGroup := ∃ P ∈ primitiveGroups L, Odd (groupedExponent L e P)
    (oddGroup → M.{v} B ∧ ∀ a : ArithmeticSequence, BoundedPeriodic a →
      SignPatternsSpec.HasMean (fun n => a n * B n) 0) ∧
    ∀ (a : ArithmeticSequence) (D : ℕ),
      BoundedPeriodic a → 0 < D → (∀ n : ℕ, 0 < n → a (n + D) = a n) →
      (∀ i, (L i).content ∣ D) →
      SignPatternsSpec.HasMean (fun n => a n * B n)
        (if oddGroup then 0 else evenMomentValue L f e a D)

/-- The root count and the uniform square-root error at positive affine arguments. -/
def squarefreeCountsStatement : Prop :=
  ∀ (J : Finset AffineForm), (∀ L ∈ J, L.IsPrimitive) →
    (∀ p : ℕ, p.Prime → (badResidues J p).card ≤ J.card) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N P : ℕ,
      ((lateExclusions J N P).card : ℝ) ≤ (J.card : ℝ) * N * primeTail P + C * Real.sqrt N

def liouvilleDoubleStatement : Prop :=
  (∀ n : ℕ, 0 < n → liouville n * liouville (2 * n) = -1) ∧
    SignPatternsSpec.HasMean (fun n => liouville n * liouville (2 * n)) (-1)

def moebiusDoubleStatement : Prop :=
  let b : ArithmeticSequence := fun n => moebius n * moebius (2 * n)
  let z : ℂ := ((-(1 : ℝ) / 2) *
    ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / (p : ℝ) ^ 2 else 1 : ℝ)
  (∀ n : ℕ, 0 < n → b n = -(if 2 ∣ n then 0 else 1) * moebius n ^ 2) ∧
    SignPatternsSpec.HasMean b z

end
end ShiftLimits.Classical.AffineMomentsSpec
