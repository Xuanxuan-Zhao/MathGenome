import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSieveNorm
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZRadial
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZCount
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

open MeasureTheory
open scoped BigOperators ContDiff

namespace LocalUniformity.Eisenstein.SieveKernelSpec

noncomputable section
open Classical

/-- The absolute norm of an ideal, given by its index. -/
def q (I : Ideal Integer) : ℝ := Nat.card (Integer ⧸ I)

def IsSquarefree (I : NonzeroIdeal) : Prop := ∀ P, idealValuation P I ≤ 1

def Coprime (I J : Ideal Integer) : Prop := I ⊔ J = ⊤

def IsWeight (W : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ W ∧ Function.support W ⊆ Set.Icc (1 / 2) 3 ∧
    (∀ x, 0 ≤ W x) ∧ (∀ x ∈ Set.Icc 1 2, 1 ≤ W x)

/-- The squared-radius profile of the Fourier transform in trace normalization. -/
def dualWeight (W : ℝ → ℝ) : ℝ → ℂ :=
  RadialSpec.profile (fourier fun z => (W (normSquared z) : ℂ))

def pairCharacter (b c m : NonzeroIdeal) : ℂ :=
  quadraticSymbol b (normalizedGenerator m) * quadraticSymbol c (normalizedGenerator m)

/-- The two original columns and their residual factors after removing their gcd. -/
def ColumnPair {S : Set (Ideal Integer)} {N : ℝ} (n₁ n₂ : SieveNormSpec.Band S N)
    (d b c : NonzeroIdeal) : Prop :=
  n₁.val.val = d.val * b.val ∧ n₂.val.val = d.val * c.val ∧
    Coprime b.val c.val ∧ b ≠ c ∧
    QuadraticSpec.residue 4 (normalizedGenerator n₁.val) =
      QuadraticSpec.residue 4 (normalizedGenerator n₂.val)

def rowKernel (W : ℝ → ℝ) (M : ℝ) (d b c : NonzeroIdeal) : ℂ :=
  ∑ᶠ m : NonzeroIdeal, if Coprime m.val d.val then
    (W (q m.val / M) : ℂ) * pairCharacter b c m else 0

def dualKernel (W : ℝ → ℝ) (M : ℝ) (d b c : NonzeroIdeal) : ℂ :=
  let P := q b.val * q c.val
  (M / Real.sqrt P : ℝ) •
    ∑ᶠ e : NonzeroIdeal, if d.val ≤ e.val then
      ((idealMobius e : ℂ) * pairCharacter b c e / (q e.val : ℂ)) *
        (∑' j : NonzeroIdeal, pairCharacter b c j * dualWeight W (M * q j.val / (P * q e.val)))
      else 0

def poissonKernelStatement : Prop :=
  ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)), ValidExclusions moduli S →
    ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
    ∀ (W : ℝ → ℝ), IsWeight W →
    ∀ (n₁ n₂ : SieveNormSpec.Band S N) (d b c : NonzeroIdeal),
      ColumnPair n₁ n₂ d b c →
      (∀ e : NonzeroIdeal, d.val ≤ e.val →
        Summable fun j : NonzeroIdeal => pairCharacter b c j *
          dualWeight W (M * q j.val / (q b.val * q c.val * q e.val))) ∧
      rowKernel W M d b c = dualKernel W M d b c

def preliminaryBoundStatement : Prop :=
  ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)), ValidExclusions moduli S →
    EpsilonBound (fun X : Set.Ici (1 : ℝ) × Set.Ici (1 : ℝ) => 2 * X.1.val * X.2.val)
      (fun X => SieveNormSpec.sieveBoundValue S X.1.val X.2.val)
      (fun X => X.1.val + X.2.val ^ 2)

def squarefreeCutoff (M N : ℝ) : ℝ := N ^ 2 / (4 * M)

def retainsBandStatement : Prop :=
  ∀ (S : Set (Ideal Integer)) (M N : ℝ), 1 ≤ N → N ≤ M →
    ∀ m : SieveNormSpec.Band S M, squarefreeCutoff M N < q (idealSquarefreePart m.val)

def removedKernel (W : ℝ → ℝ) (M K : ℝ) (d b c : NonzeroIdeal) : ℂ :=
  ∑ᶠ m : NonzeroIdeal, if Coprime m.val d.val ∧ q (idealSquarefreePart m) ≤ K then
    (W (q m.val / M) : ℂ) * pairCharacter b c m else 0

def removedKernelStatement : Prop :=
  ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)), ValidExclusions moduli S →
    ∀ M N : ℝ, 1 ≤ N → N ≤ M →
    ∀ (W : ℝ → ℝ), IsWeight W →
    ∀ (n₁ n₂ : SieveNormSpec.Band S N) (d b c : NonzeroIdeal),
      ColumnPair n₁ n₂ d b c →
      let K := squarefreeCutoff M N
      removedKernel W M K d b c =
        ∑ᶠ a : NonzeroIdeal, if IsSquarefree a ∧ q a.val ≤ K ∧ Coprime a.val d.val then
          pairCharacter b c a *
            (∑ᶠ l : NonzeroIdeal, if Coprime l.val (b.val * c.val * d.val) then
              (W (q a.val * q l.val ^ 2 / M) : ℂ) else 0)
        else 0

def idealDensity : ℝ := Real.pi / (3 * Real.sqrt 3)

def radialSum (U : ℝ → ℂ) (Z : ℝ) : ℂ :=
  ∑' l : NonzeroIdeal, U ((q l.val / Z) ^ 2)

def radialMain (U : ℝ → ℂ) (Z : ℝ) : ℂ :=
  (idealDensity * Z) • (∫ t : ℝ in Set.Ioi 0, U (t ^ 2))

/-- Differentiating in the logarithm of the scale gives the logarithmic derivatives. -/
def radialSumStatement : Prop :=
  ∀ (W : ℝ → ℝ), IsWeight W →
    ∀ U : ℝ → ℂ, (U = (fun x => (W x : ℂ)) ∨ U = dualWeight W) →
    (∀ Z : ℝ, 0 < Z → Summable fun l : NonzeroIdeal => U ((q l.val / Z) ^ 2)) ∧
    ContDiff ℝ ∞ (fun u : ℝ => radialSum U (Real.exp u)) ∧
    (∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ,
      ‖iteratedDeriv k (fun v => radialSum U (Real.exp v) - radialMain U (Real.exp v)) u‖
        ≤ C * min 1 (Real.exp u)) ∧
    (∀ (k : ℕ) (A : ℝ), 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, u < 0 →
      ‖iteratedDeriv k (fun v => radialSum U (Real.exp v)) u‖ ≤ C * Real.exp (A * u))

/-- The product of the local coprimality densities. -/
def eulerDensity (I : NonzeroIdeal) : ℝ :=
  ∏ᶠ P : Ideal Integer, if 0 < idealValuation P I then 1 - (q P)⁻¹ else 1

/-- The squarefree part of a product, expressed by its prime exponents. -/
def squarefreeProduct (I J : NonzeroIdeal) : Ideal Integer :=
  ∏ᶠ P : Ideal Integer, P ^ ((idealValuation P I + idealValuation P J) % 2)

def dualCoefficient (d bc a' : NonzeroIdeal) : ℝ :=
  eulerDensity bc *
    (∑ᶠ e : NonzeroIdeal, if d.val ≤ e.val then
      (idealMobius e : ℝ) * Real.sqrt (q a'.val / (q (squarefreeProduct a' e) * q e.val))
      else 0)

def directCoefficient (d bcd a' : NonzeroIdeal) : ℝ :=
  if Coprime a'.val d.val then eulerDensity bcd else 0

/-- Equality of the local main-term coefficients, including the vanishing case. -/
def mainCoefficientStatement : Prop :=
  ∀ (d bc bcd a' : NonzeroIdeal), IsSquarefree d → IsSquarefree a' →
    bcd.val = bc.val * d.val → Coprime bc.val d.val →
    dualCoefficient d bc a' = directCoefficient d bcd a'

/-- The direct and retained dual terms agree pointwise after grouping by a'
and replacing the square sums by their main integrals. Summing this identity
over squarefree a' of norm at most K gives the exact cancellation. -/
def mainCancellationStatement : Prop :=
  ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)), ValidExclusions moduli S →
    ∀ M N : ℝ, 1 ≤ N → N ≤ M →
    ∀ (W : ℝ → ℝ), IsWeight W →
    ∀ (n₁ n₂ : SieveNormSpec.Band S N) (d b c bc bcd a' : NonzeroIdeal),
      ColumnPair n₁ n₂ d b c → bc.val = b.val * c.val → bcd.val = bc.val * d.val →
      IsSquarefree a' → q a'.val ≤ squarefreeCutoff M N →
      pairCharacter b c a' * (dualCoefficient d bc a' : ℂ) *
        radialMain (dualWeight W) (Real.sqrt (M / q a'.val)) =
      pairCharacter b c a' * (directCoefficient d bcd a' : ℂ) *
        radialMain (fun x => (W x : ℂ)) (Real.sqrt (M / q a'.val))

/-- The main terms in the retained dual sum and the removed direct sum agree
before the squarefree indices of the dual sum have been reindexed. -/
def retainedMainEqualityStatement : Prop :=
  ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)), ValidExclusions moduli S →
    ∀ (M N : ℝ), 0 < M → ∀ (W : ℝ → ℝ), IsWeight W →
    ∀ (n₁ n₂ : SieveNormSpec.Band S N) (d b c bc bcd : NonzeroIdeal),
      ColumnPair n₁ n₂ d b c → bc.val = b.val * c.val → bcd.val = bc.val * d.val →
      ∀ K : ℝ,
      let P := q b.val * q c.val
      (∑ᶠ e : NonzeroIdeal, if d.val ≤ e.val then
        ∑ᶠ a : {a : NonzeroIdeal // IsSquarefree a},
          if q (squarefreeProduct a.val e) ≤ K then
            ((M / Real.sqrt P : ℝ) : ℂ) *
              ((idealMobius e : ℂ) * pairCharacter b c e / q e.val) *
              pairCharacter b c a.val *
              radialMain (dualWeight W) (Real.sqrt (P * q e.val / (M * q a.val.val))) *
              (eulerDensity bc : ℂ)
          else 0
        else 0) =
      ∑ᶠ a' : {a : NonzeroIdeal // IsSquarefree a},
        if q a'.val.val ≤ K then
          pairCharacter b c a'.val * (directCoefficient d bcd a'.val : ℂ) *
            radialMain (fun x => (W x : ℂ)) (Real.sqrt (M / q a'.val.val))
        else 0

end

end LocalUniformity.Eisenstein.SieveKernelSpec
