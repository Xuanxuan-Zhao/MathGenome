import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CharacterDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Gram
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open scoped BigOperators ContDiff

namespace OrdinaryV89

noncomputable section

/-- The fixed exponent in the ordinary prime estimates, Section 27. -/
def rho0 : ℝ := 1 / 100000000

def thetaCircle : ℝ := 4 * rho0

/-- A width parameter for companion definitions that take half the width as an exponent. -/
def delta0 : ℝ := 2 * rho0

/-- The complex cutoffs used in the localized prime sum estimate. -/
def KernelCutoff (Φ : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧ tsupport Φ ⊆ Set.Ioo (1 / 2 : ℝ) 3

/-- The real cutoffs used for lists of twists, including the lower bound on `[1, 2]`. -/
abbrev GramCutoff := LocalUniformity.GramSpec.Cutoff

private def cutoffBump : ContDiffBump (3 / 2 : ℝ) where
  rIn := 1 / 2
  rOut := 3 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- A fixed real cutoff for Section 28. The list estimates can use any such cutoff. -/
def gramCutoff : ℝ → ℝ := cutoffBump

/-- `K_χ(P,w)`, with the positive frequency sign. -/
abbrev primeKernel (Φ : ℝ → ℂ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (P w : ℝ) : ℂ :=
  LocalUniformity.PrimeKernelSpec.primeSum Φ χ P w

/-- A list of twists at common positive modulus, with separation within each character. -/
def TwistList {q : ℕ} [NeZero q] {J : ℕ} (V : ℝ)
    (χ : Fin J → DirichletCharacter ℂ q) (t : Fin J → ℝ) : Prop :=
  0 ≤ V ∧ (∀ j, |t j| ≤ V) ∧
    ∀ j k, j ≠ k → χ j = χ k → 1 ≤ |t j - t k|

abbrev primeVector := @LocalUniformity.GramSpec.primeVector

/-- The inner product is conjugate-linear in its first argument. In applications
the second vector is supported on primes up to `3 * P`. -/
def primeInner (P : ℝ) (a w : ℕ → ℂ) : ℂ :=
  ∑ p ∈ LocalUniformity.primesUpTo (3 * P), star (a p) * w p

def kernelLog (q : ℕ) (V : ℝ) : ℝ :=
  Real.log (2 * (q : ℝ) * (3 + 2 * V))

/-- The error per Gram entry in Section 28. -/
def kernelError (P : ℝ) (q : ℕ) (V : ℝ) : ℝ :=
  P ^ (1 - 8 * rho0) * kernelLog q V

/-- The two extra size bounds for the sparse list estimates. -/
def SparseTwistList (P : ℝ) (q J : ℕ) (V : ℝ) : Prop :=
  kernelLog q V ≤ P ^ thetaCircle ∧ (J : ℝ) ≤ P ^ thetaCircle

/-- The standard band is `primeBand P false true`. Each endpoint has its own switch. -/
abbrev primeBand := LocalUniformity.GramSpec.primeBand

def primeBandCard (P : ℝ) (includeLeft includeRight : Bool) : ℕ :=
  (primeBand P includeLeft includeRight).card

abbrev bandSum (P : ℝ) (includeLeft includeRight : Bool) (c : ℕ → ℂ)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  LocalUniformity.GramSpec.bandSum P includeLeft includeRight c χ t

/-- The normalized prime average in the sparse list estimates. -/
def bandAverage (P : ℝ) (includeLeft includeRight : Bool) (c : ℕ → ℂ)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  bandSum P includeLeft includeRight c χ t / (primeBandCard P includeLeft includeRight : ℂ)

namespace KernelDefsSpec

abbrev exponentType := ℝ
abbrev kernelCutoffType := (ℝ → ℂ) → Prop
abbrev gramCutoffType := (ℝ → ℝ) → Prop
abbrev fixedCutoffType := ℝ → ℝ
abbrev primeKernelType :=
  (ℝ → ℂ) → ∀ {q : ℕ} [NeZero q], DirichletCharacter ℂ q → ℝ → ℝ → ℂ
abbrev twistListType :=
  ∀ {q : ℕ} [NeZero q] {J : ℕ}, ℝ → (Fin J → DirichletCharacter ℂ q) → (Fin J → ℝ) → Prop
abbrev primeVectorType := (ℝ → ℝ) → ℝ → ∀ {q : ℕ}, DirichletCharacter ℂ q → ℝ → ℕ → ℂ
abbrev primeInnerType := ℝ → (ℕ → ℂ) → (ℕ → ℂ) → ℂ
abbrev kernelLogType := ℕ → ℝ → ℝ
abbrev kernelErrorType := ℝ → ℕ → ℝ → ℝ
abbrev sparseTwistListType := ℝ → ℕ → ℕ → ℝ → Prop
abbrev primeBandType := ℝ → Bool → Bool → Finset ℕ
abbrev primeBandCardType := ℝ → Bool → Bool → ℕ
abbrev bandSumType :=
  ℝ → Bool → Bool → (ℕ → ℂ) → ∀ {q : ℕ} [NeZero q], DirichletCharacter ℂ q → ℝ → ℂ

def widthRhoStatement : Prop :=
  LocalUniformity.WidthSpec.rho0 delta0 = rho0

def gramCutoffValidStatement : Prop :=
  GramCutoff gramCutoff

def gramCutoffToKernelStatement : Prop :=
  ∀ Φ : ℝ → ℝ, GramCutoff Φ → KernelCutoff (fun x => (Φ x : ℂ))

def memPrimeBandStatement : Prop :=
  ∀ (P : ℝ) (l r : Bool) (p : ℕ),
    p ∈ primeBand P l r ↔ p.Prime ∧
      (if l then P ≤ (p : ℝ) else P < (p : ℝ)) ∧
      (if r then (p : ℝ) ≤ 2 * P else (p : ℝ) < 2 * P)

def primeInnerConjStatement : Prop :=
  ∀ (P : ℝ) (a w : ℕ → ℂ),
    primeInner P a w = star (∑ p ∈ LocalUniformity.primesUpTo (3 * P), a p * star (w p))

def primeKernelFiniteStatement : Prop :=
  ∀ Φ : ℝ → ℂ, KernelCutoff Φ →
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (P w : ℝ), 2 ≤ P →
      primeKernel Φ χ P w = ∑ p ∈ LocalUniformity.primesUpTo (3 * P),
        Φ ((p : ℝ) / P) * (Real.log p : ℂ) * χ p * LocalUniformity.GramSpec.twist p w

def gramEntryStatement : Prop :=
  ∀ Φ : ℝ → ℝ, GramCutoff Φ →
    ∀ {q : ℕ} [NeZero q] (χj χk : DirichletCharacter ℂ q) (P tj tk : ℝ), 2 ≤ P →
      primeInner P (primeVector Φ P χk tk) (primeVector Φ P χj tj) =
        primeKernel (fun x => (Φ x : ℂ)) (χj⁻¹ * χk) P (tk - tj)

def sparseKernelErrorStatement : Prop :=
  ∀ (P : ℝ) (q J : ℕ) (V : ℝ), 2 ≤ P → SparseTwistList P q J V →
    (J : ℝ) * kernelError P q V ≤ P

end KernelDefsSpec
end
end OrdinaryV89
