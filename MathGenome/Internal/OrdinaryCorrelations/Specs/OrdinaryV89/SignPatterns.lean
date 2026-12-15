import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineMoments
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SquarefreeDensity
import Mathlib.Data.ZMod.Basic

open Filter
open scoped BigOperators Topology

namespace OrdinaryV89.SignPatternsSpec

open SquarefreeDensitySpec

noncomputable section

universe v

/-- A common ordinary and moving logarithmic mean. -/
def HasMean (b : ArithmeticSequence) (z : ℂ) : Prop :=
  Tendsto (fun N : ℕ => prefixAverage (N : ℝ) b) atTop (𝓝 z) ∧
    UniformLogConvergence b z

def affineMomentsStatement : Prop :=
  ∀ {k : ℕ} (L : Fin k → AffineForm) (f : Fin k → ClassicalFactor) (e : Fin k → ℕ),
    (∀ i, 0 < e i) →
    let B : ArithmeticSequence := fun n =>
      affineProduct L (fun i m => (f i).sequence m ^ e i) (n : ℤ)
    let oddGroup := ∃ P ∈ primitiveGroups L, Odd (groupedExponent L e P)
    (oddGroup → OrdinaryClassicalSpec.ProductConclusion.{v} B ∧
      ∀ a : ArithmeticSequence, BoundedPeriodic a →
        UniformLogConvergence (fun n => a n * B n) 0) ∧
    ∀ (a : ArithmeticSequence) (D : ℕ),
      BoundedPeriodic a → 0 < D → (∀ n : ℕ, 0 < n → a (n + D) = a n) →
      (∀ i, (L i).content ∣ D) →
      HasMean (fun n => a n * B n)
        (if oddGroup then 0 else contentCoefficient L f e *
          densityMean (fun n => a n * contentWeight L f n) (moebiusGroups L f) D)

def shiftForm (h : ℤ) : AffineForm := ⟨1, h, Nat.one_pos⟩

/-- The two permissible nonzero signs. -/
def sign (s : Bool) : ℂ := if s then 1 else -1

def shifted (f : ClassicalFactor) (h : ℤ) (n : ℕ) : ℂ :=
  zeroExtend f.sequence (shiftForm h |>.eval n)

def shiftEuler {k : ℕ} (h : Fin k → ℤ) (I : Finset (Fin k)) : ℂ :=
  ((∏' p : ℕ, if p.Prime then
    1 - ((I.image (fun i => (h i : ZMod (p ^ 2)))).card : ℝ) / (p : ℝ) ^ 2
    else 1) : ℝ)

def liouvilleFrequencyStatement : Prop :=
  ∀ {k : ℕ} (h : Fin k → ℤ), Function.Injective h → ∀ σ : Fin k → Bool,
    HasMean (fun n => if ∀ i, shifted .liouville (h i) n = sign (σ i) then 1 else 0)
      ((2 : ℂ)⁻¹ ^ k)

def moebiusFrequencyStatement : Prop :=
  ∀ {k : ℕ} (h : Fin k → ℤ), Function.Injective h →
    ∀ (A : Finset (Fin k)) (σ : Fin k → Bool),
    HasMean (fun n => if ∀ i, shifted .moebius (h i) n =
        (if i ∈ A then sign (σ i) else 0) then 1 else 0)
      (((2 : ℂ)⁻¹ ^ A.card) *
        ∑ I ∈ Finset.univ.powerset.filter (fun I => A ⊆ I),
          (-1 : ℂ) ^ (I.card - A.card) * shiftEuler h I)

/-- Indices with nonzero exponent in a monomial, enumerated by a finite ordinal. -/
abbrev activeIndex {k : ℕ} (d : Fin k → Fin 3) :=
  {i : Fin k // d i ≠ 0}

def activeEnum {k : ℕ} (d : Fin k → Fin 3) :
    Fin (Fintype.card (activeIndex d)) ≃ activeIndex d :=
  (Fintype.equivFin _).symm

def monomial {k : ℕ} (L : Fin k → AffineForm) (f : Fin k → ClassicalFactor)
    (d : Fin k → Fin 3) : ArithmeticSequence := fun n =>
  ∏ i, zeroExtend (f i).sequence ((L i).eval n) ^ (d i : ℕ)

/-- Evaluate a monomial mean by deleting constant factors and using the affine moment formula. -/
def monomialMean {k : ℕ} (L : Fin k → AffineForm) (f : Fin k → ClassicalFactor)
    (d : Fin k → Fin 3) : ℂ :=
  let L' := fun j => L (activeEnum d j).val
  let f' := fun j => f (activeEnum d j).val
  let e := fun j => (d (activeEnum d j).val : ℕ)
  let D := ∏ j, (L' j).content
  if ∃ P ∈ primitiveGroups L', Odd (groupedExponent L' e P) then 0
  else contentCoefficient L' f' e *
    densityMean (fun n => contentWeight L' f' n) (moebiusGroups L' f') D

/-- Coefficients of the Lagrange indicators on the three possible values.
For positive affine arguments the Liouville coordinates use only the two signs. -/
def indicatorCoeff (z : Fin 3) (d : Fin 3) : ℂ :=
  if d = 0 then (if z = 0 then 1 else 0)
  else if d = 1 then (if z = 0 then 0 else if z = 1 then 1 / 2 else -1 / 2)
  else if z = 0 then -1 else 1 / 2

def indicatorValue (z : Fin 3) : ℂ :=
  if z = 0 then 0 else if z = 1 then 1 else -1

/-- Joint finite affine cylinder probabilities, with repetitions and mixed coordinates allowed. -/
def jointAffineLawsStatement : Prop :=
  ∀ {k : ℕ} (L : Fin k → AffineForm) (f : Fin k → ClassicalFactor)
    (z : Fin k → Fin 3),
    HasMean (fun n => if ∀ i, zeroExtend (f i).sequence ((L i).eval n) =
        indicatorValue (z i) then 1 else 0)
      (∑ d : Fin k → Fin 3, (∏ i, indicatorCoeff (z i) (d i)) * monomialMean L f d)

end
end OrdinaryV89.SignPatternsSpec
