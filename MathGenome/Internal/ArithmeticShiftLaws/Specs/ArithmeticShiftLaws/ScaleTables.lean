import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RetainedModule
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ResidueQuotient
import Mathlib.Algebra.BigOperators.Finprod

open Filter MeasureTheory
open scoped ENNReal Topology
open ArithmeticShiftLaws.ResidueSpecs ArithmeticShiftLaws.ResidueQuotientSpec

namespace ArithmeticShiftLaws.ScaleTablesSpec

noncomputable section
open CoreSpec RetainedModuleSpec
open scoped Classical

variable {A : Type*} [CommRing A] [Algebra ℂ A]
  {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W)

/-- The removed local label at each prime, read at its exact valuation. -/
def removedFactor (z : profiniteIntValue) (p : Nat.Primes) : B D G :=
  R D G (p.val ^ valuationValue p z)

/-- The product of the removed labels, with the finprod default off finite support. -/
def residueRemoved (z : profiniteIntValue) : B D G :=
  ∏ᶠ p : Nat.Primes, removedFactor D G z p

abbrev residueRemovedType := type_of% @residueRemoved

/-- A total extension taking the unit value of a label wherever it is a unit. -/
def unitValue (a : B D G) : (B D G)ˣ :=
  if h : IsUnit a then h.unit else 1

/-- The original denominator is the gate, even when the pair is reducible. -/
def scaleRatio (c d : ℕ) [NeZero d] (z : Divisible d) : (B D G)ˣ :=
  ∏ p ∈ (c * d).primeFactors.attach,
    let q : Nat.Primes := ⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩
    unitValue D G (H D G (q.val ^ valuationValue q (rescale c d z))) /
      unitValue D G (H D G (q.val ^ valuationValue q z.val))

abbrev scaleRatioType := type_of% @scaleRatio

/-- The finite prime part of an exact residue argument. -/
def residuePrimePart (Q : Finset Nat.Primes) (z : profiniteIntValue) : ℕ :=
  ∏ p ∈ Q, p.val ^ valuationValue p z

abbrev residuePrimePartType := type_of% residuePrimePart

def tailEvent (y : ℕ) : Set profiniteIntValue :=
  {z | ∃ p : Nat.Primes, y < p.val ∧ removedFactor D G z p ≠ 1}

def tailWeight (y : ℕ) : ℝ≥0∞ :=
  (∑ j : Retained D G, ∑' p : ℕ, if y < p then
      ENNReal.ofReal (LocalLabelsSpec.zeroPrimeWeight (D.character j.val) G p) else 0) +
    ∑' p : ℕ, if y < p then ENNReal.ofReal (LocalLabelsSpec.primeSquareWeight p) else 0

def tailWeightType := type_of% @tailWeight

def tailBoundStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] {W : Subalgebra ℂ A}
    (D : LocalFactorDecomposition W) (G : ℕ → W), IsMultiplicative G →
    ∀ y : ℕ, haarValue (tailEvent D G y) ≤ tailWeight D G y ∧
      ∀ N (hN : 0 < N),
        (uniformPrefix N hN : Measure ℕ) ((fun n : ℕ => (n : profiniteIntValue)) ⁻¹'
          tailEvent D G y) ≤ tailWeight D G y

def finiteSupportStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] {W : Subalgebra ℂ A}
    (D : LocalFactorDecomposition W) (G : ℕ → W), IsMultiplicative G →
    ∀ᵐ z ∂haarValue, (Function.mulSupport (removedFactor D G z)).Finite

def removedNatStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] {W : Subalgebra ℂ A}
    (D : LocalFactorDecomposition W) (G : ℕ → W), IsMultiplicative G →
    ∀ n : ℕ, 0 < n → residueRemoved D G (n : profiniteIntValue) = R D G n

def primePartNatStatement : Prop :=
  ∀ (Q : Finset Nat.Primes) (n : ℕ),
    residuePrimePart Q (n : profiniteIntValue) = primePart (Q.image (fun p : Nat.Primes => p.val)) n

def ratioNatStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] {W : Subalgebra ℂ A}
    (D : LocalFactorDecomposition W) (G : ℕ → W), IsMultiplicative G →
    ∀ (c d n : ℕ) [NeZero d], 0 < c → 0 < n → ∀ (h : d ∣ n),
      let z : Divisible d := ⟨(n : profiniteIntValue), by
        change residueValue d (n : profiniteIntValue) = 0
        rw [map_natCast]
        exact (ZMod.natCast_eq_zero_iff n d).mpr h⟩
      scaleRatio D G c d z = unitValue D G (H D G (c * (n / d))) /
        unitValue D G (H D G n)

/-- The positive argument on the gate retains the fixed integer shift. -/
def discardedException (f : ℕ → A) (c d : ℕ) (h : ℤ) : Set ℕ :=
  {n | 0 < (n : ℤ) + h ∧ d ∣ ((n : ℤ) + h).toNat ∧
    f (c * (((n : ℤ) + h).toNat / d)) ≠ 0}

def discardedVanishesStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] {W : Subalgebra ℂ A}
    (D : LocalFactorDecomposition W) (G : ℕ → W), IsMultiplicative G →
    ∀ j : Fin D.count, ¬ Summable (LocalLabelsSpec.zeroPrimeWeight (D.character j) G) →
    ∀ (N : ℕ → ℕ) (hN : IsCutoffSequence N) (c d C : ℕ+) (h : ℤ),
      Tendsto (fun i =>
        (uniformPrefix (C.val * N i) (Nat.mul_pos C.pos (hN.1 i)) : Measure ℕ)
          (discardedException (D.project j ∘ G) c.val d.val h))
        atTop (𝓝 0)

def tableException (c d : ℕ) [NeZero d] (Q : Finset Nat.Primes) (m : ℕ) [NeZero m]
    (table : ZMod m → (B D G)ˣ × ℕ × B D G) : Set profiniteIntValue :=
  {z | ∃ h : dividesValue d z,
    let z' := rescale c d ⟨z, h⟩
    table (residueValue m z) ≠
      (scaleRatio D G c d ⟨z, h⟩, residuePrimePart Q z', residueRemoved D G z')}

/-- A common finite table gives exact agreement both on Haar residues and at
positive shifted arguments sampled on any fixed enlarged prefix. -/
def finiteTablesStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] {W : Subalgebra ℂ A}
    (D : LocalFactorDecomposition W) (G : ℕ → W), IsMultiplicative G →
    ∀ (c d : ℕ) [NeZero c] [NeZero d] (Q : Finset Nat.Primes)
      (h : ℤ) (ε : ℝ≥0∞), 0 < ε →
      ∃ (m : ℕ) (hm : NeZero m) (table : ZMod m → (B D G)ˣ × ℕ × B D G)
        (bad : Set profiniteIntValue),
        letI := hm
        d ∣ m ∧ MeasurableSet bad ∧ tableException D G c d Q m table ⊆ bad ∧
          haarValue bad < ε ∧
          ∀ N (hN : 0 < N),
            (uniformPrefix N hN : Measure ℕ)
              {n | 0 < (n : ℤ) + h ∧ translateValue h (n : profiniteIntValue) ∈ bad} < ε

end
end ArithmeticShiftLaws.ScaleTablesSpec
