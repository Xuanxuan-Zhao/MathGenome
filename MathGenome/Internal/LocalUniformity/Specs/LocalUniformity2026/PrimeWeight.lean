import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Box
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PrimeBand

namespace LocalUniformity.PrimeWeightSpec

def multiplierType := (k : ℕ) → (Fin (k + 1) → ℕ) → ℕ
def modulusType := (k : ℕ) → (Fin (k + 1) → ℕ) → ℕ → ℕ
def weightType := (S H : ℕ) → ZMod S → ℂ
def wordIntervalType := ℕ → ShortInterval

/-- The multiplier in the cyclic embedding of the prime-step word. -/
def multiplier (k : ℕ) (B : Fin (k + 1) → ℕ) : ℕ :=
  B 0 * ∏ i : Fin k, Int.natAbs ((B i.succ : ℤ) - (B 0 : ℤ))

/-- The order of the cyclic group used for a word of length `L`. -/
def modulus (k : ℕ) (B : Fin (k + 1) → ℕ) (L : ℕ) : ℕ :=
  (4 * multiplier k B * L).succ

instance modulusNeZero (k : ℕ) (B : Fin (k + 1) → ℕ) (L : ℕ) :
    NeZero (modulus k B L) := ⟨Nat.succ_ne_zero _⟩

/-- The prime-band indicator on least nonnegative representatives, with probability normalization. -/
noncomputable def weight (S H : ℕ) (y : ZMod S) : ℂ :=
  if y.val ∈ primeBand H then (S : ℂ) / (primeBandCount H : ℂ) else 0

/-- The interval representing the positions of a word of length `L`. -/
def wordInterval (L : ℕ) : ShortInterval := ⟨0, L⟩

def uniformBoundStatement : Prop :=
  ∀ (k A : ℕ) (B : Fin (k + 1) → ℕ) (C : ℕ), PrimeWordCoefficients A B C →
    ∃ D : ℝ, 0 ≤ D ∧ ∀ H : ℕ, PrimeBandAdmissible H →
      let S := modulus k B (primeWordLength C H)
      CubeSpec.groupGowers (k + 2) (weight S H) ≤ D

def wordCubeLiftStatement : Prop :=
  ∀ (k A : ℕ) (B : Fin (k + 1) → ℕ) (C H : ℕ), PrimeWordCoefficients A B C →
    PrimeBandAdmissible H →
    let I := wordInterval (primeWordLength C H)
    let S := modulus k B (primeWordLength C H)
    ∀ (x : ZMod S) (h : Fin (k + 2) → ZMod S),
      (∀ ω : CubeVertex (k + 2), ∃ n ∈ I.integers, (n : ZMod S) = CubeSpec.position x h ω) →
      ∃! c : ℤ × (Fin (k + 2) → ℤ), c ∈ CubeSpec.intervalCubes (k + 2) I ∧
        (c.1 : ZMod S) = x ∧ ∀ i, (c.2 i : ZMod S) = h i

def wordExtensionBoundStatement : Prop :=
  ∀ (k A : ℕ) (B : Fin (k + 1) → ℕ) (C H : ℕ), PrimeWordCoefficients A B C →
    PrimeBandAdmissible H →
    let I := wordInterval (primeWordLength C H)
    let S := modulus k B (primeWordLength C H)
    ∀ b : IntegerSequence,
      CubeSpec.groupGowers (k + 2) (BoxSpec.cyclicExtend S I.integers b) ≤
        CubeSpec.intervalGowers (k + 2) I b

end LocalUniformity.PrimeWeightSpec
