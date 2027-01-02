import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C02_10

namespace PC2D1.FND05.Rows

def pack (B n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ Finset.range n, f i * B ^ i
def units (B n : ℕ) := ∑ i ∈ Finset.range n, B ^ i
def digit (B X i : ℕ) := X / B ^ i % B

namespace Expected

def units_eq : Prop :=
  ∀ B n : ℕ, 1 < B → units B n = (B ^ n - 1) / (B - 1)

def columnMask : Prop :=
  ∀ (b n X : ℕ), 2 ≤ b →
    let B := 2 ^ b
    BitIncluded X ((B / 2 - 1) * units B n) ↔
      ∃ f, X = pack B n f ∧ ∀ i < n, f i < B / 2

def selectorMask : Prop :=
  ∀ (b n S : ℕ), 2 ≤ b →
    let B := 2 ^ b
    BitIncluded S (units B n) ↔ ∃ s, S = pack B n s ∧ ∀ i < n, s i ≤ 1

def readDigit : Prop :=
  ∀ (B n : ℕ) (f : ℕ → ℕ), 1 < B → (∀ i < n, f i < B) →
    ∀ i < n, digit B (pack B n f) i = f i

def align : Prop :=
  ∀ (B t : ℕ) (f : ℕ → ℕ), 1 < B → (∀ i ≤ t, f i < B) →
    let X := pack B (t+1) f
    X % B = f 0 ∧ X / B ^ t = f t ∧ X % B ^ t = pack B t f ∧
    X / B = pack B t (fun i => f (i+1))

def partition : Prop :=
  ∀ {E : Type} [Fintype E] (b n : ℕ) (s : E → ℕ → ℕ), 2 ≤ b →
    (∀ e i, i < n → s e i ≤ 1) →
    let B := 2 ^ b
    let S := fun e => pack B n (s e)
    (Pairwise (fun e d => S e &&& S d = 0) ∧ ∑ e, S e = units B n) ↔
      ∀ i < n, ∃! e, s e i = 1

def selectRows : Prop :=
  ∀ (b n : ℕ) (f s : ℕ → ℕ), 2 ≤ b →
    let B := 2 ^ b
    (∀ i < n, f i < B) → (∀ i < n, s i ≤ 1) →
    pack B n f &&& ((B - 1) * pack B n s) = pack B n (fun i => f i * s i)

def increment : Prop :=
  ∀ (B n : ℕ) (f s : ℕ → ℕ), 4 ≤ B →
    (∀ i < n, f i < B / 2) → (∀ i < n, s i ≤ 1) →
    let X := pack B n (fun i => f i * s i) + pack B n s
    X = pack B n (fun i => (f i + 1) * s i) ∧
      ∀ i < n, (f i + 1) * s i < B ∧ digit B X i = (f i + 1) * s i

end Expected
end PC2D1.FND05.Rows
