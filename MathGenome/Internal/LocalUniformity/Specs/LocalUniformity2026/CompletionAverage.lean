import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Box

open scoped BigOperators

namespace LocalUniformity.CompletionAverageSpec

noncomputable section

abbrev Draw (k : ℕ) (I : ShortInterval) := Fin k → ↥I.integers

/-- Independent uniform draws of two interval points per coordinate induce the triangular law. -/
def average (k : ℕ) (I : ShortInterval) (f : CubeVertex k → ℤ → ℂ) (n : ℤ) : ℂ :=
  finiteAverage (Finset.univ : Finset (Draw k I × Draw k I)) fun uv =>
    ∏ ω ∈ (Finset.univ : Finset (CubeVertex k)).erase ∅,
      f ω (CubeSpec.position n (fun i => (uv.1 i : ℤ) - (uv.2 i : ℤ)) ω)

/-- The extension `[-kT,(k+1)T]` in coordinates in which the interval begins at one. -/
def extension (k : ℕ) (I : ShortInterval) : Finset ℤ :=
  Finset.Icc (⌊I.v⌋ - (k : ℤ) * I.integers.card)
    (⌊I.v⌋ + ((k : ℤ) + 1) * I.integers.card)

def modulus (k : ℕ) (I : ShortInterval) : ℕ := (4 * k + 4) * I.integers.card

def bound (k : ℕ) : ℝ := (4 * (k : ℝ) + 4) ^ (k + 1)

def BoundedTensor {k : ℕ} (I : ShortInterval) (f : CubeVertex k → ℤ → ℂ) : Prop :=
  ∀ ω : CubeVertex k, ω ≠ ∅ → ∀ n ∈ extension k I, ‖f ω n‖ ≤ 1

def noWrapStatement : Prop :=
  ∀ (k : ℕ) (I : ShortInterval) (b : ℤ → ℂ) [NeZero (modulus k I)],
    2 ≤ k → I.integers.Nonempty →
    CubeSpec.groupGowers k (BoxSpec.cyclicExtend (modulus k I) I.integers b) =
      CubeSpec.groupGowers k (BoxSpec.cyclicExtend (modulus k I) I.integers (fun _ => 1)) *
        CubeSpec.intervalGowers k I b

def tensorStatement : Prop :=
  ∀ (k : ℕ) (I : ShortInterval) (b : ℤ → ℂ) (f : CubeVertex k → ℤ → ℂ),
    2 ≤ k → BoundedTensor I f →
    ‖finiteAverage I.integers (fun n => b n * average k I f n)‖ ≤
      bound k * CubeSpec.intervalGowers k I b

def realLengthStatement : Prop :=
  ∀ (k : ℕ) (I : ShortInterval) (b : ℤ → ℂ) (f : CubeVertex k → ℤ → ℂ),
    2 ≤ k → 0 < I.length → BoundedTensor I f →
    ‖I.average (fun n => b n * average k I f n)‖ ≤
      (I.integers.card : ℝ) / I.length * bound k * CubeSpec.intervalGowers k I b

/-- A pointwise approximation using the same draws for every tensor gives the
corresponding estimate for the omitted-corner observable. -/
def approximationStatement : Prop :=
  ∀ (k : ℕ) (I : ShortInterval) (b B : ℤ → ℂ) (M : ℕ)
    (f : Fin M → CubeVertex k → ℤ → ℂ) (ζ : ℝ),
    2 ≤ k → 0 < I.length → 0 ≤ ζ → (∀ t, BoundedTensor I (f t)) →
    (∀ n ∈ I.integers, ∀ uv : Draw k I × Draw k I,
      ‖B n - ∑ t, ∏ ω ∈ (Finset.univ : Finset (CubeVertex k)).erase ∅,
        f t ω (CubeSpec.position n (fun i => (uv.1 i : ℤ) - (uv.2 i : ℤ)) ω)‖ ≤ ζ) →
    ‖I.average (fun n => b n * B n)‖ ≤
      ζ * ((∑ n ∈ I.integers, ‖b n‖) / I.length) +
        (M : ℝ) * ((I.integers.card : ℝ) / I.length * bound k *
          CubeSpec.intervalGowers k I b)

end

end LocalUniformity.CompletionAverageSpec
