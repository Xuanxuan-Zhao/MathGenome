import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZQuadratic

namespace LocalUniformity.Eisenstein.SieveNormSpec

noncomputable section

/-- Good squarefree nonzero ideals in the half-open norm interval `[X, 2X)`. -/
def Band (S : Set (Ideal Integer)) (X : ℝ) :=
  {I : NonzeroIdeal // IsGood S I.val ∧ (∀ P, idealValuation P I ≤ 1) ∧
    InDyadicBand X (idealNorm I : ℝ)}

/-- The matrix entry in row `m` and column `n`, using the chosen generator. -/
def entry {S : Set (Ideal Integer)} {M N : ℝ} (m : Band S M) (n : Band S N) : ℂ :=
  quadraticSymbol n.val (normalizedGenerator m.val)

def mass {S : Set (Ideal Integer)} {N : ℝ} (z : Band S N → ℂ) : ℝ :=
  ∑ᶠ n, ‖z n‖ ^ 2

def outputMass {S : Set (Ideal Integer)} {M N : ℝ} (z : Band S N → ℂ) : ℝ :=
  ∑ᶠ m : Band S M, ‖∑ᶠ n, z n * entry m n‖ ^ 2

def IsBound (S : Set (Ideal Integer)) (M N b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ z : Band S N → ℂ, outputMass (M := M) z ≤ b * mass z

def sieveBoundType := Set (Ideal Integer) → ℝ → ℝ → ℝ

/-- The least nonnegative squared operator bound, including empty bands. -/
def sieveBoundValue : sieveBoundType :=
  fun S M N => sInf {b | IsBound S M N b}

def leastBoundStatement : Prop :=
  ∀ (S : Set (Ideal Integer)) (M N : ℝ), 1 ≤ M → 1 ≤ N →
    IsLeast {b | IsBound S M N b} (sieveBoundValue S M N)

def symmetryStatement : Prop :=
  ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)), ValidExclusions moduli S →
    ∃ C : ℝ, 0 < C ∧ ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
      sieveBoundValue S M N ≤ C * sieveBoundValue S N M

end

end LocalUniformity.Eisenstein.SieveNormSpec
