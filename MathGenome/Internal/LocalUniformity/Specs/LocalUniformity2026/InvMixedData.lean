import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvMultidegreeData
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CubeForms

open scoped BigOperators

namespace LocalUniformity.InvMixedDataSpec

noncomputable section

/-- The coordinatewise multidegree bound `(1,t)`, with the shift coordinate first. -/
def twoVariableDegree (t : ℕ) : InvMultidegreeDataSpec.DegreeSet 2 :=
  InvMultidegreeDataSpec.tupleDegreeSet ![1, t]

/-- Evaluate the scalar test at the integer shift and base. -/
def integerEval {G : NilpotentLieGroup} {k t : ℕ} {M : FilteredNilmanifold G k}
    {L : InvMultidegreeDataSpec.Filtration G (twoVariableDegree t)}
    (φ : InvMultidegreeDataSpec.ScalarTest L M) (h n : ℤ) : ℂ :=
  φ.eval ![(h : ℝ), (n : ℝ)]

/-- The two factors share the base `n + z - y - y'`. -/
def mixedPhase (φ : ℤ → ℤ → ℂ) (h z y y' n : ℤ) : ℂ :=
  φ (h + y) (n + z - y - y') * conjugate (φ (h + y') (n + z - y - y'))

/-- The mixed difference with the duplicate variables fixed at `y₀,y₀'`. -/
def mixedDifference (φ : ℤ → ℤ → ℂ) (h z y₀ y₀' y y' n : ℤ) : ℂ :=
  mixedPhase φ h z y y' n *
    conjugate (mixedPhase φ h z y₀ y' n * mixedPhase φ h z y y₀' n) *
    mixedPhase φ h z y₀ y₀' n

/-- The exponent of conjugation in the source is `j - |ω|` at vertex `ω`. -/
def mixedCubeProduct {j : ℕ} (B : ℤ → ℂ) (n : ℤ) (u : Fin j → ℤ) : ℂ :=
  ∏ ω : CubeVertex j,
    let value := B (CubeSpec.position n u ω)
    if Even (j - ω.card) then value else conjugate value

/-- Uniform average over two integer points of `[-N,N]` and an integer cube in `[N]`. -/
def mixedCubeMean (j N : ℕ) (φ : ℤ → ℤ → ℂ) (h z y₀ y₀' : ℤ) : ℂ :=
  let Y := Finset.Icc (-(N : ℤ)) (N : ℤ)
  finiteAverage ((Y ×ˢ Y) ×ˢ CubeSpec.intervalCubes j ⟨0, (N : ℝ)⟩)
    (fun ((y, y'), n, u) =>
      mixedCubeProduct (mixedDifference φ h z y₀ y₀' y y') n u)

/-- In degree one the two free variables lie in `[N]` and both `h` and `n` are zero. -/
def mixedDegreeOneMean (N : ℕ) (φ : ℤ → ℤ → ℂ) (z y₀ y₀' : ℤ) : ℂ :=
  let Y := Finset.Icc (1 : ℤ) (N : ℤ)
  finiteAverage (Y ×ˢ Y) (fun (y, y') => mixedDifference φ 0 z y₀ y₀' y y' 0)

/-- The large-average condition of the mixed product argument. Control and top frequency
are ambient hypotheses on the test. The witness condition depends only on its values. -/
def HasLargeMixedMean {G : NilpotentLieGroup} {k : ℕ} {M : FilteredNilmanifold G k}
    (t : ℕ) {L : InvMultidegreeDataSpec.Filtration G (twoVariableDegree t)}
    (φ : InvMultidegreeDataSpec.ScalarTest L M) (A : ℝ) (C N : ℕ) : Prop :=
  let Y := Finset.Icc (1 : ℤ) (N : ℤ)
  let Ysymm := Finset.Icc (-(N : ℤ)) (N : ℤ)
  (t = 1 ∧ ∃ z y₀ y₀' : ℤ, |z| ≤ 3 * (N : ℤ) ∧ y₀ ∈ Y ∧ y₀' ∈ Y ∧
    InvSizeSpec.LargeMean A C (mixedDegreeOneMean N (integerEval φ) z y₀ y₀')) ∨
  (2 ≤ t ∧ ∃ h z y₀ y₀' : ℤ, h ∈ Y ∧ |z| ≤ 3 * (N : ℤ) ∧ y₀ ∈ Ysymm ∧ y₀' ∈ Ysymm ∧
    InvSizeSpec.LargeMean A C (mixedCubeMean (t - 1) N (integerEval φ) h z y₀ y₀'))

namespace Types

def twoVariableDegreeType := type_of% @twoVariableDegree
def integerEvalType := type_of% @integerEval
def mixedPhaseType := type_of% @mixedPhase
def mixedDifferenceType := type_of% @mixedDifference
def mixedCubeProductType := type_of% @mixedCubeProduct
def mixedCubeMeanType := type_of% @mixedCubeMean
def mixedDegreeOneMeanType := type_of% @mixedDegreeOneMean
def HasLargeMixedMeanType := type_of% @HasLargeMixedMean

end Types

end

end LocalUniformity.InvMixedDataSpec
