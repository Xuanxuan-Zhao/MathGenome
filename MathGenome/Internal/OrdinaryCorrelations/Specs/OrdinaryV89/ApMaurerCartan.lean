import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApVectorFields

open scoped Manifold ContDiff

namespace OrdinaryV89.ApMaurerCartanSpec

noncomputable section

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G]

local notation "I" => 𝓘(ℝ, E)
local notation "P" => (ℝ × ℝ)
local notation "J" => 𝓘(ℝ, P)
local notation "𝔤" => GroupLieAlgebra I G

/-- The left-trivialized derivative of a two-parameter surface in a parameter direction. -/
def leftVelocity (z : P → G) (v : P) (p : P) : 𝔤 :=
  ApVectorFieldsSpec.leftTrivialization (z p) (mfderiv J I z p v)

def leftVelocityExpected : Type _ :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G],
    (P → G) → P → P → GroupLieAlgebra 𝓘(ℝ, E) G

/-- The surface Maurer–Cartan identity, including its expansion in a left-invariant frame. -/
def surfaceIdentityExpected : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] (e : Module.Basis ι ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (z : P → G) (p : P), ContMDiffAt J 𝓘(ℝ, E) ∞ z p →
    let a := leftVelocity z (1, 0)
    let b := leftVelocity z (0, 1)
    let frame := fun i ↦ mulInvariantVectorField (e i)
    let frameSum := ∑ i, ∑ j, (e.repr (a p) i * e.repr (b p) j) •
      ApVectorFieldsSpec.leftTrivialization (z p)
        (VectorField.mlieBracket 𝓘(ℝ, E) (frame i) (frame j) (z p))
    fderiv ℝ b p (1, 0) - fderiv ℝ a p (0, 1) = -frameSum ∧
      -frameSum = -⁅a p, b p⁆

end

end OrdinaryV89.ApMaurerCartanSpec
