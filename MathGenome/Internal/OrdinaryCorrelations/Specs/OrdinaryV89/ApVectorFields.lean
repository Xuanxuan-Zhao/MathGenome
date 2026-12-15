import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Analysis.Normed.Module.FiniteDimension

open VectorField
open scoped Manifold ContDiff

namespace OrdinaryV89.ApVectorFieldsSpec

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Coordinates

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

def directionalDerivativeType : Type _ :=
  ((x : M) → TangentSpace 𝓘(ℝ, E) x) → (M → ℝ) → M → ℝ

/-- Differentiation of a scalar function along a tangent vector field. -/
def directionalDerivative (V : (x : M) → TangentSpace 𝓘(ℝ, E) x)
    (f : M → ℝ) (x : M) : ℝ :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x (V x)

def commutator : Prop :=
  ∀ [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E]
    (V W : (x : M) → TangentSpace 𝓘(ℝ, E) x) (f : M → ℝ),
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% V) →
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% W) →
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f →
    ∀ x, directionalDerivative (mlieBracket 𝓘(ℝ, E) V W) f x =
      directionalDerivative V (directionalDerivative W f) x -
        directionalDerivative W (directionalDerivative V f) x

def bracketInCoordinates : Prop :=
  ∀ [IsManifold 𝓘(ℝ, E) ∞ M] (V W : (x : M) → TangentSpace 𝓘(ℝ, E) x) (x : M),
    let c := extChartAt 𝓘(ℝ, E) x
    let V' := mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm V
    let W' := mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm W
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c x (mlieBracket 𝓘(ℝ, E) V W x) =
      (fderiv ℝ W' (c x)) (V' (c x)) - (fderiv ℝ V' (c x)) (W' (c x))

end Coordinates

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section Manifolds

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- Pullback covariance, applied to smooth local changes of coordinates. -/
def bracketNaturality : Prop :=
  ∀ [IsManifold I ∞ M] [IsManifold I' ∞ M'] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] (g : M → M') (x : M)
    (V W : (y : M') → TangentSpace I' y),
    ContMDiffAt I I' ∞ g x →
    ContMDiffAt I' I'.tangent ∞ (T% V) (g x) →
    ContMDiffAt I' I'.tangent ∞ (T% W) (g x) →
    mpullback I I' g (mlieBracket I' V W) x =
      mlieBracket I (mpullback I I' g V) (mpullback I I' g W) x

def jacobi : Prop :=
  ∀ [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    (U V W : (x : M) → TangentSpace I x),
    ContMDiff I I.tangent ∞ (T% U) →
    ContMDiff I I.tangent ∞ (T% V) →
    ContMDiff I I.tangent ∞ (T% W) →
    mlieBracket I U (mlieBracket I V W) =
      mlieBracket I (mlieBracket I U V) W + mlieBracket I V (mlieBracket I U W)

end Manifolds

section LieGroup

variable {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

def leftTrivializationType : Type _ :=
  (z : G) → TangentSpace I z →L[ℝ] GroupLieAlgebra I G

/-- Left trivialization of the tangent space at z. -/
def leftTrivialization (z : G) : TangentSpace I z →L[ℝ] GroupLieAlgebra I G :=
  mfderiv I I (fun y : G ↦ z⁻¹ * y) z

def leftTrivializationFrame : Prop :=
  ∀ [LieGroup I ∞ G] (z : G) (v : GroupLieAlgebra I G),
    leftTrivialization z (mulInvariantVectorField v z) = v

def invariantBracket : Prop :=
  ∀ [LieGroup I ∞ G] [FiniteDimensional ℝ E] (v w : GroupLieAlgebra I G),
    let B := mlieBracket I (mulInvariantVectorField v) (mulInvariantVectorField w)
    (∀ g : G, mpullback I I (g * ·) B = B) ∧
      B 1 = ⁅v, w⁆ ∧ B = mulInvariantVectorField ⁅v, w⁆

end LieGroup


def directionalDerivativeExpected : Type _ :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M],
    directionalDerivativeType (E := E) (M := M)

def commutatorExpected : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M],
    commutator (E := E) (M := M)

def bracketInCoordinatesExpected : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M],
    bracketInCoordinates (E := E) (M := M)

def bracketNaturalityExpected : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'],
    bracketNaturality (I := I) (I' := I') (M := M) (M' := M')

def jacobiExpected : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M],
    jacobi (I := I) (M := M)

def leftTrivializationExpected : Type _ :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G],
    leftTrivializationType (I := I) (G := G)

def leftTrivializationFrameExpected : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G],
    leftTrivializationFrame (I := I) (G := G)

def invariantBracketExpected : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G],
    invariantBracket (I := I) (G := G)

end

end OrdinaryV89.ApVectorFieldsSpec
