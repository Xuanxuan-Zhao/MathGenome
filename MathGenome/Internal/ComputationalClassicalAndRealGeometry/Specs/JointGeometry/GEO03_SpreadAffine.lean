import Mathlib.SetTheory.Cardinal.Finite
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Spread

namespace JointGeometry

universe u v

variable {K : Type u} [Field K] {W : Type v} [AddCommGroup W] [Module K W]
variable (M : Set (W →ₗ[K] W))

/-- The difference of any two distinct permitted slopes is an invertible
linear endomorphism, expressed as bijectivity of its underlying map. -/
def GraphSpread.InvertibleDifferences : Prop :=
  ∀ m n : M, m ≠ n → Function.Bijective
    ((m.val - n.val : W →ₗ[K] W) : W → W)

namespace GraphSpreadAffineSpec

set_option linter.checkUnivs false

/-- The vertical direction is none, and graph directions record their slope. -/
def directionType :=
  {K : Type u} → [Field K] → {W : Type v} → [AddCommGroup W] → [Module K W] →
    (M : Set (W →ₗ[K] W)) → GraphSpreadSpec.lineValue K W M → Option M

def directionValue : directionType.{u, v} :=
  fun {_} _ {_} _ _ _ l => match l with
    | .inl _ => none
    | .inr (m, _) => some m

def evaluationBijective : Prop :=
  ∀ {K : Type u} [Field K] {W : Type v} [AddCommGroup W] [Module K W]
    (M : Set (W →ₗ[K] W)) [Finite W] (q : ℕ), Nat.card W = q → Nat.card M = q →
    GraphSpread.InvertibleDifferences M →
    ∀ x : W, x ≠ 0 → Function.Bijective (fun m : M => m.val x)

def affine : Prop :=
  ∀ {K : Type u} [Field K] {W : Type v} [AddCommGroup W] [Module K W]
    (M : Set (W →ₗ[K] W)) [Finite W] (q : ℕ), 2 ≤ q → Nat.card W = q → Nat.card M = q →
    GraphSpread.InvertibleDifferences M →
    ∃ A : AffinePlane.{v, v}, A.toIncidenceStructure = GraphSpreadSpec.incidenceValue K W M

def parallelIffDirection : Prop :=
  ∀ {K : Type u} [Field K] {W : Type v} [AddCommGroup W] [Module K W]
    (M : Set (W →ₗ[K] W)),
    GraphSpread.InvertibleDifferences M →
    ∀ l l' : GraphSpreadSpec.lineValue K W M,
      (GraphSpreadSpec.incidenceValue K W M).Parallel l l' ↔
        directionValue M l = directionValue M l'

def uniqueMeetOfDifferentDirections : Prop :=
  ∀ {K : Type u} [Field K] {W : Type v} [AddCommGroup W] [Module K W]
    (M : Set (W →ₗ[K] W)),
    GraphSpread.InvertibleDifferences M →
    ∀ l l' : GraphSpreadSpec.lineValue K W M,
      directionValue M l ≠ directionValue M l' →
      ∃! p : W × W, (GraphSpreadSpec.incidenceValue K W M).Incident p l ∧
        (GraphSpreadSpec.incidenceValue K W M).Incident p l'

def uniqueLineInDirection : Prop :=
  ∀ {K : Type u} [Field K] {W : Type v} [AddCommGroup W] [Module K W]
    (M : Set (W →ₗ[K] W)) (p : W × W) (d : Option M),
    ∃! l : GraphSpreadSpec.lineValue K W M,
      (GraphSpreadSpec.incidenceValue K W M).Incident p l ∧ directionValue M l = d

def lineCard : Prop :=
  ∀ {K : Type u} [Field K] {W : Type v} [AddCommGroup W] [Module K W]
    (M : Set (W →ₗ[K] W)) (q : ℕ), Nat.card W = q →
    ∀ l : GraphSpreadSpec.lineValue K W M,
      Nat.card {p // (GraphSpreadSpec.incidenceValue K W M).Incident p l} = q

end GraphSpreadAffineSpec
end JointGeometry
