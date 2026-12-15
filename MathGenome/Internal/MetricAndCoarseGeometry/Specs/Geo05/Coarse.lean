import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Approximation

open scoped NNReal
open Filter

namespace Specs.Geo05

universe u v
-- The type aliases retain separate universe parameters for source and target.
set_option linter.checkUnivs false

abbrev AtBoundedDistanceType :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace Y], (X → Y) → (X → Y) → Prop

/-- A single finite bound for the pointwise distances of the two maps. -/
def AtBoundedDistance : AtBoundedDistanceType.{u, v} :=
  fun f g => ∃ D : ℝ≥0, ∀ x, dist (f x) (g x) ≤ (D : ℝ)

abbrev IsCoarseEmbeddingType :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y], (X → Y) → Prop

/-- Both controls are nondecreasing and the lower control diverges to infinity. -/
def IsCoarseEmbedding : IsCoarseEmbeddingType.{u, v} :=
  fun f => ∃ lower upper : ℝ≥0 → ℝ≥0,
    Monotone lower ∧ Monotone upper ∧ Tendsto lower atTop atTop ∧
    ∀ x x', lower (nndist x x') ≤ nndist (f x) (f x') ∧
      nndist (f x) (f x') ≤ upper (nndist x x')

abbrev IsCoarselySurjectiveType :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace Y], (X → Y) → Prop

/-- Every point of the target lies within one finite radius of a point of the image. -/
def IsCoarselySurjective : IsCoarselySurjectiveType.{u, v} :=
  fun f => ∃ D : ℝ≥0, IsDenseWithin D Set.univ (Set.range f)

abbrev IsCoarseEquivalenceType :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y], (X → Y) → Prop

def IsCoarseEquivalence : IsCoarseEquivalenceType.{u, v} :=
  fun f => IsCoarseEmbedding f ∧ IsCoarselySurjective f

abbrev IsQuasiIsometricEmbeddingWithType :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y], ℝ → ℝ → (X → Y) → Prop

/-- The affine lower inequality uses ordinary real subtraction. -/
def IsQuasiIsometricEmbeddingWith : IsQuasiIsometricEmbeddingWithType.{u, v} :=
  fun lam ε f => 1 ≤ lam ∧ 0 ≤ ε ∧
    ∀ x x', lam⁻¹ * dist x x' - ε ≤ dist (f x) (f x') ∧
      dist (f x) (f x') ≤ lam * dist x x' + ε

abbrev IsQuasiIsometricEmbeddingType :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y], (X → Y) → Prop

def IsQuasiIsometricEmbedding : IsQuasiIsometricEmbeddingType.{u, v} :=
  fun f => ∃ lam ε, IsQuasiIsometricEmbeddingWith lam ε f

abbrev IsQuasiIsometryType :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y], (X → Y) → Prop

def IsQuasiIsometry : IsQuasiIsometryType.{u, v} :=
  fun f => IsQuasiIsometricEmbedding f ∧ IsCoarselySurjective f

abbrev IsInverseUpToBoundedDistanceType :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y], (X → Y) → (Y → X) → Prop

/-- Each composite is at bounded distance from the identity on its own domain. -/
def IsInverseUpToBoundedDistance : IsInverseUpToBoundedDistanceType.{u, v} :=
  fun f g => AtBoundedDistance (g ∘ f) id ∧ AtBoundedDistance (f ∘ g) id

def isCoarselySurjective_iff : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace Y] {f : X → Y},
    IsCoarselySurjective f ↔ ∃ D : ℝ≥0, ∀ y, ∃ x, dist (f x) y ≤ (D : ℝ)

end Specs.Geo05
