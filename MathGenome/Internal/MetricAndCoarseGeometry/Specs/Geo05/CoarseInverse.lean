import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Coarse

open scoped NNReal

namespace Specs.Geo05

universe u v

/-- A coarsely onto coarse embedding admits a coarse embedding as a
two-sided inverse up to bounded distance, and conversely. -/
def coarseEquivalence_iff_exists_coarseInverse : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y]
    {f : X → Y}, IsCoarseEmbedding f →
    (IsCoarseEquivalence f ↔
      ∃ g : Y → X, IsCoarseEmbedding g ∧ IsInverseUpToBoundedDistance f g)

/-- Every selection within distance (D+1) gives the affine inverse estimates. -/
def quasiInverse_estimates : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y]
    {f : X → Y} {g : Y → X} {lam ε : ℝ} {D : ℝ≥0},
    IsQuasiIsometricEmbeddingWith lam ε f →
    (∀ y, dist (f (g y)) y ≤ (D : ℝ) + 1) →
    (∀ x, dist (g (f x)) x ≤ lam * ((D : ℝ) + 1 + ε)) ∧
    (∀ y y', (dist y y' - 2 * ((D : ℝ) + 1) - ε) / lam ≤ dist (g y) (g y') ∧
      dist (g y) (g y') ≤ lam * (dist y y' + 2 * ((D : ℝ) + 1) + ε))

/-- A quasi-isometric embedding with a (D)-dense image has a quasi-isometric
inverse with both composite error bounds and the affine distance estimates. -/
def exists_quasiInverse : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y]
    {f : X → Y} {lam ε : ℝ} {D : ℝ≥0},
    IsQuasiIsometricEmbeddingWith lam ε f →
    (∀ y, ∃ x, dist (f x) y ≤ (D : ℝ)) →
    ∃ g : Y → X, IsQuasiIsometry g ∧
      (∀ y, dist (f (g y)) y ≤ (D : ℝ) + 1) ∧
      (∀ x, dist (g (f x)) x ≤ lam * ((D : ℝ) + 1 + ε)) ∧
      (∀ y y', (dist y y' - 2 * ((D : ℝ) + 1) - ε) / lam ≤ dist (g y) (g y') ∧
        dist (g y) (g y') ≤ lam * (dist y y' + 2 * ((D : ℝ) + 1) + ε))

end Specs.Geo05
