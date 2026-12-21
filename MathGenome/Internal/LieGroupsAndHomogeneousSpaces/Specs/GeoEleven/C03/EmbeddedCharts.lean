import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.RankForms

open Set
open scoped ContDiff Manifold

namespace GeoEleven

variable {E A B M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace M] [ChartedSpace E M]

/-- An ambient coordinate chart adapted to a subset. Its first block is the
model for the subset, and its second block vanishes exactly along the subset. -/
def IsSliceChart (S : Set M)
    (a : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, A × B) M (A × B) ∞) : Prop :=
  ∀ y ∈ a.source, y ∈ S ↔ (a y).2 = 0

/-- Every chart of the atlas is the restriction of an adapted ambient chart.
The topology on the subtype is the induced topology throughout. -/
def IsSliceAtlas (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (S : Set M) (c : ChartedSpace A S) : Prop :=
  ∀ e ∈ @atlas A _ S _ c,
    ∃ a : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, A × B) M (A × B) ∞,
      IsSliceChart S a ∧
      e.source = Subtype.val ⁻¹' a.source ∧
      ∀ y ∈ e.source, e y = (a y.val).1

end GeoEleven

namespace Specs.GeoEleven.EmbeddedCharts
open _root_.GeoEleven


/-- Slice charts covering the subset induce a smooth structure with embedded inclusion. -/
def embeddedSliceAtlasType : Prop :=
  ∀ {E A B M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M],
  ∀ S : Set M,
    (∀ x : S, ∃ a : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, A × B) M (A × B) ∞,
      x.val ∈ a.source ∧ IsSliceChart S a) →
    ∃ c : ChartedSpace A S,
      IsSliceAtlas (E := E) B S c ∧
      (letI := c
       IsManifold 𝓘(ℝ, A) ∞ S ∧
        SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, E) (Subtype.val : S → M))

/-- In any adapted chart the tangent image of the inclusion is the coordinate plane. -/
def embeddedSliceTangentType : Prop :=
  ∀ {E A B M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M],
  ∀ {S : Set M} [c : ChartedSpace A S] [IsManifold 𝓘(ℝ, A) ∞ S],
    IsSliceAtlas (E := E) B S c →
    ∀ (a : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, A × B) M (A × B) ∞),
      IsSliceChart S a → ∀ x : S, x.val ∈ a.source →
      Set.range (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, A × B) (a ∘ Subtype.val) x) =
        {v : A × B | v.2 = 0}

/-- Factorization through the slice is smooth wherever the ambient map is smooth. -/
def embeddedSliceFactorType : Prop :=
  ∀ {E A B M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M],
  ∀ {S : Set M} [c : ChartedSpace A S] [IsManifold 𝓘(ℝ, A) ∞ S],
    IsSliceAtlas (E := E) B S c →
    ∀ {F N : Type*}
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
      (g : N → S) (x : N),
      ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ (Subtype.val ∘ g) x →
      ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, A) ∞ g x

/-- The identity is a diffeomorphism from any other embedded structure on the subset. -/
def embeddedSliceUniqueType : Prop :=
  ∀ {E A B M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M],
  ∀ {S : Set M} [c : ChartedSpace A S] [IsManifold 𝓘(ℝ, A) ∞ S],
    IsSliceAtlas (E := E) B S c →
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (d : ChartedSpace F S),
      (letI := d
       IsManifold 𝓘(ℝ, F) ∞ S ∧
        SmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) (Subtype.val : S → M)) →
      SameSmoothStructure 𝓘(ℝ, F) 𝓘(ℝ, A) S d c
end Specs.GeoEleven.EmbeddedCharts
