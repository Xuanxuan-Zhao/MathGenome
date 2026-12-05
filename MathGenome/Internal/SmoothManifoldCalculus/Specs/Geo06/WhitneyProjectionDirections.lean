import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldMapClasses
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch04.GoodProjections

namespace Specs.Geo06.WhitneyProjectionDirections

open _root_.SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.MapData SmoothManifolds.FiniteRegularityData
  SmoothManifolds.ProjectiveData SmoothManifolds.GoodProjectionData
open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open Specs.Geo06.SmoothAtlases (IsMixedContDiffAtlas)
open Set Filter
open scoped Topology

set_option linter.checkUnivs false
universe u v

/-- A map into a normed real vector space is a Cʳ immersion when it is
continuous and each coordinate germ has an ambient Cʳ extension with
injective derivative on the entire coordinate vector space. This also
tests immersion at points on the boundary. -/
def IsContDiffImmersionIntoValue {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : ℕ∞) (A : Set (ModelChart n a M)) (f : M → F) : Prop :=
  Continuous f ∧
    ∀ p : M, ∀ c ∈ A, p ∈ c.source →
      ∃ U : Set (Euclidean n), IsOpen U ∧ (c p).val ∈ U ∧
        ∃ G : Euclidean n → F, ContDiffOn ℝ r G U ∧
          (fun x => G (c x).val) =ᶠ[𝓝 p] f ∧
          Function.Injective (fderiv ℝ G (c p).val)

abbrev IsContDiffImmersionIntoType.{x,y} := type_of% @IsContDiffImmersionIntoValue.{x,y}

/-- In a Euclidean target the extension test uses the shared ambient
coordinate derivative and the shared Cʳ map predicate. -/
def euclidean_immersion_iffType : Prop :=
  ∀ {n q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {r : ℕ∞} {A : Set (ModelChart n a M)} {e : M → Euclidean q}, 1 ≤ r →
    (IsContDiffImmersionIntoValue r A e ↔
      (∀ p, ManifoldContDiffToEuclideanAt r A e p) ∧
      ∀ p : M, ∀ c ∈ A, p ∈ c.source → Function.Injective (coordinateDerivative c e p))

/-- The target of each projected map is the orthogonal complement of its
line, realized as the range of the orthogonal projection. Here the ambient
dimension is d + 1, since the strict bound forces it to be positive. -/
def injective_immersion_directions_denseType : Prop :=
  ∀ {n d : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    {r : ℕ∞} {A : Set (ModelChart n a M)} (e : M → Euclidean (d + 1)),
    IsContDiffAtlas r A → 2 ≤ r → IsContDiffImmersionIntoValue r A e →
    Function.Injective e → 2 * n + 1 < d + 1 →
    ∀ V : Submodule ℝ (Euclidean (d + 1)), V ≠ ⊤ →
      Dense {L : RealProjectiveSpace d | L ∉ projectiveSubspace V ∧
        Function.Injective (projectedMap L e) ∧
        IsContDiffImmersionIntoValue r A (projectedMap L e)}

/-- The corresponding bound without injectivity of the original map. -/
def immersion_directions_denseType : Prop :=
  ∀ {n d : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    {r : ℕ∞} {A : Set (ModelChart n a M)} (e : M → Euclidean (d + 1)),
    IsContDiffAtlas r A → 2 ≤ r → IsContDiffImmersionIntoValue r A e →
    2 * n < d + 1 →
    ∀ V : Submodule ℝ (Euclidean (d + 1)), V ≠ ⊤ →
      Dense {L : RealProjectiveSpace d | L ∉ projectiveSubspace V ∧
        IsContDiffImmersionIntoValue r A (projectedMap L e)}

/-- The same criterion on a chart cover using both ordinary model kinds. -/
def IsMixedContDiffImmersionIntoValue {n : ℕ} {M : Type u} [TopologicalSpace M]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : ℕ∞) (A : Set (MixedModelChartValue n M)) (f : M → F) : Prop :=
  Continuous f ∧ ∀ c ∈ A, IsContDiffImmersionIntoValue r {c.2} f

abbrev IsMixedContDiffImmersionIntoType.{x,y} := type_of% @IsMixedContDiffImmersionIntoValue.{x,y}

/-- Projection directions for an atlas allowing Euclidean and half-space
charts on the same manifold, with the conclusion on that original atlas. -/
def mixed_injective_immersion_directions_denseType : Prop :=
  ∀ {n d : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    {r : ℕ∞} {A : Set (MixedModelChartValue n M)} (e : M → Euclidean (d + 1)),
    IsMixedContDiffAtlas r A → 2 ≤ r → IsMixedContDiffImmersionIntoValue r A e →
    Function.Injective e → 2 * n + 1 < d + 1 →
    ∀ V : Submodule ℝ (Euclidean (d + 1)), V ≠ ⊤ →
      Dense {L : RealProjectiveSpace d | L ∉ projectiveSubspace V ∧
        Function.Injective (projectedMap L e) ∧
        IsMixedContDiffImmersionIntoValue r A (projectedMap L e)}

def mixed_immersion_directions_denseType : Prop :=
  ∀ {n d : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    {r : ℕ∞} {A : Set (MixedModelChartValue n M)} (e : M → Euclidean (d + 1)),
    IsMixedContDiffAtlas r A → 2 ≤ r → IsMixedContDiffImmersionIntoValue r A e →
    2 * n < d + 1 →
    ∀ V : Submodule ℝ (Euclidean (d + 1)), V ≠ ⊤ →
      Dense {L : RealProjectiveSpace d | L ∉ projectiveSubspace V ∧
        IsMixedContDiffImmersionIntoValue r A (projectedMap L e)}

end Specs.Geo06.WhitneyProjectionDirections
