import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Manifolds
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

open Set
open scoped ContDiff Manifold

namespace Specs.GeoEleven.SubmersionSections

open _root_.GeoEleven

/-- A submersion has a smooth local right inverse through any prescribed point. -/
def submersionLocalSectionType : Prop :=
  ∀ {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]
  {p : M → N}, SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) p →
    ∀ x : M, ∃ (V : Set N) (s : N → M),
      IsOpen V ∧ p x ∈ V ∧ ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ s V ∧
      s (p x) = x ∧ ∀ y ∈ V, p (s y) = y

/-- A submersion sends open sets to open sets. -/
def submersionIsOpenMapType : Prop :=
  ∀ {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]
  {p : M → N}, SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) p →
    IsOpenMap p

/-- Smoothness out of the base is detected by pullback. -/
def surjectiveSubmersion_contMDiff_iffType : Prop :=
  ∀ {E F G M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ChartedSpace F N]
  [TopologicalSpace P] [T2Space P] [SecondCountableTopology P] [ChartedSpace G P]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N] [IsManifold 𝓘(ℝ, G) ∞ P]
  {p : M → N}, SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) p →
    Function.Surjective p → ∀ g : N → P,
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, G) ∞ g ↔ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, G) ∞ (g ∘ p)

/-- A fiber-constant smooth map has a unique smooth descent. -/
def surjectiveSubmersion_descendType : Prop :=
  ∀ {E F G M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ChartedSpace F N]
  [TopologicalSpace P] [T2Space P] [SecondCountableTopology P] [ChartedSpace G P]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N] [IsManifold 𝓘(ℝ, G) ∞ P]
  {p : M → N}, SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) p →
    Function.Surjective p → ∀ f : M → P,
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, G) ∞ f → (∀ x y, p x = p y → f x = f y) →
      ∃! g : N → P, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, G) ∞ g ∧ g ∘ p = f

/-- Adding an arbitrary smooth manifold as a parameter preserves submersions. -/
def submersionProdIdType : Prop :=
  ∀ {E F G M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ChartedSpace F N]
  [TopologicalSpace P] [T2Space P] [SecondCountableTopology P] [ChartedSpace G P]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N] [IsManifold 𝓘(ℝ, G) ∞ P]
  {p : M → N}, SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, F) p →
    SmoothSubmersion (𝓘(ℝ, E).prod 𝓘(ℝ, G)) (𝓘(ℝ, F).prod 𝓘(ℝ, G)) (Prod.map p (id : P → P)) ∧
      (Function.Surjective p → Function.Surjective (Prod.map p (id : P → P)))

end Specs.GeoEleven.SubmersionSections
