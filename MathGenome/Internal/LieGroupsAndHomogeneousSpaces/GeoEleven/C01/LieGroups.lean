import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.Manifolds
import Mathlib.Geometry.Manifold.Algebra.LieGroup

open scoped ContDiff Manifold

namespace GeoEleven

/-- The real Lie group condition on the given group, topology and boundaryless charts. -/
abbrev RealLieGroup (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] : Prop :=
  SmoothManifold E G ∧ LieGroup 𝓘(ℝ, E) ∞ G

/-- A group homomorphism whose underlying map is smooth. -/
abbrev SmoothGroupHom {E F : Type*} (G H : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [ChartedSpace E G] [ChartedSpace F H] :=
  {f : G →* H // ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f}

/-- A group isomorphism that is smooth in both directions. -/
abbrev SmoothGroupIso {E F : Type*} (G H : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [ChartedSpace E G] [ChartedSpace F H] :=
  {f : G ≃* H //
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f ∧ ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ f.symm}

variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [ChartedSpace E G] [ChartedSpace F H]

def leftTranslation (g h : G) : G := g * h

def rightTranslation (g h : G) : G := h * g

def conjugation (g h : G) : G := g * h * g⁻¹

/-- The differential at the identity, with target fiber identified by `f.map_one`. -/
noncomputable def groupHomDifferential (f : G →* H) :
    TangentSpace 𝓘(ℝ, E) (1 : G) →L[ℝ] TangentSpace 𝓘(ℝ, F) (1 : H) :=
  Eq.rec (motive := fun y _ =>
    TangentSpace 𝓘(ℝ, E) (1 : G) →L[ℝ] TangentSpace 𝓘(ℝ, F) y)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (f : G → H) (1 : G)) f.map_one

end GeoEleven
