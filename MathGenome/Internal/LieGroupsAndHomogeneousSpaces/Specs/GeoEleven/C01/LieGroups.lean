import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Manifolds
import Mathlib.Geometry.Manifold.Algebra.LieGroup

open scoped ContDiff Manifold

namespace Specs.GeoEleven.LieGroups

set_option linter.checkUnivs false in
def RealLieGroupType.{e, g} : Type _ :=
  ∀ (E : Type e) (G : Type g) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G], Prop

/-- The Lie group condition on the given group, topology and boundaryless charts. -/
def RealLieGroupValue (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] : Prop :=
  Manifolds.SmoothManifoldValue E G ∧ LieGroup 𝓘(ℝ, E) ∞ G

set_option linter.checkUnivs false in
def SmoothGroupHomType.{e, f, g, h} : Type _ :=
  ∀ {E : Type e} {F : Type f} (G : Type g) (H : Type h) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [ChartedSpace E G] [ChartedSpace F H],
    Type (max g h)

/-- A group homomorphism equipped with smoothness for the given charts. -/
abbrev SmoothGroupHomValue.{e, f, g, h} : SmoothGroupHomType.{e, f, g, h} := by
  intro E F G H _ _ _ _ _ _ _ _ _ _
  exact {f : G →* H // ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f}

set_option linter.checkUnivs false in
def SmoothGroupIsoType.{e, f, g, h} : Type _ := SmoothGroupHomType.{e, f, g, h}

/-- A group equivalence whose forward and inverse maps are smooth. -/
abbrev SmoothGroupIsoValue.{e, f, g, h} : SmoothGroupIsoType.{e, f, g, h} := by
  intro E F G H _ _ _ _ _ _ _ _ _ _
  exact {f : G ≃* H //
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f ∧ ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ f.symm}

def leftTranslationType : Type _ :=
  ∀ {G : Type*} [Group G], G → G → G

def rightTranslationType : Type _ := leftTranslationType

def conjugationType : Type _ := leftTranslationType

def leftTranslationValue : leftTranslationType := fun g h => g * h

def rightTranslationValue : rightTranslationType := fun g h => h * g

def conjugationValue : conjugationType := fun g h => g * h * g⁻¹

set_option linter.checkUnivs false in
def groupHomDifferentialType.{e, f, g, h} : Type _ :=
  ∀ {E : Type e} {F : Type f} {G : Type g} {H : Type h} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [ChartedSpace E G] [ChartedSpace F H],
    (G →* H) → TangentSpace 𝓘(ℝ, E) (1 : G) →L[ℝ] TangentSpace 𝓘(ℝ, F) (1 : H)

/-- The differential at the identity, with its target fiber transported using (f(1)=1). -/
noncomputable def groupHomDifferentialValue.{e, f, g, h} : groupHomDifferentialType.{e, f, g, h} := by
  intro E F G H _ _ _ _ _ _ _ _ _ _ f
  exact Eq.rec (motive := fun y _ =>
    TangentSpace 𝓘(ℝ, E) (1 : G) →L[ℝ] TangentSpace 𝓘(ℝ, F) y)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (f : G → H) (1 : G)) f.map_one

end Specs.GeoEleven.LieGroups
