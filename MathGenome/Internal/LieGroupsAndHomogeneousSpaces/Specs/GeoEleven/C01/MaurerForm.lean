import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Adjoint
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Forms

open scoped ContDiff Manifold

noncomputable section

namespace Specs.GeoEleven.MaurerForm

open LieGroups

set_option linter.checkUnivs false in
def maurerFormType.{u,v} :=
  ∀ {E : Type u} {G : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G],
    Forms.FormValue (M := G) 𝓘(ℝ, E) 1 E

/-- The value space is the identity tangent fiber in its model-space norm. -/
def maurerFormValue : maurerFormType :=
  fun {E _G} _ _ _ _ _ g =>
    let I := 𝓘(ℝ, E)
    ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I g) E (0 : Fin 1)
      (mfderiv I I (leftTranslationValue g⁻¹) g)

def maurerForm_smoothType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    let I := 𝓘(ℝ, E)
    Forms.IsSmoothValue I (maurerFormValue (G := G))

def maurerForm_leftInvariantType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    let I := 𝓘(ℝ, E)
    ∀ a : G, Forms.pullbackValue I I (leftTranslationValue a) maurerFormValue = maurerFormValue

def maurerForm_leftFrameType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    let I := 𝓘(ℝ, E)
    ∀ g : G,
      (∀ v : TangentSpace I (1 : G),
        maurerFormValue (E := E) g (fun _ => mfderiv I I (leftTranslationValue g) (1 : G) v) =
          (show E from v)) ∧
      (∀ u : TangentSpace I g,
        mfderiv I I (leftTranslationValue g) (1 : G) (maurerFormValue (E := E) g (fun _ => u)) = u)

def maurerForm_rightEquivariantType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    let I := 𝓘(ℝ, E)
    ∀ (a g : G) (v : Fin 1 → TangentSpace I g),
      Forms.pullbackValue I I (rightTranslationValue a) maurerFormValue (E := E) g v =
        Adjoint.adjointLinearValue a⁻¹ (maurerFormValue (E := E) g v)

end Specs.GeoEleven.MaurerForm
