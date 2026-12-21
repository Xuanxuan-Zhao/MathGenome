import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.MatrixGL
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.ComplexActions

open scoped ContDiff Manifold Matrix.Norms.Operator Specs.GeoEleven.MatrixGL
open Topology

namespace Specs.GeoEleven.D03.SmoothRepresentation

open ComplexActions

universe u v w

/-- The matrix of the action in a complex basis, with inverse given by the action of (g^{-1}). -/
noncomputable def matrixRepresentationValue
    {G : Type u} {V : Type v} [Group G] [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ V) (ρ : Representation ℂ G V) :
    G →* MatrixModels.GLValue n ℂ :=
  ((LinearMap.toMatrixAlgEquiv b).toAlgHom.toMonoidHom.comp ρ).toHomUnits

def matrixRepresentationType := type_of% (@matrixRepresentationValue)

def matrixRepresentation_continuousType : Prop :=
  ∀ {G : Type u} {V : Type v} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℂ V] [T2Space V] [FiniteDimensional ℂ V] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ V) (ρ : ContinuousRepresentation G V),
    Continuous (matrixRepresentationValue b ρ.toRepresentation)

set_option backward.isDefEq.respectTransparency false in
def matrixRepresentation_smoothType : Prop :=
  ∀ {E : Type w} {G : Type u} {V : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℂ V] [T2Space V] [FiniteDimensional ℂ V] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ V) (ρ : ContinuousRepresentation G V),
    letI : ChartedSpace (Matrix (Fin n) (Fin n) ℂ) (MatrixModels.GLValue n ℂ) :=
      MatrixGL.matrixGLChartedSpace n ℂ
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞
      (matrixRepresentationValue b ρ.toRepresentation)

/-- Joint smoothness on the original carrier, using the global basis chart on its given topology.
The quantifier over bases includes the empty basis of the zero vector space. -/
noncomputable def representationAction_smoothType : Prop :=
  ∀ {E : Type w} {G : Type u} {V : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℂ V] [T2Space V] [FiniteDimensional ℂ V] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ V) (ρ : ContinuousRepresentation G V),
    let e := b.equivFun.toContinuousLinearEquiv.toHomeomorph
    letI := e.isOpenEmbedding.singletonChartedSpace
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, Fin n → ℂ) ∞
      (fun p : G × V => ρ.toRepresentation p.1 p.2)

end Specs.GeoEleven.D03.SmoothRepresentation
