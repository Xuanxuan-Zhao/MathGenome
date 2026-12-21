import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.InvariantHermitian
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.SmoothRepresentation
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Manifolds
import Mathlib.Analysis.InnerProductSpace.Subspace

open scoped ContDiff Manifold Matrix.Norms.Operator Specs.GeoEleven.MatrixGL

namespace Specs.GeoEleven.D03.Unitarization

open ComplexActions
open _root_.AN06.Groups

universe u v w

section Algebraic

variable {G : Type u} {V : Type v} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The subspace is preserved by all elements of the acting group. -/
def Invariant (ρ : Representation ℂ G V) (S : Submodule ℂ V) : Prop :=
  ∀ (g : G) ⦃x : V⦄, x ∈ S → ρ g x ∈ S

/-- An invariant summand is irreducible if it is nonzero and has no proper nonzero
invariant subspace under the restricted action. -/
def IrreducibleSubspace (ρ : Representation ℂ G V) (S : Submodule ℂ V) : Prop :=
  Invariant ρ S ∧ S ≠ ⊥ ∧
    ∀ T : Submodule ℂ V, T ≤ S → Invariant ρ T → T = ⊥ ∨ T = S

/-- The summands lie in the original carrier and form a finite orthogonal internal
direct sum. When the carrier is zero, the nonzero-summand condition forces the empty family. -/
def OrthogonalSplitting (ρ : Representation ℂ G V) (c : InnerProductSpace.Core ℂ V) : Prop :=
  ∃ D : Finset (Submodule ℂ V),
    (∀ S ∈ D, IrreducibleSubspace ρ S) ∧
    (∀ S ∈ D, ∀ T ∈ D, S ≠ T → ∀ x ∈ S, ∀ y ∈ T, c.inner x y = 0) ∧
    iSupIndep (fun S : D => S.val) ∧ (⨆ S : D, S.val) = ⊤

def invariantFormSplittingType : Prop :=
  ∀ {G : Type u} {V : Type v} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (c : InnerProductSpace.Core ℂ V),
    (∀ g x y, c.inner (ρ g x) (ρ g y) = c.inner x y) →
    OrthogonalSplitting ρ c

end Algebraic

section Continuous

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G]
  {V : Type v} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V] [FiniteDimensional ℂ V]

/-- Haar averaging gives a unitary realization and an orthogonal splitting for the
same averaged form, expressed on the original vector space. -/
def AveragedUnitarySplitting (ρ : ContinuousRepresentation G V)
    (b : InnerProductSpace.Core ℂ V) : Prop :=
  ∃ (c : InnerProductSpace.Core ℂ V)
    (e : V ≃L[ℂ] RepresentationSpace (Module.finrank ℂ V))
    (σ : UnitaryRepresentation G (RepresentationSpace (Module.finrank ℂ V))),
    (∀ x y, c.inner y x = InvariantHermitian.average ρ b x y) ∧
    (∀ x y, paperInner (e x) (e y) = c.inner y x) ∧
    (∀ g x, e (ρ g x) = σ g (e x)) ∧
    (∀ g x y, c.inner (ρ g x) (ρ g y) = c.inner x y) ∧
    OrthogonalSplitting ρ.toRepresentation c

def averagedUnitarySplittingType : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V] [FiniteDimensional ℂ V]
    (ρ : ContinuousRepresentation G V) (b : InnerProductSpace.Core ℂ V),
    AveragedUnitarySplitting ρ b

end Continuous

section Lie

open SmoothRepresentation

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type u} [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

set_option backward.isDefEq.respectTransparency false in
/-- Smoothness as a homomorphism into the complex general linear group, joint
smoothness of the action, and a unitary splitting. -/
noncomputable def Conclusion
    {V : Type v} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V] [FiniteDimensional ℂ V]
    (ρ : ContinuousRepresentation G V) : Prop :=
  (∀ {n : ℕ} (b : Module.Basis (Fin n) ℂ V),
    (letI := MatrixGL.matrixGLChartedSpace n ℂ
     ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞
       (matrixRepresentationValue b ρ.toRepresentation)) ∧
    (let e := b.equivFun.toContinuousLinearEquiv.toHomeomorph
     letI := e.isOpenEmbedding.singletonChartedSpace
     ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, Fin n → ℂ) ∞
       (fun p : G × V => ρ.toRepresentation p.1 p.2))) ∧
  (letI := topologicalGroup_of_lieGroup (G := G) 𝓘(ℝ, E) ∞
   ∃ b : InnerProductSpace.Core ℂ V, AveragedUnitarySplitting ρ b)

noncomputable def unitarizationType : Prop :=
  ∀ {E : Type w} {G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [CompactSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V] [FiniteDimensional ℂ V]
    (ρ : ContinuousRepresentation G V), Conclusion (E := E) ρ

/-- The closed subgroup carries its embedded compact Lie group structure with the
inherited topology, and the assertion covers every action of the subgroup. -/
noncomputable def closedSubgroupUnitarizationType : Prop :=
  ∀ {E : Type w} {G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [CompactSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (H : Subgroup G) (hH : IsClosed (H : Set G)),
    letI : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
    ∃ (A : Submodule ℝ E) (c : ChartedSpace A H),
      letI := c
      ∃ (m : IsManifold 𝓘(ℝ, A) ∞ H) (g : LieGroup 𝓘(ℝ, A) ∞ H),
        letI := m
        letI := g
        _root_.GeoEleven.SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, E) (H.subtype : H → G) ∧
        ∀ {V : Type v} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
          [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V] [FiniteDimensional ℂ V]
          (ρ : ContinuousRepresentation H V), Conclusion (E := A) ρ

end Lie

end Specs.GeoEleven.D03.Unitarization
