import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.LieI
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.IrrationalLine

open scoped ContDiff Manifold Topology
open Set

set_option linter.overlappingInstances false

namespace Specs.GeoEleven.ImmersedCorrespondence

universe e g a h b k

/-- A representative of a connected immersed subgroup, equipped with the intrinsic
topology and smooth structure of its source. Finite-dimensional models may be
taken in Type, and representatives can be taken in the ambient carrier universe. -/
structure Representative (E : Type e) (G : Type g)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G] where
  model : Type
  carrier : Type g
  [normed : NormedAddCommGroup model]
  [realNormed : NormedSpace ℝ model]
  [finiteDimensional : FiniteDimensional ℝ model]
  [group : Group carrier]
  [topology : TopologicalSpace carrier]
  [hausdorff : T2Space carrier]
  [secondCountable : SecondCountableTopology carrier]
  [charted : ChartedSpace model carrier]
  [manifold : IsManifold 𝓘(ℝ, model) ∞ carrier]
  [lieGroup : LieGroup 𝓘(ℝ, model) ∞ carrier]
  [connected : ConnectedSpace carrier]
  immersion : ImmersedSubgroup.Inclusion model carrier E G

attribute [instance] Representative.normed Representative.realNormed
  Representative.finiteDimensional Representative.group Representative.topology
  Representative.hausdorff Representative.secondCountable Representative.charted
  Representative.manifold Representative.lieGroup Representative.connected

/-- Intrinsic subgroup classes identify inclusions by smooth group isomorphisms
commuting with their maps to the ambient group. -/
abbrev Classes (E : Type e) (G : Type g)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G] :=
  Quot (fun S T : Representative E G => ImmersedSubgroup.sameOverValue S.immersion T.immersion)

/-- The bijection sends the intrinsic class of each inclusion to its tangent image. -/
def correspondenceType : Prop :=
  ∀ {E : Type e} {G : Type g}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    ∃ f : Classes E G ≃ LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G),
      ∀ S : Representative E G,
        (f (Quot.mk _ S)).toSubmodule = ImmersedSubgroup.algebraImageValue S.immersion

/-- Intrinsic equality is characterized by the tangent image, even for
inclusions whose intrinsic models and carriers are in different universes. -/
def sameOver_iff_tangentImageType : Prop :=
  ∀ {E : Type e} {G : Type g}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {A : Type a} {H : Type h}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Group H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
    [ChartedSpace A H] [IsManifold 𝓘(ℝ, A) ∞ H] [LieGroup 𝓘(ℝ, A) ∞ H]
    [ConnectedSpace H]
    {B : Type b} {K : Type k}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [Group K] [TopologicalSpace K] [T2Space K] [SecondCountableTopology K]
    [ChartedSpace B K] [IsManifold 𝓘(ℝ, B) ∞ K] [LieGroup 𝓘(ℝ, B) ∞ K]
    [ConnectedSpace K]
    (S : ImmersedSubgroup.Inclusion A H E G) (T : ImmersedSubgroup.Inclusion B K E G),
    ImmersedSubgroup.sameOverValue S T ↔
      ImmersedSubgroup.algebraImageValue S = ImmersedSubgroup.algebraImageValue T

/-- Any zero neighborhood in the tangent image gives generators by exponentiation. -/
def generatedType : Prop := LieI.immersedSubgroup_generatedType.{e, g, a, h}

open IrrationalLine
open scoped IrrationalLine

/-- The slope in the torus is measured in period-one angular coordinates. -/
noncomputable def slope (α : ℝ) : Submodule ℝ (GroupLieAlgebra 𝓘(ℝ, TorusModel) Torus) :=
  Submodule.span ℝ
    {mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, TorusModel) torusParameter (0 : ℝ × ℝ) (1, α)}

/-- The specified real-line homomorphism represents the slope subgroup with its
intrinsic structure. Its image is dense and proper, and the immersion fails to be an embedding. -/
def irrationalSlopeType : Prop :=
  ∀ (α : ℝ), Irrational α →
    ConnectedSpace RealLine ∧
    ∃ S : ImmersedSubgroup.Inclusion ℝ RealLine TorusModel Torus,
      S.inclusion = lineMapValue α ∧ ImmersedSubgroup.algebraImageValue S = slope α ∧
      DenseRange S.inclusion ∧ range S.inclusion ≠ univ ∧
      ¬ Topology.IsEmbedding S.inclusion ∧
      ∀ {A : Type a} {H : Type h}
        [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
        [Group H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
        [ChartedSpace A H] [IsManifold 𝓘(ℝ, A) ∞ H] [LieGroup 𝓘(ℝ, A) ∞ H]
        [ConnectedSpace H] (T : ImmersedSubgroup.Inclusion A H TorusModel Torus),
        ImmersedSubgroup.algebraImageValue T = slope α →
        T.inclusion.range = S.inclusion.range ∧
        ∃! f : LieGroups.SmoothGroupIsoValue (E := A) (F := ℝ) H RealLine,
          S.inclusion.comp f.val.toMonoidHom = T.inclusion

end Specs.GeoEleven.ImmersedCorrespondence
