import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.ImmersedSubgroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.ExpLocal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.Exponential

open Set Filter
open scoped ContDiff Manifold Topology

namespace Specs.GeoEleven.LieI

universe e g a h b k


/-- Every Lie subalgebra is realized by a connected immersed Lie subgroup with
its own topology and smooth structure, parametrized near the identity by exponentiation. -/
def existsConnectedImmersedSubgroupType : Prop :=
  ∀ {E : Type e} {G : Type g}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    ∀ V : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G),
      let F := Fin (Module.finrank ℝ V) → ℝ
      let W : Submodule ℝ E := V.toSubmodule
      ∃ (H : Type g) (_grp : Group H) (_top : TopologicalSpace H)
        (_hausdorff : T2Space H) (_secondCountable : SecondCountableTopology H)
        (_connected : ConnectedSpace H) (_charts : ChartedSpace F H)
        (_smooth : IsManifold 𝓘(ℝ, F) ∞ H) (_smoothGroup : LieGroup 𝓘(ℝ, F) ∞ H),
        ∃ S : ImmersedSubgroup.Inclusion F H E G,
          ImmersedSubgroup.algebraImageValue S = V.toSubmodule ∧
          ∃ d : PartialDiffeomorph 𝓘(ℝ, W) 𝓘(ℝ, F) W H ∞,
            0 ∈ d.source ∧ d 0 = 1 ∧
              ∀ X ∈ d.source, S.inclusion (d X) = Exponential.expValue (E := E) (G := G) X.val

/-- Any zero neighborhood in the Lie algebra image exponentiates to
a generating set for the ambient image of a connected immersed subgroup. -/
def immersedSubgroup_generatedType : Prop :=
  ∀ {E : Type e} {G : Type g}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {A : Type a} {H : Type h}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Group H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
    [ChartedSpace A H] [IsManifold 𝓘(ℝ, A) ∞ H] [LieGroup 𝓘(ℝ, A) ∞ H]
    [ConnectedSpace H] (S : ImmersedSubgroup.Inclusion A H E G),
    let V : Submodule ℝ E := ImmersedSubgroup.algebraImageValue S
    ∀ U ∈ 𝓝 (0 : V),
      Subgroup.closure ((fun X : V => Exponential.expValue (E := E) (G := G) X.val) '' U) =
        S.inclusion.range

/-- For equal Lie algebra images there is a unique smooth group isomorphism over
the ambient group. The topology and charts of each source are intrinsic. -/
def connectedImmersedSubgroup_uniqueType : Prop :=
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
    (S : ImmersedSubgroup.Inclusion A H E G)
    (T : ImmersedSubgroup.Inclusion B K E G),
      ImmersedSubgroup.algebraImageValue S = ImmersedSubgroup.algebraImageValue T →
      ∃! f : LieGroups.SmoothGroupIsoValue (E := A) (F := B) H K,
        T.inclusion.comp f.val.toMonoidHom = S.inclusion

end Specs.GeoEleven.LieI
