import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CartanMetric

open scoped ContDiff Manifold

namespace Specs.GeoEleven.D01.MaximalCompact

open AutomorphismLie CartanData AdjointPolar
attribute [local instance] coordinateNorm coordinateNormedSpace endComplete
set_option backward.isDefEq.respectTransparency false

/-- A compact subgroup maximal among compact subgroups of the same ambient group. -/
def IsMaximalCompact {G : Type*} [Group G] [TopologicalSpace G] (K : Subgroup G) : Prop :=
  IsCompact (K : Set G) ∧ ∀ Q : Subgroup G, IsCompact (Q : Set G) → K ≤ Q → Q = K

/-- For the Cartan subgroup, defined as the full inverse image of the orthogonal
adjoint subgroup, every compact subgroup is conjugate into it, and the maximal
compact subgroups are conjugate to it. -/
def maximalCompactType.{u,v} : Prop :=
  ∀ {E : Type u} {G : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [ConnectedSpace G],
    let I := 𝓘(ℝ, E)
    let L := GroupLieAlgebra I G
    letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
    letI : LieRing L := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    ∀ (d : Data L), (Subgroup.center G : Set G).Finite →
    let H := identityComponentValue L
    let Kbar := (compactSubgroupValue d).comap H.subtype
    ∃ a : G →* H,
      (∀ g (x : L), (a g).val.val x =
        (show L from Adjoint.adjointLinearValue (E := E) g (show E from x))) ∧
      let K := Kbar.comap a
      IsMaximalCompact K ∧
      (∀ Q : Subgroup G, IsCompact (Q : Set G) →
        ∃ g : G, Q.map (MulAut.conj g⁻¹).toMonoidHom ≤ K) ∧
      (∀ Q : Subgroup G, IsMaximalCompact Q →
        ∃ g : G, Q.map (MulAut.conj g⁻¹).toMonoidHom = K)

end Specs.GeoEleven.D01.MaximalCompact
