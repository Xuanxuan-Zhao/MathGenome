import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.AdjointPolar
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.AdjointCover

open scoped ContDiff Manifold

noncomputable section

namespace Specs.GeoEleven.D01.CartanPolar

open AutomorphismLie CartanData AdjointPolar

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete

set_option backward.isDefEq.respectTransparency false
set_option linter.overlappingInstances false

section

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G]

local notation "I" => 𝓘(ℝ, E)
local notation "L" => GroupLieAlgebra I G

/-- Global polar coordinates for the full inverse image of the compact adjoint
subgroup. The Lie algebra is identified by the differential of the inclusion. -/
def cartanPolarConclusion : Prop :=
  letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  letI : LieRing L := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  ∀ (d : Data L), (Subgroup.center G : Set G).Finite →
    ∃ a : G →* identityComponentValue L,
      (∀ g (x : L), (a g).val.val x =
        (show L from Adjoint.adjointLinearValue (E := E) g (show E from x))) ∧
      let K := (compactSubgroupValue d).comap ((identityComponentValue L).subtype.comp a)
      IsCompact (K : Set G) ∧ ConnectedSpace K ∧
      (∀ (k : K) (x : L),
        d.theta ((a k.val).val.val x) = (a k.val).val.val (d.theta x)) ∧
      (∀ (k : K) (x : L),
        (((a k.val).val.val x) ∈ kValue L d ↔ x ∈ kValue L d) ∧
        (((a k.val).val.val x) ∈ pValue L d ↔ x ∈ pValue L d)) ∧
      ∃ T : LieSubalgebra ℝ L, (T : Set L) = (kValue L d : Set L) ∧
        let A : Submodule ℝ E := T.toSubmodule
        let P : Submodule ℝ E := pValue L d
        letI : TopologicalSpace A := (inferInstance : NormedAddCommGroup A).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        letI : TopologicalSpace P := (inferInstance : NormedAddCommGroup P).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        let J := 𝓘(ℝ, A)
        let IP := 𝓘(ℝ, P)
        ∃ c : ChartedSpace A K,
          letI := c
          ∃ (m : IsManifold J ∞ K) (h : LieGroup J ∞ K),
            letI := m
            letI := h
            letI := TangentLie.tangentLieRingValue (E := A) (G := K)
            letI := TangentLie.tangentLieAlgebraValue (E := A) (G := K)
            _root_.GeoEleven.SmoothEmbedding J I (K.subtype : K → G) ∧
            (∃ l : GroupLieAlgebra J K ≃ₗ⁅ℝ⁆ T,
              ∀ v, (l v : L) = LieGroups.groupHomDifferentialValue K.subtype v) ∧
            (∃ e : (K × P) ≃ₘ⟮J.prod IP, I⟯ G,
              (∀ (k : K) (X : P), e (k, X) = k.val * Exponential.expValue (E := E) (G := G) X.val) ∧
              (∀ g, logarithmCoordinate d (a g) (e.symm g).2 ∧
                (e.symm g).1.val = g * Exponential.expValue (E := E) (G := G) (-(e.symm g).2.val))) ∧
            (∃ r : (P × K) ≃ₘ⟮IP.prod J, I⟯ G,
              ∀ (X : P) (k : K), r (X, k) = Exponential.expValue (E := E) (G := G) X.val * k.val)

end

def cartanPolarType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G], cartanPolarConclusion (E := E) (G := G)

end Specs.GeoEleven.D01.CartanPolar
