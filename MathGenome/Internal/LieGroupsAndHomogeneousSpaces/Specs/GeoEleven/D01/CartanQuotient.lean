import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CartanPolar
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.HomogeneousSpace

open scoped ContDiff Manifold

noncomputable section

namespace Specs.GeoEleven.D01.CartanQuotient

open AutomorphismLie CartanData AdjointPolar

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete
set_option backward.isDefEq.respectTransparency false

/-- Cartan exponential coordinates on the smooth left-coset space, and comparison
with the adjoint quotient. The last two equations express the tangent comparison
via the differentials of the two quotient projections and the adjoint inclusion. -/
def cartanQuotientType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G],
    let I := 𝓘(ℝ, E)
    let L := GroupLieAlgebra I G
    letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
    letI : LieRing L := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    ∀ (d : Data L), (Subgroup.center G : Set G).Finite →
    let P : Submodule ℝ E := pValue L d
    let H := identityComponentValue L
    let Kbar := (compactSubgroupValue d).comap H.subtype
    ∃ a : G →* H,
      (∀ g (x : L), (a g).val.val x =
        (show L from Adjoint.adjointLinearValue (E := E) g (show E from x))) ∧
      let K := Kbar.comap a
      ∃ (B : Submodule ℝ (End L)) (b : ChartedSpace B H),
        letI := b
        let J := 𝓘(ℝ, B)
        ∃ (_ : IsManifold J ∞ H) (_ : LieGroup J ∞ H),
          IsLocalDiffeomorph I J ∞ a ∧ Function.Surjective a ∧
          ∃ (F : Submodule ℝ E) (Fbar : Submodule ℝ B)
            (c : ChartedSpace F (G ⧸ K)) (cbar : ChartedSpace Fbar (H ⧸ Kbar)),
            letI := c
            letI := cbar
            let IF := 𝓘(ℝ, F)
            let IFbar := 𝓘(ℝ, Fbar)
            let q : G → G ⧸ K := QuotientGroup.mk
            let qbar : H → H ⧸ Kbar := QuotientGroup.mk
            ∃ (_ : IsManifold IF ∞ (G ⧸ K)) (_ : IsManifold IFbar ∞ (H ⧸ Kbar)),
              T2Space (G ⧸ K) ∧ SecondCountableTopology (G ⧸ K) ∧
              T2Space (H ⧸ Kbar) ∧ SecondCountableTopology (H ⧸ Kbar) ∧
              _root_.GeoEleven.SmoothSubmersion I IF q ∧
              _root_.GeoEleven.SmoothSubmersion J IFbar qbar ∧
              (∃ e : P ≃ₘ⟮𝓘(ℝ, P), IF⟯ (G ⧸ K),
                ∀ X : P, e X = q (Exponential.expValue (E := E) (G := G) X.val)) ∧
              ∃ D : (G ⧸ K) ≃ₘ⟮IF, IFbar⟯ (H ⧸ Kbar),
                (∀ g, D (q g) = qbar (a g)) ∧
                (∀ (g : G) (z : G ⧸ K), D (g • z) = a g • D z) ∧
                let da := LieGroups.groupHomDifferentialValue a
                (∀ (X y : L), (show End L from
                  mfderiv J 𝓘(ℝ, End L) (fun h : H => h.val.val) 1 (da X)) y = ⁅X, y⁆) ∧
                (∀ X : L, (show Fbar from mfderiv IF IFbar D (q 1)
                  (mfderiv I IF q 1 X)) = (show Fbar from mfderiv J IFbar qbar 1 (da X)))

end Specs.GeoEleven.D01.CartanQuotient
