import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.AdjointCover
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CoverConnectedSubgroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.IwasawaAdjointN
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.LieI

open scoped ContDiff Manifold
open TopologicalSpace

namespace Specs.GeoEleven.D01.IwasawaLift

open _root_.GeoEleven
open CoverConnectedSubgroup (preimageIdentityComponent)
open AutomorphismLie (End identityComponentValue)
open IwasawaAdjointN (expAd)
open RestrictedRootDefs (isMaximalAbelianValue isRegularValue)

attribute [local instance] AutomorphismLie.coordinateNorm
  AutomorphismLie.coordinateNormedSpace AutomorphismLie.endComplete

set_option backward.isDefEq.respectTransparency false

/-- The connected lift has the indicated algebra and realizes the corresponding
analytic subgroup with its intrinsic smooth structure. -/
def LiftedSubgroup.{e, f, g, b, u, v} {E : Type e} {F : Type f} {G : Type g} {B : Type b}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [Group B] [TopologicalSpace B] [ChartedSpace F B]
    (p : G →* B) (V : Submodule ℝ E) (H : Subgroup B) : Prop :=
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let K := preimageIdentityComponent p H
  IsClosed (K : Set G) ∧ ConnectedSpace K ∧ SimplyConnectedSpace K ∧
  ∃ (W : Submodule ℝ E) (c : ChartedSpace W K),
    letI := c
    ∃ (m : IsManifold 𝓘(ℝ, W) ∞ K) (g : LieGroup 𝓘(ℝ, W) ∞ K),
      letI := m
      letI := g
      letI : SecondCountableTopology K := Subtype.secondCountableTopology (K : Set G)
      ∃ S : ImmersedSubgroup.Inclusion W K E G,
        S.inclusion = K.subtype ∧ ImmersedSubgroup.algebraImageValue S = V ∧
        SmoothEmbedding 𝓘(ℝ, W) 𝓘(ℝ, E) (K.subtype : K → G) ∧
        (∀ {P : Type u} {T : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]
          [FiniteDimensional ℝ P] [Group T] [TopologicalSpace T] [T2Space T]
          [SecondCountableTopology T] [ChartedSpace P T] [IsManifold 𝓘(ℝ, P) ∞ T]
          [LieGroup 𝓘(ℝ, P) ∞ T] [ConnectedSpace T]
          (i : ImmersedSubgroup.Inclusion P T E G),
          ImmersedSubgroup.algebraImageValue i = V →
          ∃! e : LieGroups.SmoothGroupIsoValue (E := P) (F := W) T K,
            K.subtype.comp e.val.toMonoidHom = i.inclusion) ∧
        ∃ (D : Submodule ℝ F) (d : ChartedSpace D H),
          letI := d
          IsClosed (H : Set B) ∧
          SmoothEmbedding 𝓘(ℝ, D) 𝓘(ℝ, F) (H.subtype : H → B) ∧
          ∃ e : LieGroups.SmoothGroupIsoValue (E := W) (F := D) K H,
            ∀ x, (e.val x : B) = p (x : G)

/-- For the finite adjoint cover, the lifts of the two exponential subgroups
are the closed simply connected analytic subgroups of the split and
positive-root algebras. -/
def iwasawaLiftType.{e, g, u, v} : Prop :=
  ∀ {E : Type e} {G : Type g} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G],
    let L := GroupLieAlgebra 𝓘(ℝ, E) G
    letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    ∀ (d : CartanData.Data L) (a : Submodule ℝ L), isMaximalAbelianValue L d a →
    ∀ (H₀ : a), isRegularValue L a H₀ →
    (Subgroup.center G : Set G).Finite →
    let B := identityComponentValue L
    let n := IwasawaAlgebra.positiveSubspaceValue L a H₀
    ∃ (F : Submodule ℝ (End L)) (c : ChartedSpace F B),
      letI := c
      ∃ (m : IsManifold 𝓘(ℝ, F) ∞ B) (g : LieGroup 𝓘(ℝ, F) ∞ B),
        letI := m
        letI := g
        SmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, End L) (B.subtype : B → (End L)ˣ) ∧
        ∃ (p : G →* B),
          (∀ (x : G) (v : L), (p x).val.val v =
            (show L from Adjoint.adjointLinearValue (E := E) x (show E from v))) ∧
          ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p ∧ IsCoveringMap p ∧
          Function.Surjective p ∧ p.ker = Subgroup.center G ∧
          (∀ b : B, (p ⁻¹' {b}).Finite) ∧
          ∃ (Abar Nbar : Subgroup B),
            (∀ b : B, b ∈ Abar ↔ ∃ x : a, expAd (x : L) = b.val) ∧
            (∀ b : B, b ∈ Nbar ↔ ∃ x : n, expAd (x : L) = b.val) ∧
            LiftedSubgroup.{e, e, g, e, u, v} (E := E) (F := F) p a Abar ∧
            LiftedSubgroup.{e, e, g, e, u, v} (E := E) (F := F) p n Nbar

end Specs.GeoEleven.D01.IwasawaLift
