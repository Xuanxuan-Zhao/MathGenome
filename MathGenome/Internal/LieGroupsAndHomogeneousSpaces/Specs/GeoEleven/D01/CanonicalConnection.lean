import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.ReductiveDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.PrincipalConnectionDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.CosetPrincipal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.MaurerCartan

open scoped ContDiff Manifold

namespace Specs.GeoEleven.CanonicalConnection

/-- The canonical connection on the principal bundle of a reductive presentation.
The differential of the subgroup inclusion identifies its values and curvature
with elements of the ambient identity tangent space. -/
def canonicalConnectionType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {H : Subgroup G} (P : ReductiveDefs.ReductivePresentationValue (E := E) H),
    ∃ (A B : Submodule ℝ E) (cH : ChartedSpace A H) (cQ : ChartedSpace B (G ⧸ H)),
      letI := cH
      letI := cQ
      letI := CosetPrincipal.rightMulAction H
      let I := 𝓘(ℝ, E)
      IsManifold 𝓘(ℝ, A) ∞ H ∧
      _root_.GeoEleven.SmoothEmbedding 𝓘(ℝ, A) I (H.subtype : H → G) ∧
      IsManifold 𝓘(ℝ, B) ∞ (G ⧸ H) ∧
      BundleCharts.SmoothPrincipalBundleValue (EB := B) (EP := E) (EH := A)
        H (QuotientGroup.mk : G → G ⧸ H) ∧
      ∃ (lH : LieGroup 𝓘(ℝ, A) ∞ H) (eta : Forms.FormValue (M := G) I 1 A),
        letI := lH
        let D : A →L[ℝ] E := LieGroups.groupHomDifferentialValue (E := A) (F := E) H.subtype
        PrincipalConnectionDefs.IsPrincipalConnection (H := H) eta ∧
        (∀ (g : G) (v : Fin 1 → TangentSpace I g),
          D (eta g v) = (ReductiveDefs.projHValue P (MaurerForm.maurerFormValue (E := E) g v) :
            GroupLieAlgebra I G)) ∧
        (∀ a : G, Forms.pullbackValue I I (LieGroups.leftTranslationValue a) eta = eta) ∧
        (∀ g : G, PrincipalConnectionDefs.horizontalSpaceValue eta g =
          P.m.map (mfderiv I I (LieGroups.leftTranslationValue g) (1 : G)).toLinearMap) ∧
        ∀ (g : G) (X Y : P.m),
          D (PrincipalConnectionDefs.curvatureFormValue (H := H) eta g
            (fun i => mfderiv I I (LieGroups.leftTranslationValue g) (1 : G)
              (![↑X, ↑Y] i))) =
            -(ReductiveDefs.bracketHValue P X Y : GroupLieAlgebra I G)

end Specs.GeoEleven.CanonicalConnection
