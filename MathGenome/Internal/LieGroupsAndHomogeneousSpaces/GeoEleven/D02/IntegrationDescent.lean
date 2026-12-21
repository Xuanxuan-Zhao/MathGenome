import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.IntegrationDescent
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.LieII
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CoverExistence
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.UniversalCover
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CoverDescent

open scoped ContDiff Manifold
open Specs.GeoEleven.IntegrationDescent
open Specs.GeoEleven.LieGroups (SmoothGroupHomValue groupHomDifferentialValue)

namespace GeoEleven.D02

/-- A smooth homomorphism integrates the Lie map on the base exactly when it
pulls back to the unique integral on the universal cover. -/
theorem integrationDescent : integrationDescentType := by
  intro E G F H P C
    _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _
    p hcover hp D hD A
  let : SimplyConnectedSpace C := hcover.2
  let : LieRing (GroupLieAlgebra 𝓘(ℝ, P) C) :=
    Specs.GeoEleven.TangentLie.tangentLieRingValue (E := P) (G := C)
  let : LieRing (GroupLieAlgebra 𝓘(ℝ, E) G) :=
    Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  let : LieRing (GroupLieAlgebra 𝓘(ℝ, F) H) :=
    Specs.GeoEleven.TangentLie.tangentLieRingValue (E := F) (G := H)
  let : LieAlgebra ℝ (GroupLieAlgebra 𝓘(ℝ, P) C) :=
    Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := P) (G := C)
  let : LieAlgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
    Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  let : LieAlgebra ℝ (GroupLieAlgebra 𝓘(ℝ, F) H) :=
    Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := F) (G := H)
  obtain ⟨u, hu, _, hu_unique⟩ :=
    LieII.existsUnique_integratingHom (E := P) (G := C) (F := F) (H := H)
      (A.comp D.toLieHom)
  have hp_smooth : ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ p := hp.contMDiff
  have hfactor (f : SmoothGroupHomValue (E := E) (F := F) G H) :
      (∀ v, groupHomDifferentialValue (E := E) (F := F) f.val v = A v) ↔
        f.val.comp p = u.val := by
    have chain (v : TangentSpace 𝓘(ℝ, P) (1 : C)) :
        groupHomDifferentialValue (E := P) (F := F) (f.val.comp p) v =
          groupHomDifferentialValue (E := E) (F := F) f.val (D v) := by
      rw [hD]
      exact DFunLike.congr_fun (groupHomDifferential_comp p f.val hp_smooth f.property) v
    constructor
    · intro hf
      let lift : SmoothGroupHomValue (E := P) (F := F) C H :=
        ⟨f.val.comp p, f.property.comp hp_smooth⟩
      exact congrArg Subtype.val (hu_unique lift (fun v => (chain v).trans (hf (D v))))
    · intro hf v
      have hv := chain (D.symm v)
      rw [hf, D.apply_symm_apply] at hv
      exact hv.symm.trans ((hu (D.symm v)).trans (congrArg A (D.apply_symm_apply v)))
  have hdescent := coverDescent (E := P) (F := E) (P := F) p u.val hcover.1 hp u.property
  refine ⟨u, hu, hu_unique, hfactor, ?_⟩
  constructor
  · intro hker
    obtain ⟨f, ⟨hsmooth, hf⟩, hf_unique⟩ := hdescent.mp hker
    let descended : SmoothGroupHomValue (E := E) (F := F) G H := ⟨f, hsmooth⟩
    refine ⟨descended, (hfactor descended).mpr hf, ?_⟩
    intro g hg
    exact Subtype.ext (hf_unique g.val ⟨g.property, (hfactor g).mp hg⟩)
  · rintro ⟨f, hf, _⟩
    intro x hx
    change p x = 1 at hx
    change u.val x = 1
    rw [← (hfactor f).mp hf, MonoidHom.comp_apply, hx, map_one]

/-- Realize the integration and descent criterion on a universal covering Lie
group constructed from the connected source. -/
theorem exists_universalCover_integrationDescent : exists_universalCover_integrationDescentType := by
  intro E G _ _ _ _ _ _ _ _ hm _ _ F H _ _ _ _ _ _ _ _ _ _
  obtain ⟨C, top, q, e, hcover⟩ := exists_basedUniversalCover E G hm 1
  let : TopologicalSpace C := top
  obtain ⟨hausdorff, secondCountable, law, charts, hlaw, manifold, lieGroup, p, hpq, hlocal,
    _, _, D, hD⟩ := exists_universalCoverLieGroup (E := E) q e hcover
  let : T2Space C := hausdorff
  let : SecondCountableTopology C := secondCountable
  let : Group C := law
  let : ChartedSpace E C := charts
  let : IsManifold 𝓘(ℝ, E) ∞ C := manifold
  let : LieGroup 𝓘(ℝ, E) ∞ C := lieGroup
  have hbased : GeoElevenSpecs.D02.BasedUniversalCover p (1 : C) (1 : G) := by
    rw [hpq, hlaw.2.1]
    exact hcover
  have hp : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ p := hpq.symm ▸ hlocal
  refine ⟨C, top, hausdorff, secondCountable, law, charts, manifold, lieGroup, p,
    hbased, hp, D, hD, ?_⟩
  intro A
  exact integrationDescent p hbased hp D hD A

/-- For a simply connected source, every Lie algebra map integrates uniquely. -/
theorem existsUnique_integration_of_simplyConnected :
    existsUnique_integration_of_simplyConnectedType := by
  intro E G F H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A
  obtain ⟨f, hf, _, hf_unique⟩ :=
    LieII.existsUnique_integratingHom (E := E) (G := G) (F := F) (H := H) A
  exact ⟨f, hf, hf_unique⟩

end GeoEleven.D02
