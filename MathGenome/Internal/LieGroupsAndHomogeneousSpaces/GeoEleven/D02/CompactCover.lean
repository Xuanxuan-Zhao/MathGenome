import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CompactCover
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.NegativeIntegrationCompact
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.CompactLieStructure
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.LieIII
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CoverExistence
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.UniversalCover
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.VectorGroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.LieFunctor
import Batteries.Tactic.OpenPrivate

open scoped ContDiff Manifold
open Function

namespace GeoEleven.D02.CompactCover

open _root_.Specs.GeoEleven.D02.CompactCover
open private simplyConnectedSpace_prod from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.LiftedGroup
open private discrete_central_kernel from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.UniversalCover

/-- Addition of the inclusions is a Lie equivalence when one of the complementary
ideals is the center. -/
private noncomputable def centerDerivedEquiv {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {S : LieIdeal ℝ L} (h : IsCompl (LieAlgebra.center ℝ L) S) :
    (LieAlgebra.center ℝ L × S) ≃ₗ⁅ℝ⁆ L := by
  let Z := LieAlgebra.center ℝ L
  let e := Submodule.prodEquivOfIsCompl Z.toSubmodule S.toSubmodule
    (LieSubmodule.isCompl_toSubmodule.mpr h)
  have hc (z : Z) (x : L) : ⁅x, (z : L)⁆ = 0 :=
    (LieModule.mem_maxTrivSubmodule ℝ L L (z : L)).mp z.property x
  have hcz (z : Z) (x : L) : ⁅(z : L), x⁆ = 0 := by
    rw [← lie_skew (z : L) x, hc, neg_zero]
  exact
    { toLinearMap := e.toLinearMap
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_lie' := by
        intro x y
        change ⁅(x.1 : L), (y.1 : L)⁆ + ⁅(x.2 : L), (y.2 : L)⁆ =
          ⁅(x.1 : L) + (x.2 : L), (y.1 : L) + (y.2 : L)⁆
        simp only [add_lie, lie_add, hc, hcz, zero_add] }

@[local instance]
private theorem lieGroup_minSmoothness
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
theorem exists_compactUniversalCover : exists_compactUniversalCoverType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ L Z S
  letI := _root_.Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := _root_.Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  let finiteL : FiniteDimensional ℝ L := FiniteDimensional.of_injective
    (tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).toLinearEquiv.toLinearMap
    (tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).injective
  letI : FiniteDimensional ℝ Z :=
    @FiniteDimensional.of_injective ℝ _ _ _ _ _ _ _ Z.incl.toLinearMap Subtype.val_injective finiteL
  letI : FiniteDimensional ℝ S :=
    @FiniteDimensional.of_injective ℝ _ _ _ _ _ _ _ S.incl.toLinearMap Subtype.val_injective finiteL
  obtain ⟨_, _, _, _, hCompl, hNegative, hSemisimple, _⟩ :=
    C05.CompactLieStructure.exists_biInvariantMetric_with_derived_split (E := E) (G := G)
  refine ⟨hCompl, hSemisimple, ?_⟩

  obtain ⟨F, K, normF, spaceF, finiteF, groupK, topK, hausK, countK,
    connK, simplyK, chartK, manifoldK, lieK, ⟨m⟩⟩ := GeoEleven.D02.exists_simplyConnectedIntegration S
  letI := normF
  letI := spaceF
  letI := finiteF
  letI := groupK
  letI := topK
  letI := hausK
  letI := countK
  letI := connK
  letI := simplyK
  letI := chartK
  letI := manifoldK
  letI := lieK
  letI : CompactSpace K :=
    NegativeIntegrationCompact.compact_of_negativeKillingForm_integration (E := F) (G := K)
      m.symm hNegative
  refine ⟨F, K, normF, spaceF, finiteF, groupK, topK, hausK, countK, inferInstance,
    chartK, manifoldK, lieK, m, simplyK, ?_⟩

  intro A
  letI normZ : NormedAddCommGroup Z := _root_.Specs.GeoEleven.VectorGroup.basisNormValue Z
  letI : NormedSpace ℝ Z := _root_.Specs.GeoEleven.VectorGroup.basisNormedSpaceValue Z
  letI : TopologicalSpace Z := normZ.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  letI : ChartedSpace Z A := _root_.Specs.GeoEleven.VectorGroup.chartedSpaceValue Z
  letI : ChartedSpace (Z × F) (A × K) := prodChartedSpace Z A F K
  let P := A × K
  letI : IsManifold 𝓘(ℝ, Z) ∞ A := VectorGroup.isManifold
  letI : LieGroup 𝓘(ℝ, Z) ∞ A := VectorGroup.lieGroup
  letI : T2Space A := (VectorGroup.topology (E := Z)).1
  letI : SecondCountableTopology A := (VectorGroup.topology (E := Z)).2
  letI : SimplyConnectedSpace A := (VectorGroup.simplyConnected (E := Z)).2
  letI : SimplyConnectedSpace P := simplyConnectedSpace_prod A K
  letI : IsManifold 𝓘(ℝ, Z × F) ∞ P := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := 𝓘(ℝ, Z)) (I' := 𝓘(ℝ, F)) A K
  letI : LieGroup 𝓘(ℝ, Z × F) ∞ P := by
    rw [modelWithCornersSelf_prod]
    exact Prod.instLieGroup (I := 𝓘(ℝ, Z)) (I' := 𝓘(ℝ, F))

  -- Mark the product by adding the central and derived components.
  let cZ := VectorGroup.tangentCoordinates (1 : A)
  let zCoords : GroupLieAlgebra 𝓘(ℝ, Z) A ≃ₗ⁅ℝ⁆ Z :=
    { cZ.toLinearEquiv with
      map_lie' := by
        intro x y
        change cZ ⁅x, y⁆ = ⁅cZ x, cZ y⁆
        calc
          cZ ⁅x, y⁆ = 0 := (congrArg cZ (VectorGroup.bracket_eq_zero x y)).trans cZ.map_zero
          _ = ⁅cZ x, cZ y⁆ := (trivial_lie_zero Z Z (cZ x) (cZ y)).symm }
  obtain ⟨Dprod, hDprod⟩ := exists_lieEquivProd (E := Z) (G := A) (F := F) (H := K)
  let Dfactors := LieEquiv.ofBijective (zCoords.toLieHom.prodMap m.toLieHom)
    (zCoords.bijective.prodMap m.bijective)
  let mP : _root_.Specs.GeoEleven.MarkedIntegration.LieGroupMarkingValue (Z × F) P L :=
    (Dprod.trans Dfactors).trans (centerDerivedEquiv hCompl)
  have hmP (v : GroupLieAlgebra 𝓘(ℝ, Z × F) P) :
      mP v =
        (VectorGroup.tangentCoordinates (1 : A) (groupHomDifferential (MonoidHom.fst A K) v) : Z).val +
        (m (groupHomDifferential (MonoidHom.snd A K) v)).val := by
    change ((zCoords (Dprod v).1 : Z) : L) + ((m (Dprod v).2 : S) : L) = _
    rw [hDprod]
    rfl

  -- Transfer the universal covering projection along the marked isomorphism.
  obtain ⟨C, topC, q, e, hq⟩ := exists_basedUniversalCover E G inferInstance 1
  letI := topC
  letI : SimplyConnectedSpace C := hq.2
  obtain ⟨hausC, countC, lawC, chartC, _, manifoldC, lieC, f, hfq, hlocal, _, _, D, hD⟩ :=
    exists_universalCoverLieGroup (E := E) q e hq
  letI := hausC
  letI := countC
  letI := lawC
  letI := chartC
  letI := manifoldC
  letI := lieC
  have hfLocal : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (f : C → G) := hfq.symm ▸ hlocal
  obtain ⟨iso, _, _⟩ := GeoEleven.D02.lieIII.2 mP D
  let u : P ≃ₘ^∞⟮𝓘(ℝ, Z × F), 𝓘(ℝ, E)⟯ C :=
    ⟨iso.val.val.toEquiv, iso.val.property.1, iso.val.property.2⟩
  let p : P →* G := f.comp iso.val.val.toMonoidHom
  have hp : IsCoveringMap (p : P → G) := by
    have hf : IsCoveringMap (f : C → G) := hfq.symm ▸ hq.1.1
    exact hf.comp_homeomorph u.toHomeomorph
  have hpLocal : IsLocalDiffeomorph 𝓘(ℝ, Z × F) 𝓘(ℝ, E) ∞ (p : P → G) :=
    fun x => IsLocalDiffeomorphAt.comp 𝓘(ℝ, E) G (u.isLocalDiffeomorph x) (hfLocal (u x))
  have hsurj : Surjective (f : C → G) := hfq.symm ▸ hq.1.2.1
  letI : IsTopologicalGroup P := topologicalGroup_of_lieGroup 𝓘(ℝ, Z × F) ∞
  obtain ⟨hd, hc⟩ := discrete_central_kernel p hp
  refine ⟨p, ⟨⟨hp, hsurj.comp iso.val.val.surjective, p.map_one⟩, inferInstance⟩,
    hpLocal, hd, hc, ?_⟩
  intro v
  have hcomp := groupHomDifferential_comp (E := Z × F) (F := E) (P := E)
    iso.val.val.toMonoidHom f iso.val.property.1 hfLocal.contMDiff
  exact (DFunLike.congr_fun hcomp v).trans
    (((hD _).symm.trans (iso.property v)).trans (hmP v))

end GeoEleven.D02.CompactCover
