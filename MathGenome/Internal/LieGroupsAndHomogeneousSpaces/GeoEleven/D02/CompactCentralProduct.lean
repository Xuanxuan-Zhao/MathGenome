import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CompactCentralProduct
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CompactCover
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CompactDerived
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CompactCenterImage
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.LieCoverCriterion

open Function Set
open scoped ContDiff Manifold

namespace GeoEleven.D02.CompactCentralProduct

open _root_.Specs.GeoEleven.D02.CompactCentralProduct
open _root_.Specs.GeoEleven.D02.CompactCenterImage (centerComponent)

set_option linter.style.haveILetI false
set_option linter.overlappingInstances false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem centerComponent_le_center {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G] [TopologicalSpace G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    centerComponent (E := E) (G := G) ≤ Subgroup.center G := by
  rintro x ⟨y, _, rfl⟩
  exact y.property

private theorem directions_centerComponent {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ConnectedSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    letI := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    Specs.GeoEleven.ClosedDirections.directionsValue (E := E)
        (centerComponent (E := E) (G := G)) =
      (LieAlgebra.center ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) : Set (GroupLieAlgebra 𝓘(ℝ, E) G)) := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  rw [← (CompactCenterImage.centerDirections (E := E) (G := G)).2]
  ext X
  change (∀ t : ℝ, Exponential.exp (t • X) ∈ centerComponent (E := E) (G := G)) ↔
    (∀ t : ℝ, Exponential.exp (t • X) ∈ Subgroup.center G)
  refine ⟨fun h t => centerComponent_le_center (E := E) (h t), ?_⟩
  intro h
  let γ : ℝ → Subgroup.center G := fun t =>
    ⟨Exponential.gamma X t, by
      have ht : Exponential.gamma X t = Exponential.exp (t • X) :=
        Exponential.gamma_eq_exp_smul X t
      exact ht.symm ▸ h t⟩
  have hγ : Continuous γ :=
    (Exponential.gamma_hasInitialVelocity X).1.continuous.subtype_mk _
  have hγ0 : γ 0 = 1 := Subtype.ext (Exponential.gamma_hasInitialVelocity X).2.1
  have hc : range γ ⊆ connectedComponent (1 : Subgroup.center G) :=
    (isConnected_range hγ).subset_connectedComponent ⟨0, hγ0⟩
  intro t
  exact ⟨γ t, hc ⟨t, rfl⟩, Exponential.gamma_eq_exp_smul X t⟩

/-- Identity differential of the product of two commuting homomorphism images. -/
private theorem differential_mul_subtypes {E B C G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] {T H : Subgroup G}
    [SecondCountableTopology T] [ChartedSpace B T] [IsManifold 𝓘(ℝ, B) ∞ T]
    [LieGroup 𝓘(ℝ, B) ∞ T]
    [SecondCountableTopology H] [ChartedSpace C H] [IsManifold 𝓘(ℝ, C) ∞ H]
    [LieGroup 𝓘(ℝ, C) ∞ H]
    (μ : T × H →* G) (hμ : ∀ x, μ x = (x.1 : G) * (x.2 : G))
    (hT : ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, E) ∞ (T.subtype : T → G))
    (hH : ContMDiff 𝓘(ℝ, C) 𝓘(ℝ, E) ∞ (H.subtype : H → G)) :
    letI : ChartedSpace (B × C) (T × H) := prodChartedSpace B T C H
    ∀ v : GroupLieAlgebra 𝓘(ℝ, B × C) (T × H),
      groupHomDifferential (E := B × C) (F := E) μ v =
        groupHomDifferential (E := B) (F := E) T.subtype
          (groupHomDifferential (MonoidHom.fst T H) v) +
        groupHomDifferential (E := C) (F := E) H.subtype
          (groupHomDifferential (MonoidHom.snd T H) v) := by
  intro v
  letI : ChartedSpace (B × C) (T × H) := prodChartedSpace B T C H
  letI : IsManifold 𝓘(ℝ, B × C) ∞ (T × H) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := 𝓘(ℝ, B)) (I' := 𝓘(ℝ, C)) T H
  letI : LieGroup 𝓘(ℝ, B × C) ∞ (T × H) := by
    rw [modelWithCornersSelf_prod]
    exact Prod.instLieGroup (I := 𝓘(ℝ, B)) (I' := 𝓘(ℝ, C))
  let I := 𝓘(ℝ, E)
  let P := 𝓘(ℝ, B × C)
  let f := T.subtype.comp (MonoidHom.fst T H)
  let g := H.subtype.comp (MonoidHom.snd T H)
  have hf₁ : ContMDiff P 𝓘(ℝ, B) ∞ (MonoidHom.fst T H : T × H → T) := by
    change ContMDiff 𝓘(ℝ, B × C) 𝓘(ℝ, B) ∞ (Prod.fst : T × H → T)
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst
  have hg₁ : ContMDiff P 𝓘(ℝ, C) ∞ (MonoidHom.snd T H : T × H → H) := by
    change ContMDiff 𝓘(ℝ, B × C) 𝓘(ℝ, C) ∞ (Prod.snd : T × H → H)
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd
  have hd₁ := DFunLike.congr_fun (groupHomDifferential_comp _ _ hf₁ hT) v
  have hd₂ := DFunLike.congr_fun (groupHomDifferential_comp _ _ hg₁ hH) v
  change groupHomDifferential f v =
    groupHomDifferential T.subtype (groupHomDifferential (MonoidHom.fst T H) v) at hd₁
  change groupHomDifferential g v =
    groupHomDifferential H.subtype (groupHomDifferential (MonoidHom.snd T H) v) at hd₂
  rw [← hd₁, ← hd₂]
  let a : T × H → G × G := fun x => (f x, g x)
  let b : G × G → G := fun x => x.1 * x.2
  have hf : MDifferentiableAt P I f (1 : T × H) :=
    (hT.comp hf₁).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt P I g (1 : T × H) :=
    (hH.comp hg₁).mdifferentiableAt (by simp)
  have hba : b ∘ a = (μ : T × H → G) := funext fun x => (hμ x).symm
  have ha : a 1 = (1, 1) := Prod.ext f.map_one g.map_one
  have hd := mfderiv_comp_apply_of_eq (1 : T × H)
    ((contMDiff_mul I ∞).mdifferentiableAt (by simp) :
      MDifferentiableAt (I.prod I) I b (1, 1))
    (hf.prodMk hg) ha v
  change mfderiv P I (b ∘ a) 1 v =
    mfderiv (I.prod I) I b (1, 1) (mfderiv P (I.prod I) a 1 v) at hd
  rw [hba, show mfderiv P (I.prod I) a 1 = _ from mfderiv_prodMk hf hg] at hd
  simp only [groupHomDifferential_apply]
  exact hd.trans (mfderiv_mul_one_apply (E := E) (G := G) _ _)

theorem compactCentralProduct : compactCentralProductType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ L Z S T H
  letI := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  let finiteL : FiniteDimensional ℝ L := FiniteDimensional.of_injective
    (tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).toLinearEquiv.toLinearMap
    (tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).injective
  letI : FiniteDimensional ℝ Z :=
    @FiniteDimensional.of_injective ℝ _ _ _ _ _ _ _ Z.incl.toLinearMap Subtype.val_injective finiteL
  letI : FiniteDimensional ℝ S :=
    @FiniteDimensional.of_injective ℝ _ _ _ _ _ _ _ S.incl.toLinearMap Subtype.val_injective finiteL
  obtain ⟨hCompl, hS, F, K, normF, spaceF, finiteF, groupK, topK, hausK, countK,
      compactK, chartK, manifoldK, lieK, m, simplyK, hcover⟩ :=
    CompactCover.exists_compactUniversalCover (E := E) (G := G)
  letI := normF
  letI := spaceF
  letI := finiteF
  letI := groupK
  letI := topK
  letI := hausK
  letI := countK
  letI := compactK
  letI := chartK
  letI := manifoldK
  letI := lieK
  letI := simplyK
  refine ⟨hCompl, hS, F, K, normF, spaceF, finiteF, groupK, topK, hausK, countK,
    compactK, chartK, manifoldK, lieK, m, simplyK, ?_⟩
  letI normZ : NormedAddCommGroup Z := Specs.GeoEleven.VectorGroup.basisNormValue Z
  letI : NormedSpace ℝ Z := Specs.GeoEleven.VectorGroup.basisNormedSpaceValue Z
  letI : TopologicalSpace Z :=
    normZ.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let A := Multiplicative Z
  letI : ChartedSpace Z A := Specs.GeoEleven.VectorGroup.chartedSpaceValue Z
  letI : ChartedSpace (Z × F) (A × K) := prodChartedSpace Z A F K
  obtain ⟨p, hp, hpLocal, hpDiscrete, hpCentral, hpD⟩ := hcover
  obtain ⟨hT, htorus⟩ := CompactCenterImage.centralFactorImage (E := E) (G := G)
    m p hpLocal hpD
  obtain ⟨hH, hHClosed, hHConnected, C, cH, mH, lH, hHEmb, hHSemisimple,
    ⟨dH, hdH⟩, _⟩ := CompactDerived.compactDerived (E := E) (G := G)
      hS m p hp hpLocal hpDiscrete hpCentral hpD
  have htorusT : Specs.GeoEleven.TorusDefs.IsTorusValue T := by
    rw [← (show _ = T from hT)]
    exact htorus
  refine ⟨p, hp, hpLocal, hpDiscrete, hpCentral, hpD, hT, hH.symm, htorusT,
    hHClosed, hHConnected, ?_⟩
  obtain ⟨D, hD, cT, mT, lT, hTEmb, ⟨d, hd⟩, _, _⟩ :=
    closedSubgroup.{_, _, 0, 0, 0} (E := E) T htorusT.1.isClosed
  let B : Submodule ℝ E := D.toSubmodule
  letI := cT
  letI := mT
  letI := lT
  letI := cH
  letI := mH
  letI := lH
  letI : SecondCountableTopology T := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  letI : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  letI : ChartedSpace (B × C) (T × H) := prodChartedSpace B T C H
  letI : IsManifold 𝓘(ℝ, B × C) ∞ (T × H) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := 𝓘(ℝ, B)) (I' := 𝓘(ℝ, C)) T H
  letI : LieGroup 𝓘(ℝ, B × C) ∞ (T × H) := by
    rw [modelWithCornersSelf_prod]
    exact Prod.instLieGroup (I := 𝓘(ℝ, B)) (I' := 𝓘(ℝ, C))
  letI := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := B) (G := T)
  letI := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := B) (G := T)
  letI := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := C) (G := H)
  letI := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := C) (G := H)
  have hDZ : (D : Set L) = (Z : Set L) := hD.trans (directions_centerComponent (E := E))
  let eZ : D ≃ₗ⁅ℝ⁆ Z :=
    { toFun := fun x => ⟨x.val, by
        change x.val ∈ (Z : Set L)
        rw [← hDZ]
        exact x.property⟩
      invFun := fun x => ⟨x.val, by
        change x.val ∈ (D : Set L)
        rw [hDZ]
        exact x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := fun {_ _} => rfl }
  let dT := d.trans eZ
  have hdT (v : GroupLieAlgebra 𝓘(ℝ, B) T) :
      (dT v : L) = groupHomDifferential T.subtype v := by
    change (d v : L) = groupHomDifferential T.subtype v
    exact hd v
  let μ : (T × H) →* G :=
    { toFun := fun x => (x.1 : G) * (x.2 : G)
      map_one' := one_mul 1
      map_mul' := by
        intro x y
        have hcomm := Subgroup.mem_center_iff.mp
          (centerComponent_le_center (E := E) y.1.property) (x.2 : G)
        change ((x.1 : G) * (y.1 : G)) * ((x.2 : G) * (y.2 : G)) =
          ((x.1 : G) * (x.2 : G)) * ((y.1 : G) * (y.2 : G))
        simp only [mul_assoc]
        rw [← mul_assoc (y.1 : G), ← hcomm, mul_assoc] }
  have hμ : ContMDiff 𝓘(ℝ, B × C) 𝓘(ℝ, E) ∞ (μ : T × H → G) := by
    change ContMDiff 𝓘(ℝ, B × C) 𝓘(ℝ, E) ∞ (fun x : T × H => (x.1 : G) * (x.2 : G))
    rw [modelWithCornersSelf_prod]
    exact (hTEmb.1.1.comp contMDiff_fst).mul (hHEmb.1.1.comp contMDiff_snd)
  have hμD (v : GroupLieAlgebra 𝓘(ℝ, B × C) (T × H)) :
      groupHomDifferential (E := B × C) (F := E) μ v =
        (dT (groupHomDifferential (MonoidHom.fst T H) v) : L) +
        (dH (groupHomDifferential (MonoidHom.snd T H) v) : L) := by
    rw [hdT, hdH]
    exact differential_mul_subtypes μ (fun _ => rfl) hTEmb.1.1 hHEmb.1.1 v
  obtain ⟨dP, hdP⟩ := exists_lieEquivProd (E := B) (G := T) (F := C) (H := H)
  let sum := Submodule.prodEquivOfIsCompl Z.toSubmodule S.toSubmodule
    (LieSubmodule.isCompl_toSubmodule.mpr hCompl)
  have hμBijective : Bijective (groupHomDifferential (E := B × C) (F := E) μ) := by
    have heq : (groupHomDifferential (E := B × C) (F := E) μ : _ → _) =
        sum ∘ Prod.map dT dH ∘ dP := by
      funext v
      rw [hμD v]
      change _ = sum (Prod.map dT dH (dP v))
      rw [hdP v]
      rfl
    rw [heq]
    exact sum.bijective.comp ((dT.bijective.prodMap dH.bijective).comp dP.bijective)
  obtain ⟨hSurj, _, _, hDiscrete, hCentral⟩ :=
    lieCoverCriterion (E := B × C) (F := E) μ hμ hμBijective
  letI : CompactSpace T := isCompact_iff_compactSpace.mp htorusT.1
  letI : CompactSpace H := isCompact_iff_compactSpace.mp hHClosed.isCompact
  letI : CompactSpace μ.ker := isCompact_iff_compactSpace.mp
    (isClosed_singleton.preimage hμ.continuous).isCompact
  letI : DiscreteTopology μ.ker := hDiscrete
  letI : ConnectedSpace T := isConnected_iff_connectedSpace.mp htorusT.2.1
  letI : ConnectedSpace H := hHConnected
  exact ⟨B, C, cT, cH, mT, lT, mH, lH, hTEmb, hHEmb, hHSemisimple, dT, dH, hdT, hdH,
    μ, fun _ => rfl, hμ, hSurj, hμBijective, hμD, finite_of_compact_of_discrete,
    hCentral inferInstance⟩

end GeoEleven.D02.CompactCentralProduct
