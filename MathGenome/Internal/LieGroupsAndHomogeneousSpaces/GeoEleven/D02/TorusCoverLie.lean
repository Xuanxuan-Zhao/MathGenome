import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.TorusCoverLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CompactCover
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusLieCentralizer
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.CompactTorusClosure
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CentralInTorus
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpNaturality

open scoped ContDiff Manifold
open Function Set

namespace GeoEleven.D02.TorusCoverLie

open _root_.Specs.GeoEleven.D02.TorusCoverLie
open _root_.Specs.GeoEleven.ClosedDirections (directionsValue)
open _root_.Specs.GeoEleven.Exponential (expValue)
open GeoEleven.Exponential (map_exp)

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
theorem exists_compactUniversalCover_torusLift : exists_compactUniversalCover_torusLiftType := by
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
  obtain ⟨hCompl, hSemi, F, K, normF, spaceF, finiteF, groupK, topK, hausK, countK, compactK,
      chartK, manifoldK, lieK, m, simplyK, hCover⟩ :=
    CompactCover.exists_compactUniversalCover (E := E) (G := G)
  refine ⟨hCompl, hSemi, F, K, normF, spaceF, finiteF, groupK, topK, hausK, countK, compactK,
    chartK, manifoldK, lieK, m, simplyK, ?_⟩
  intro A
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
  letI : IsManifold 𝓘(ℝ, Z × F) ∞ P := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := 𝓘(ℝ, Z)) (I' := 𝓘(ℝ, F)) A K
  letI : LieGroup 𝓘(ℝ, Z × F) ∞ P := by
    rw [modelWithCornersSelf_prod]
    exact Prod.instLieGroup (I := 𝓘(ℝ, Z)) (I' := 𝓘(ℝ, F))
  obtain ⟨p, hp, hpLocal, hpDiscrete, hpCentral, hpSum⟩ := hCover
  refine ⟨p, hp, hpLocal, hpDiscrete, hpCentral, hpSum, ?_⟩

  letI := _root_.Specs.GeoEleven.TangentLie.tangentLieRingValue (E := F) (G := K)
  letI := _root_.Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := F) (G := K)
  let LK := GroupLieAlgebra 𝓘(ℝ, F) K
  let LP := GroupLieAlgebra 𝓘(ℝ, Z × F) P
  let d := groupHomDifferential (E := Z × F) (F := E) p
  let dFst := groupHomDifferential (E := Z × F) (F := Z) (MonoidHom.fst A K)
  let dSnd := groupHomDifferential (E := Z × F) (F := F) (MonoidHom.snd A K)
  let zCoord (v : LP) : Z := VectorGroup.tangentCoordinates (1 : A) (dFst v)
  let sCoord (v : LP) : S := m (dSnd v)
  let e := Submodule.prodEquivOfIsCompl Z.toSubmodule S.toSubmodule
    (LieSubmodule.isCompl_toSubmodule.mpr hCompl)
  have hd (v : LP) : d v = e (zCoord v, sCoord v) := hpSum v
  have hdBij : Bijective d := by
    have hcast : (d : LP → L) =
        (tangentSpaceCast 𝓘(ℝ, E) (p 1) 1) ∘ mfderiv 𝓘(ℝ, Z × F) 𝓘(ℝ, E) p 1 := by
      funext v
      exact groupHomDifferential_apply p v
    rw [hcast]
    exact (tangentSpaceCast 𝓘(ℝ, E) (p 1) 1).bijective.comp
      (hpLocal.isInvertible_mfderiv (by simp) 1).bijective

  -- Split the torus algebra using its self-centralizer property.
  intro T hT
  obtain ⟨t, ht, htAb, htExp⟩ := torus_eq_exp_lieSubalgebra (E := E) T hT.1
  obtain ⟨t', ht', htCent, _⟩ := maximalTorus_lieCentralizer (E := E) T hT
  have htEq : t' = t := SetLike.coe_injective (ht'.trans ht.symm)
  subst t'
  let tS := t.comap S.incl
  have hzComm (z : Z) (y : L) : ⁅y, (z : L)⁆ = 0 :=
    (LieModule.mem_maxTrivSubmodule ℝ L L (z : L)).mp z.property y
  have hz (z : Z) : (z : L) ∈ t :=
    (htCent z).mp fun y _ => by rw [← lie_skew (z : L) y, hzComm, neg_zero]
  have hsumMem (z : Z) (s : S) : (z.val + s.val : L) ∈ t ↔ s ∈ tS := by
    change z.val + s.val ∈ t ↔ s.val ∈ t
    constructor
    · intro h
      simpa using t.sub_mem h (hz z)
    · exact t.add_mem (hz z)
  have htSplit (x : L) : x ∈ t ↔ ∃ (z : Z) (s : tS), x = z.val + s.val.val := by
    constructor
    · intro hx
      let pair := e.symm x
      have he : (pair.1 : L) + (pair.2 : L) = x := e.apply_symm_apply x
      exact ⟨pair.1, ⟨pair.2, (hsumMem _ _).mp (he.symm ▸ hx)⟩, he.symm⟩
    · rintro ⟨z, s, rfl⟩
      exact (hsumMem z s).mpr s.property
  have htSAb (x : S) (hx : x ∈ tS) (y : S) (hy : y ∈ tS) : ⁅x, y⁆ = 0 :=
    Subtype.ext (htAb (x : L) hx (y : L) hy)
  have htSMax (B : LieSubalgebra ℝ S)
      (hB : ∀ x ∈ B, ∀ y ∈ B, ⁅x, y⁆ = 0) (hLe : tS ≤ B) : B = tS := by
    apply le_antisymm _ hLe
    intro x hx
    change (x : L) ∈ t
    apply (htCent x).mp
    intro y hy
    obtain ⟨z, s, rfl⟩ := (htSplit y).mp hy
    rw [lie_add, hzComm, zero_add]
    exact congrArg (fun v : S => (v : L)) (hB x hx s (hLe s.property))

  -- Transport the maximal abelian summand to the compact derived factor.
  let b := tS.comap m.toLieHom
  have hbAb (v : LK) (hv : v ∈ b) (w : LK) (hw : w ∈ b) : ⁅v, w⁆ = 0 := by
    apply m.injective
    rw [m.toLieHom.map_lie, map_zero]
    exact htSAb _ hv _ hw
  have hbMax (B : LieSubalgebra ℝ LK)
      (hB : ∀ v ∈ B, ∀ w ∈ B, ⁅v, w⁆ = 0) (hLe : b ≤ B) : B = b := by
    have hMapAb : ∀ x ∈ B.map m.toLieHom, ∀ y ∈ B.map m.toLieHom, ⁅x, y⁆ = 0 := by
      intro x hx y hy
      obtain ⟨v, hv, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hx
      obtain ⟨w, hw, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hy
      rw [← m.toLieHom.map_lie, hB v hv w hw, map_zero]
    have hMapLe : tS ≤ B.map m.toLieHom := by
      intro x hx
      obtain ⟨v, hv⟩ := m.surjective x
      have hvb : v ∈ b := by change m.toLieHom v ∈ tS; rwa [hv]
      exact (LieSubalgebra.mem_map _ _ _).mpr ⟨v, hLe hvb, hv⟩
    have hMap := htSMax _ hMapAb hMapLe
    apply le_antisymm _ hLe
    intro v hv
    change m v ∈ tS
    rw [← hMap]
    exact (LieSubalgebra.mem_map _ _ _).mpr ⟨v, hv, rfl⟩
  obtain ⟨TK, hTKExp, hTK, hTKDir⟩ := exists_maximalTorus_exp (E := F) b hbAb hbMax
  let U := (⊤ : Subgroup A).prod TK
  refine ⟨t, TK, ht, htSplit, htSAb, htSMax, hTK, hTKDir.symm, ?_⟩

  have hNat (v : LP) : p (expValue (E := Z × F) v) = expValue (E := E) (d v) :=
    map_exp p hpLocal.contMDiff v
  have hFst (v : LP) : (expValue (E := Z × F) v : P).1 = Multiplicative.ofAdd (zCoord v) := by
    have hSmooth : ContMDiff 𝓘(ℝ, Z × F) 𝓘(ℝ, Z) ∞ (MonoidHom.fst A K : P → A) := by
      rw [modelWithCornersSelf_prod]
      exact contMDiff_fst
    exact (map_exp (MonoidHom.fst A K) hSmooth v).trans (VectorGroup.exp_eq (dFst v))
  have hSnd (v : LP) : (expValue (E := Z × F) v : P).2 = expValue (E := F) (dSnd v) := by
    have hSmooth : ContMDiff 𝓘(ℝ, Z × F) 𝓘(ℝ, F) ∞ (MonoidHom.snd A K : P → K) := by
      rw [modelWithCornersSelf_prod]
      exact contMDiff_snd
    exact map_exp (MonoidHom.snd A K) hSmooth v
  have hdMem (v : LP) : d v ∈ t ↔ dSnd v ∈ b := by
    rw [hd]
    exact hsumMem (zCoord v) (sCoord v)
  -- Projecting exponential curves identifies the exponential image in the cover.
  have hUExp : (U : Set P) = expValue (E := Z × F) '' {v : LP | d v ∈ t} := by
    ext u
    constructor
    · intro hu
      have huK : u.2 ∈ (TK : Set K) := hu.2
      rw [hTKExp] at huK
      obtain ⟨w, hw, hwu⟩ := huK
      obtain ⟨v, hv⟩ := hdBij.surjective (e (u.1.toAdd, m w))
      have hcoords := e.injective ((hd v).symm.trans hv)
      have hfst : zCoord v = u.1.toAdd := congrArg Prod.fst hcoords
      have hsnd : dSnd v = w := m.injective (congrArg Prod.snd hcoords)
      refine ⟨v, (hdMem v).mpr (hsnd.symm ▸ hw), Prod.ext ?_ ?_⟩
      · rw [hFst, hfst]
        rfl
      · rw [hSnd, hsnd, hwu]
    · rintro ⟨v, hv, rfl⟩
      refine ⟨Subgroup.mem_top _, ?_⟩
      change (expValue (E := Z × F) v : P).2 ∈ (TK : Set K)
      rw [hSnd, hTKExp]
      exact ⟨dSnd v, (hdMem v).mp hv, rfl⟩
  have hMap : U.map p = T := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu' : u ∈ (U : Set P) := hu
      rw [hUExp] at hu'
      obtain ⟨v, hv, rfl⟩ := hu'
      change p (expValue (E := Z × F) v) ∈ (T : Set G)
      rw [hNat, htExp]
      exact ⟨d v, hv, rfl⟩
    · intro hy
      change y ∈ (T : Set G) at hy
      rw [htExp] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨v, rfl⟩ := hdBij.surjective x
      refine ⟨expValue (E := Z × F) v, ?_, hNat v⟩
      change expValue (E := Z × F) v ∈ (U : Set P)
      rw [hUExp]
      exact ⟨v, hx, rfl⟩
  -- The central kernel is already contained in the product subgroup.
  have hKer : p.ker ≤ U := by
    intro u hu
    have hc := hpCentral hu
    rw [Subgroup.center_prod] at hc
    exact ⟨Subgroup.mem_top _, center_le_maximalTorus (E := F) TK hTK hc.2⟩
  have hPre : T.comap p = U := by
    apply le_antisymm _ (by rw [← Subgroup.map_le_iff_le_comap, hMap])
    intro u hu
    have huT : p u ∈ U.map p := hMap.symm ▸ (show p u ∈ T from hu)
    obtain ⟨v, hv, heq⟩ := Subgroup.mem_map.mp huT
    have hdiff : v⁻¹ * u ∈ p.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, heq, inv_mul_cancel]
    have hcancel : v * (v⁻¹ * u) = u := mul_inv_cancel_left v u
    exact hcancel ▸ U.mul_mem hv (hKer hdiff)
  have hConn : IsConnected (U : Set P) :=
    (isConnected_univ (α := A)).prod hTK.1.2.1
  have hDir (v : LP) : v ∈ directionsValue (E := Z × F) U ↔ d v ∈ t := by
    rw [← hPre]
    have hscale (a : ℝ) : p (expValue (E := Z × F) (a • v)) =
        expValue (E := E) (a • d v) := by rw [hNat, map_smul]
    change (∀ a : ℝ, p (expValue (E := Z × F) (a • v)) ∈ T) ↔ d v ∈ t
    simp only [hscale]
    change d v ∈ directionsValue (E := E) T ↔ d v ∈ (t : Set L)
    rw [ht]
  refine ⟨hPre, hConn, hMap, ?_⟩
  refine ⟨fun v hv => (hDir v).mp hv, hdBij.injective.injOn, ?_⟩
  intro x hx
  obtain ⟨v, rfl⟩ := hdBij.surjective x
  exact ⟨v, (hDir v).mpr hx, rfl⟩

end GeoEleven.D02.TorusCoverLie
