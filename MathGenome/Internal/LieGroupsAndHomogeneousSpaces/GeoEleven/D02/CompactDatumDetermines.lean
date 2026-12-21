import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CompactDatumDetermines
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CompactAlgebraReconstruction
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CoverPeriodImage
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.LieII
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpNaturality
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CoverDescent

open scoped ContDiff Manifold TensorProduct

set_option linter.overlappingInstances false
set_option linter.style.haveILetI false

namespace GeoEleven.D02.CompactDatumDetermines

open Specs.GeoEleven.ClosedDirections (directionsValue)
open Specs.GeoEleven.Exponential (expValue)
open Specs.GeoEleven.D02.CompactAlgebraReconstruction (TorusModel PeriodDatum realExtension)
open Specs.GeoEleven.D02.CompactDatumDetermines (compactDatumDeterminesType)
open Specs.GeoEleven.TorusDefs (IsMaximalTorusValue)
open Specs.GeoEleven.TangentLie (tangentLieRingValue tangentLieAlgebraValue)
open GeoEleven.Exponential (map_exp)

local notation "𝔤[" E "," G "]" => GroupLieAlgebra 𝓘(ℝ, E) G
local notation "d[" X "," Y "]" =>
  Specs.GeoEleven.LieGroups.groupHomDifferentialValue (E := X) (F := Y)
local notation "exp[" X "]" => expValue (E := X)

section Integration

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [ConnectedSpace G]
  {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
  [ChartedSpace F H] [IsManifold 𝓘(ℝ, F) ∞ H] [LieGroup 𝓘(ℝ, F) ∞ H]

noncomputable local instance : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)
noncomputable local instance : LieGroup 𝓘(ℝ, F) (minSmoothness ℝ 3) H :=
  LieGroup.of_le (n := ∞) (by simp)

noncomputable local instance : LieRing 𝔤[E,G] := tangentLieRingValue (E := E) (G := G)
noncomputable local instance : LieAlgebra ℝ 𝔤[E,G] := tangentLieAlgebraValue (E := E) (G := G)
noncomputable local instance : LieRing 𝔤[F,H] := tangentLieRingValue (E := F) (G := H)
noncomputable local instance : LieAlgebra ℝ 𝔤[F,H] := tangentLieAlgebraValue (E := F) (G := H)

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
private theorem integrate_of_maps_periods (T : Subgroup G) (hT : IsMaximalTorusValue T)
    (a : 𝔤[E,G] →ₗ⁅ℝ⁆ 𝔤[F,H])
    (hPeriods : ∀ x ∈ directionsValue (E := E) T, exp[E] x = 1 → exp[F] (a x) = 1) :
    ∃ f : G →* H, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f ∧ ∀ x, d[E,F] f x = a x := by
  let L := 𝔤[E,G]
  let Z := LieAlgebra.center ℝ L
  letI finiteL : FiniteDimensional ℝ L := FiniteDimensional.of_injective
    (tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).toLinearEquiv.toLinearMap
    (tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).injective
  letI : FiniteDimensional ℝ Z :=
    @FiniteDimensional.of_injective ℝ _ _ _ _ _ _ _ Z.incl.toLinearMap Subtype.val_injective finiteL
  obtain ⟨_, _, B, K, normB, spaceB, finiteB, groupK, topK, hausK, countK, _, chartK,
      manifoldK, lieK, _, _, hCover⟩ :=
    TorusCoverLie.exists_compactUniversalCover_torusLift (E := E) (G := G)
  letI := normB
  letI := spaceB
  letI := finiteB
  letI := groupK
  letI := topK
  letI := hausK
  letI := countK
  letI := chartK
  letI := manifoldK
  letI := lieK
  letI normZ : NormedAddCommGroup Z := Specs.GeoEleven.VectorGroup.basisNormValue Z
  letI : NormedSpace ℝ Z := Specs.GeoEleven.VectorGroup.basisNormedSpaceValue Z
  letI : TopologicalSpace Z := normZ.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let A := Multiplicative Z
  let P := A × K
  letI : ChartedSpace Z A := Specs.GeoEleven.VectorGroup.chartedSpaceValue Z
  letI : ChartedSpace (Z × B) P := prodChartedSpace Z A B K
  letI : IsManifold 𝓘(ℝ, Z) ∞ A := VectorGroup.isManifold
  letI : LieGroup 𝓘(ℝ, Z) ∞ A := VectorGroup.lieGroup
  letI : T2Space A := (VectorGroup.topology (E := Z)).1
  letI : SecondCountableTopology A := (VectorGroup.topology (E := Z)).2
  letI : IsManifold 𝓘(ℝ, Z × B) ∞ P := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := 𝓘(ℝ, Z)) (I' := 𝓘(ℝ, B)) A K
  letI : LieGroup 𝓘(ℝ, Z × B) ∞ P := by
    rw [modelWithCornersSelf_prod]
    exact Prod.instLieGroup (I := 𝓘(ℝ, Z)) (I' := 𝓘(ℝ, B))
  obtain ⟨p, hp, hpLocal, _, _, _, hLift⟩ := hCover
  letI : SimplyConnectedSpace P := hp.2
  obtain ⟨t, TK, ht, _, _, _, hTK, _, hComap, hConn, _, hBij⟩ := hLift T hT
  rw [ht] at hBij
  obtain ⟨expLift, hExp, _, _, hKer⟩ :=
    CoverPeriodImage.coverPeriodImage p hpLocal.contMDiff T TK hTK.1 hComap hConn hBij
  letI : LieGroup 𝓘(ℝ, Z × B) (minSmoothness ℝ 3) P := LieGroup.of_le (n := ∞) (by simp)
  letI := tangentLieRingValue (E := Z × B) (G := P)
  letI := tangentLieAlgebraValue (E := Z × B) (G := P)
  let aCover := a.comp (lieHomDifferential p hpLocal.contMDiff)
  obtain ⟨u, hu, _, _⟩ := LieII.existsUnique_integratingHom aCover
  -- Each covering-kernel point is the lifted exponential of a base period.
  have hKills : p.ker ≤ u.val.ker := by
    intro y hy
    change y ∈ (p.ker : Set P) at hy
    rw [← hKer] at hy
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hy
    let U := (⊤ : Subgroup A).prod TK
    obtain ⟨v, hv, hvx⟩ := hBij.surjOn x.property
    have he := hExp (⟨v, hv⟩ : directionsValue (E := Z × B) U)
    have hSub : (⟨d[Z × B,E] p v, hBij.mapsTo hv⟩ : directionsValue (E := E) T) = x :=
      Subtype.ext hvx
    change (expLift ⟨d[Z × B,E] p v, hBij.mapsTo hv⟩).val = exp[Z × B] v at he
    rw [hSub] at he
    change u.val (expLift x).val = 1
    rw [he, map_exp u.val u.property, hu]
    change exp[F] (a (d[Z × B,E] p v)) = 1
    rw [hvx]
    exact hPeriods x.val x.property hx
  obtain ⟨f, ⟨hf, hfac⟩, _⟩ :=
    (coverDescent p u.val hp.1 hpLocal u.property).mp hKills
  obtain ⟨D, hD, hdiff⟩ := coverDescentDifferential p u.val hp.1 hpLocal u.property
  refine ⟨f, hf, fun x => ?_⟩
  rw [hdiff f hf hfac, ContinuousLinearMap.comp_apply, hu]
  change a (d[Z × B,E] p (D.symm x)) = a x
  exact congrArg a (DFunLike.congr_fun hD.symm (D.symm x) |>.trans (D.apply_symm_apply x))

end Integration

section Periods

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]

set_option backward.isDefEq.respectTransparency false in
private theorem embedded_period_iff {T : Subgroup G}
    (hT : IsMaximalTorusValue T) (m : TorusModel (V := E) T)
    (v : m.algebra.toSubmodule) :
    v ∈ m.lattice hT ↔ exp[E] (m.differential v : 𝔤[E,G]) = 1 := by
  let U : Submodule ℝ E := m.algebra.toSubmodule
  letI : ChartedSpace U T := m.atlas
  letI : CommGroup T := { Subgroup.toGroup T with mul_comm := hT.1.2.2 }
  letI : LieGroup 𝓘(ℝ, U) ∞ T := m.lieGroup
  letI : SecondCountableTopology T := m.embedding.2.secondCountableTopology
  letI : T2Space T := m.embedding.2.t2Space
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hT.1.1
  letI : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.1.2.1
  change v ∈ Specs.GeoEleven.PeriodNormalization.periodLatticeValue U T ↔ _
  rw [PeriodNormalization.memPeriodLattice (E := U) (T := T) v, m.differential_apply v]
  rw [← map_exp (E := U) (F := E) T.subtype m.embedding.1.1 v]
  exact ⟨fun h => (congrArg T.subtype h).trans (map_one T.subtype), fun h => Subtype.ext h⟩

end Periods

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
theorem compactDatumDetermines : compactDatumDeterminesType := by
  intro E G F H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  letI : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  letI : LieGroup 𝓘(ℝ, F) (minSmoothness ℝ 3) H := LieGroup.of_le (n := ∞) (by simp)
  letI := tangentLieRingValue (E := E) (G := G)
  letI := tangentLieAlgebraValue (E := E) (G := G)
  letI := tangentLieRingValue (E := F) (G := H)
  letI := tangentLieAlgebraValue (E := F) (G := H)
  intro T T' hT hT' m m' p p' σ
  obtain ⟨a, ha⟩ := CompactAlgebraReconstruction.reconstruction T T' hT hT' m m' p p' σ
  let e := (p.extend.symm.trans (realExtension σ.latticeEquiv)).trans p'.extend
  have he (x : m.algebra.toSubmodule) :
      a (m.differential x : 𝔤[E,G]) = (m'.differential (e x) : 𝔤[F,H]) := by
    obtain ⟨y, rfl⟩ := p.extend.surjective x
    simpa only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] using ha y
  have hePeriod (x : m.lattice hT) :
      a (m.differential x.val : 𝔤[E,G]) =
        (m'.differential (σ.latticeEquiv x).val : 𝔤[F,H]) := by
    have h := ha ((1 : ℝ) ⊗ₜ[ℤ] x)
    simpa only [realExtension, LinearEquiv.baseChange_tmul, p.extend_tmul, p'.extend_tmul,
      one_smul] using h
  have hDirections (x : 𝔤[E,G]) :
      x ∈ directionsValue (E := E) T ↔ ∃ v, (m.differential v : 𝔤[E,G]) = x := by
    rw [← m.directions]
    constructor
    · intro hx
      obtain ⟨v, hv⟩ := m.differential.surjective ⟨x, hx⟩
      exact ⟨v, congrArg Subtype.val hv⟩
    · rintro ⟨v, rfl⟩
      exact (m.differential v).property
  have hDirections' (x : 𝔤[F,H]) :
      x ∈ directionsValue (E := F) T' ↔ ∃ v, (m'.differential v : 𝔤[F,H]) = x := by
    rw [← m'.directions]
    constructor
    · intro hx
      obtain ⟨v, hv⟩ := m'.differential.surjective ⟨x, hx⟩
      exact ⟨v, congrArg Subtype.val hv⟩
    · rintro ⟨v, rfl⟩
      exact (m'.differential v).property
  obtain ⟨f, hf, hdf⟩ := integrate_of_maps_periods T hT a.toLieHom (by
    intro x hx hp
    obtain ⟨v, rfl⟩ := (hDirections x).mp hx
    let z : m.lattice hT := ⟨v, (embedded_period_iff hT m v).mpr hp⟩
    change exp[F] (a (m.differential z.val)) = 1
    rw [hePeriod]
    exact (embedded_period_iff hT' m' _).mp (σ.latticeEquiv z).property)
  obtain ⟨f', hf', hdf'⟩ := integrate_of_maps_periods T' hT' a.symm.toLieHom (by
    intro x hx hp
    obtain ⟨v, rfl⟩ := (hDirections' x).mp hx
    let z : m'.lattice hT' := ⟨v, (embedded_period_iff hT' m' v).mpr hp⟩
    obtain ⟨y, hy⟩ := σ.latticeEquiv.surjective z
    have h := hePeriod y
    rw [hy] at h
    change exp[E] (a.symm (m'.differential z.val)) = 1
    rw [← h, a.symm_apply_apply]
    exact (embedded_period_iff hT m _).mp y.property)
  obtain ⟨fIso, hIso, _⟩ := exists_smoothGroupIso_of_inverse_differentials
    f f' hf hf' (by
      ext x
      change d[F,E] f' (d[E,F] f x) = x
      rw [hdf, hdf']
      exact a.symm_apply_apply x) (by
      ext x
      change d[E,F] f (d[F,E] f' x) = x
      rw [hdf', hdf]
      exact a.apply_symm_apply x)
  refine ⟨fIso, ?_, ?_⟩
  · rw [hIso]
    obtain ⟨L, hL, _, hExp⟩ := torus_eq_exp_lieSubalgebra (E := E) T hT.1
    obtain ⟨L', hL', _, hExp'⟩ := torus_eq_exp_lieSubalgebra (E := F) T' hT'.1
    apply SetLike.coe_injective
    change f '' (T : Set G) = (T' : Set H)
    rw [hExp, hExp', hL, hL']
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨v, rfl⟩ := (hDirections x).mp hx
      refine ⟨m'.differential (e v), (hDirections' _).mpr ⟨e v, rfl⟩, ?_⟩
      rw [map_exp f hf, show _ = a (m.differential v) from hdf _, he]
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨v', rfl⟩ := (hDirections' x).mp hx
      obtain ⟨v, rfl⟩ := e.surjective v'
      refine ⟨exp[E] (m.differential v), ⟨_, (hDirections _).mpr ⟨v, rfl⟩, rfl⟩, ?_⟩
      rw [map_exp f hf, show _ = a (m.differential v) from hdf _, he]
  · intro x
    rw [hIso]
    change d[E,F] f (m.differential x.val) = _
    exact (hdf _).trans (hePeriod x)

end GeoEleven.D02.CompactDatumDetermines
