import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.UniversalHighestModule
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.HighestExistence
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.ReductiveModules
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.IntegrateModule
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.DerivedRepresentation
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.TorusCoverLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.AdjointWeights
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusLattices
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.TorusDominance
open scoped ContDiff Manifold TensorProduct IsMulCommutative
open Function

namespace GeoEleven.D03.UniversalHighestModule

open _root_.Specs.GeoEleven
open _root_.Specs.GeoEleven.Exponential (expValue)
open _root_.Specs.GeoEleven.D03
open _root_.Specs.GeoEleven.D03.UniversalHighestModule
open _root_.Specs.GeoEleven.C05.Complexification (space ofReal)
open _root_.Specs.GeoEleven.C05.ComplexLieBaseChange (map mapEquiv)
open _root_.Specs.GeoEleven.C05.AdjointWeights (complexSubalgebra)
open _root_.Specs.GeoEleven.CharacterDefs
open _root_.Specs.GeoEleven.D03.TorusDominance (centerInclusion torusDominanceType)
open _root_.Specs.GeoEleven.D03.ReductiveModules (split restrict HasCentralCharacter IsSimple)
open _root_.Specs.LieAlgebrasAndRepresentations.SerreRelations (positive)
open _root_.Specs.LieAlgebrasAndRepresentations.RootDecomposition (rootSpace_value)
open private centerDerivedEquiv from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CompactCover
open private simple_iff from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.ReductiveModules
open private circleLieExp from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusLattices

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.overlappingInstances false
set_option linter.style.haveILetI false

private theorem split_symm_inclusions
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] {D : LieIdeal ℝ L}
    (s : L ≃ₗ⁅ℝ⁆ (LieAlgebra.center ℝ L × D))
    (hs : ∀ z d, s.symm (z, d) = (z : L) + (d : L)) :
    let Z := LieAlgebra.center ℝ L
    (∀ z : space Z, (split s).symm (z, 0) = map Z.incl z) ∧
    ∀ d : space D, (split s).symm (0, d) = map D.incl d := by
  intro Z
  constructor
  · intro z
    induction z using TensorProduct.inductionOn with
    | tmul a z =>
      apply (split s).injective
      change (split s) ((split s).symm _) = (split s) _
      rw [LieEquiv.apply_symm_apply]
      change (a ⊗ₜ[ℝ] z, 0) = (split s) (map Z.incl (a ⊗ₜ[ℝ] z))
      have hr : s (z : L) = (z, 0) := by
        apply s.symm.injective
        change s.symm (s _) = s.symm _
        rw [LieEquiv.symm_apply_apply]
        rw [hs]
        change (z : L) = (z : L) + (0 : D).val
        simp
      change (a ⊗ₜ[ℝ] z, 0) =
        (Specs.GeoEleven.C05.ComplexLieBaseChange.prodEquiv Z D) (a ⊗ₜ[ℝ] s (z : L))
      rw [hr]
      change (a ⊗ₜ[ℝ] z, 0) = (a ⊗ₜ[ℝ] z, a ⊗ₜ[ℝ] (0 : D))
      rw [TensorProduct.tmul_zero]
    | add a b ha hb =>
      change (split s).symm ((a, 0) + (b, 0)) = map Z.incl (a + b)
      rw [map_add, map_add, ha, hb]
  · intro d
    induction d using TensorProduct.inductionOn with
    | tmul a d =>
      apply (split s).injective
      change (split s) ((split s).symm _) = (split s) _
      rw [LieEquiv.apply_symm_apply]
      change (0, a ⊗ₜ[ℝ] d) = (split s) (map D.incl (a ⊗ₜ[ℝ] d))
      have hr : s (d : L) = (0, d) := by
        apply s.symm.injective
        change s.symm (s _) = s.symm _
        rw [LieEquiv.symm_apply_apply]
        rw [hs]
        change (d : L) = (0 : Z).val + (d : L)
        simp
      change (0, a ⊗ₜ[ℝ] d) =
        (Specs.GeoEleven.C05.ComplexLieBaseChange.prodEquiv Z D) (a ⊗ₜ[ℝ] s (d : L))
      rw [hr]
      change (0, a ⊗ₜ[ℝ] d) = (a ⊗ₜ[ℝ] (0 : Z), a ⊗ₜ[ℝ] d)
      rw [TensorProduct.tmul_zero]
    | add a b ha hb =>
      change (split s).symm ((0, a) + (0, b)) = map D.incl (a + b)
      rw [map_add, map_add, ha, hb]

private theorem map_tmul_spec : Specs.GeoEleven.C05.ComplexLieBaseChange.map_tmul_type :=
  fun _ _ _ => rfl

private theorem character_exp_complex {F T : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Group T] [TopologicalSpace T] [ChartedSpace F T]
    [FiniteDimensional ℝ F] [T2Space T] [SecondCountableTopology T]
    [LieGroup 𝓘(ℝ, F) ∞ T] (χ : SmoothCharacterValue F T)
    (X : GroupLieAlgebra 𝓘(ℝ, F) T) :
    (characterHomValue χ (expValue X) : ℂ) =
      Complex.exp (characterDifferentialValue χ X) := by
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
    (GeoEleven.characterDifferential_mem χ X)
  have hd : characterDifferentialValue χ X = (r : ℂ) * Complex.I := hr.symm
  have hNat := GeoEleven.Exponential.map_exp (characterHomValue χ)
    (GeoEleven.characterHom_smooth χ) X
  have hCircle : GeoEleven.Exponential.exp
      (groupHomDifferential (E := F) (characterHomValue χ) X) = Circle.exp r :=
    circleLieExp _ r (((congrArg circleTangentInclusionValue (groupHomDifferential_apply (characterHomValue χ) X)).trans
      ((GeoEleven.characterDifferential_factor χ X).symm.trans hd)))
  change characterHomValue χ (expValue X) =
    GeoEleven.Exponential.exp (groupHomDifferential (E := F) (characterHomValue χ) X) at hNat
  rw [hNat, hCircle, hd, Circle.coe_exp]

universe uE uG

set_option maxHeartbeats 3000000 in
theorem universalHighestModule_conditional
    (dominance : torusDominanceType.{uE, uG}) : universalHighestModuleType.{uE, uG} := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ L D Z T hT
  obtain ⟨A, hA, hZ, atlas, grp, hEmb, e, he, j, hj, hjSplit, r, hr, c, _, _, hOrders⟩ :=
    dominance (V := E) (G := G) T hT
  letI := atlas
  letI := grp
  letI : SecondCountableTopology T := Topology.IsInducing.subtypeVal.secondCountableTopology
  let U : Submodule ℝ E := A.toSubmodule
  let H := complexSubalgebra (A.comap D.incl)
  let k := ((e.symm.toLinearMap).comp (centerInclusion A hZ)).baseChange ℂ
  refine ⟨A, hZ, hA, atlas, grp, hEmb, e, he, j, hj, r, hr, c, ?_⟩
  intro x hx
  obtain ⟨φ, hφ, _, hpos, _, hdom⟩ := hOrders x hx
  refine ⟨φ, hφ, hpos, ?_⟩
  intro χ hχ
  let weight := (complexCharacterDifferentialValue χ).comp j
  let central := (complexCharacterDifferentialValue χ).comp k
  obtain ⟨A', hA', _, _, _, _, _, hCartan, _⟩ :=
    GeoEleven.C05.AdjointWeights.adjointWeights (E := E) T hT
  have hAA' : A' = A := SetLike.coe_injective (hA'.trans hA.symm)
  subst A'
  letI : H.IsCartanSubalgebra := hCartan
  obtain ⟨_, _, _, _, hComplement, _, _, hSemisimple⟩ :=
    GeoEleven.C05.CompactLieStructure.exists_biInvariantMetric_with_derived_split (E := E) (G := G)
  have hweight := (hdom χ).mp hχ
  obtain ⟨V, addV, modV, ringV, lieV, finiteV, simpleV, v, hv, hWeight, hHighest⟩ :=
    GeoEleven.D03.HighestExistence.exists_simple_highest_weight hSemisimple H φ hφ weight hweight
  letI := addV
  letI := modV
  letI := ringV
  letI := lieV
  letI := finiteV
  let b := Module.finBasis ℂ V
  letI normV := MatrixGL.basisNormValue b
  letI normSpaceV := MatrixGL.basisNormedSpaceValue b
  let s := (centerDerivedEquiv hComplement).symm
  have hs (z : Z) (d : D) : s.symm (z, d) = (z : L) + (d : L) := rfl
  let σ := LieModule.toEnd ℂ (space D) V
  have hSimple : IsSimple σ := simpleV
  letI : IsLieAbelian Z := LieAlgebra.abelian_of_le_center ℝ L Z le_rfl
  obtain ⟨π, ⟨hCentral, hRestrict, hSimpleπ⟩, _⟩ :=
    GeoEleven.ReductiveModules.simple_extension s σ central hSimple
  refine ⟨s, V, normV, normSpaceV, finiteV, π, v, hs, hCentral, hSimpleπ,
    hRestrict.symm ▸ hSimple, hv, ?_, ?_, ?_⟩
  · intro a
    rw [hRestrict]
    exact hWeight a
  · intro α hα y hy
    rw [hRestrict]
    exact hHighest α hα y hy
  have hz := (split_symm_inclusions s hs).1
  have hd := (split_symm_inclusions s hs).2
  have hCentral' (z : space Z) : π (map Z.incl z) v = central z • v := by
    rw [← hz]
    exact hCentral z v
  have hWeight' (h : H) : π (map D.incl (h : space D)) v = weight h • v := by
    rw [← hd]
    exact (DFunLike.congr_fun (DFunLike.congr_fun hRestrict (h : space D)) v).trans (hWeight h)
  have hCenterMap (z : space Z) :
      map A.incl (e.toLinearMap.baseChange ℂ (k z)) = map Z.incl z := by
    induction z using TensorProduct.inductionOn with
    | tmul a z =>
      change map A.incl (e.toLinearMap.baseChange ℂ
        (((e.symm.toLinearMap).comp (centerInclusion A hZ)).baseChange ℂ (a ⊗ₜ[ℝ] z))) = _
      simp only [LinearMap.baseChange_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply]
      rfl
    | add z w hz hw => simp only [map_add, hz, hw]
  have hTangent (X : GroupLieAlgebra 𝓘(ℝ, U) T) :
      π (ofReal L (groupHomDifferential (E := U) (F := E) T.subtype X)) v =
        characterDifferentialValue χ X • v := by
    obtain ⟨⟨z, h⟩, hzh, _⟩ := hjSplit ((1 : ℂ) ⊗ₜ[ℝ] X)
    change (1 : ℂ) ⊗ₜ[ℝ] X = k z + j h at hzh
    have hX : map A.incl (e.toLinearMap.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℝ] X)) =
        ofReal L (groupHomDifferential (E := U) (F := E) T.subtype X) := by
      rw [LinearMap.baseChange_tmul, map_tmul_spec]
      exact congrArg (fun Y : L => (1 : ℂ) ⊗ₜ[ℝ] Y) (he X)
    have hχX := GeoEleven.complexCharacterDifferential_tmul χ (1 : ℂ) X
    rw [one_mul] at hχX
    rw [← hX, ← hχX, hzh]
    simp only [map_add, LinearMap.add_apply, hj, hCenterMap, hCentral']
    change central z • v + π (map D.incl (h : space D)) v = (central z + weight h) • v
    rw [hWeight' h, add_smul]

  obtain ⟨_, _, F, K, normF, spaceF, finiteF, groupK, topK, hausK, countK, compactK,
      chartK, manifoldK, lieK, mK, simplyK, hCover⟩ :=
    GeoEleven.D02.TorusCoverLie.exists_compactUniversalCover_torusLift (E := E) (G := G)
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
  letI normZ : NormedAddCommGroup Z := VectorGroup.basisNormValue Z
  letI : NormedSpace ℝ Z := VectorGroup.basisNormedSpaceValue Z
  letI : TopologicalSpace Z := normZ.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let C := Multiplicative Z
  letI : ChartedSpace Z C := VectorGroup.chartedSpaceValue Z
  letI : ChartedSpace (Z × F) (C × K) := prodChartedSpace Z C F K
  let P := C × K
  let M := Z × F
  letI : IsManifold 𝓘(ℝ, Z) ∞ C := GeoEleven.VectorGroup.isManifold
  letI : LieGroup 𝓘(ℝ, Z) ∞ C := GeoEleven.VectorGroup.lieGroup
  letI : T2Space C := (GeoEleven.VectorGroup.topology (E := Z)).1
  letI : SecondCountableTopology C := (GeoEleven.VectorGroup.topology (E := Z)).2
  letI : IsManifold 𝓘(ℝ, M) ∞ P := by
    change IsManifold 𝓘(ℝ, Z × F) ∞ (C × K)
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := 𝓘(ℝ, Z)) (I' := 𝓘(ℝ, F)) C K
  letI : LieGroup 𝓘(ℝ, M) ∞ P := by
    change LieGroup 𝓘(ℝ, Z × F) ∞ (C × K)
    rw [modelWithCornersSelf_prod]
    exact Prod.instLieGroup (I := 𝓘(ℝ, Z)) (I' := 𝓘(ℝ, F))
  obtain ⟨p, hp, hpLocal, _, _, _, hTorus⟩ := hCover
  letI : SimplyConnectedSpace P := hp.2
  letI : ConnectedSpace P := inferInstance
  letI := TangentLie.tangentLieRingValue (E := M) (G := P)
  letI := TangentLie.tangentLieAlgebraValue (E := M) (G := P)
  obtain ⟨A₁, TK, hA₁, _, _, _, hTK, _, hPre, hConn, hMap, hDirections⟩ := hTorus T hT
  have hA₁A : A₁ = A := SetLike.coe_injective (hA₁.trans hA.symm)
  let B := T.comap p
  have hBConn : IsConnected (B : Set P) := by
    change IsConnected ((T.comap p : Subgroup P) : Set P)
    rwa [hPre]
  have hBMap : B.map p = T := by
    change (T.comap p).map p = T
    rwa [hPre]
  have hBij : Bijective (groupHomDifferential (E := M) (F := E) p) := by
    have hcast : (groupHomDifferential (E := M) (F := E) p : _ → _) =
        (tangentSpaceCast 𝓘(ℝ, E) (p 1) 1) ∘ mfderiv 𝓘(ℝ, M) 𝓘(ℝ, E) p 1 := by
      funext Y
      exact groupHomDifferential_apply p Y
    rw [hcast]
    exact (tangentSpaceCast 𝓘(ℝ, E) (p 1) 1).bijective.comp
      (hpLocal.isInvertible_mfderiv (by simp) 1).bijective
  let m := LieEquiv.ofBijective (lieHomDifferential p hpLocal.contMDiff) hBij
  refine ⟨M, P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    p, hp, hpLocal, hBConn, hBMap, m, fun _ => rfl, ?_⟩
  letI := LieRingModule.compLieHom V π
  letI := LieModule.compLieHom V π
  obtain ⟨ρ, ⟨hSmooth, hDiff⟩, _, hExp⟩ :=
    GeoEleven.D03.IntegrateModule.integrateNormedModule (V := V) m
  let η := π.comp (mapEquiv m).toLieHom
  have hSimpleη : IsSimple η := by
    obtain ⟨hV, hs⟩ := (simple_iff π).mp hSimpleπ
    refine (simple_iff η).mpr ⟨hV, fun W hW => hs W ?_⟩
    intro Y w hw
    obtain ⟨a, rfl⟩ := (mapEquiv m).surjective Y
    exact hW a w hw
  have hIrr : ρ.IsIrreducible := by
    letI action := LieRingModule.compLieHom V η
    exact (GeoEleven.D03.DerivedRepresentation.irreducible_iff ρ hSmooth
      (fun a w => (hDiff a w).symm)).mpr hSimpleη
  refine ⟨ρ, hSmooth, hIrr, hDiff, ?_⟩

  have hBClosed : IsClosed (B : Set P) := hT.1.1.isClosed.preimage hpLocal.contMDiff.continuous
  obtain ⟨S, hS, bAtlas, bManifold, bLie, bEmb, bMark, _, _⟩ :=
    GeoEleven.closedSubgroup.{uE, uE, uE, uE, uE} (E := M) B hBClosed
  let W : Submodule ℝ M := S.toSubmodule
  letI := bAtlas
  letI := bManifold
  letI := bLie
  letI : ConnectedSpace B := isConnected_iff_connectedSpace.mp hBConn
  letI : SecondCountableTopology B := Topology.IsInducing.subtypeVal.secondCountableTopology
  have hFactor (a : B) : a.val.2 ∈ TK := by
    have ha : a.val ∈ T.comap p := a.prop
    rw [hPre] at ha
    exact ha.2
  letI : CommGroup B :=
    { Subgroup.toGroup B with
      mul_comm := fun a b => Subtype.ext (Prod.ext (mul_comm a.val.1 b.val.1)
        (congrArg Subtype.val (hTK.1.2.2 ⟨_, hFactor a⟩ ⟨_, hFactor b⟩))) }
  obtain ⟨f, hfExp, _, hfOnto, _⟩ := GeoEleven.AbelianExponential.exists_expHom (E := W) (G := B)
  intro y
  obtain ⟨a, ha⟩ := hfOnto y
  have hy : expValue (E := W) (G := B) a.toAdd = y := (hfExp a.toAdd).symm.trans ha
  clear ha
  subst y
  let Y := groupHomDifferential (E := W) (F := M) B.subtype a.toAdd
  have hYExp : (expValue (G := B) a.toAdd : P) = expValue (E := M) Y :=
    GeoEleven.Exponential.map_exp B.subtype bEmb.1.1 a.toAdd
  have hYS : Y ∈ (S : Set _) := by
    obtain ⟨n, hn⟩ := bMark
    have hy := (n a.toAdd).prop
    rw [hn] at hy
    exact hy
  have hYP : Y ∈ ClosedDirections.directionsValue (E := M) ((⊤ : Subgroup C).prod TK) := by
    rw [← hPre, ← hS]
    exact hYS
  have hYA : m Y ∈ A := hA₁A ▸ hDirections.mapsTo hYP
  let X := e.symm ⟨m Y, hYA⟩
  have hX : groupHomDifferential (E := U) (F := E) T.subtype X = m Y := by
    exact (he X).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨m Y, hYA⟩))
  have hPX : (⟨p (expValue (G := B) a.toAdd).val,
      (expValue (G := B) a.toAdd).prop⟩ : T) = expValue X := by
    apply Subtype.ext
    change p (expValue (G := B) a.toAdd).val = (expValue X : T).val
    calc
      _ = p (expValue (E := M) Y) := congrArg p hYExp
      _ = expValue (E := E) (G := G) (m Y) := GeoEleven.Exponential.map_exp p hpLocal.contMDiff Y
      _ = expValue (E := E) (G := G) (groupHomDifferential (E := U) (F := E) T.subtype X) := by rw [hX]
      _ = T.subtype (expValue X) := (GeoEleven.Exponential.map_exp T.subtype hEmb.1.1 X).symm
  rw [hPX, character_exp_complex, hYExp]
  have hEig : ⁅((1 : ℂ) ⊗ₜ[ℝ] m Y : space L), v⁆ = characterDifferentialValue χ X • v := by
    change π (ofReal L (m Y)) v = _
    rw [← hX]
    exact hTangent X
  simpa only [LieEquiv.symm_apply_apply] using hExp (m Y) v _ hEig

end

end GeoEleven.D03.UniversalHighestModule

universe v8_closure_b58b7a8edec62c3f_u0 v8_closure_b58b7a8edec62c3f_u1
theorem _root_.«GeoEleven».«D03».«UniversalHighestModule».«universalHighestModule» : _root_.«Specs».«GeoEleven».«D03».«UniversalHighestModule».«universalHighestModuleType».{v8_closure_b58b7a8edec62c3f_u0, v8_closure_b58b7a8edec62c3f_u1} :=
  @_root_.«GeoEleven».«D03».«UniversalHighestModule».«universalHighestModule_conditional».{v8_closure_b58b7a8edec62c3f_u0, v8_closure_b58b7a8edec62c3f_u1} (@_root_.«GeoEleven».«D03».«TorusDominance».«torusDominance».{v8_closure_b58b7a8edec62c3f_u0, v8_closure_b58b7a8edec62c3f_u1})
