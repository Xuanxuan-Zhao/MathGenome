import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CompactFundamentalGroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.TorusCoverLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CoverLoops

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CompactCoverKernel
open scoped ContDiff Manifold TensorProduct unitInterval

namespace GeoEleven.D02.CompactFundamentalGroup

open _root_.Specs.GeoEleven
open _root_.Specs.GeoEleven.D02.CompactCoverKernel (coverKernelType)
open _root_.Specs.GeoEleven.D02.CompactFundamentalGroup (compactFundamentalGroupType)
open ClosedDirections (directionsValue)
open Exponential (expValue)

universe u v

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
theorem compactFundamentalGroup_conditional (kernel : coverKernelType.{u, v, 0, 0}) :
    compactFundamentalGroupType.{u, v} := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ L S
  letI := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  letI : FiniteDimensional ℝ L := FiniteDimensional.of_injective
    (tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).toLinearEquiv.toLinearMap
    (tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).injective
  letI : FiniteDimensional ℝ S := FiniteDimensional.of_injective
    S.incl.toLinearMap Subtype.val_injective
  letI : FiniteDimensional ℂ (C05.Complexification.space S) :=
    inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] S))
  intro T hT
  let Z := LieAlgebra.center ℝ L
  letI : FiniteDimensional ℝ Z := FiniteDimensional.of_injective
    Z.incl.toLinearMap Subtype.val_injective
  obtain ⟨hCompl, hSemi, F, K, normF, spaceF, finiteF, groupK, topK, hausK, countK,
    compactK, chartK, manifoldK, lieK, m, simplyK, hCover⟩ :=
    TorusCoverLie.exists_compactUniversalCover_torusLift (E := E) (G := G)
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
  let A := Multiplicative Z
  let P := A × K
  letI : ChartedSpace Z A := VectorGroup.chartedSpaceValue Z
  letI : ChartedSpace (Z × F) P := prodChartedSpace Z A F K
  letI : IsManifold 𝓘(ℝ, Z) ∞ A := VectorGroup.isManifold
  letI : LieGroup 𝓘(ℝ, Z) ∞ A := VectorGroup.lieGroup
  letI : T2Space A := (VectorGroup.topology (E := Z)).1
  letI : SecondCountableTopology A := (VectorGroup.topology (E := Z)).2
  letI : IsManifold 𝓘(ℝ, Z × F) ∞ P := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod («I» := 𝓘(ℝ, Z)) (I' := 𝓘(ℝ, F)) A K
  letI : LieGroup 𝓘(ℝ, Z × F) ∞ P := by
    rw [modelWithCornersSelf_prod]
    exact Prod.instLieGroup («I» := 𝓘(ℝ, Z)) (I' := 𝓘(ℝ, F))
  letI : IsTopologicalGroup P := topologicalGroup_of_lieGroup 𝓘(ℝ, Z × F) ∞
  obtain ⟨p, hp, hpLocal, _, hpCentral, hpSum, hTorus⟩ := hCover
  change GeoElevenSpecs.D02.BasedUniversalCover (p : P → G) 1 1 at hp
  letI : SimplyConnectedSpace P := hp.2
  obtain ⟨t, TK, ht, _, _, _, hTK, hDir, hPre, hConn, _, hBij⟩ := hTorus T hT
  have hDir' (w : GroupLieAlgebra 𝓘(ℝ, F) K) :
      w ∈ directionsValue TK ↔ (m w : L) ∈ directionsValue T := by
    rw [hDir, ← ht]
    rfl
  rw [ht] at hBij
  have hpSmooth : ContMDiff 𝓘(ℝ, Z × F) 𝓘(ℝ, E) ∞ p := hpLocal.contMDiff
  obtain ⟨g, B, b, f, hNorm, hPeriod, hExp, _, hKer, _, φ, hφ⟩ :=
    kernel (E := E) (G := G) (F := F) (K := K) p m hpSmooth hCompl hSemi hpSum
      T TK hT hTK hDir' hPre hConn hBij
  obtain ⟨endpoint, _, _, hEndpoint⟩ := loopEndpointEquivalences p hp.1.1 hpCentral
  refine ⟨g, B, b, hNorm, hPeriod, endpoint.trans φ.symm, ?_⟩
  intro X
  let x : L := g.coordinates (X : g.model)
  have hx : x ∈ directionsValue T := by
    rw [← g.directions]
    exact (g.coordinates (X : g.model)).property
  obtain ⟨w, hw, hdw⟩ := hBij.surjOn hx
  have hwExp : (f (Multiplicative.ofAdd (X : g.model)) : P) =
      expValue (E := Z × F) w := hExp _ w hw hdw
  have hEnd : expValue (E := E) x = 1 := by
    rw [← hdw, ← GeoEleven.Exponential.map_exp p hpSmooth, ← hwExp]
    exact (hKer _).mpr X.property
  let a : Path (1 : G) 1 :=
    { toFun := fun t => expValue (E := E) ((t : ℝ) • x)
      continuous_toFun := (GeoEleven.Exponential.contMDiff_exp (E := E) (G := G)).continuous.comp
        (continuous_subtype_val.smul continuous_const)
      source' := by
        change expValue (E := E) ((0 : ℝ) • x) = 1
        simpa only [zero_smul] using (GeoEleven.Exponential.exp_zero (E := E) (G := G))
      target' := by
        change expValue (E := E) ((1 : ℝ) • x) = 1
        simpa only [one_smul] using hEnd }
  refine ⟨a, fun _ => rfl, ?_⟩
  have hLift : (fun t : unitInterval => expValue (E := Z × F) ((t : ℝ) • w)) =
      hp.1.1.liftPath a (1 : P) (a.source.trans p.map_one.symm) := by
    apply (hp.1.1.eq_liftPath_iff (a.source.trans p.map_one.symm)).mpr
    refine ⟨(GeoEleven.Exponential.contMDiff_exp (E := Z × F) (G := P)).continuous.comp
      (continuous_subtype_val.smul continuous_const), ?_, ?_⟩
    · funext t
      change p (expValue (E := Z × F) ((t : ℝ) • w)) = expValue (E := E) ((t : ℝ) • x)
      rw [GeoEleven.Exponential.map_exp p hpSmooth, map_smul, hdw]
    · change expValue (E := Z × F) (G := P) ((0 : ℝ) • w) = 1
      exact (congrArg (expValue (E := Z × F) (G := P)) (zero_smul ℝ w)).trans
        (GeoEleven.Exponential.exp_zero (E := Z × F) (G := P))
  apply endpoint.injective
  rw [MulEquiv.symm_trans_apply, MulEquiv.apply_symm_apply]
  apply Subtype.ext
  change (φ (QuotientGroup.mk (Multiplicative.ofAdd X)) : P) = _
  rw [hφ, hwExp, hEndpoint a, ← congrFun hLift (1 : unitInterval)]
  change expValue (E := Z × F) w = expValue (E := Z × F) ((1 : ℝ) • w)
  exact congrArg (expValue (E := Z × F) (G := P)) (one_smul ℝ w).symm

end GeoEleven.D02.CompactFundamentalGroup

universe v8_closure_b875779a0ca99fc3_u0 v8_closure_b875779a0ca99fc3_u1
theorem _root_.«GeoEleven».«D02».«CompactFundamentalGroup».«compactFundamentalGroup» : _root_.«Specs».«GeoEleven».«D02».«CompactFundamentalGroup».«compactFundamentalGroupType».{v8_closure_b875779a0ca99fc3_u0, v8_closure_b875779a0ca99fc3_u1} :=
  @_root_.«GeoEleven».«D02».«CompactFundamentalGroup».«compactFundamentalGroup_conditional».{v8_closure_b875779a0ca99fc3_u0, v8_closure_b875779a0ca99fc3_u1} (@_root_.«GeoEleven».«D02».«CompactCoverKernel».«coverKernel».{v8_closure_b875779a0ca99fc3_u0, v8_closure_b875779a0ca99fc3_u1, 0, 0})
