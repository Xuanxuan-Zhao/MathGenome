import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CompactDerived
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.VectorGroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.LieFunctor
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CompactPerfect
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.DiscreteQuotient
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.ClosedSubgroup

open Function Set Filter
open scoped ContDiff Manifold Topology

namespace GeoEleven.D02.CompactDerived

open Specs.GeoEleven.D02.CompactDerived

private theorem radical_eq_bot_of_equiv {L S : Type*} [LieRing L] [LieAlgebra ℝ L]
    [LieRing S] [LieAlgebra ℝ S]
    (e : L ≃ₗ⁅ℝ⁆ S) (h : LieAlgebra.radical ℝ S = ⊥) :
    LieAlgebra.radical ℝ L = ⊥ := by
  apply le_bot_iff.mp
  apply sSup_le
  intro I hI
  letI : LieAlgebra.IsSolvable I := hI
  let J := I.map e.toLieHom
  let t : I →ₗ⁅ℝ⁆ J :=
    { (e.toLinearMap.comp I.incl.toLinearMap).codRestrict J.toSubmodule
        (fun x => LieIdeal.mem_map x.property) with
      map_lie' := by intro x y; exact Subtype.ext (e.map_lie (x : L) (y : L)) }
  have ht : Surjective t := by
    intro y
    obtain ⟨x, hx⟩ := LieIdeal.mem_map_of_surjective e.surjective y.property
    exact ⟨x, Subtype.ext hx⟩
  have hs : LieAlgebra.IsSolvable J := ht.lieAlgebra_isSolvable
  have hJ : J ≤ LieAlgebra.radical ℝ S := le_sSup hs
  rw [h] at hJ
  exact (LieIdeal.bot_of_map_eq_bot e.injective (le_bot_iff.mp hJ)).le

private theorem commutator_prod_eq_range {A K : Type*} [CommGroup A] [Group K]
    (hK : commutator K = ⊤) : commutator (A × K) = (MonoidHom.inr A K).range := by
  rw [commutator_def, ← Subgroup.top_prod_top, Subgroup.commutator_prod_prod,
    ← commutator_def, ← commutator_def, commutator_eq_bot, hK]
  ext x
  rcases x with ⟨a, k⟩
  change (a ∈ (⊥ : Subgroup A) ∧ k ∈ (⊤ : Subgroup K)) ↔ ∃ y : K, (1, y) = (a, k)
  simp [eq_comm]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem compactDerived : compactDerivedType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ L Z S hS
  letI := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  let finiteL : FiniteDimensional ℝ L := FiniteDimensional.of_injective
    (tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).toLinearEquiv.toLinearMap
    (tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).injective
  letI : FiniteDimensional ℝ Z :=
    @FiniteDimensional.of_injective ℝ _ _ _ _ _ _ _ Z.incl.toLinearMap Subtype.val_injective finiteL
  letI : FiniteDimensional ℝ S :=
    @FiniteDimensional.of_injective ℝ _ _ _ _ _ _ _ S.incl.toLinearMap Subtype.val_injective finiteL
  intro F K _ _ _ _ _ _ _ _ _ _ _ _ m A
  letI normZ : NormedAddCommGroup Z := Specs.GeoEleven.VectorGroup.basisNormValue Z
  letI : NormedSpace ℝ Z := Specs.GeoEleven.VectorGroup.basisNormedSpaceValue Z
  letI : TopologicalSpace Z :=
    normZ.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  letI : ChartedSpace Z A := Specs.GeoEleven.VectorGroup.chartedSpaceValue Z
  letI : ChartedSpace (Z × F) (A × K) := prodChartedSpace Z A F K
  intro p hp hplocal hpdiscrete hpcentral hdp f H ΓK
  letI : IsManifold 𝓘(ℝ, Z) ∞ A := VectorGroup.isManifold
  letI : LieGroup 𝓘(ℝ, Z) ∞ A := VectorGroup.lieGroup
  letI : IsManifold 𝓘(ℝ, Z × F) ∞ (A × K) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := 𝓘(ℝ, Z)) (I' := 𝓘(ℝ, F)) A K
  letI : LieGroup 𝓘(ℝ, Z × F) ∞ (A × K) := by
    rw [modelWithCornersSelf_prod]
    exact Prod.instLieGroup (I := 𝓘(ℝ, Z)) (I' := 𝓘(ℝ, F))
  letI := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := F) (G := K)
  letI := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := F) (G := K)
  letI : T2Space A := (VectorGroup.topology (E := Z)).1
  letI : SecondCountableTopology A := (VectorGroup.topology (E := Z)).2
  have hcenter : LieAlgebra.center ℝ (GroupLieAlgebra 𝓘(ℝ, F) K) = ⊥ :=
    le_bot_iff.mp ((LieAlgebra.center_le_radical ℝ (GroupLieAlgebra 𝓘(ℝ, F) K)).trans
      (radical_eq_bot_of_equiv m hS).le)
  have hperfect := GeoEleven.CompactPerfect.commutator_eq_top_of_centerless
    (E := F) (G := K) hcenter
  have hH : H = f.range := by
    change commutator G = f.range
    rw [← map_commutator_of_surjective hp.1.2.1, commutator_prod_eq_range hperfect]
    exact (MonoidHom.range_comp p (MonoidHom.inr A K)).symm
  have hinr : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, Z × F) ∞ (MonoidHom.inr A K : K → A × K) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_const.prodMk contMDiff_id
  have hsnd : ContMDiff 𝓘(ℝ, Z × F) 𝓘(ℝ, F) ∞ (MonoidHom.snd A K : A × K → K) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd
  have hfst : ContMDiff 𝓘(ℝ, Z × F) 𝓘(ℝ, Z) ∞ (MonoidHom.fst A K : A × K → A) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst
  have hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ (f : K → G) := hplocal.contMDiff.comp hinr
  have hclosed : IsClosed (H : Set G) := by
    rw [hH]
    exact (isCompact_range hf.continuous).isClosed
  have hconn : ConnectedSpace H := by
    apply (isConnected_iff_connectedSpace (s := (H : Set G))).mp
    rw [hH]
    exact isConnected_range hf.continuous
  refine ⟨hH, hclosed, hconn, ?_⟩
  have hcentral : ΓK ≤ Subgroup.center K := by
    intro k hk
    have hc := Subgroup.mem_center_iff.mp (hpcentral (show (1, k) ∈ p.ker from hk))
    exact Subgroup.mem_center_iff.mpr fun j =>
      congrArg Prod.snd (hc (1, j))
  have hdisc : IsDiscrete (ΓK : Set K) := by
    have hd : IsDiscrete (p.ker : Set (A × K)) := isDiscrete_iff_discreteTopology.mpr hpdiscrete
    exact hd.preimage (Continuous.prodMk_right (1 : A)).continuousOn (Prod.mk_right_injective 1)
  letI nΓ := ΓK.normal_of_le_center hcentral
  let Q := K ⧸ ΓK
  let q : K →* Q := QuotientGroup.mk' ΓK
  obtain ⟨_, tQ, sQ, C, cQ, mQ, lQ, hq, _, hsurj, hqlocal, dQ, hdQ⟩ :=
    GeoEleven.D02.discreteCentralQuotient (E := F) ΓK hcentral hdisc
  letI := tQ
  letI := sQ
  letI := cQ
  letI := mQ
  letI := lQ
  obtain ⟨D, _, cH, mH, lH, hEmb, _, hfactor, _⟩ :=
    GeoEleven.closedSubgroup.{_, _, _, _, 0} (E := E) H hclosed
  let B : Submodule ℝ E := D.toSubmodule
  letI : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
  letI : ChartedSpace B H := cH
  letI : IsManifold 𝓘(ℝ, B) ∞ H := mH
  letI : LieGroup 𝓘(ℝ, B) ∞ H := lH
  letI := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := B) (G := H)
  letI := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := B) (G := H)
  letI := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := C) (G := Q)
  letI := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := C) (G := Q)
  let iso : Q ≃* H := (QuotientGroup.quotientKerEquivRange f).trans
    (MulEquiv.subgroupCongr hH.symm)
  have hiso (k : K) : (iso (q k) : G) = f k := rfl
  have hIso : ContMDiff 𝓘(ℝ, C) 𝓘(ℝ, B) ∞ (iso : Q → H) := by
    intro y
    obtain ⟨k, rfl⟩ := hsurj y
    have hk := hqlocal k
    have hcomp : ContMDiffAt 𝓘(ℝ, C) 𝓘(ℝ, B) ∞
        (fun z => iso (q (hk.localInverse z))) (q k) := by
      have h : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, B) ∞ (fun x => iso (q x)) :=
        hfactor f (fun x => (hiso x) ▸ (iso (q x)).property) hf
      exact h.contMDiffAt.comp (q k) hk.contMDiffAt_localInverse
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [hk.localInverse_eventuallyEq_right] with z hz
    exact congrArg iso hz.symm
  have hIsoInvContinuous : Continuous (iso.symm : H → Q) := by
    letI : CompactSpace Q := isCompact_univ_iff.mp (by
      rw [← Set.range_eq_univ.mpr hsurj]
      exact isCompact_range hq.continuous)
    exact Continuous.continuous_symm_of_equiv_compact_to_t2 (f := iso.toEquiv) hIso.continuous
  have hIsoInv : ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, C) ∞ (iso.symm : H → Q) := by
    intro y
    obtain ⟨k, hk⟩ := hsurj (iso.symm y)
    have hy : iso (q k) = y := by rw [hk, iso.apply_symm_apply]
    have hyG : p (1, k) = y.val := (hiso k).symm.trans (congrArg Subtype.val hy)
    have hpk := hplocal (1, k)
    have hqk := hqlocal k
    have hlocal : ContMDiffAt 𝓘(ℝ, B) 𝓘(ℝ, C) ∞
        (fun z : H => q ((hpk.localInverse z.val).2)) y := by
      have hi : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Z × F) ∞ hpk.localInverse y.val :=
        hyG ▸ hpk.contMDiffAt_localInverse
      exact (hq.comp hsnd).contMDiffAt.comp y (hi.comp y hEmb.1.1.contMDiffAt)
    apply hlocal.congr_of_eventuallyEq
    have hqkc : ContinuousAt hqk.localInverse (iso.symm y) := hk ▸ hqk.continuousAt_localInverse
    have hc : ContinuousAt (fun z : H => ((1 : A), hqk.localInverse (iso.symm z))) y :=
      continuousAt_const.prodMk (hqkc.comp hIsoInvContinuous.continuousAt)
    have hz0 : (1, hqk.localInverse (iso.symm y)) = ((1 : A), k) := by
      rw [← hk, hqk.localInverse_left_inv hqk.localInverse_mem_target]
    have htarget : ((1 : A), hqk.localInverse (iso.symm y)) ∈ hpk.localInverse.target := by
      rw [hz0]
      exact hpk.localInverse_mem_target
    have hnear := Filter.Tendsto.eventually hc (hpk.localInverse.open_target.mem_nhds htarget)
    have hsource : hqk.localInverse.source ∈ 𝓝 (iso.symm y) :=
      hk ▸ hqk.localInverse_open_source.mem_nhds hqk.localInverse_mem_source
    have hnear' := Filter.Tendsto.eventually hIsoInvContinuous.continuousAt hsource
    filter_upwards [hnear, hnear'] with z hz hz'
    have hright := hqk.localInverse_right_inv hz'
    have he : p (1, hqk.localInverse (iso.symm z)) = z.val := by
      change f (hqk.localInverse (iso.symm z)) = z.val
      rw [← hiso, hright, iso.apply_symm_apply]
    symm
    rw [← he, hpk.localInverse_left_inv hz]
    exact hright
  obtain ⟨di, hdi, _⟩ := exists_lieEquivDifferential (E := C) (F := B) iso hIso hIsoInv
  let d := (dQ.symm.trans m)
  let marking := di.symm.trans d
  refine ⟨B, cH, mH, lH, hEmb, radical_eq_bot_of_equiv marking hS, ⟨marking, ?_⟩,
    nΓ, C, cQ, mQ, lQ, hqlocal, ⟨iso, hIso, hIsoInv⟩, hiso⟩
  intro v
  -- Compare both differentials after pulling the tangent vector back to K.
  obtain ⟨w, rfl⟩ := (dQ.trans di).surjective v
  change (marking (di (dQ w)) : L) = groupHomDifferential H.subtype (di (dQ w))
  have hmark : marking (di (dQ w)) = m w := by simp [marking, d]
  rw [hmark]
  let j := MonoidHom.inr A K
  have hcomp := groupHomDifferential_comp (E := F) (F := Z × F) (P := E)
    j p hinr hplocal.contMDiff
  have hfstj := groupHomDifferential_comp (E := F) (F := Z × F) (P := Z)
    j (MonoidHom.fst A K) hinr hfst
  have hconst : (MonoidHom.fst A K).comp j = (1 : K →* A) := rfl
  rw [hconst] at hfstj
  have hzero : groupHomDifferential (E := F) (F := Z) (1 : K →* A) w = 0 := by
    rw [groupHomDifferential_apply]
    change tangentSpaceCast 𝓘(ℝ, Z) (1 : A) 1 (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, Z)
      (fun _ : K => (1 : A)) 1 w) = 0
    rw [mfderiv_const]
    rfl
  have hfstw := DFunLike.congr_fun hfstj w
  change groupHomDifferential (E := F) (F := Z) (1 : K →* A) w = _ at hfstw
  rw [hzero] at hfstw
  have hsndj := groupHomDifferential_comp (E := F) (F := Z × F) (P := F)
    j (MonoidHom.snd A K) hinr hsnd
  have hid : (MonoidHom.snd A K).comp j = MonoidHom.id K := rfl
  rw [hid, groupHomDifferential_id (E := F) (G := K)] at hsndj
  have hsndw := DFunLike.congr_fun hsndj w
  let u := groupHomDifferential (E := F) (F := Z × F) j w
  have hz : groupHomDifferential (E := Z × F) (F := Z) (MonoidHom.fst A K) u = 0 :=
    hfstw.symm
  have hk : groupHomDifferential (E := Z × F) (F := F) (MonoidHom.snd A K) u = w :=
    hsndw.symm
  have hdf : groupHomDifferential f w = (m w : L) := by
    calc
      _ = groupHomDifferential p u := DFunLike.congr_fun hcomp w
      _ = _ := (hdp u).trans (by
        change (Specs.GeoEleven.VectorGroup.tangentCoordinatesValue (1 : A)
          (groupHomDifferential (E := Z × F) (F := Z) (MonoidHom.fst A K) u) : Z).val +
          (m (groupHomDifferential (E := Z × F) (F := F) (MonoidHom.snd A K) u)).val = _
        rw [hz, hk, map_zero]
        exact zero_add _)
  let r : K →* H := iso.toMonoidHom.comp q
  have hr : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, B) ∞ (r : K → H) := hIso.comp hq
  have hrf : H.subtype.comp r = f := MonoidHom.ext hiso
  have hdr : groupHomDifferential r w = di (dQ w) := by
    have hh := DFunLike.congr_fun (groupHomDifferential_comp (E := F) (F := C) (P := B)
      q iso.toMonoidHom hq hIso) w
    exact hh.trans ((congrArg (groupHomDifferential iso.toMonoidHom) (hdQ w).symm).trans
      (hdi (dQ w)).symm)
  have hinc := DFunLike.congr_fun (groupHomDifferential_comp (E := F) (F := B) (P := E)
    r H.subtype hr hEmb.1.1) w
  change groupHomDifferential (H.subtype.comp r) w =
    groupHomDifferential H.subtype (groupHomDifferential r w) at hinc
  rw [hrf, hdr, hdf] at hinc
  exact hinc

end GeoEleven.D02.CompactDerived
