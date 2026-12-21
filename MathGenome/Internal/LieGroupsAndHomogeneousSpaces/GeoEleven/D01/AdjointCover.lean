import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.AdjointCover
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.AutomorphismLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.SemisimpleAlgebra
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.AdKernel
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.InfinitesimalAdjoint
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.LieCoverCriterion
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

open scoped ContDiff Manifold
open Set Topology

noncomputable section

namespace GeoEleven.D01

open Specs.GeoEleven
open Specs.GeoEleven.AdjointCover
open Specs.GeoEleven.AutomorphismLie
open GeoEleven.D02.SemisimpleAlgebra

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open private adjointLinear_differential from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.InfinitesimalAdjoint

private def normedLinearEquiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (j : E ≃ₗ[ℝ] F) : E ≃L[ℝ] F :=
  j.toContinuousLinearEquiv

private def endConjugation {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (j : E ≃L[ℝ] F) :
    (E →L[ℝ] E) ≃L[ℝ] (F →L[ℝ] F) :=
  j.arrowCongr j

/-- Change the normed coordinates of invertible endomorphisms by a linear equivalence. -/
private def unitsConjugation {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (j : E ≃L[ℝ] F) :
    (E →L[ℝ] E)ˣ →* (F →L[ℝ] F)ˣ :=
  Units.map
    { toFun := endConjugation j
      map_one' := by ext x; simp [endConjugation]
      map_mul' := by intro a b; ext x; simp [endConjugation] }

private theorem covering_isProper_of_finite_fibers
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [CompactlyCoherentSpace Y] {p : X → Y}
    (hp : Continuous p) (hc : IsCoveringMap p)
    (hf : ∀ y : Y, (p ⁻¹' {y}).Finite) : IsProperMap p := by
  classical
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨hp, fun {K} hK => ?_⟩
  have compactLift (y : Y) : ∃ C : Set Y, C ∈ 𝓝 y ∧ IsCompact (p ⁻¹' C) := by
    obtain ⟨_, U, hy, ho, _, e, he⟩ := hc y
    obtain ⟨C, hCn, hCU, hCc⟩ := LocallyCompactSpace.local_compact_nhds y U (ho.mem_nhds hy)
    let C' : Set U := Subtype.val ⁻¹' C
    have hC' : IsCompact C' := by
      apply IsEmbedding.subtypeVal.isCompact_iff.mpr
      rw [image_preimage_eq_inter_range, Subtype.range_coe_subtype]
      change IsCompact (C ∩ U)
      rwa [inter_eq_left.mpr hCU]
    letI : Finite (p ⁻¹' {y}) := finite_coe_iff.mpr (hf y)
    have hProd : IsCompact (C' ×ˢ (univ : Set (p ⁻¹' {y}))) :=
      hC'.prod isCompact_univ
    have hEq : (Subtype.val ∘ e.symm) '' (C' ×ˢ (univ : Set (p ⁻¹' {y}))) = p ⁻¹' C := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        have h := he (e.symm z)
        rw [e.apply_symm_apply] at h
        change p (e.symm z).val ∈ C
        rw [← h]
        exact hz.1
      · intro hx
        let a : p ⁻¹' U := ⟨x, hCU hx⟩
        refine ⟨e a, ⟨?_, mem_univ _⟩, by simp [a]⟩
        change (e a).1.val ∈ C
        rw [he]
        exact hx
    exact ⟨C, hCn, hEq ▸ hProd.image (continuous_subtype_val.comp e.symm.continuous)⟩
  choose C hCn hCc using compactLift
  obtain ⟨s, _, hs⟩ := hK.elim_nhds_subcover C (fun y _ => hCn y)
  refine (s.isCompact_biUnion fun y _ => hCc y).of_isClosed_subset
    (hK.isClosed.preimage hp) ?_
  intro x hx
  obtain ⟨y, hys, hy⟩ := mem_iUnion₂.mp (hs hx)
  exact mem_iUnion₂.mpr ⟨y, hys, hy⟩

theorem adjointCover : adjointCoverType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _
  unfold adjointCoverConclusion
  intro hss hZ
  let I := 𝓘(ℝ, E)
  let L := GroupLieAlgebra I G
  letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  letI : LieRing L := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  letI : NormedAddCommGroup L := coordinateNorm L
  letI : NormedSpace ℝ L := coordinateNormedSpace L
  let R := End L
  let H := identityComponentValue L
  let B := automorphismsValue L
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : CompleteSpace R := endComplete L
  let : IsTopologicalGroup Rˣ := topologicalGroup_of_lieGroup 𝓘(ℝ, R) ∞
  let : SecondCountableTopology Rˣ :=
    Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  let : SecondCountableTopology H := IsEmbedding.subtypeVal.secondCountableTopology
  let j := @normedLinearEquiv E L inferInstance inferInstance (coordinateNorm L)
    (coordinateNormedSpace L) inferInstance inferInstance
    (tangentSpaceCastModel I (1 : G)).symm.toLinearEquiv
  let α : (E →L[ℝ] E) ≃L[ℝ] R := endConjugation j
  let a : G →* Rˣ := (unitsConjugation j).comp (adjoint (E := E))
  have hav (g : G) : (a g : R) = α (adjointLinear (E := E) g) := rfl
  have ha_apply (g : G) (x : L) :
      (a g : R) x = (show L from adjointLinear (E := E) g (show E from x)) := rfl
  have hα : ContMDiff 𝓘(ℝ, E →L[ℝ] E) 𝓘(ℝ, R) ∞ α :=
    α.toContinuousLinearMap.contDiff.contMDiff
  have hav_smooth : ContMDiff I 𝓘(ℝ, R) ∞ (fun g => (a g : R)) := by
    change ContMDiff I 𝓘(ℝ, R) ∞ (α ∘ adjointLinear (E := E))
    exact hα.comp (contMDiff_adjointLinear (E := E) (G := G))
  have ha : ContMDiff I 𝓘(ℝ, R) ∞ a :=
    ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val hav_smooth
  have haB (g : G) : a g ∈ B := by
    change ∀ x y : L, (a g : R) ⁅x, y⁆ = ⁅(a g : R) x, (a g : R) y⁆
    simpa only [ha_apply, adjointLinear] using adjoint_preservesBracket (E := E) g
  let b : G →* B := a.codRestrict B haB
  have hb : Continuous b := ha.continuous.subtype_mk _
  have hB₀ (g : G) : b g ∈ connectedComponent (1 : B) :=
    (isPreconnected_range hb).subset_connectedComponent
      (b.map_one ▸ mem_range_self 1) (mem_range_self g)
  have haH (g : G) : a g ∈ H := ⟨b g, hB₀ g, rfl⟩
  let f : G →* H := a.codRestrict H haH
  let B₀ := Subgroup.connectedComponentOfOne B
  let i : B₀ →* H := (B.subtype.comp B₀.subtype).codRestrict H
    (fun y => ⟨y.val, y.property, rfl⟩)
  let : ConnectedSpace B₀ := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let : ConnectedSpace H := Function.Surjective.connectedSpace
    (f := i)
    (fun ⟨_, ha⟩ => by
      rcases ha with ⟨b, hb, rfl⟩
      exact ⟨⟨b, hb⟩, rfl⟩)
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  obtain ⟨A, c, m, h, hi, e, he⟩ :=
    (GeoEleven.AutomorphismLie.automorphismLieGroups (L := L)).2
  let J := 𝓘(ℝ, A)
  let : ChartedSpace A H := c
  let : IsManifold J ∞ H := m
  let : LieGroup J ∞ H := h
  let := TangentLie.tangentLieRingValue (E := A) (G := H)
  let := TangentLie.tangentLieAlgebraValue (E := A) (G := H)
  have hs : ContMDiff I J ∞ f := by
    obtain ⟨K, _, d, dm, _, _, _, hfactor, hunique⟩ :=
      GeoEleven.closedSubgroup (E := R) H
        (GeoEleven.AutomorphismLie.identityComponentClosed (L := L))
    obtain ⟨q, hq⟩ := hunique c ⟨m, hi⟩
    have hd := hfactor (F := E) (N := G) a haH ha
    have hz : (q.symm : H → H) ∘ (fun x : G => (⟨a x, haH x⟩ : H)) = f := by
      funext x
      change q.symm (f x) = f x
      exact (hq (q.symm (f x))).symm.trans (q.apply_symm_apply (f x))
    rw [← hz]
    exact q.symm.contMDiff.comp hd
  let D := Specs.GeoEleven.LieGroups.groupHomDifferentialValue (E := E) (F := A) f
  have hD (X : L) : e (D X) = LieDerivation.ad ℝ L X := by
    apply LieDerivation.ext
    intro Y
    let inc : H → R := fun g => g.val
    have hinc : ContMDiff J 𝓘(ℝ, R) ∞ inc := Units.contMDiff_val.comp hi.1.1
    have hcomp := mfderiv_comp_apply_of_eq (I := I) (I' := J) (I'' := 𝓘(ℝ, R)) (1 : G)
      (hinc.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp)) f.map_one X
    have hD' : D X = (show GroupLieAlgebra J H from mfderiv I J (f : G → H) 1 X) :=
      groupHomDifferential_apply (E := E) (F := A) f X
    calc
      e (D X) Y = (show R from mfderiv J 𝓘(ℝ, R) inc 1 (D X)) Y :=
        DFunLike.congr_fun (he (D X)) Y
      _ = (show R from mfderiv I 𝓘(ℝ, R) (inc ∘ f) 1 X) Y := by
        rw [hD']
        exact congrArg (fun z : R => z Y) hcomp.symm
      _ = _ := by
        have hαcomp := mvfderiv_comp_apply (I' := I) (I := 𝓘(ℝ, E →L[ℝ] E))
          (f := adjointLinear (E := E)) (g := α) (1 : G)
          (hα.mdifferentiableAt (by simp))
          ((contMDiff_adjointLinear (E := E) (G := G)).mdifferentiableAt (by simp)) X
        change (mvfderiv I (α ∘ adjointLinear (E := E)) 1 X) Y = _
        rw [hαcomp, mvfderiv_eq_fderiv, α.fderiv]
        change (show L from (show E →L[ℝ] E from
          mfderiv I 𝓘(ℝ, E →L[ℝ] E) (adjointLinear (E := E)) 1 X) (show E from Y)) =
          LieDerivation.ad ℝ L X Y
        exact (adjointLinear_differential (E := E) (G := G) X Y).trans
          (DFunLike.congr_fun (LieDerivation.coe_ad_apply_eq_ad_apply (R := ℝ) X) Y).symm
  have had : Function.Bijective (LieDerivation.ad ℝ L) := by
    refine ⟨LieDerivation.injective_ad_of_center_eq_bot (semisimple_center_eq_bot ℝ L hss), ?_⟩
    intro d
    obtain ⟨x, hx, _⟩ := derivation_inner_unique ℝ L hss d
    exact ⟨x, hx⟩
  have hBij : Function.Bijective D :=
    ⟨fun x y hxy => had.1 ((hD x).symm.trans ((congrArg e hxy).trans (hD y))),
      fun z => by
        obtain ⟨x, hx⟩ := had.2 (e z)
        exact ⟨x, e.injective ((hD x).trans hx)⟩⟩
  obtain ⟨hsurj, hcov, hlocal, _, _⟩ := GeoEleven.D02.lieCoverCriterion (E := E) (F := A) f hs hBij
  have hk : f.ker = Subgroup.center G := by
    change (a.codRestrict H haH).ker = Subgroup.center G
    rw [MonoidHom.ker_codRestrict, ← GeoEleven.AdKernel.adjoint_ker (E := E)]
    ext g
    simp only [MonoidHom.mem_ker]
    constructor
    · intro hg
      apply Units.ext
      apply α.injective
      change α (adjointLinear (E := E) g) = α 1
      have hαone : α (1 : E →L[ℝ] E) = 1 := by
        change ((unitsConjugation j) (1 : (E →L[ℝ] E)ˣ) : R) = 1
        rw [map_one]; rfl
      simpa only [hav, Units.val_one, hαone] using congrArg (fun w : Rˣ => (w : R)) hg
    · intro hg
      change unitsConjugation j (adjoint (E := E) g) = 1
      rw [hg, map_one]
  have hfib (y : H) : (f ⁻¹' {y}).Finite := by
    letI : Finite f.ker := finite_coe_iff.mpr (hk.symm ▸ hZ)
    exact finite_coe_iff.mp (Finite.of_equiv f.ker (MonoidHom.fiberEquivKerOfSurjective hsurj y).symm)
  let : LocallyCompactSpace H := Manifold.locallyCompact_of_finiteDimensional J
  have hp := covering_isProper_of_finite_fibers hs.continuous hcov hfib
  refine ⟨A, c, m, h, hi, e, ?_, f, ha_apply, hsurj, hs, hlocal, hcov, hk, hfib, hp, hD⟩
  intro v x
  exact DFunLike.congr_fun (he v) x

end GeoEleven.D01
