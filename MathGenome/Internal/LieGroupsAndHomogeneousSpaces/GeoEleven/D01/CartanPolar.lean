import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CartanPolar
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.AdjointPolar

open scoped ContDiff Manifold
open Set Topology

noncomputable section

namespace GeoEleven.D01.CartanPolar

open Specs.GeoEleven
open Specs.GeoEleven.AutomorphismLie
open Specs.GeoEleven.D01.CartanData
open Specs.GeoEleven.D01.AdjointPolar
open Specs.GeoEleven.D01.CartanPolar

open private expUnit polarEquiv polarCoordinate coordinate_smooth
  logarithmCoordinate_polar compact_directions adEnd_injective compact_closed from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.AdjointPolar

open private unitsDerivative from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.MatrixGL

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete

universe u v

set_option maxHeartbeats 2000000 in
theorem cartanPolar : cartanPolarType.{u, v} := by
  intro E G _ _ _ _ _ _ _ _ _ _ _
  unfold cartanPolarConclusion
  let I := 𝓘(ℝ, E)
  let L := GroupLieAlgebra I G
  letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  letI : LieRing L := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  intro d hZ
  obtain ⟨B, b, mb, gb, hinc, j, hj, a, ha, _, has, _, _, _, _, hap, hD⟩ :=
    (GeoEleven.D01.adjointCover (E := E) (G := G)) d.radical_eq_bot hZ
  let R := End L
  let U := Rˣ
  let H := identityComponentValue L
  let Kbar := compactSubgroupValue d
  let J := 𝓘(ℝ, B)
  let IR := 𝓘(ℝ, R)
  letI : ChartedSpace B H := b
  letI : IsManifold J ∞ H := mb
  letI : LieGroup J ∞ H := gb
  letI : T2Space U := Units.isOpenEmbedding_val.isEmbedding.t2Space
  letI : SecondCountableTopology U := Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  letI : T2Space H := IsEmbedding.subtypeVal.t2Space
  letI : SecondCountableTopology H := IsEmbedding.subtypeVal.secondCountableTopology
  let F : G →* U := H.subtype.comp a
  let K := Kbar.comap F
  have hFs : ContMDiff I IR ∞ F := hinc.1.1.comp has
  have hFexp (X : L) :
      F (Specs.GeoEleven.Exponential.expValue (E := E) X) = expUnit (adEnd X) := by
    rw [GeoEleven.Exponential.map_exp F hFs]
    change Specs.GeoEleven.Exponential.expValue (E := R)
      (LieGroups.groupHomDifferentialValue F X) = _
    apply congrArg (Specs.GeoEleven.Exponential.expValue (E := R) (G := U))
    have hc := GeoEleven.groupHomDifferential_comp a H.subtype has hinc.1.1
    have hcx := DFunLike.congr_fun hc X
    change LieGroups.groupHomDifferentialValue F X =
      LieGroups.groupHomDifferentialValue H.subtype (LieGroups.groupHomDifferentialValue a X) at hcx
    rw [hcx]
    let v := LieGroups.groupHomDifferentialValue (E := E) (F := B) a X
    have hchain := mfderiv_comp_apply (I := J) (I' := IR) (I'' := IR)
      (f := (H.subtype : H → U)) (g := (Units.val : U → R)) (1 : H)
      ((Units.contMDiff_val (𝕜 := ℝ) (n := ∞)).mdifferentiableAt (by simp))
      (hinc.1.1.mdifferentiableAt (by simp)) v
    rw [unitsDerivative] at hchain
    change (show R from mfderiv J IR (fun t : H => t.val.val) 1 v) =
      (show R from mfderiv J IR (H.subtype : H → U) 1 v) at hchain
    change GeoEleven.groupHomDifferential (E := B) (F := R) H.subtype v = adEnd X
    rw [GeoEleven.groupHomDifferential_apply]
    change (show R from mfderiv J IR (H.subtype : H → U) 1 v) = adEnd X
    rw [← hchain]
    let topL := (coordinateNorm L).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    apply @ContinuousLinearMap.ext ℝ ℝ _ _ (RingHom.id ℝ) L topL _ L topL _ _ _
    intro y
    exact (hj v y).symm.trans ((congrArg (fun D : LieDerivation ℝ L L => D y) (hD X)).trans
      (DFunLike.congr_fun (LieDerivation.coe_ad_apply_eq_ad_apply (R := ℝ) X) y))
  have hcompact : IsCompact (K : Set G) := by
    have hbar := (GeoEleven.D01.AdjointPolar.compactAndFixed d).1
    have h' : IsCompact ((Subtype.val : H → U) ⁻¹' (Kbar : Set U)) := by
      apply IsEmbedding.subtypeVal.isCompact_iff.mpr
      rw [image_preimage_eq_inter_range, Subtype.range_coe_subtype]
      change IsCompact ((Kbar : Set U) ∩ (H : Set U))
      rwa [inter_eq_left.mpr (show (Kbar : Set U) ⊆ H from inf_le_left)]
    exact hap.isCompact_preimage h'
  have hexpNeg (x : L) :
      Specs.GeoEleven.Exponential.expValue (E := E) (G := G) (-x) =
        (Specs.GeoEleven.Exponential.expValue (E := E) (G := G) x)⁻¹ :=
    GeoEleven.Exponential.exp_neg x
  have hcomm (k : K) (x : L) :
      d.theta ((a k.val).val.val x) = (a k.val).val.val (d.theta x) := by
    have hm : F k.val ∈ Kbar := k.prop
    have hc := Subgroup.mem_centralizer_iff.mp hm.2 (thetaUnit d) (mem_singleton _)
    exact congrArg (fun z : U => z.val x) hc
  have hpres (k : K) (x : L) :
      ((a k.val).val.val x ∈ kValue L d ↔ x ∈ kValue L d) ∧
      ((a k.val).val.val x ∈ pValue L d ↔ x ∈ pValue L d) := by
    let A := (a k.val).val
    have hInv (y : L) : A.inv (A.val y) = y :=
      congrArg (fun f : R => f y) A.inv_val
    have hinj : Function.Injective A.val :=
      (show Function.LeftInverse A.inv A.val from hInv).injective
    simp only [kValue, pValue, Module.End.mem_eigenspace_iff, one_smul, neg_smul]
    change (d.theta (A.val x) = A.val x ↔ d.theta x = x) ∧
      (d.theta (A.val x) = -A.val x ↔ d.theta x = -x)
    have hc : d.theta (A.val x) = A.val (d.theta x) := hcomm k x
    letI : TopologicalSpace L := (coordinateNorm L).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    have hn : A.val (-x) = -A.val x :=
      (show L →ₗ[ℝ] L from A.val.toLinearMap).map_neg x
    rw [hc, ← hn]
    exact ⟨⟨fun h => hinj h, congrArg (fun y : L => A.val y)⟩,
      ⟨fun h => hinj h, congrArg (fun y : L => A.val y)⟩⟩
  obtain ⟨T, hT, c, mc, gc, hi, he, liftK, _⟩ :=
    GeoEleven.closedSubgroup.{u, v, u, v, 0} (E := E) K (compact_closed d |>.preimage hFs.continuous)
  have hTk : (T : Set L) = (kValue L d : Set L) := by
    rw [hT]
    ext X
    change (∀ t : ℝ, F (Specs.GeoEleven.Exponential.expValue (E := E) (t • X)) ∈ Kbar) ↔ _
    simp only [hFexp, map_smul]
    change adEnd X ∈ ClosedDirections.directionsValue Kbar ↔ _
    rw [compact_directions]
    exact (adEnd_injective d).mem_set_image
  let A : Submodule ℝ E := T.toSubmodule
  let P : Submodule ℝ E := pValue L d
  letI : TopologicalSpace A := (inferInstance : NormedAddCommGroup A).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace P := (inferInstance : NormedAddCommGroup P).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let IK := 𝓘(ℝ, A)
  let IP := 𝓘(ℝ, P)
  letI : ChartedSpace A K := c
  letI : IsManifold IK ∞ K := mc
  letI : LieGroup IK ∞ K := gc
  let q := polarEquiv d
  let X (g : G) : P := (q.symm (a g)).2
  have hlog (g : G) : logarithmCoordinate d (a g) (X g) :=
    logarithmCoordinate_polar d (a g)
  have hX : ContMDiff I IP ∞ X := by
    let P' := pValue L d
    let n' := @Submodule.normedAddCommGroup ℝ L _ (coordinateNorm L) _ P'
    let s' := @Submodule.normedSpace ℝ ℝ _ _ _ L
      (coordinateNorm L).toSeminormedAddCommGroup (coordinateNormedSpace L) _ _ P'
    have hc := coordinate_smooth d (B := B) hinc.1.1
    let top' := n'.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    let topP := (Submodule.normedAddCommGroup P).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    letI : NormedAddCommGroup P' := n'
    letI : NormedSpace ℝ P' := s'
    let convertP := @LinearMap.toContinuousLinearMap ℝ _ P' _ _ top' _ _ P _ _ topP _ _ _ _ _
    let jP := convertP (LinearMap.id : P' →ₗ[ℝ] P)
    have hId := @ContinuousLinearMap.contMDiff ℝ _ P' n' s' P
      (Submodule.normedAddCommGroup P) (Submodule.normedSpace P) ∞ jP
    exact hId.comp (hc.comp has)
  have hq (z : Kbar × pValue L d) : (q z).val = z.1.val * expUnit (adEnd z.2.val) := rfl
  let k (g : G) : K := ⟨g * Specs.GeoEleven.Exponential.expValue (E := E) (-(X g).val), by
    change F (g * Specs.GeoEleven.Exponential.expValue (E := E) (-(X g).val)) ∈ Kbar
    rw [map_mul, hexpNeg, map_inv, hFexp]
    have hh := hq (q.symm (a g))
    rw [Equiv.apply_symm_apply] at hh
    change (a g).val = _ at hh
    change (a g).val * (expUnit (L := L) (adEnd (L := L) (X g).val))⁻¹ ∈ Kbar
    rw [hh, mul_inv_cancel_right]
    exact (q.symm (a g)).1.prop⟩
  let expP (x : P) : G := Specs.GeoEleven.Exponential.expValue (E := E) x.val
  have hExpP : ContMDiff IP I ∞ expP :=
    (GeoEleven.Exponential.contMDiff_exp (E := E) (G := G)).comp
      P.subtype.toContinuousLinearMap.contMDiff
  have hneg : ContMDiff IP IP ∞ (fun x : P => -x) := contDiff_neg.contMDiff
  have hk : ContMDiff I IK ∞ k :=
    liftK _ (fun g => (k g).prop) (contMDiff_id.mul (hExpP.comp (hneg.comp hX)))
  let m (z : K × P) : G := z.1.val * expP z.2
  have hm : ContMDiff (IK.prod IP) I ∞ m :=
    (hi.1.1.comp contMDiff_fst).mul (hExpP.comp contMDiff_snd)
  let e : (K × P) ≃ₘ⟮IK.prod IP, I⟯ G :=
    ⟨{ toFun := m
       invFun := fun g => (k g, X g)
       left_inv := by
         intro z
         have ha' : a (m z) = q (⟨F z.1.val, z.1.prop⟩, z.2) := by
           apply Subtype.ext
           change F (z.1.val * expP z.2) = _
           rw [hq, map_mul, hFexp]
         have hX' : X (m z) = z.2 := by simp [X, ha']
         refine Prod.ext (Subtype.ext ?_) hX'
         change z.1.val * expP z.2 *
           Specs.GeoEleven.Exponential.expValue (E := E) (-(X (m z)).val) = z.1.val
         rw [hX', hexpNeg]
         exact mul_inv_cancel_right _ _
       right_inv := by
         intro g
         change g * Specs.GeoEleven.Exponential.expValue (E := E) (-(X g).val) *
           expP (X g) = g
         rw [hexpNeg]
         exact inv_mul_cancel_right _ _ },
     hm, hk.prodMk hX⟩
  have hKconn : ConnectedSpace K :=
    Function.Surjective.connectedSpace
      (f := fun g => (e.symm g).1)
      (fun y => ⟨e (y, 0), congrArg Prod.fst (e.symm_apply_apply (y, 0))⟩)
      (continuous_fst.comp e.symm.continuous)
  let s : (P × K) ≃ₘ⟮IP.prod IK, IK.prod IP⟯ (K × P) :=
    ⟨{ toFun := fun z => (z.2⁻¹, -z.1)
       invFun := fun z => (-z.2, z.1⁻¹)
       left_inv := by intro z; simp
       right_inv := by intro z; simp },
      contMDiff_snd.inv.prodMk (hneg.comp contMDiff_fst),
      (hneg.comp contMDiff_snd).prodMk contMDiff_fst.inv⟩
  let i : G ≃ₘ⟮I, I⟯ G :=
    ⟨{ toFun := Inv.inv, invFun := Inv.inv, left_inv := inv_inv, right_inv := inv_inv },
      contMDiff_id.inv, contMDiff_id.inv⟩
  refine ⟨a, ha, hcompact, hKconn, hcomm, hpres, T, hTk, c, mc, gc, hi, he,
    ⟨e, fun _ _ => rfl, fun g => ⟨hlog g, rfl⟩⟩, s.trans (e.trans i), ?_⟩
  intro Y h
  change (h.val⁻¹ * Specs.GeoEleven.Exponential.expValue (E := E) (-Y.val))⁻¹ = _
  rw [hexpNeg, mul_inv_rev, inv_inv, inv_inv]

end GeoEleven.D01.CartanPolar
