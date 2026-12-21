import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ReductiveDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.PrincipalConnectionDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C04.CosetPrincipal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.MaurerCartan
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CanonicalConnection
import Batteries.Tactic.OpenPrivate

open Set Filter MulOpposite
open scoped ContDiff Manifold

noncomputable section

namespace GeoEleven

open Forms (Form)
open Specs.GeoEleven.LieGroups (leftTranslationValue rightTranslationValue)
open Specs.GeoEleven.CosetPrincipal (rightMulAction)
open private transport_tangentMap from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.LieFunctor
open private smoothExtension_postcomp from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.Forms

set_option linter.overlappingInstances false

section Postcomposition

variable {E G V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace G] [ChartedSpace E G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  (F : V →L[ℝ] W) {q : ℕ} (eta : Form (M := G) 𝓘(ℝ, E) q V)

local notation "𝓘E" => 𝓘(ℝ, E)

private def postcomposeForm : Form (M := G) 𝓘E q W :=
  fun g => F.compContinuousAlternatingMap (eta g)

private theorem coefficients_postcomposeForm (g : G) (z : E) :
    Specs.GeoEleven.Forms.coefficientsValue 𝓘E (postcomposeForm F eta) g z =
      ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V W (Fin q) F
        (Specs.GeoEleven.Forms.coefficientsValue 𝓘E eta g z) := by
  ext v
  rfl

private theorem smooth_postcomposeForm (h : Specs.GeoEleven.Forms.IsSmoothValue 𝓘E eta) :
    Specs.GeoEleven.Forms.IsSmoothValue 𝓘E (postcomposeForm F eta) := by
  intro g z hz
  let L := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V W (Fin q) F
  have heq : Specs.GeoEleven.Forms.coefficientsValue 𝓘E (postcomposeForm F eta) g =
      L ∘ Specs.GeoEleven.Forms.coefficientsValue 𝓘E eta g :=
    funext (coefficients_postcomposeForm F eta g)
  rw [heq]
  exact smoothExtension_postcomp L (h g z hz)

private theorem exteriorDerivative_postcomposeForm
    (h : Specs.GeoEleven.Forms.IsSmoothValue 𝓘E eta) (g : G)
    (v : Fin (q + 1) → TangentSpace 𝓘E g) :
    Specs.GeoEleven.Forms.exteriorDerivativeValue 𝓘E (postcomposeForm F eta) g v =
      F (Specs.GeoEleven.Forms.exteriorDerivativeValue 𝓘E eta g v) := by
  let z := extChartAt 𝓘E g g
  let S := (extChartAt 𝓘E g).target
  have hz : z ∈ S := (extChartAt 𝓘E g).map_source (mem_extChartAt_source g)
  obtain ⟨U, f, hU, hzU, hf, heq, _⟩ := h g z hz
  have hd : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
  let L := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V W (Fin q) F
  have hevent : f =ᶠ[nhdsWithin z S] Specs.GeoEleven.Forms.coefficientsValue 𝓘E eta g :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨S ∩ U,
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hU.mem_nhds hzU)), heq⟩
  have hpost : L ∘ f =ᶠ[nhdsWithin z S]
      Specs.GeoEleven.Forms.coefficientsValue 𝓘E (postcomposeForm F eta) g := by
    filter_upwards [hevent] with x hx
    exact (congrArg L hx).trans (coefficients_postcomposeForm F eta g x).symm
  rw [Forms.exteriorDerivative_extension 𝓘E eta g hd hevent,
    Forms.exteriorDerivative_extension 𝓘E (postcomposeForm F eta) g
      (L.differentiableAt.comp z hd) hpost]
  let w : Fin (q + 1) → E := fun i => mvfderiv 𝓘E (extChartAt 𝓘E g) g (v i)
  change extDeriv (L ∘ f) z w = F (extDeriv f z w)
  rw [extDeriv_apply (L.differentiableAt.comp z hd), extDeriv_apply hd, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  have hfun : (fun x => (L ∘ f) x (i.removeNth w)) =
      F ∘ (fun x => f x (i.removeNth w)) := rfl
  rw [hfun, fderiv_comp z F.differentiableAt (hd.continuousAlternatingMap_apply_const _),
    F.fderiv]
  rfl

end Postcomposition

section Reductive

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {H : Subgroup G}

local notation "𝓘E" => 𝓘(ℝ, E)
local notation "𝔤" => GroupLieAlgebra 𝓘E G
local notation "𝔥" => subgroupLieSubmodule (E := E) H

private theorem inclusionDifferential_range {A : Submodule ℝ E}
    [c : ChartedSpace A H] [m : IsManifold 𝓘(ℝ, A) ∞ H] (hH : IsClosed (H : Set G))
    (hinc : SmoothEmbedding 𝓘(ℝ, A) 𝓘E (H.subtype : H → G)) :
    LinearMap.range (groupHomDifferential (E := A) (F := E) H.subtype).toLinearMap = 𝔥 := by
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  obtain ⟨L, hL, d, md, ld, hdinc, ⟨eL, heL⟩, _, hcompare⟩ :=
    closedSubgroup.{_, _, 0, 0, _} (E := E) H hH
  let C : Submodule ℝ E := L.toSubmodule
  let : ChartedSpace C H := d
  let : IsManifold 𝓘(ℝ, C) ∞ H := md
  let : LieGroup 𝓘(ℝ, C) ∞ H := ld
  let : LieRing (GroupLieAlgebra 𝓘(ℝ, C) H) :=
    Specs.GeoEleven.TangentLie.tangentLieRingValue (E := C) (G := H)
  let : LieAlgebra ℝ (GroupLieAlgebra 𝓘(ℝ, C) H) :=
    Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := C) (G := H)
  change SmoothEmbedding 𝓘(ℝ, C) 𝓘E (H.subtype : H → G) at hdinc
  let eLin : TangentSpace 𝓘(ℝ, C) (1 : H) ≃ₗ[ℝ] L.toSubmodule := eL.toLinearEquiv
  have heLin (w : TangentSpace 𝓘(ℝ, C) (1 : H)) :
      (eLin w : 𝔤) = mfderiv 𝓘(ℝ, C) 𝓘E (H.subtype : H → G) (1 : H) w :=
    (heL w).trans (groupHomDifferential_apply (E := C) (F := E) H.subtype w)
  have hsub : L.toSubmodule = 𝔥 := by
    ext x
    change x ∈ (L : Set 𝔤) ↔ x ∈ (𝔥 : Set 𝔤)
    rw [subgroupLieSubmodule_eq_directions (E := E) H hH, hL]
  -- The two embedded subgroup atlases are compared by the identity on H.
  have hc := hcompare c ⟨m, hinc⟩
  change SameSmoothStructure 𝓘(ℝ, A) 𝓘(ℝ, C) H c d at hc
  obtain ⟨e, he⟩ := hc
  have he1 : e (1 : H) = 1 := he 1
  have heinv (x : H) : e.symm x = x := (he (e.symm x)).symm.trans (e.apply_symm_apply x)
  have heinv1 : e.symm (1 : H) = 1 := heinv 1
  have hcomp : (H.subtype : H → G) ∘ e = H.subtype :=
    funext fun x => congrArg (H.subtype : H → G) (he x)
  have hcompinv : (H.subtype : H → G) ∘ e.symm = H.subtype :=
    funext fun x => congrArg (H.subtype : H → G) (heinv x)
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    rw [← hsub]
    let w : TangentSpace 𝓘(ℝ, C) (1 : H) := mfderiv 𝓘(ℝ, A) 𝓘(ℝ, C) e (1 : H) v
    have h := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, A)) (I' := 𝓘(ℝ, C)) (I'' := 𝓘E)
      (1 : H) (hdinc.1.1.mdifferentiableAt (by simp))
      (e.contMDiff.mdifferentiableAt (by simp)) he1 v
    rw [hcomp] at h
    change groupHomDifferential (E := A) (F := E) H.subtype v ∈ L.toSubmodule
    rw [groupHomDifferential_apply]
    change mfderiv 𝓘(ℝ, A) 𝓘E (H.subtype : H → G) (1 : H) v ∈ L.toSubmodule
    rw [h]
    exact heLin w ▸ (eLin w).property
  · intro hx
    rw [← hsub] at hx
    let w := eLin.symm ⟨x, hx⟩
    let v : TangentSpace 𝓘(ℝ, A) (1 : H) := mfderiv 𝓘(ℝ, C) 𝓘(ℝ, A) e.symm (1 : H) w
    refine ⟨v, ?_⟩
    have h := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, C)) (I' := 𝓘(ℝ, A)) (I'' := 𝓘E)
      (1 : H) (hinc.1.1.mdifferentiableAt (by simp))
      (e.symm.contMDiff.mdifferentiableAt (by simp)) heinv1 w
    rw [hcompinv] at h
    change groupHomDifferential (E := A) (F := E) H.subtype _ = _
    rw [groupHomDifferential_apply]
    change mfderiv 𝓘(ℝ, A) 𝓘E (H.subtype : H → G) (1 : H)
      (mfderiv 𝓘(ℝ, C) 𝓘(ℝ, A) e.symm (1 : H) w) = x
    exact h.symm.trans ((heLin w).symm.trans (congrArg Subtype.val
      (eLin.apply_symm_apply ⟨x, hx⟩)))

private theorem projH_adjoint (P : ReductivePresentation (E := E) H) (h : H) (x : 𝔤) :
    (P.projH (adjointLinear (E := E) (h : G) x) : 𝔤) =
      adjointLinear (E := E) (h : G) (P.projH x : 𝔤) := by
  let C := adjointLinear (E := E) (h : G)
  have hx : (P.projH x : 𝔤) + (P.projM x : 𝔤) = x :=
    Submodule.projection_add_projection_eq_self P.isCompl x
  have hh : C (P.projH x : 𝔤) ∈ 𝔥 :=
    subgroupLieSubmodule_adjoint_mem (E := E) H P.isClosed h _ (P.projH x).property
  have hm : C (P.projM x : 𝔤) ∈ P.m := P.adjoint_mem h _ (P.projM x).property
  change (P.projH (C x) : 𝔤) = C (P.projH x : 𝔤)
  have hsplit : (C x : E) = C (P.projH x : 𝔤) + C (P.projM x : 𝔤) :=
    (congrArg C hx).symm.trans (C.map_add _ _)
  have hp := congrArg (fun z : 𝔤 => (P.projH z : 𝔤))
    (show (C x : 𝔤) = (C (P.projH x : 𝔤) : 𝔤) + (C (P.projM x : 𝔤) : 𝔤) from hsplit)
  rw [hp]
  erw [P.projH.map_add]
  rw [show P.projH (C (P.projH x : 𝔤)) = ⟨_, hh⟩ from
    Submodule.projectionOnto_apply_of_mem_left P.isCompl hh,
    show P.projH (C (P.projM x : 𝔤)) = 0 from
      Submodule.projectionOnto_apply_of_mem_right P.isCompl hm, add_zero]

omit [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G]
  [IsManifold 𝓘(ℝ, E) ∞ G] in
private theorem rightFundamental_eq_leftTranslate {A : Submodule ℝ E}
    [ChartedSpace A H] (hinc : ContMDiff 𝓘(ℝ, A) 𝓘E ∞ (H.subtype : H → G))
    (g : G) (a : GroupLieAlgebra 𝓘(ℝ, A) H) :
    letI := rightMulAction H
    Specs.GeoEleven.SmoothActions.rightFundamentalFieldValue 𝓘E a g =
      mfderiv 𝓘E 𝓘E (leftTranslationValue g) (1 : G)
        (groupHomDifferential (E := A) (F := E) H.subtype a) := by
  let : MulAction Hᵐᵒᵖ G := rightMulAction H
  unfold Specs.GeoEleven.SmoothActions.rightFundamentalFieldValue
    Specs.GeoEleven.SmoothActions.rightOrbitDifferentialValue
  erw [transport_tangentMap]
  change mfderiv 𝓘(ℝ, A) 𝓘E (leftTranslationValue g ∘ (H.subtype : H → G)) (1 : H) a = _
  rw [groupHomDifferential_apply]
  exact mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, A)) (I' := 𝓘E) (I'' := 𝓘E) (1 : H)
    ((contMDiff_mul_left (I := 𝓘E) (a := g) (n := ∞)).mdifferentiableAt (by simp))
    (hinc.mdifferentiableAt (by simp)) rfl a

/-- The subgroup component of the Maurer–Cartan form is the invariant principal
connection of any reductive presentation, with the projected-bracket curvature. -/
theorem canonicalConnection : Specs.GeoEleven.CanonicalConnection.canonicalConnectionType := by
  intro E G _ _ _ _ _ _ _ _ _ _ H P
  let I := 𝓘(ℝ, E)
  change ReductivePresentation (E := E) H at P
  obtain ⟨_, _, A, B, cH, cQ, mH, lH, hinc, mQ, _, hbundle, _⟩ :=
    cosetPrincipalBundle (E := E) H P.isClosed
  let : ChartedSpace A H := cH
  let : ChartedSpace B (G ⧸ H) := cQ
  let : IsManifold 𝓘(ℝ, A) ∞ H := mH
  let : LieGroup 𝓘(ℝ, A) ∞ H := lH
  let : MulAction Hᵐᵒᵖ G := rightMulAction H
  let D : A →L[ℝ] E := groupHomDifferential (E := A) (F := E) H.subtype
  have hDinj : Function.Injective D := by
    intro a b hab
    change groupHomDifferential (E := A) (F := E) H.subtype a =
      groupHomDifferential (E := A) (F := E) H.subtype b at hab
    erw [groupHomDifferential_apply, groupHomDifferential_apply] at hab
    exact hinc.1.2 1 hab
  have hrange : LinearMap.range D.toLinearMap = subgroupLieSubmodule (E := E) H :=
    inclusionDifferential_range P.isClosed hinc
  let D' : A →ₗ[ℝ] subgroupLieSubmodule (E := E) H :=
    D.toLinearMap.codRestrict _ fun a => hrange ▸ LinearMap.mem_range_self D.toLinearMap a
  let e : A ≃ₗ[ℝ] subgroupLieSubmodule (E := E) H :=
    LinearEquiv.ofBijective D' ⟨fun _ _ h => hDinj (congrArg Subtype.val h), fun x => by
      have hx : (x : GroupLieAlgebra I G) ∈ LinearMap.range D.toLinearMap := hrange.symm ▸ x.property
      obtain ⟨a, ha⟩ := hx
      exact ⟨a, Subtype.ext ha⟩⟩
  -- Express the reductive projection in the identity tangent of the bundle group.
  let f : E →ₗ[ℝ] A := e.symm.toLinearMap.comp P.projH
  let F : E →L[ℝ] A := f.toContinuousLinearMap
  have hFD (x : E) : D (F x) = (P.projH x : GroupLieAlgebra I G) :=
    congrArg Subtype.val (e.apply_symm_apply (P.projH x))
  have hFzero {x : E} : F x = 0 ↔ (show GroupLieAlgebra I G from x) ∈ P.m := by
    change e.symm (P.projH x) = 0 ↔ _
    rw [e.symm.map_eq_zero_iff]
    exact Submodule.projectionOnto_apply_eq_zero_iff P.isCompl
  let eta := postcomposeForm F (maurerForm (E := E) (G := G))
  have htheta : Specs.GeoEleven.Forms.IsSmoothValue I (maurerForm (E := E) (G := G)) :=
    maurerForm_smooth
  have hframe (g : G) := @maurerForm_leftFrame E G _ _ _ _ _ _ _ _ _ _ g
  have hframeF (g : G) (x : GroupLieAlgebra I G) :
      eta g (fun _ => mfderiv I I (leftTranslationValue g) (1 : G) x) = F x :=
    congrArg F ((hframe g).1 x)
  refine ⟨A, B, cH, cQ, mH, hinc, mQ, hbundle, lH, eta, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨smooth_postcomposeForm F _ htheta, ?_, ?_⟩
    · intro g a
      rw [rightFundamental_eq_leftTranslate hinc.1.1 g a, hframeF]
      apply hDinj
      change D (F (D a)) = D a
      rw [hFD]
      have ha : D a ∈ subgroupLieSubmodule (E := E) H :=
        hrange ▸ LinearMap.mem_range_self D.toLinearMap a
      exact congrArg Subtype.val (Submodule.projectionOnto_apply_of_mem_left P.isCompl ha)
    · intro h g v
      apply hDinj
      have hright := @maurerForm_rightEquivariant E G _ _ _ _ _ _ _ _ _ _ (h : G) g (fun _ => v)
      have hnatural (a : A) : D (adjointLinear (E := A) h⁻¹ a) =
          adjointLinear (E := E) ((h⁻¹ : H) : G) (D a) :=
        congrArg (fun L : A →L[ℝ] E => L a)
          (adjoint_natural (E := A) (F := E) H.subtype hinc.1.1 h⁻¹)
      change D (F (Specs.GeoEleven.Forms.pullbackValue I I (rightTranslationValue (h : G))
            (maurerForm (E := E)) g (fun _ => v))) =
        D (adjointLinear (E := A) h⁻¹ (F (maurerForm (E := E) g (fun _ => v))))
      erw [hright, hnatural, hFD, hFD]
      exact projH_adjoint P h⁻¹ _
  · intro g v
    exact hFD _
  · intro a
    have hleft := @maurerForm_leftInvariant E G _ _ _ _ _ _ _ _ _ _ a
    funext g
    apply ContinuousAlternatingMap.ext
    intro v
    exact congrArg F (congrArg (fun b : Form (M := G) I 1 E => b g v) hleft)
  · intro g
    ext v
    change eta g (fun _ => v) = 0 ↔ ∃ x ∈ P.m,
      mfderiv I I (leftTranslationValue g) (1 : G) x = v
    change F (maurerForm (E := E) g (fun _ => v)) = 0 ↔ _
    rw [hFzero]
    constructor
    · intro hv
      exact ⟨_, hv, (hframe g).2 v⟩
    · rintro ⟨x, hx, rfl⟩
      exact ((hframe g).1 x).symm ▸ hx
  · intro g X Y
    let w : Fin 2 → GroupLieAlgebra I G := ![↑X, ↑Y]
    let v : Fin 2 → TangentSpace I g :=
      fun i => mfderiv I I (leftTranslationValue g) (1 : G) (w i)
    have hX : eta g (fun _ => v 0) = 0 := by
      rw [hframeF]
      exact hFzero.mpr X.property
    have hY : eta g (fun _ => v 1) = 0 := by
      rw [hframeF]
      exact hFzero.mpr Y.property
    -- Both vectors are horizontal, so the bracket term in the curvature vanishes.
    change D (principalCurvatureForm (H := H) eta g v) = _
    let : LieRing (GroupLieAlgebra 𝓘(ℝ, A) H) :=
      Specs.GeoEleven.TangentLie.tangentLieRingValue (E := A) (G := H)
    have hzero : (show A from
        (⁅(0 : GroupLieAlgebra 𝓘(ℝ, A) H), (0 : GroupLieAlgebra 𝓘(ℝ, A) H)⁆ :
          GroupLieAlgebra 𝓘(ℝ, A) H)) = 0 :=
      lie_self (0 : GroupLieAlgebra 𝓘(ℝ, A) H)
    erw [principalCurvatureForm_apply, hX, hY, hzero, add_zero]
    change D (Specs.GeoEleven.Forms.exteriorDerivativeValue I (postcomposeForm F _) g v) = _
    rw [exteriorDerivative_postcomposeForm F _ htheta, hFD]
    let x : GroupLieAlgebra I G := maurerForm (E := E) g (fun _ => v 0)
    let y : GroupLieAlgebra I G := maurerForm (E := E) g (fun _ => v 1)
    let b : GroupLieAlgebra I G := ⁅x, y⁆
    have hMC : Specs.GeoEleven.Forms.exteriorDerivativeValue I (maurerForm (E := E)) g v +
        (1 / 2 : ℝ) • ((2 : ℝ) • (show E from b)) = 0 :=
      @maurerCartan E G _ _ _ _ _ _ _ _ _ _ g v
    rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at hMC
    have hx : x = (X : GroupLieAlgebra I G) := (hframe g).1 (w 0)
    have hy : y = (Y : GroupLieAlgebra I G) := (hframe g).1 (w 1)
    have hb : b = ⁅(X : GroupLieAlgebra I G), (Y : GroupLieAlgebra I G)⁆ :=
      congrArg₂ (fun a c : GroupLieAlgebra I G => ⁅a, c⁆) hx hy
    have hd := (eq_neg_of_add_eq_zero_left hMC).trans (congrArg (fun a : E => -a) hb)
    erw [hd, map_neg]
    rfl

end Reductive

end GeoEleven
