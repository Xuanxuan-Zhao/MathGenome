import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.NomizuConstruction
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ReductiveDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.MaurerForm
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.InfinitesimalAdjoint
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C04.CosetPrincipal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.SmoothTangentFamilies
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Geometry.Manifold.BumpFunction

open Function Set
open GeoEleven.Exponential
open scoped ContDiff Manifold Topology

noncomputable section

namespace GeoEleven.NomizuConstruction

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Specs.GeoEleven.NomizuConstruction Specs.GeoEleven.ReductiveDefs

abbrev Equivariant : EquivariantType := @EquivariantValue
abbrev frame : frameType := @frameValue
abbrev correction : correctionType := @correctionValue

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G] {H : Subgroup G}

local notation "𝓘G" => 𝓘(ℝ, E)
local notation "𝔤" => GroupLieAlgebra 𝓘(ℝ, E) G
local notation "𝓹" => (QuotientGroup.mk : G → G ⧸ H)
local notation "𝔥" => subgroupLieSubmoduleValue (E := E) H

variable (P : ReductivePresentationValue (E := E) H)

private theorem split (x : 𝔤) : (projHValue P x : 𝔤) + (projMValue P x : 𝔤) = x :=
  Submodule.projection_add_projection_eq_self P.isCompl x

local notation "Ad" => Specs.GeoEleven.Adjoint.adjointLinearValue (E := E)
open private adjointLinear_differential from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.InfinitesimalAdjoint

attribute [local instance 100] LieRing.ofAssociativeRing

private def bracketMap : 𝔤 →ₗ[ℝ] 𝔤 →ₗ[ℝ] 𝔤 :=
  (Specs.GeoEleven.InfinitesimalAdjoint.adValue (E := E) (G := G)).toLinearMap

local notation "ad" => bracketMap (E := E) (G := G)
local notation "θ" => Specs.GeoEleven.MaurerForm.maurerFormValue (E := E)

private theorem projection_transform (h : H) (x : 𝔤) :
    (projHValue P (Ad (h : G) x) : 𝔤) = Ad (h : G) (projHValue P x : 𝔤) ∧
      projMValue P (Ad (h : G) x) = adjointOnComplementValue P h (projMValue P x) := by
  let y : 𝔥 := ⟨Ad (h : G) (projHValue P x : 𝔤),
    subgroupLieSubmodule_adjoint_mem (E := E) H P.isClosed h _ (projHValue P x).property⟩
  let z : P.m := adjointOnComplementValue P h (projMValue P x)
  have hz : (y : 𝔤) + (z : 𝔤) = Ad (h : G) x := by
    change Ad (h : G) (projHValue P x : 𝔤) + Ad (h : G) (projMValue P x : 𝔤) =
      Ad (h : G) x
    have he := congrArg (Ad (h : G)) (split P x)
    exact ((Ad (h : G)).map_add _ _).symm.trans he
  have hH := congrArg (projHValue P) hz
  have hM := congrArg (projMValue P) hz
  change ((𝔥).projectionOnto P.m P.isCompl) ((y : 𝔤) + (z : 𝔤)) = _ at hH
  change (P.m.projectionOnto 𝔥 P.isCompl.symm) ((y : 𝔤) + (z : 𝔤)) = _ at hM
  rw [map_add, Submodule.projectionOnto_apply_left, Submodule.projectionOnto_apply_right,
    add_zero] at hH
  rw [map_add, Submodule.projectionOnto_apply_right, Submodule.projectionOnto_apply_left,
    zero_add] at hM
  exact ⟨congrArg Subtype.val hH.symm, hM.symm⟩


private def connectionForm (α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m) :
    𝔤 →ₗ[ℝ] P.m →ₗ[ℝ] 𝔤 :=
  { toFun := fun x =>
      ((ad (projHValue P x : 𝔤)).comp P.m.subtype) +
        P.m.subtype.comp (α (projMValue P x))
    map_add' := by
      intro x y
      ext v
      change ad (projHValue P (x + y) : 𝔤) (v : 𝔤) +
          (α (projMValue P (x + y)) v : 𝔤) =
        (ad (projHValue P x : 𝔤) (v : 𝔤) + (α (projMValue P x) v : 𝔤)) +
        (ad (projHValue P y : 𝔤) (v : 𝔤) + (α (projMValue P y) v : 𝔤))
      simp only [map_add, Submodule.coe_add, LinearMap.add_apply]
      abel
    map_smul' := by
      intro a x
      ext v
      change ad (projHValue P (a • x) : 𝔤) (v : 𝔤) +
          (α (projMValue P (a • x)) v : 𝔤) =
        a • (ad (projHValue P x : 𝔤) (v : 𝔤) + (α (projMValue P x) v : 𝔤))
      simp only [map_smul, Submodule.coe_smul, LinearMap.smul_apply, smul_add] }

private theorem connectionForm_vertical (α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m)
    (x : 𝔥) (v : P.m) : connectionForm P α x v = ad x (v : 𝔤) := by
  change ad ((𝔥).projectionOnto P.m P.isCompl (x : 𝔤) : 𝔤) (v : 𝔤) +
    (α (P.m.projectionOnto 𝔥 P.isCompl.symm (x : 𝔤)) v : 𝔤) = _
  rw [Submodule.projectionOnto_apply_left, Submodule.projectionOnto_apply_right,
    map_zero, LinearMap.zero_apply, Submodule.coe_zero, add_zero]

private theorem connectionForm_equivariant
    {α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m} (hα : EquivariantValue P α)
    (h : H) (x : 𝔤) (v : P.m) :
    connectionForm P α (Ad (h : G) x) (adjointOnComplementValue P h v) =
      Ad (h : G) (connectionForm P α x v) := by
  obtain ⟨hh, hm⟩ := projection_transform P h x
  letI := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  change ad (projHValue P (Ad (h : G) x) : 𝔤) (Ad (h : G) (v : 𝔤)) +
    (α (projMValue P (Ad (h : G) x)) (adjointOnComplementValue P h v) : 𝔤) =
    Ad (h : G) (ad (projHValue P x : 𝔤) (v : 𝔤) + (α (projMValue P x) v : 𝔤))
  rw [hh, hm, hα, map_add]
  exact congrArg (fun z : 𝔤 => z + (show 𝔤 from Ad (h : G) (α (projMValue P x) v : 𝔤)))
    (adjoint_preservesBracket (E := E) (h : G) (projHValue P x : 𝔤) v).symm

private theorem maurer_curve_mul {g k : ℝ → G} {t : ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ) 𝓘G g t) (hk : MDifferentiableAt 𝓘(ℝ) 𝓘G k t) :
    let e := (tangentSpaceCastModel 𝓘(ℝ) t).symm 1
    θ (g t * k t) (fun _ => mfderiv 𝓘(ℝ) 𝓘G (fun r => g r * k r) t e) =
      Ad (k t)⁻¹ (θ (g t) (fun _ => mfderiv 𝓘(ℝ) 𝓘G g t e)) +
        θ (k t) (fun _ => mfderiv 𝓘(ℝ) 𝓘G k t e) := by
  dsimp only
  let e := (tangentSpaceCastModel 𝓘(ℝ) t).symm 1
  let m : G × G → G := fun z => z.1 * z.2
  have hm : MDifferentiableAt ((𝓘G).prod 𝓘G) 𝓘G m (g t, k t) :=
    (show ContMDiff ((𝓘G).prod 𝓘G) 𝓘G ∞ m from contMDiff_mul 𝓘G ∞).mdifferentiableAt (by simp)
  have hprod : mfderiv 𝓘(ℝ) 𝓘G (fun r => g r * k r) t e =
      mfderiv 𝓘G 𝓘G (· * k t) (g t) (mfderiv 𝓘(ℝ) 𝓘G g t e) +
        mfderiv 𝓘G 𝓘G (g t * ·) (k t) (mfderiv 𝓘(ℝ) 𝓘G k t e) := by
    have hpair : MDifferentiableAt 𝓘(ℝ) ((𝓘G).prod 𝓘G) (fun r => (g r, k r)) t :=
      hg.prodMk hk
    have hchain := mfderiv_comp_apply (I := 𝓘(ℝ)) (I' := (𝓘G).prod 𝓘G) (I'' := 𝓘G)
      t hm hpair e
    rw [hg.mfderiv_prod hk] at hchain
    exact hchain.trans (mfderiv_prod_eq_add_apply (I := 𝓘G) (I' := 𝓘G) (I'' := 𝓘G) hm)
  rw [hprod]
  change mfderiv 𝓘G 𝓘G ((g t * k t)⁻¹ * ·) (g t * k t) (_ + _) = _
  rw [map_add]
  exact congrArg₂ (· + ·)
    (maurerForm_rightEquivariant (E := E) (k t) (g t) (fun _ => mfderiv 𝓘(ℝ) 𝓘G g t e))
    (congrArg (fun 𝓕 => 𝓕 (k t) (fun _ => mfderiv 𝓘(ℝ) 𝓘G k t e))
      (maurerForm_leftInvariant (E := E) (g t)))


/-- Differentiate the adjoint action by first translating the curve to the identity. -/
private theorem deriv_adjoint_apply {k : ℝ → G} {t : ℝ}
    (hk : MDifferentiableAt 𝓘(ℝ) 𝓘G k t) (v : E) :
    HasDerivAt (fun r => Ad (k r) v)
      (Ad (k t) (ad (θ (k t) (fun _ =>
        mfderiv 𝓘(ℝ) 𝓘G k t ((tangentSpaceCastModel 𝓘(ℝ) t).symm 1))) v)) t := by
  letI := FiniteDimensional.complete ℝ E
  let A := adjoint (E := E) (G := G)
  let b : ℝ → G := fun r => (k t)⁻¹ * k r
  have hb : b t = 1 := inv_mul_cancel _
  have hL : MDifferentiableAt 𝓘G 𝓘G ((k t)⁻¹ * ·) (k t) := mdifferentiableAt_mul_left
  have hbDiff : MDifferentiableAt 𝓘(ℝ) 𝓘G b t := hL.comp t hk
  have haDiff : MDifferentiableAt 𝓘G 𝓘(ℝ, E →L[ℝ] E) (fun g : G => Ad g) (1 : G) :=
    contMDiff_adjointLinear.mdifferentiableAt (by simp)
  let u := (tangentSpaceCastModel 𝓘(ℝ) t).symm 1
  have hd := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ)) (I' := 𝓘G) (I'' := 𝓘(ℝ, E →L[ℝ] E))
    t haDiff hbDiff hb u
  have hθ : mfderiv 𝓘(ℝ) 𝓘G b t u =
      θ (k t) (fun _ => mfderiv 𝓘(ℝ) 𝓘G k t u) := by
    exact mfderiv_comp_apply t hL hk u
  have hbA : HasDerivAt (fun r => Ad (b r) v)
      (ad (θ (k t) (fun _ => mfderiv 𝓘(ℝ) 𝓘G k t u)) v) t := by
    have hdiff : DifferentiableAt ℝ (fun r => Ad (b r)) t :=
      (contMDiff_adjointLinear.mdifferentiableAt (by simp) |>.comp t hbDiff).differentiableAt
    have hEval := hdiff.hasDerivAt.clm_apply (hasDerivAt_const t v)
    change (show E →L[ℝ] E from
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, E →L[ℝ] E) (fun r => Ad (b r)) t) u) = _ at hd
    rw [mfderiv_eq_fderiv] at hd
    have hder : deriv (fun r => Ad (b r)) t =
        (show E →L[ℝ] E from mfderiv 𝓘G 𝓘(ℝ, E →L[ℝ] E) (fun g : G => Ad g) (1 : G)
          (θ (k t) (fun _ => mfderiv 𝓘(ℝ) 𝓘G k t u))) := by
      rw [← hθ]
      exact hd
    rw [hder, map_zero, add_zero] at hEval
    have hident := adjointLinear_differential (E := E)
      (θ (k t) (fun _ => mfderiv 𝓘(ℝ) 𝓘G k t u)) (show 𝔤 from v)
    exact hEval.congr_deriv hident
  have htrans := (Ad (k t)).hasFDerivAt.comp_hasDerivAt t hbA
  have heq : ((Ad (k t)) ∘ (fun r => Ad (b r) v)) = fun r => Ad (k r) v := by
    funext r
    change ((A (k t) : E →L[ℝ] E) * (A (b r) : E →L[ℝ] E)) v = _
    rw [← Units.val_mul, ← map_mul]
    rw [show k t * b r = k r from mul_inv_cancel_left _ _]
    rfl
  rwa [heq] at htrans


private theorem adjoint_cancel (g : G) (v : E) :
    Ad g (Ad g⁻¹ v) = v := by
  let A := adjoint (E := E) (G := G)
  change ((A g : E →L[ℝ] E) * (A g⁻¹ : E →L[ℝ] E)) v = v
  rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one]
  rfl

private theorem deriv_adjoint_inv_apply {k : ℝ → G} {v : ℝ → E} {t : ℝ}
    (hk : MDifferentiableAt 𝓘(ℝ) 𝓘G k t) (hv : DifferentiableAt ℝ v t) :
    HasDerivAt (fun r => Ad (k r)⁻¹ (v r))
      (Ad (k t)⁻¹ (deriv v t) -
        (show E from ad (θ (k t) (fun _ => mfderiv 𝓘(ℝ) 𝓘G k t
          ((tangentSpaceCastModel 𝓘(ℝ) t).symm 1))) (Ad (k t)⁻¹ (v t)))) t := by
  let w : ℝ → E := fun r => Ad (k r)⁻¹ (v r)
  let x : 𝔤 := θ (k t) (fun _ => mfderiv 𝓘(ℝ) 𝓘G k t
    ((tangentSpaceCastModel 𝓘(ℝ) t).symm 1))
  have hAdj : MDifferentiable 𝓘G 𝓘(ℝ, E →L[ℝ] E)
      (fun g : G => Ad g) :=
    contMDiff_adjointLinear.mdifferentiable (by simp)
  have hA : DifferentiableAt ℝ (fun r => Ad (k r)) t :=
    ((hAdj (k t)).comp t hk).differentiableAt
  have hB : DifferentiableAt ℝ (fun r => Ad (k r)⁻¹) t := by
    have hi : MDifferentiableAt 𝓘G 𝓘G Inv.inv (k t) :=
      (contMDiff_inv (I := 𝓘G) (n := ∞)).mdifferentiableAt (by simp)
    exact ((hAdj _).comp t (hi.comp t hk)).differentiableAt
  have hw : DifferentiableAt ℝ w t := hB.clm_apply hv
  have hA' := hA.hasDerivAt.clm_apply (hasDerivAt_const t (w t))
  simp only [map_zero, add_zero] at hA'
  have hAux : (deriv (fun r => Ad (k r)) t) (w t) = Ad (k t) (ad x (w t)) :=
    hA'.unique (deriv_adjoint_apply hk (w t))
  have hV := hA.hasDerivAt.clm_apply hw.hasDerivAt
  have heq : (fun r => Ad (k r) (w r)) = v := funext (fun r => adjoint_cancel (k r) (v r))
  rw [heq, hAux, ← map_add] at hV
  have he := congrArg (Ad (k t)⁻¹) (hV.unique hv.hasDerivAt)
  have he' : (show E from ad x (w t)) + deriv w t = Ad (k t)⁻¹ (deriv v t) := by
    have hcancel := adjoint_cancel (E := E) (k t)⁻¹ ((show E from ad x (w t)) + deriv w t)
    rw [inv_inv] at hcancel
    exact hcancel.symm.trans he
  convert hw.hasDerivAt using 1
  exact (eq_sub_of_add_eq (by simpa only [add_comm] using he')).symm


private theorem adjoint_one (v : E) : Ad (1 : G) v = v := by
  let A := adjoint (E := E) (G := G)
  change (A 1 : E →L[ℝ] E) v = v
  rw [map_one]
  rfl

/-- Differentiating a complement-valued curve in the ambient model stays in the
complement. The projection provides the continuous linear test for membership. -/
private theorem hasDerivAt_mem_complement {f : ℝ → E} {d : E} {t : ℝ}
    (hf : HasDerivAt f d t) (hm : ∀ r, (show 𝔤 from f r) ∈ P.m) :
    (show 𝔤 from d) ∈ P.m := by
  let e := tangentSpaceCastModel 𝓘G (1 : G)
  let L : E →L[ℝ] E := (e.toLinearMap.comp
    ((𝔥).subtype.comp ((projHValue P).comp e.symm.toLinearMap))).toContinuousLinearMap
  have heq : L ∘ f = fun _ => 0 := by
    funext r
    have hz := Submodule.projectionOnto_apply_of_mem_right P.isCompl (hm r)
    exact congrArg Subtype.val hz
  have hD := L.hasFDerivAt.comp_hasDerivAt t hf
  rw [heq] at hD
  have hd := hD.unique (hasDerivAt_const t (0 : E))
  exact (Submodule.projectionOnto_apply_eq_zero_iff P.isCompl).mp (Subtype.ext hd)

private theorem bracket_mem_complement (x : 𝔥) (v : P.m) :
    ad (x : 𝔤) (v : 𝔤) ∈ P.m := by
  let k : ℝ → G := gamma (E := E) (x : 𝔤)
  have hi := gamma_hasInitialVelocity (E := E) (x : 𝔤)
  have hk : ∀ r, k r ∈ H := by
    intro r
    have hx : (x : 𝔤) ∈ (𝔥 : Set 𝔤) := x.property
    rw [subgroupLieSubmodule_eq_directions (E := E) H P.isClosed] at hx
    change ∀ r : ℝ, Specs.GeoEleven.Exponential.expValue (r • (x : 𝔤)) ∈ H at hx
    change gamma (E := E) (x : 𝔤) r ∈ H
    rw [gamma_eq_exp_smul]
    exact hx r
  have hd := deriv_adjoint_apply (v := (v : 𝔤)) (hi.1.mdifferentiableAt (x := (0 : ℝ)) (by simp))
  have ht : (show 𝔤 from θ (k 0)
      (fun _ => mfderiv 𝓘(ℝ) 𝓘G k 0 ((tangentSpaceCastModel 𝓘(ℝ) (0 : ℝ)).symm 1))) = x := by
    have hk' := hi.2.2.2
    change mfderiv 𝓘(ℝ) 𝓘G k 0 ((tangentSpaceCastModel 𝓘(ℝ) (0 : ℝ)).symm 1) = _ at hk'
    rw [hk']
    have hk0 : k 0 = 1 := hi.2.1
    rw [hk0]
    change mfderiv 𝓘G 𝓘G (((1 : G)⁻¹) * ·) 1 (x : 𝔤) = _
    rw [inv_one, show ((1 : G) * ·) = id from funext one_mul, mfderiv_id]
    rfl
  have hd' : HasDerivAt (fun r => Ad (k r) v.val)
      (Ad (k 0) (ad (θ (k 0)
        (fun _ => mfderiv 𝓘(ℝ) 𝓘G k 0 ((tangentSpaceCastModel 𝓘(ℝ) (0 : ℝ)).symm 1))) v.val)) 0 := hd
  have hbr : ad (θ (k 0)
      (fun _ => mfderiv 𝓘(ℝ) 𝓘G k 0 ((tangentSpaceCastModel 𝓘(ℝ) (0 : ℝ)).symm 1))) v.val =
      ad (x : 𝔤) v.val := congrArg (fun y : 𝔤 => ad y v.val) ht
  have hD : HasDerivAt (fun r => Ad (k r) v.val) (show E from ad (x : 𝔤) v.val) 0 := by
    refine hd'.congr_deriv ?_
    have he : Ad (k 0) (ad (x : 𝔤) v.val) = (show E from ad (x : 𝔤) v.val) := by
      rw [show k 0 = 1 from hi.2.1]
      exact adjoint_one _
    exact (congrArg (Ad (k 0)) hbr).trans he
  exact hasDerivAt_mem_complement P hD (fun r => P.adjoint_mem ⟨k r, hk r⟩ v v.property)

/-- The bracket correction and the Nomizu term both take values in the
reductive complement. -/
theorem correction_mem (α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m)
    (g : G) (u : TangentSpace 𝓘G g) (v : P.m) :
    correctionValue P α g u v ∈ P.m :=
  P.m.add_mem (bracket_mem_complement P (projHValue P (θ g (fun _ => u))) v)
    (α (projMValue P (θ g (fun _ => u))) v).property

/-- The moving-frame derivative is a vector of the same frame coefficient space. -/
theorem curveValue_mem (α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m) (g : ℝ → G) (v : ℝ → P.m) (t : ℝ)
    (hv : DifferentiableAt ℝ (fun r => (show E from (v r).val)) t) :
    curveValue P α g v t ∈ P.m :=
  P.m.add_mem (hasDerivAt_mem_complement P hv.hasDerivAt (fun r => (v r).property))
    (correction_mem P α (g t) (mfderiv 𝓘(ℝ) 𝓘G g t ((tangentSpaceCastModel 𝓘(ℝ) t).symm 1)) (v t))


section Frame

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [ChartedSpace B (G ⧸ H)] [IsManifold 𝓘(ℝ, B) ∞ (G ⧸ H)]

local notation "𝓘Q" => 𝓘(ℝ, B)
local notation "𝓕" => frameValue (E := E) (H := H) (B := B)

private theorem frame_origin :
    𝓕 (1 : G) = mfderiv 𝓘G 𝓘Q 𝓹 (1 : G) := by
  have h : Specs.GeoEleven.LieGroups.leftTranslationValue (1 : G) = id := funext one_mul
  unfold frameValue
  rw [h, mfderiv_id]
  rfl

private theorem frame_action
    (h𝓹 : ContMDiff 𝓘G 𝓘Q ∞ 𝓹)
    (hs : Specs.GeoEleven.SmoothActions.SmoothLeftActionValue (E := E) (G := G) (M := G ⧸ H) 𝓘Q)
    (a g : G) (v : 𝔤) :
    𝓕 (a * g) v = mfderiv 𝓘Q 𝓘Q (fun q : G ⧸ H => a • q) (𝓹 g) (𝓕 g v) := by
  let L (k : G) := Specs.GeoEleven.LieGroups.leftTranslationValue k
  let A : G ⧸ H → G ⧸ H := fun q => a • q
  have hL (k : G) : ContMDiff 𝓘G 𝓘G ∞ (L k) := contMDiff_mul_left
  have hA : ContMDiff 𝓘Q 𝓘Q ∞ A :=
    hs.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)
  have heq : 𝓹 ∘ L (a * g) = A ∘ (𝓹 ∘ L g) := by
    funext x
    change 𝓹 ((a * g) * x) = 𝓹 (a * (g * x))
    rw [mul_assoc]
  change mfderiv 𝓘G 𝓘Q 𝓹 (a * g) (mfderiv 𝓘G 𝓘G (L (a * g)) 1 v) =
    mfderiv 𝓘Q 𝓘Q A (𝓹 g) (mfderiv 𝓘G 𝓘Q 𝓹 g (mfderiv 𝓘G 𝓘G (L g) 1 v))
  rw [← mfderiv_comp_apply_of_eq (I := 𝓘G) (I' := 𝓘G) (I'' := 𝓘Q)
    (1 : G) (h𝓹.mdifferentiableAt (by simp)) ((hL (a * g)).mdifferentiableAt (by simp))
    (mul_one (a * g)) v, heq,
    mfderiv_comp_apply_of_eq (I := 𝓘G) (I' := 𝓘Q) (I'' := 𝓘Q)
      (1 : G) (hA.mdifferentiableAt (by simp))
      ((h𝓹.comp (hL g)).mdifferentiableAt (by simp))
      (congrArg 𝓹 (mul_one g)) v,
    mfderiv_comp_apply_of_eq (I := 𝓘G) (I' := 𝓘G) (I'' := 𝓘Q)
      (1 : G) (h𝓹.mdifferentiableAt (by simp)) ((hL g).mdifferentiableAt (by simp))
      (mul_one g) v]

private theorem frame_bijective
    (h𝓹 : ContMDiff 𝓘G 𝓘Q ∞ 𝓹)
    (hs : Specs.GeoEleven.SmoothActions.SmoothLeftActionValue (E := E) (G := G) (M := G ⧸ H) 𝓘Q)
    (hd : Surjective (mfderiv 𝓘G 𝓘Q 𝓹 (1 : G)).toLinearMap)
    (hk : (mfderiv 𝓘G 𝓘Q 𝓹 (1 : G)).toLinearMap.ker = 𝔥)
    (g : G) : Bijective ((𝓕 g).toLinearMap.comp P.m.subtype) := by
  let D := (mfderiv 𝓘G 𝓘Q 𝓹 (1 : G)).toLinearMap
  have hDF (v : P.m) : 𝓕 g v =
      mfderiv 𝓘Q 𝓘Q (leftActionValue hs g) (𝓹 (1 : G)) (D v) := by
    change 𝓕 g v = mfderiv 𝓘Q 𝓘Q (fun q : G ⧸ H => g • q) (𝓹 (1 : G)) (D v)
    have h := frame_action h𝓹 hs g 1 (v : 𝔤)
    rw [frame_origin] at h
    exact (congrArg (fun k : G => (show B from 𝓕 k (v : 𝔤))) (mul_one g)).symm.trans h
  have hDiff : Bijective (mfderiv 𝓘Q 𝓘Q (leftActionValue hs g) (𝓹 (1 : G))) :=
    by
      letI := FiniteDimensional.complete ℝ B
      exact ((leftActionValue hs g).mfderivToContinuousLinearEquiv (by simp) _).bijective
  have hD : Bijective (D.comp P.m.subtype) := by
    constructor
    · intro x y hxy
      have hsub : ((x - y : P.m) : 𝔤) ∈ 𝔥 := by
        rw [← hk]
        change D ((x : 𝔤) - (y : 𝔤)) = 0
        rw [map_sub, show D x = D y from hxy, sub_self]
      have hz : ((x - y : P.m) : 𝔤) ∈ (𝔥 ⊓ P.m : Submodule ℝ 𝔤) :=
        ⟨hsub, (x - y).property⟩
      rw [P.isCompl.inf_eq_bot, Submodule.mem_bot] at hz
      exact sub_eq_zero.mp (Subtype.ext hz)
    · intro w
      obtain ⟨v, hv⟩ := hd w
      have hker : D (projHValue P v : 𝔤) = 0 := by
        change (projHValue P v : 𝔤) ∈ D.ker
        rw [hk]
        exact (projHValue P v).property
      have h := congrArg D (split P v)
      rw [map_add, hker, zero_add, hv] at h
      exact ⟨projMValue P v, h⟩
  have hcomp : (⇑((𝓕 g).toLinearMap.comp P.m.subtype) : P.m → TangentSpace 𝓘Q (𝓹 g)) =
      fun (v : P.m) => mfderiv 𝓘Q 𝓘Q (leftActionValue hs g) (𝓹 (1 : G)) (D (v : 𝔤)) := funext hDF
  rw [hcomp]
  exact hDiff.comp hD

private theorem frame_change (h𝓹 : ContMDiff 𝓘G 𝓘Q ∞ 𝓹) (g : G) (h : H) (v : 𝔤) :
    HEq (𝓕 (g * h.val) (Ad (h⁻¹ : H).val v)) (𝓕 g v) := by
  let L (k : G) := Specs.GeoEleven.LieGroups.leftTranslationValue k
  let C := Specs.GeoEleven.LieGroups.conjugationValue (h⁻¹ : H).val
  have hL (k : G) : ContMDiff 𝓘G 𝓘G ∞ (L k) := contMDiff_mul_left
  have hC : ContMDiff 𝓘G 𝓘G ∞ C := by
    change ContMDiff 𝓘G 𝓘G ∞ (fun x : G => h.val⁻¹ * x * (h.val⁻¹)⁻¹)
    exact contMDiff_mul_right.comp contMDiff_mul_left
  have hC1 : C 1 = 1 := by simp [C, Specs.GeoEleven.LieGroups.conjugationValue]
  have hc : 𝓹 ∘ (L (g * h.val) ∘ C) = 𝓹 ∘ L g := by
    funext x
    change 𝓹 ((g * h.val) * (h.val⁻¹ * x * (h.val⁻¹)⁻¹)) = 𝓹 (g * x)
    rw [inv_inv, mul_assoc g, ← mul_assoc h.val, ← mul_assoc h.val, mul_inv_cancel,
      one_mul, ← mul_assoc, QuotientGroup.mk_mul_of_mem _ h.property]
  apply heq_of_eq
  change mfderiv 𝓘G 𝓘Q 𝓹 (g * h.val)
      (mfderiv 𝓘G 𝓘G (L (g * h.val)) 1 (mfderiv 𝓘G 𝓘G C 1 v)) =
    mfderiv 𝓘G 𝓘Q 𝓹 g (mfderiv 𝓘G 𝓘G (L g) 1 v)
  rw [← mfderiv_comp_apply_of_eq (I := 𝓘G) (I' := 𝓘G) (I'' := 𝓘G)
    (1 : G) ((hL (g * h.val)).mdifferentiableAt (by simp)) (hC.mdifferentiableAt (by simp))
    hC1 v,
    ← mfderiv_comp_apply_of_eq (I := 𝓘G) (I' := 𝓘G) (I'' := 𝓘Q)
      (1 : G) (h𝓹.mdifferentiableAt (by simp))
      (((hL (g * h.val)).comp hC).mdifferentiableAt (by simp))
      (show L (g * h.val) (C 1) = g * h.val by rw [hC1]; exact mul_one _) v,
    hc, mfderiv_comp_apply_of_eq (I := 𝓘G) (I' := 𝓘G) (I'' := 𝓘Q)
      (1 : G) (h𝓹.mdifferentiableAt (by simp)) ((hL g).mdifferentiableAt (by simp))
      (mul_one g) v]

private theorem maurer_subgroup {k : ℝ → G} {t : ℝ}
    (hk : MDifferentiableAt 𝓘(ℝ) 𝓘G k t) (hkH : ∀ r, k r ∈ H)
    (h𝓹 : ContMDiff 𝓘G 𝓘Q ∞ 𝓹)
    (hker : (mfderiv 𝓘G 𝓘Q 𝓹 (1 : G)).toLinearMap.ker = 𝔥) :
    (show 𝔤 from θ (k t) (fun _ => mfderiv 𝓘(ℝ) 𝓘G k t
      ((tangentSpaceCastModel 𝓘(ℝ) t).symm 1))) ∈ 𝔥 := by
  let c : ℝ → G := fun r => (k t)⁻¹ * k r
  let u := (tangentSpaceCastModel 𝓘(ℝ) t).symm 1
  have hct : c t = 1 := inv_mul_cancel _
  have hL : MDifferentiableAt 𝓘G 𝓘G ((k t)⁻¹ * ·) (k t) := mdifferentiableAt_mul_left
  have hc : MDifferentiableAt 𝓘(ℝ) 𝓘G c t := hL.comp t hk
  have hcc : 𝓹 ∘ c = fun _ => 𝓹 (1 : G) := by
    funext r
    change 𝓹 ((k t)⁻¹ * k r) = 𝓹 1
    simpa only [one_mul] using
      (QuotientGroup.mk_mul_of_mem (1 : G) (H.mul_mem (H.inv_mem (hkH t)) (hkH r)))
  have h := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ)) (I' := 𝓘G) (I'' := 𝓘Q)
    t (h𝓹.mdifferentiableAt (by simp)) hc hct u
  rw [hcc, mfderiv_const, zero_apply] at h
  have hθ : mfderiv 𝓘(ℝ) 𝓘G c t u =
      θ (k t) (fun _ => mfderiv 𝓘(ℝ) 𝓘G k t u) := mfderiv_comp_apply t hL hk u
  rw [hθ] at h
  rw [← hker]
  exact h.symm

private theorem curve_change {α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m} (hα : EquivariantValue P α)
    (h𝓹 : ContMDiff 𝓘G 𝓘Q ∞ 𝓹)
    (hker : (mfderiv 𝓘G 𝓘Q 𝓹 (1 : G)).toLinearMap.ker = 𝔥)
    {g : ℝ → G} {h : ℝ → H} {v : ℝ → P.m} {t : ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ) 𝓘G g t)
    (hh : MDifferentiableAt 𝓘(ℝ) 𝓘G (fun r => (h r : G)) t)
    (hv : DifferentiableAt ℝ (fun r => (show E from (v r).val)) t) :
    let g' : ℝ → G := fun r => g r * (h r : G)
    let v' : ℝ → P.m := fun r => adjointOnComplementValue P (h r)⁻¹ (v r)
    curveValue P α g' v' t = Ad (↑(h t)⁻¹ : G) (curveValue P α g v t) := by
  dsimp only
  let k : ℝ → G := fun r => (h r : G)
  let u := (tangentSpaceCastModel 𝓘(ℝ) t).symm 1
  let x : 𝔤 := θ (g t) (fun _ => mfderiv 𝓘(ℝ) 𝓘G g t u)
  let y : 𝔤 := θ (k t) (fun _ => mfderiv 𝓘(ℝ) 𝓘G k t u)
  let v' : ℝ → P.m := fun r => adjointOnComplementValue P (h r)⁻¹ (v r)
  have hm := maurer_curve_mul hg hh
  have hy : y ∈ 𝔥 := maurer_subgroup hh (fun r => (h r).property) h𝓹 hker
  let V : ℝ → E := fun r => (v r).val
  let W : ℝ → E := fun r => (v' r).val
  let Bv : E := ad y (v' t).val
  let A' := Ad (k t)⁻¹
  let C : E := connectionForm P α x (v t)
  have hV : deriv W t = A' (deriv V t) - Bv :=
    (deriv_adjoint_inv_apply (k := k) hh hv).deriv
  have hC : (show E from connectionForm P α
      (θ (g t * k t) (fun _ => mfderiv 𝓘(ℝ) 𝓘G (fun r => g r * k r) t u)) (v' t)) =
      A' C + Bv := by
    change connectionForm P α _ (v' t) =
      (show 𝔤 from A' C) + (show 𝔤 from Bv)
    rw [hm]
    have hAdd := (connectionForm P α).map_add (Ad (k t)⁻¹ x) y
    rw [hAdd, LinearMap.add_apply]
    exact congrArg₂ (fun a b : 𝔤 => a + b)
      (connectionForm_equivariant P hα (h t)⁻¹ x (v t))
      (connectionForm_vertical P α (⟨y, hy⟩ : 𝔥) (v' t))
  change deriv W t + (show E from connectionForm P α
    (θ (g t * k t) (fun _ => mfderiv 𝓘(ℝ) 𝓘G (fun r => g r * k r) t u)) (v' t)) =
    A' (deriv V t + C)
  rw [hC, hV, map_add]
  abel

/-- The frame and its covariant derivative give the same tangent vectors
after a differentiable change of subgroup-valued lift. -/
theorem curve_lift_independent
    {α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m} (hα : EquivariantValue P α)
    (hproj : ContMDiff 𝓘G 𝓘Q ∞ 𝓹)
    (hker : (mfderiv 𝓘G 𝓘Q 𝓹 (1 : G)).toLinearMap.ker = 𝔥)
    {g : ℝ → G} {h : ℝ → H} {v : ℝ → P.m} {t : ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ) 𝓘G g t)
    (hh : MDifferentiableAt 𝓘(ℝ) 𝓘G (fun r => (h r : G)) t)
    (hv : DifferentiableAt ℝ (fun r => (show E from (v r).val)) t) :
    let g' : ℝ → G := fun r => g r * (h r : G)
    let v' : ℝ → P.m := fun r => adjointOnComplementValue P (h r)⁻¹ (v r)
    (∀ r, HEq (𝓕 (g' r) (v' r)) (𝓕 (g r) (v r))) ∧
    curveValue P α g' v' t = Ad ((h t)⁻¹ : H).val (curveValue P α g v t) ∧
    HEq (𝓕 (g' t) (curveValue P α g' v' t)) (𝓕 (g t) (curveValue P α g v t)) := by
  have hc := curve_change P hα hproj hker hg hh hv
  refine ⟨fun r => frame_change hproj (g r) (h r) (v r : 𝔤), hc, ?_⟩
  dsimp only
  rw [hc]
  exact frame_change hproj (g t) (h t) (curveValue P α g v t)


section SmoothFrame

variable [T2Space (G ⧸ H)] [SecondCountableTopology (G ⧸ H)]

open Bundle
open Specs.GeoEleven.AffineDefs

local notation "𝓣" => TangentBundle 𝓘Q (G ⧸ H)
local notation "Field" => SmoothVectorFieldValue (M := G ⧸ H) 𝓘Q

variable (hb : ∀ g : G, Bijective (fun v : P.m => frameValue (E := E) (H := H) (B := B) g v))

private theorem frame_coordinates (g : G) (w : TangentSpace 𝓘Q (𝓹 g)) :
    𝓕 g (coordinatesValue (B := B) P g (hb g) w) = w :=
  (LinearEquiv.ofBijective ((𝓕 g).toLinearMap.comp P.m.subtype) (hb g)).apply_symm_apply w

private theorem smooth_framed
    (hproj : ContMDiff 𝓘G 𝓘Q ∞ 𝓹)
    (hact : Specs.GeoEleven.SmoothActions.SmoothLeftActionValue
      (E := E) (G := G) (M := G ⧸ H) 𝓘Q)
    {N A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [TopologicalSpace N] [ChartedSpace A N]
    (k : N → G) (v : N → E)
    (hk : ContMDiff 𝓘(ℝ, A) 𝓘G ∞ k) (hv : ContMDiff 𝓘(ℝ, A) 𝓘G ∞ v) :
    ContMDiff 𝓘(ℝ, A) (𝓘Q).tangent ∞
      (fun x => (⟨𝓹 (k x), 𝓕 (k x) (v x)⟩ : 𝓣)) := by
  let o : G ⧸ H := 𝓹 (1 : G)
  let e : E →L[ℝ] B := (tangentSpaceCastModel 𝓘Q o).toContinuousLinearMap.comp
    ((𝓕 (1 : G)).comp (tangentSpaceCastModel 𝓘G (1 : G)).symm.toContinuousLinearMap)
  let tr := trivializationAt B (TangentSpace 𝓘Q) o
  have ho : o ∈ tr.baseSet := FiberBundle.mem_baseSet_trivializationAt B (TangentSpace 𝓘Q) o
  have hv' : ContMDiff 𝓘(ℝ, A) ((𝓘Q).prod 𝓘(ℝ, B)) ∞ (fun x => (o, e (v x))) :=
    contMDiff_const.prodMk (e.contDiff.contMDiff.comp hv)
  have ht : ContMDiff 𝓘(ℝ, A) (𝓘Q).tangent ∞ (fun x => tr.toOpenPartialHomeomorph.symm (o, e (v x))) :=
    tr.contMDiffOn_symm.comp_contMDiff hv' (fun x => by
      change (o, e (v x)) ∈ tr.target
      rw [tr.target_eq]
      exact ⟨ho, Set.mem_univ _⟩)
  have htr (x : N) : tr.toOpenPartialHomeomorph.symm (o, e (v x)) = (⟨o, 𝓕 (1 : G) (v x)⟩ : 𝓣) := by
    have heval : tr (⟨o, 𝓕 (1 : G) (v x)⟩ : 𝓣) = (o, e (v x)) := by
      refine Prod.ext ?_ ?_
      · rfl
      · change tangentCoordChange 𝓘Q o o o _ = _
        exact tangentCoordChange_self (mem_extChartAt_source (I := 𝓘Q) o)
    rw [← heval]
    exact tr.toOpenPartialHomeomorph.left_inv (by rw [tr.source_eq]; exact ho)
  let t : N → 𝓣 := fun x => ⟨o, 𝓕 (1 : G) (v x)⟩
  have hT : ContMDiff 𝓘(ℝ, A) (𝓘Q).tangent ∞ t := ht.congr fun x => (htr x).symm
  have hsm : ContMDiff ((𝓘G).prod 𝓘Q) 𝓘Q ∞ (fun p : G × (G ⧸ H) => p.1 • p.2) :=
    hact.contMDiff_smul
  have hh := (GeoEleven.contMDiff_tangentMapFamily hsm).comp (hk.prodMk hT)
  exact hh.congr fun x => by
    refine Bundle.TotalSpace.ext (show 𝓹 (k x) = k x • o from ?_) ?_
    · change 𝓹 (k x) = 𝓹 (k x * 1)
      rw [mul_one]
    · have h := frame_action (B := B) (H := H) hproj hact (k x) 1 (v x)
      have hh := congrArg (fun y : G => (show B from 𝓕 y (v x))) (mul_one (k x))
      exact heq_of_eq (hh.symm.trans h)

private theorem smooth_coordinates
    (hproj : ContMDiff 𝓘G 𝓘Q ∞ 𝓹)
    (hact : Specs.GeoEleven.SmoothActions.SmoothLeftActionValue
      (E := E) (G := G) (M := G ⧸ H) 𝓘Q)
    (Y : Field) :
    ContMDiff 𝓘G 𝓘G ∞ (fun g => (show E from (coordinatesValue (B := B) P g (hb g) (Y (𝓹 g))).val)) := by
  let o : G ⧸ H := 𝓹 (1 : G)
  let invFrame : TangentSpace 𝓘Q o ≃ₗ[ℝ] P.m :=
    (LinearEquiv.ofBijective ((𝓕 (1 : G)).toLinearMap.comp P.m.subtype) (hb (1 : G))).symm
  let c : B →L[ℝ] E := (((tangentSpaceCastModel 𝓘G (1 : G)).toLinearMap.comp
    (P.m.subtype.comp invFrame.toLinearMap)).comp
    (tangentSpaceCastModel 𝓘Q o).symm.toLinearMap).toContinuousLinearMap
  let t : G → 𝓣 := fun g =>
    ⟨g⁻¹ • 𝓹 g, mfderiv 𝓘Q 𝓘Q (fun q : G ⧸ H => g⁻¹ • q) (𝓹 g) (Y (𝓹 g))⟩
  have hsm : ContMDiff ((𝓘G).prod 𝓘Q) 𝓘Q ∞ (fun p : G × (G ⧸ H) => p.1 • p.2) :=
    hact.contMDiff_smul
  have ht : ContMDiff 𝓘G (𝓘Q).tangent ∞ t :=
    (GeoEleven.contMDiff_tangentMapFamily hsm).comp
      ((contMDiff_inv (I := 𝓘G) (n := ∞)).prodMk (Y.contMDiff.comp hproj))
  have htbase (g : G) : (t g).1 = o := by
    change 𝓹 (g⁻¹ * g) = 𝓹 1
    rw [inv_mul_cancel]
  let tr := trivializationAt B (TangentSpace 𝓘Q) o
  have ho : o ∈ tr.baseSet := FiberBundle.mem_baseSet_trivializationAt B (TangentSpace 𝓘Q) o
  have htr : ContMDiff 𝓘G ((𝓘Q).prod 𝓘(ℝ, B)) ∞ (fun g => tr (t g)) :=
    tr.contMDiffOn.comp_contMDiff ht fun g => by
      rw [tr.source_eq]
      change (t g).proj ∈ tr.baseSet
      rw [htbase g]
      exact ho
  apply (c.contDiff.contMDiff.comp (contMDiff_snd.comp htr)).congr
  intro g
  have htrval : (tr (t g)).2 = (show B from (t g).2) := by
    change tangentCoordChange 𝓘Q (t g).1 o (t g).1 _ = _
    rw [htbase g]
    exact tangentCoordChange_self (mem_extChartAt_source (I := 𝓘Q) o)
  change (show E from (coordinatesValue (B := B) P g (hb g) (Y (𝓹 g))).val) = c (tr (t g)).2
  rw [htrval]
  let w := coordinatesValue (B := B) P g (hb g) (Y (𝓹 g))
  have h := frame_action (B := B) (H := H) hproj hact g⁻¹ g (w : 𝔤)
  have hf := frame_coordinates P hb g (Y (𝓹 g))
  change 𝓕 (g⁻¹ * g) (w : 𝔤) = _ at h
  rw [hf] at h
  have h' : (show B from 𝓕 (1 : G) (w : 𝔤)) = (show B from (t g).2) :=
    (congrArg (fun k : G => (show B from 𝓕 k (w : 𝔤))) (inv_mul_cancel g)).symm.trans h
  rw [← h']
  change w.val = (invFrame (𝓕 (1 : G) (w : 𝔤))).val
  exact congrArg Subtype.val ((LinearEquiv.ofBijective ((𝓕 (1 : G)).toLinearMap.comp P.m.subtype) (hb (1 : G))).symm_apply_apply w).symm


private def fieldCoordinates (Y : Field) (g : G) : P.m :=
  coordinatesValue (B := B) P g (hb g) (Y (𝓹 g))

private def liftedDerivative (α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m)
    (Y : Field) (g : G) (u : TangentSpace 𝓘G g) : 𝔤 :=
  (show E from mfderiv 𝓘G 𝓘G (fun k => (show E from (fieldCoordinates P hb Y k).val)) g u) +
    (show E from connectionForm P α (θ g (fun _ => u)) (fieldCoordinates P hb Y g))

private theorem coordinates_right (hproj : ContMDiff 𝓘G 𝓘Q ∞ 𝓹) (Y : Field) (g : G) (h : H) :
    fieldCoordinates P hb Y (g * h.val) =
      adjointOnComplementValue P h⁻¹ (fieldCoordinates P hb Y g) := by
  let v := fieldCoordinates P hb Y g
  apply (hb (g * h.val)).injective
  change 𝓕 (g * h.val) (fieldCoordinates P hb Y (g * h.val)) =
    𝓕 (g * h.val) (adjointOnComplementValue P h⁻¹ (fieldCoordinates P hb Y g))
  have hl : 𝓕 (g * h.val) (fieldCoordinates P hb Y (g * h.val)) = Y (𝓹 (g * h.val)) :=
    frame_coordinates P hb _ _
  rw [hl]
  have hp : 𝓹 (g * h.val) = 𝓹 g := QuotientGroup.mk_mul_of_mem g h.property
  have heq := frame_change (B := B) hproj g h (v : 𝔤)
  have hf : 𝓕 g (v : 𝔤) = Y (𝓹 g) := frame_coordinates P hb _ _
  rw [hf] at heq
  change (show B from Y (𝓹 (g * h.val))) =
    (show B from 𝓕 (g * h.val) (adjointOnComplementValue P h⁻¹ v))
  have he : (show B from Y (𝓹 (g * h.val))) = (show B from Y (𝓹 g)) :=
    congrArg (fun q : G ⧸ H => (show B from Y q)) hp
  exact he.trans (eq_of_heq heq).symm

private theorem liftedDerivative_right
    (hproj : ContMDiff 𝓘G 𝓘Q ∞ 𝓹)
    (hact : Specs.GeoEleven.SmoothActions.SmoothLeftActionValue
      (E := E) (G := G) (M := G ⧸ H) 𝓘Q)
    {α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m} (hα : EquivariantValue P α)
    (Y : Field) (g : G) (h : H) (u : TangentSpace 𝓘G g) :
    liftedDerivative P hb α Y (g * h.val) (mfderiv 𝓘G 𝓘G (· * h.val) g u) =
      Ad (h⁻¹ : H).val (liftedDerivative P hb α Y g u) := by
  let W : G → E := fun k => (fieldCoordinates P hb Y k).val
  let D : E →L[ℝ] E := Ad (h⁻¹ : H).val
  have hW : ContMDiff 𝓘G 𝓘G ∞ W := smooth_coordinates P hb hproj hact Y
  have heq : W ∘ (· * h.val) = D ∘ W := by
    funext x
    exact congrArg Subtype.val (coordinates_right (B := B) P hb hproj Y x h)
  have hR : MDifferentiableAt 𝓘G 𝓘G (· * h.val) g := mdifferentiableAt_mul_right
  have hd := mfderiv_comp_apply (I := 𝓘G) (I' := 𝓘G) (I'' := 𝓘G) g
    (hW.mdifferentiableAt (by simp)) hR u
  rw [heq, mfderiv_comp_apply (I := 𝓘G) (I' := 𝓘G) (I'' := 𝓘G) g
    D.hasFDerivAt.hasMFDerivAt.mdifferentiableAt (hW.mdifferentiableAt (by simp)),
    D.hasFDerivAt.hasMFDerivAt.mfderiv] at hd
  have hd' : (show E from mfderiv 𝓘G 𝓘G W (g * h.val)
      (mfderiv 𝓘G 𝓘G (· * h.val) g u)) = D (mfderiv 𝓘G 𝓘G W g u) := hd.symm
  have ht := maurerForm_rightEquivariant (E := E) h.val g (fun _ => u)
  change θ (g * h.val) (fun _ => mfderiv 𝓘G 𝓘G (· * h.val) g u) =
    D (θ g (fun _ => u)) at ht
  change (show E from mfderiv 𝓘G 𝓘G W (g * h.val) (mfderiv 𝓘G 𝓘G (· * h.val) g u)) +
      (show E from connectionForm P α
        (θ (g * h.val) (fun _ => mfderiv 𝓘G 𝓘G (· * h.val) g u))
        (fieldCoordinates P hb Y (g * h.val))) =
    D ((show E from mfderiv 𝓘G 𝓘G W g u) +
      (show E from connectionForm P α (θ g (fun _ => u)) (fieldCoordinates P hb Y g)))
  rw [hd', ht, coordinates_right (B := B) P hb hproj Y g h, D.map_add]
  exact congrArg (fun z : E => D (mfderiv 𝓘G 𝓘G W g u) + z)
    (connectionForm_equivariant P hα h⁻¹ (θ g (fun _ => u)) (fieldCoordinates P hb Y g))



private theorem liftedDerivative_vertical
    (hproj : ContMDiff 𝓘G 𝓘Q ∞ 𝓹)
    (hact : Specs.GeoEleven.SmoothActions.SmoothLeftActionValue
      (E := E) (G := G) (M := G ⧸ H) 𝓘Q) {α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m} (Y : Field) (g : G)
    (x : 𝔥) :
    liftedDerivative P hb α Y g
      (mfderiv 𝓘G 𝓘G (Specs.GeoEleven.LieGroups.leftTranslationValue g) (1 : G) (x : 𝔤)) = 0 := by
  let k : ℝ → G := gamma (E := E) (x : 𝔤)
  let L := Specs.GeoEleven.LieGroups.leftTranslationValue g
  let W : G → E := fun a => (fieldCoordinates P hb Y a).val
  let e := (tangentSpaceCastModel 𝓘(ℝ) (0 : ℝ)).symm 1
  have hinit := gamma_hasInitialVelocity (E := E) (x : 𝔤)
  have hk0 : k 0 = 1 := hinit.2.1
  have hkDiff : MDifferentiableAt 𝓘(ℝ) 𝓘G k 0 := hinit.1.mdifferentiableAt (by simp)
  have hkDeriv : mfderiv 𝓘(ℝ) 𝓘G k 0 e = (x : 𝔤) := hinit.2.2.2
  have hkH (r : ℝ) : k r ∈ H := by
    have hx := x.property
    change (x : 𝔤) ∈ (𝔥 : Set 𝔤) at hx
    rw [subgroupLieSubmodule_eq_directions (E := E) H P.isClosed] at hx
    change ∀ t : ℝ, Specs.GeoEleven.Exponential.expValue (t • (x : 𝔤)) ∈ H at hx
    change gamma (E := E) (x : 𝔤) r ∈ H
    rw [gamma_eq_exp_smul]
    exact hx r
  let h (r : ℝ) : H := ⟨k r, hkH r⟩
  have heq : (W ∘ (L ∘ k)) = fun r => Ad (k r)⁻¹ (W g) := by
    funext r
    exact congrArg Subtype.val (coordinates_right (B := B) P hb hproj Y g (h r))
  have hDer := deriv_adjoint_inv_apply (k := k) (v := fun _ => W g) hkDiff
    (differentiableAt_const (W g))
  rw [← heq] at hDer
  have hh : (show 𝔤 from θ (k 0) (fun _ => mfderiv 𝓘(ℝ) 𝓘G k 0 e)) = x.val := by
    rw [hkDeriv, hk0]
    change mfderiv 𝓘G 𝓘G (((1 : G)⁻¹) * ·) (1 : G) (x : 𝔤) = _
    rw [inv_one, show ((1 : G) * ·) = id from funext one_mul, mfderiv_id]
    rfl
  have hV : deriv (W ∘ (L ∘ k)) 0 = -(show E from ad (x : 𝔤) (W g)) := by
    have hz := hDer.deriv
    rw [deriv_const, map_zero, zero_sub] at hz
    refine hz.trans ?_
    apply congrArg (fun a : 𝔤 => -(show E from a))
    have hW0 : Ad (k 0)⁻¹ (W g) = W g := by rw [hk0, inv_one, adjoint_one]
    exact congrArg₂ (fun a b : 𝔤 => ad a b) hh hW0
  have hL : ContMDiff 𝓘G 𝓘G ∞ L := contMDiff_mul_left
  have hLk : L (k 0) = g := by rw [hk0]; exact mul_one g
  have hW : ContMDiff 𝓘G 𝓘G ∞ W := smooth_coordinates P hb hproj hact Y
  have h1 := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ)) (I' := 𝓘G) (I'' := 𝓘G) (0 : ℝ)
    (hW.mdifferentiableAt (by simp)) ((hL.mdifferentiableAt (by simp)).comp 0 hkDiff) hLk e
  have h2 := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ)) (I' := 𝓘G) (I'' := 𝓘G) (0 : ℝ)
    (hL.mdifferentiableAt (by simp)) hkDiff hk0 e
  rw [h2, hkDeriv, mfderiv_eq_fderiv] at h1
  let u : TangentSpace 𝓘G g := mfderiv 𝓘G 𝓘G L (1 : G) (x : 𝔤)
  have hw : (show E from mfderiv 𝓘G 𝓘G W g u) =
      -(show E from ad (x : 𝔤) (W g)) := h1.symm.trans hV
  have hθ : θ g (fun _ => u) = (show E from x.val) :=
    (maurerForm_leftFrame (E := E) g).1 x
  change (show E from mfderiv 𝓘G 𝓘G W g u) +
    (show E from connectionForm P α (θ g (fun _ => u)) (fieldCoordinates P hb Y g)) = 0
  rw [hw, hθ, show connectionForm P α x (fieldCoordinates P hb Y g) =
      ad (x : 𝔤) (W g) from connectionForm_vertical P α x _]
  exact neg_add_cancel _


private theorem liftedDerivative_sub {α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m} (Y : Field) (g : G)
    (u v : TangentSpace 𝓘G g) :
    liftedDerivative P hb α Y g (u - v) =
      liftedDerivative P hb α Y g u - liftedDerivative P hb α Y g v := by
  let W : G → E := fun k => (fieldCoordinates P hb Y k).val
  let M := mfderiv 𝓘G 𝓘G (g⁻¹ * ·) g
  let D := mfderiv 𝓘G 𝓘G W g
  let C : 𝔤 →ₗ[ℝ] 𝔤 := (connectionForm P α).flip (fieldCoordinates P hb Y g)
  change (show 𝔤 from D (u - v)) + C (M (u - v)) =
    ((show 𝔤 from D u) + C (M u)) - ((show 𝔤 from D v) + C (M v))
  rw [D.map_sub, M.map_sub, C.map_sub]
  let a : 𝔤 := D u
  let b : 𝔤 := D v
  let c : 𝔤 := C (M u)
  let d : 𝔤 := C (M v)
  change (a - b) + (c - d) = (a + c) - (b + d)
  abel

private theorem liftedDerivative_same_tangent
    (hproj : ContMDiff 𝓘G 𝓘Q ∞ 𝓹)
    (hact : Specs.GeoEleven.SmoothActions.SmoothLeftActionValue
      (E := E) (G := G) (M := G ⧸ H) 𝓘Q)
    (hker : (mfderiv 𝓘G 𝓘Q 𝓹 (1 : G)).toLinearMap.ker = 𝔥)
    (α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m) (Y : Field) (g : G) (u v : TangentSpace 𝓘G g)
    (h : mfderiv 𝓘G 𝓘Q 𝓹 g u = mfderiv 𝓘G 𝓘Q 𝓹 g v) :
    liftedDerivative P hb α Y g u = liftedDerivative P hb α Y g v := by
  let x : 𝔤 := θ g (fun _ => u - v)
  let L := Specs.GeoEleven.LieGroups.leftTranslationValue g
  let o : G ⧸ H := 𝓹 (1 : G)
  have hL : mfderiv 𝓘G 𝓘G L (1 : G) x = u - v := (maurerForm_leftFrame (E := E) g).2 _
  have h0 : 𝓕 g x = 0 := by
    change mfderiv 𝓘G 𝓘Q 𝓹 g (mfderiv 𝓘G 𝓘G L (1 : G) x) = 0
    rw [hL, map_sub, h, sub_self]
  have hf := frame_action (B := B) (H := H) hproj hact g 1 x
  have hFg : (show B from 𝓕 (g * 1) x) = 0 :=
    (congrArg (fun z : G => (show B from 𝓕 z x)) (mul_one g)).trans h0
  rw [frame_origin] at hf
  letI := FiniteDimensional.complete ℝ B
  have hDiff : Injective (mfderiv 𝓘Q 𝓘Q (leftActionValue hact g) o) :=
    ((leftActionValue hact g).mfderivToContinuousLinearEquiv (by simp) o).injective
  have hh : mfderiv 𝓘Q 𝓘Q (leftActionValue hact g) o (mfderiv 𝓘G 𝓘Q 𝓹 (1 : G) x) =
      mfderiv 𝓘Q 𝓘Q (leftActionValue hact g) o 0 := hf.symm.trans (hFg.trans (map_zero _).symm)
  have hx : x ∈ 𝔥 := by
    rw [← hker]
    exact hDiff hh
  have hz := liftedDerivative_vertical P hb hproj hact (α := α) Y g (⟨x, hx⟩ : 𝔥)
  change liftedDerivative P hb α Y g (mfderiv 𝓘G 𝓘G L (1 : G) x) = 0 at hz
  rw [hL, liftedDerivative_sub] at hz
  exact sub_eq_zero.mp hz


/-- The lifted differential operator agrees at any two representatives whenever
the directions have the same projection. This applies pointwise to overlapping
smooth principal sections and to arbitrary lifts of the direction field. -/
private theorem liftedDerivative_glue
    (hproj : ContMDiff 𝓘G 𝓘Q ∞ 𝓹)
    (hact : Specs.GeoEleven.SmoothActions.SmoothLeftActionValue
      (E := E) (G := G) (M := G ⧸ H) 𝓘Q)
    (hker : (mfderiv 𝓘G 𝓘Q 𝓹 (1 : G)).toLinearMap.ker = 𝔥)
    {α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m} (hα : EquivariantValue P α) (Y : Field)
    {g k : G} (hgk : 𝓹 g = 𝓹 k)
    (u : TangentSpace 𝓘G g) (v : TangentSpace 𝓘G k)
    (huv : (show B from mfderiv 𝓘G 𝓘Q 𝓹 g u) = (show B from mfderiv 𝓘G 𝓘Q 𝓹 k v)) :
    HEq (𝓕 g (liftedDerivative P hb α Y g u)) (𝓕 k (liftedDerivative P hb α Y k v)) := by
  obtain ⟨h, rfl⟩ : ∃ h : H, k = g * h.val :=
    ⟨⟨g⁻¹ * k, QuotientGroup.eq.mp hgk⟩, (mul_inv_cancel_left g k).symm⟩
  let u' := mfderiv 𝓘G 𝓘G (· * h.val) g u
  have hπR : 𝓹 ∘ (· * h.val) = 𝓹 := funext (fun a => QuotientGroup.mk_mul_of_mem a h.property)
  have hchain := mfderiv_comp_apply (I := 𝓘G) (I' := 𝓘G) (I'' := 𝓘Q) g
    (hproj.mdifferentiableAt (by simp)) (mdifferentiableAt_mul_right (I := 𝓘G) (a := h.val)) u
  rw [hπR] at hchain
  have hv : mfderiv 𝓘G 𝓘Q 𝓹 (g * h.val) u' = mfderiv 𝓘G 𝓘Q 𝓹 (g * h.val) v :=
    hchain.symm.trans huv
  rw [← liftedDerivative_same_tangent P hb hproj hact hker α Y (g * h.val) u' v hv]
  rw [show liftedDerivative P hb α Y (g * h.val) u' =
      Ad (h⁻¹ : H).val (liftedDerivative P hb α Y g u) from
    liftedDerivative_right P hb hproj hact hα Y g h u]
  exact (frame_change (B := B) hproj g h (liftedDerivative P hb α Y g u)).symm


private def horizontalLift (X : Field) (g : G) : TangentSpace 𝓘G g :=
  mfderiv 𝓘G 𝓘G (Specs.GeoEleven.LieGroups.leftTranslationValue g) (1 : G)
    (fieldCoordinates P hb X g)

private theorem horizontalLift_projects (X : Field) (g : G) :
    mfderiv 𝓘G 𝓘Q 𝓹 g (horizontalLift P hb X g) = X (𝓹 g) :=
  frame_coordinates P hb g (X (𝓹 g))

private def descendedOperator (α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m) (X Y : Field) (q : G ⧸ H) :
    TangentSpace 𝓘Q q :=
  𝓕 q.out (liftedDerivative P hb α Y q.out (horizontalLift P hb X q.out))

private theorem descendedOperator_eval
    (hproj : ContMDiff 𝓘G 𝓘Q ∞ 𝓹)
    (hact : Specs.GeoEleven.SmoothActions.SmoothLeftActionValue
      (E := E) (G := G) (M := G ⧸ H) 𝓘Q)
    (hker : (mfderiv 𝓘G 𝓘Q 𝓹 (1 : G)).toLinearMap.ker = 𝔥)
    {α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m} (hα : EquivariantValue P α)
    (X Y : Field) (g : G) (u : TangentSpace 𝓘G g) (hX : mfderiv 𝓘G 𝓘Q 𝓹 g u = X (𝓹 g)) :
    descendedOperator P hb α X Y (𝓹 g) = 𝓕 g (liftedDerivative P hb α Y g u) := by
  have hq : 𝓹 (𝓹 g).out = 𝓹 g := QuotientGroup.out_eq' (𝓹 g)
  have huv : (show B from mfderiv 𝓘G 𝓘Q 𝓹 (𝓹 g).out (horizontalLift P hb X (𝓹 g).out)) =
      (show B from mfderiv 𝓘G 𝓘Q 𝓹 g u) := by
    rw [horizontalLift_projects, hX]
    exact congrArg (fun q : G ⧸ H => (show B from X q)) hq
  exact eq_of_heq (liftedDerivative_glue P hb hproj hact hker hα Y hq
    (horizontalLift P hb X (𝓹 g).out) u huv)


private theorem horizontalLift_smooth
    (hproj : ContMDiff 𝓘G 𝓘Q ∞ 𝓹)
    (hact : Specs.GeoEleven.SmoothActions.SmoothLeftActionValue
      (E := E) (G := G) (M := G ⧸ H) 𝓘Q) (X : Field) :
    ContMDiff 𝓘G (𝓘G).tangent ∞
      (fun g => (⟨g, horizontalLift P hb X g⟩ : TangentBundle 𝓘G G)) := by
  let W : G → E := fun g => (fieldCoordinates P hb X g).val
  have hW : ContMDiff 𝓘G 𝓘G ∞ W := smooth_coordinates P hb hproj hact X
  let tr := trivializationAt E (TangentSpace 𝓘G) (1 : G)
  have hbase : (1 : G) ∈ tr.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace 𝓘G) _
  have hT : ContMDiff 𝓘G (𝓘G).tangent ∞ (fun g => tr.toOpenPartialHomeomorph.symm (1, W g)) :=
    tr.contMDiffOn_symm.comp_contMDiff (contMDiff_const.prodMk hW) (fun g => by
      change (1, W g) ∈ tr.target
      rw [tr.target_eq]
      exact ⟨hbase, mem_univ _⟩)
  let t : G → TangentBundle 𝓘G G := fun g => ⟨1, W g⟩
  have ht : ContMDiff 𝓘G (𝓘G).tangent ∞ t := hT.congr fun g => by
    have heval : tr (t g) = (1, W g) := by
      refine Prod.ext rfl ?_
      change tangentCoordChange 𝓘G (1 : G) 1 1 _ = _
      exact tangentCoordChange_self (mem_extChartAt_source (I := 𝓘G) (1 : G))
    rw [← heval]
    exact (tr.toOpenPartialHomeomorph.left_inv (by rw [tr.source_eq]; exact hbase)).symm
  have hMul := GeoEleven.contMDiff_tangentMapFamily (contMDiff_mul 𝓘G ∞ (G := G))
  exact (hMul.comp (contMDiff_id.prodMk ht)).congr fun g => by
    refine Bundle.TotalSpace.ext (mul_one g).symm ?_
    exact heq_of_eq rfl

private theorem smooth_liftedOperator
    (hproj : ContMDiff 𝓘G 𝓘Q ∞ 𝓹)
    (hact : Specs.GeoEleven.SmoothActions.SmoothLeftActionValue
      (E := E) (G := G) (M := G ⧸ H) 𝓘Q)
    (α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m) (X Y : Field) :
    ContMDiff 𝓘G (𝓘Q).tangent ∞ (fun g => (⟨𝓹 g,
      𝓕 g (liftedDerivative P hb α Y g (horizontalLift P hb X g))⟩ : 𝓣)) := by
  let W : G → E := fun g => (fieldCoordinates P hb Y g).val
  let V : G → E := fun g => (fieldCoordinates P hb X g).val
  let U : G → TangentBundle 𝓘G G := fun g => ⟨g, horizontalLift P hb X g⟩
  have hW : ContMDiff 𝓘G 𝓘G ∞ W := smooth_coordinates P hb hproj hact Y
  have hV : ContMDiff 𝓘G 𝓘G ∞ V := smooth_coordinates P hb hproj hact X
  have hU : ContMDiff 𝓘G (𝓘G).tangent ∞ U := horizontalLift_smooth P hb hproj hact X
  have hd : ContMDiff 𝓘G 𝓘G ∞
      (fun g => (show E from mfderiv 𝓘G 𝓘G W g (horizontalLift P hb X g))) :=
    (contMDiff_snd_tangentBundle_modelSpace E 𝓘G).comp
      ((hW.contMDiff_tangentMap (m := ∞) (by simp)).comp hU)
  let L := tangentSpaceCastModel 𝓘G (1 : G)
  let b : E →ₗ[ℝ] E →ₗ[ℝ] E :=
    (LinearMap.compr₂ ((connectionForm P α).compl₁₂
      L.symm.toLinearMap ((projMValue P).comp L.symm.toLinearMap)) L.toLinearMap)
  have hC : ContMDiff 𝓘G 𝓘G ∞ (fun g => b (V g) (W g)) := by
    exact (b.toContinuousBilinearMap.contDiff.contMDiff.comp hV).clm_apply hW
  have he (g : G) : (show E from liftedDerivative P hb α Y g (horizontalLift P hb X g)) =
      (show E from mfderiv 𝓘G 𝓘G W g (horizontalLift P hb X g)) + b (V g) (W g) := by
    have hθ : θ g (fun _ => horizontalLift P hb X g) = V g :=
      (maurerForm_leftFrame (E := E) g).1 _
    have hp : projMValue P (fieldCoordinates P hb Y g : 𝔤) = fieldCoordinates P hb Y g :=
      Submodule.projectionOnto_apply_left _ _
    unfold liftedDerivative
    rw [hθ]
    change _ + (show E from connectionForm P α (V g) (fieldCoordinates P hb Y g)) =
      _ + (show E from connectionForm P α (V g) (projMValue P (W g)))
    rw [hp]
  exact (smooth_framed (B := B) hproj hact id _ contMDiff_id (hd.add hC)).congr
    (fun g => congrArg (fun v : E => (⟨𝓹 g, 𝓕 g v⟩ : 𝓣)) (he g))


private theorem smooth_descendedOperator
    (hsub : GeoEleven.SmoothSubmersion 𝓘G 𝓘Q 𝓹)
    (hact : Specs.GeoEleven.SmoothActions.SmoothLeftActionValue
      (E := E) (G := G) (M := G ⧸ H) 𝓘Q)
    (hker : (mfderiv 𝓘G 𝓘Q 𝓹 (1 : G)).toLinearMap.ker = 𝔥)
    {α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m} (hα : EquivariantValue P α)
    (X Y : Field) :
    ContMDiff 𝓘Q (𝓘Q).tangent ∞ (fun q => (⟨q, descendedOperator P hb α X Y q⟩ : 𝓣)) := by
  intro q
  obtain ⟨S, s, hS, hq, hs, _, hsec⟩ := cosetLocalSection H hsub q.out
  have he : 𝓹 q.out = q := QuotientGroup.out_eq' q
  rw [he] at hq
  have hh := (smooth_liftedOperator P hb hsub.1 hact α X Y).comp_contMDiffOn hs
  refine (hh.congr ?_).contMDiffAt (hS.mem_nhds hq)
  intro p hp
  have hp' : 𝓹 (s p) = p := hsec p hp
  have hEval := descendedOperator_eval P hb hsub.1 hact hker hα X Y (s p)
    (horizontalLift P hb X (s p)) (horizontalLift_projects P hb X (s p))
  have he' : (show B from descendedOperator P hb α X Y p) =
      (show B from descendedOperator P hb α X Y (𝓹 (s p))) :=
    congrArg (fun a : G ⧸ H => (show B from descendedOperator P hb α X Y a)) hp'.symm
  exact Bundle.TotalSpace.ext hp'.symm (heq_of_eq (he'.trans hEval))


private theorem fieldCoordinates_add (X Y : Field) (g : G) :
    fieldCoordinates P hb (X + Y) g =
      fieldCoordinates P hb X g + fieldCoordinates P hb Y g :=
  (LinearEquiv.ofBijective _ (hb g)).symm.map_add _ _

private theorem fieldCoordinates_scale (f : C^∞⟮𝓘Q, G ⧸ H; ℝ⟯) (Y : Field) (g : G) :
    fieldCoordinates P hb (scaleFieldValue f Y) g = f (𝓹 g) • fieldCoordinates P hb Y g :=
  (LinearEquiv.ofBijective _ (hb g)).symm.map_smul _ _

private def directionLinear (α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m) (Y : Field) (g : G) :
    TangentSpace 𝓘G g →ₗ[ℝ] 𝔤 :=
  let W : G → E := fun k => (fieldCoordinates P hb Y k).val
  let L := tangentSpaceCastModel 𝓘G (1 : G)
  let M := mfderiv 𝓘G 𝓘G (g⁻¹ * ·) g
  (L.symm.toLinearMap.comp (mvfderiv 𝓘G W g).toLinearMap) +
    ((connectionForm P α).flip (fieldCoordinates P hb Y g)).comp
      (L.symm.toLinearMap.comp
        ((tangentSpaceCastModel 𝓘G (g⁻¹ * g)).toLinearMap.comp M.toLinearMap))

private theorem directionLinear_apply (α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m)
    (Y : Field) (g : G) (u : TangentSpace 𝓘G g) :
    directionLinear P hb α Y g u = liftedDerivative P hb α Y g u := rfl

private theorem liftedDerivative_add_field
    (hproj : ContMDiff 𝓘G 𝓘Q ∞ 𝓹)
    (hact : Specs.GeoEleven.SmoothActions.SmoothLeftActionValue
      (E := E) (G := G) (M := G ⧸ H) 𝓘Q)
    (α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m)
    (X Y : Field) (g : G) (u : TangentSpace 𝓘G g) :
    liftedDerivative P hb α (X + Y) g u =
      liftedDerivative P hb α X g u + liftedDerivative P hb α Y g u := by
  let W (Z : Field) : G → E := fun k => (fieldCoordinates P hb Z k).val
  have hW (Z : Field) : MDifferentiableAt 𝓘G 𝓘G (W Z) g :=
    (smooth_coordinates P hb hproj hact Z).mdifferentiableAt (by simp)
  have he : W (X + Y) = W X + W Y :=
    funext fun k => congrArg Subtype.val (fieldCoordinates_add P hb X Y k)
  let C := connectionForm P α (θ g (fun _ => u))
  change (show 𝔤 from mvfderiv 𝓘G (W (X + Y)) g u) + C (fieldCoordinates P hb (X + Y) g) =
    ((show 𝔤 from mvfderiv 𝓘G (W X) g u) + C (fieldCoordinates P hb X g)) +
    ((show 𝔤 from mvfderiv 𝓘G (W Y) g u) + C (fieldCoordinates P hb Y g))
  rw [he, mvfderiv_add (hW X) (hW Y), add_apply,
    fieldCoordinates_add, C.map_add]
  let a : 𝔤 := mvfderiv 𝓘G (W X) g u
  let b : 𝔤 := mvfderiv 𝓘G (W Y) g u
  change a + b + _ = (a + _) + (b + _)
  abel

private theorem liftedDerivative_scale_field
    (hproj : ContMDiff 𝓘G 𝓘Q ∞ 𝓹)
    (hact : Specs.GeoEleven.SmoothActions.SmoothLeftActionValue
      (E := E) (G := G) (M := G ⧸ H) 𝓘Q)
    (α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m)
    (f : C^∞⟮𝓘Q, G ⧸ H; ℝ⟯) (Y : Field) (g : G) (u : TangentSpace 𝓘G g) :
    liftedDerivative P hb α (scaleFieldValue f Y) g u =
      (show ℝ from mfderiv 𝓘Q 𝓘(ℝ) f (𝓹 g) (mfderiv 𝓘G 𝓘Q 𝓹 g u)) • (fieldCoordinates P hb Y g : 𝔤) +
        f (𝓹 g) • liftedDerivative P hb α Y g u := by
  let W (Z : Field) : G → E := fun k => (fieldCoordinates P hb Z k).val
  let f' := f ∘ 𝓹
  have hf : MDifferentiableAt 𝓘Q 𝓘(ℝ) f (𝓹 g) := f.contMDiff.mdifferentiableAt (by simp)
  have hp : MDifferentiableAt 𝓘G 𝓘Q 𝓹 g := hproj.mdifferentiableAt (by simp)
  have hW : MDifferentiableAt 𝓘G 𝓘G (W Y) g :=
    (smooth_coordinates P hb hproj hact Y).mdifferentiableAt (by simp)
  have he : W (scaleFieldValue f Y) = f' • W Y :=
    funext fun k => congrArg Subtype.val (fieldCoordinates_scale P hb f Y k)
  have hchain := mfderiv_comp_apply (I := 𝓘G) (I' := 𝓘Q) (I'' := 𝓘(ℝ)) g hf hp u
  let C := connectionForm P α (θ g (fun _ => u))
  change (show 𝔤 from mvfderiv 𝓘G (W (scaleFieldValue f Y)) g u) +
      C (fieldCoordinates P hb (scaleFieldValue f Y) g) =
    (show ℝ from mfderiv 𝓘Q 𝓘(ℝ) f (𝓹 g) (mfderiv 𝓘G 𝓘Q 𝓹 g u)) •
      (fieldCoordinates P hb Y g : 𝔤) +
    f (𝓹 g) • ((show 𝔤 from mvfderiv 𝓘G (W Y) g u) + C (fieldCoordinates P hb Y g))
  rw [he, mvfderiv_smul (hf.comp g hp) hW, add_apply,
    smul_apply, fieldCoordinates_scale, C.map_smul]
  have hchain' : mvfderiv 𝓘G (⇑f ∘ (QuotientGroup.mk : G → G ⧸ H)) g u =
    (show ℝ from mfderiv 𝓘Q 𝓘(ℝ) f (𝓹 g) (mfderiv 𝓘G 𝓘Q 𝓹 g u)) := hchain
  -- Expand the Leibniz term as application of the rank-one linear map.
  simp only [ContinuousLinearMap.smulRight_apply, smul_add]
  rw [hchain']
  let a : 𝔤 := (f (𝓹 g)) • (show 𝔤 from mvfderiv 𝓘G (W Y) g u)
  let b : 𝔤 := (show ℝ from mfderiv 𝓘Q 𝓘(ℝ) f (𝓹 g) (mfderiv 𝓘G 𝓘Q 𝓹 g u)) •
    (fieldCoordinates P hb Y g : 𝔤)
  let c : 𝔤 := (f (𝓹 g)) • C (fieldCoordinates P hb Y g)
  change a + b + c = b + (a + c)
  abel


private def connection
    (hsub : GeoEleven.SmoothSubmersion 𝓘G 𝓘Q 𝓹)
    (hact : Specs.GeoEleven.SmoothActions.SmoothLeftActionValue
      (E := E) (G := G) (M := G ⧸ H) 𝓘Q)
    (hker : (mfderiv 𝓘G 𝓘Q 𝓹 (1 : G)).toLinearMap.ker = 𝔥)
    {α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m} (hα : EquivariantValue P α) :
    AffineConnectionValue (M := G ⧸ H) 𝓘Q := by
  let op (X Y : Field) : Field :=
    ⟨descendedOperator P hb α X Y, smooth_descendedOperator P hb hsub hact hker hα X Y⟩
  have eval (X Y : Field) (g : G) :
      op X Y (𝓹 g) = 𝓕 g (liftedDerivative P hb α Y g (horizontalLift P hb X g)) :=
    descendedOperator_eval P hb hsub.1 hact hker hα X Y g _ (horizontalLift_projects P hb X g)
  have hscale (f : C^∞⟮𝓘Q, G ⧸ H; ℝ⟯) (X Y : Field) :
      op (scaleFieldValue f X) Y = scaleFieldValue f (op X Y) := by
    apply ContMDiffSection.ext
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hHor : horizontalLift P hb (scaleFieldValue f X) g =
        f (𝓹 g) • horizontalLift P hb X g := by
      unfold horizontalLift
      rw [fieldCoordinates_scale, Submodule.coe_smul, map_smul]
    change op (scaleFieldValue f X) Y (𝓹 g) = f (𝓹 g) • op X Y (𝓹 g)
    rw [eval, eval, hHor, ← directionLinear_apply, map_smul, directionLinear_apply, map_smul]
  have hLeibniz (f : C^∞⟮𝓘Q, G ⧸ H; ℝ⟯) (X Y : Field) :
      op X (scaleFieldValue f Y) =
        scaleFieldValue (fieldDerivativeValue X f) Y + scaleFieldValue f (op X Y) := by
    apply ContMDiffSection.ext
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    change op X (scaleFieldValue f Y) (𝓹 g) =
      (show ℝ from mfderiv 𝓘Q 𝓘(ℝ) f (𝓹 g) (X (𝓹 g))) • Y (𝓹 g) + f (𝓹 g) • op X Y (𝓹 g)
    rw [eval, eval, liftedDerivative_scale_field P hb hsub.1 hact, horizontalLift_projects,
      map_add, map_smul, map_smul,
      show 𝓕 g (fieldCoordinates P hb Y g) = Y (𝓹 g) from frame_coordinates P hb g _]
  have hmul (r : ℝ) (Z : Field) :
      scaleFieldValue (ContMDiffMap.const r) Z = r • Z := rfl
  have hD (r : ℝ) (X : Field) :
      fieldDerivativeValue X (ContMDiffMap.const r) = ContMDiffMap.const (0 : ℝ) := by
    apply ContMDiffMap.ext
    intro q
    change (show ℝ from mfderiv 𝓘Q 𝓘(ℝ) (fun _ : G ⧸ H => r) q (X q)) = 0
    rw [mfderiv_const, zero_apply]
  let covY (X : Field) : Field →ₗ[ℝ] Field := {
    toFun := op X
    map_add' := by
      intro Y Z
      apply ContMDiffSection.ext
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      change op X (Y + Z) (𝓹 g) = op X Y (𝓹 g) + op X Z (𝓹 g)
      rw [eval, eval, eval, liftedDerivative_add_field P hb hsub.1 hact, map_add]
    map_smul' := by
      intro r Y
      have h := hLeibniz (ContMDiffMap.const r) X Y
      rw [hmul, hD, hmul] at h
      rw [zero_smul, zero_add, hmul] at h
      exact h }
  refine ⟨{ toFun := covY, map_add' := ?_, map_smul' := ?_ }, hscale, hLeibniz⟩
  · intro X X'
    ext Y q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hHor : horizontalLift P hb (X + X') g =
        horizontalLift P hb X g + horizontalLift P hb X' g := by
      unfold horizontalLift
      rw [fieldCoordinates_add, Submodule.coe_add, map_add]
    change op (X + X') Y (𝓹 g) = op X Y (𝓹 g) + op X' Y (𝓹 g)
    rw [eval, eval, eval, hHor, ← directionLinear_apply, map_add, directionLinear_apply,
      directionLinear_apply, map_add]
  · intro r X
    ext Y q
    change op (r • X) Y q = (r • op X Y) q
    exact congrArg (fun Z : Field => Z q) (by simpa only [hmul] using hscale (ContMDiffMap.const r) X Y)


private theorem connection_eval
    (hsub : GeoEleven.SmoothSubmersion 𝓘G 𝓘Q 𝓹)
    (hact : Specs.GeoEleven.SmoothActions.SmoothLeftActionValue
      (E := E) (G := G) (M := G ⧸ H) 𝓘Q)
    (hker : (mfderiv 𝓘G 𝓘Q 𝓹 (1 : G)).toLinearMap.ker = 𝔥)
    {α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m} (hα : EquivariantValue P α)
    (X Y : Field) (g : G) (u : TangentSpace 𝓘G g)
    (hu : mfderiv 𝓘G 𝓘Q 𝓹 g u = X (𝓹 g)) :
    (connection P hb hsub hact hker hα).cov X Y (𝓹 g) =
      𝓕 g (liftedDerivative P hb α Y g u) :=
  descendedOperator_eval P hb hsub.1 hact hker hα X Y g u hu

private theorem push_field_eval
    (hact : Specs.GeoEleven.SmoothActions.SmoothLeftActionValue
      (E := E) (G := G) (M := G ⧸ H) 𝓘Q)
    (a g : G) (Y : Field) :
    pushforwardFieldValue (leftActionValue hact a) Y (𝓹 (a * g)) =
      mfderiv 𝓘Q 𝓘Q (leftActionValue hact a) (𝓹 g) (Y (𝓹 g)) := by
  let phi := leftActionValue hact a
  change mfderiv 𝓘Q 𝓘Q phi (phi.symm (𝓹 (a * g))) (Y (phi.symm (𝓹 (a * g)))) = _
  exact congrArg (fun q : G ⧸ H => (show B from mfderiv 𝓘Q 𝓘Q phi q (Y q)))
    (phi.symm_apply_apply (𝓹 g))

private theorem liftedDerivative_left
    (hproj : ContMDiff 𝓘G 𝓘Q ∞ 𝓹)
    (hact : Specs.GeoEleven.SmoothActions.SmoothLeftActionValue
      (E := E) (G := G) (M := G ⧸ H) 𝓘Q)
    (α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m) (Y : Field) (a g : G) (u : TangentSpace 𝓘G g) :
    liftedDerivative P hb α (pushforwardFieldValue (leftActionValue hact a) Y) (a * g)
      (mfderiv 𝓘G 𝓘G (a * ·) g u) = liftedDerivative P hb α Y g u := by
  let Y' := pushforwardFieldValue (leftActionValue hact a) Y
  let L : G → G := (a * ·)
  have hV (k : G) : fieldCoordinates P hb Y' (a * k) = fieldCoordinates P hb Y k := by
    apply (hb (a * k)).injective
    change 𝓕 (a * k) (fieldCoordinates P hb Y' (a * k)) =
      𝓕 (a * k) (fieldCoordinates P hb Y k)
    rw [show 𝓕 (a * k) (fieldCoordinates P hb Y' (a * k)) = Y' (𝓹 (a * k))
          from frame_coordinates P hb _ _,
      frame_action (B := B) (H := H) hproj hact,
      show 𝓕 k (fieldCoordinates P hb Y k) = Y (𝓹 k) from frame_coordinates P hb _ _]
    exact push_field_eval hact a k Y
  let W (Z : Field) : G → E := fun k => (fieldCoordinates P hb Z k).val
  have he : W Y' ∘ L = W Y := funext fun k => congrArg Subtype.val (hV k)
  have hL : MDifferentiableAt 𝓘G 𝓘G L g := mdifferentiableAt_mul_left
  have hW : MDifferentiableAt 𝓘G 𝓘G (W Y') (a * g) :=
    (smooth_coordinates P hb hproj hact Y').mdifferentiableAt (by simp)
  have hD := mfderiv_comp_apply (I := 𝓘G) (I' := 𝓘G) (I'' := 𝓘G) g hW hL u
  rw [he] at hD
  have hθ : θ (a * g) (fun _ => mfderiv 𝓘G 𝓘G L g u) = θ g (fun _ => u) :=
    congrArg (fun f => f g (fun _ => u)) (maurerForm_leftInvariant (E := E) a)
  change (show E from mfderiv 𝓘G 𝓘G (W Y') (a * g) (mfderiv 𝓘G 𝓘G L g u)) +
      (show E from connectionForm P α (θ (a * g) (fun _ => mfderiv 𝓘G 𝓘G L g u))
        (fieldCoordinates P hb Y' (a * g))) =
    (show E from mfderiv 𝓘G 𝓘G (W Y) g u) +
      (show E from connectionForm P α (θ g (fun _ => u)) (fieldCoordinates P hb Y g))
  rw [hD, hθ, hV]

private theorem connection_invariant
    (hsub : GeoEleven.SmoothSubmersion 𝓘G 𝓘Q 𝓹)
    (hact : Specs.GeoEleven.SmoothActions.SmoothLeftActionValue
      (E := E) (G := G) (M := G ⧸ H) 𝓘Q)
    (hker : (mfderiv 𝓘G 𝓘Q 𝓹 (1 : G)).toLinearMap.ker = 𝔥)
    {α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m} (hα : EquivariantValue P α) :
    InvariantAffineConnectionValue (leftActionValue hact) (connection P hb hsub hact hker hα) := by
  intro a X Y
  apply ContMDiffSection.ext
  intro q
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨g, rfl⟩ : ∃ g : G, k = a * g := ⟨a⁻¹ * k, (mul_inv_cancel_left a k).symm⟩
  let N := connection P hb hsub hact hker hα
  let phi := leftActionValue hact a
  let u := horizontalLift P hb X g
  let u' := mfderiv 𝓘G 𝓘G (a * ·) g u
  have hX := horizontalLift_projects P hb X g
  have hcomp : 𝓹 ∘ (a * ·) = phi ∘ 𝓹 := rfl
  have ht₁ := mfderiv_comp_apply (I := 𝓘G) (I' := 𝓘G) (I'' := 𝓘Q) g
    (hsub.1.mdifferentiableAt (by simp)) (mdifferentiableAt_mul_left (I := 𝓘G) (a := a)) u
  rw [hcomp] at ht₁
  have ht₂ := mfderiv_comp_apply (I := 𝓘G) (I' := 𝓘Q) (I'' := 𝓘Q) g
    (phi.contMDiff.mdifferentiableAt (by simp)) (hsub.1.mdifferentiableAt (by simp)) u
  have hX' : mfderiv 𝓘G 𝓘Q 𝓹 (a * g) u' = pushforwardFieldValue phi X (𝓹 (a * g)) :=
    ht₁.symm.trans (ht₂.trans ((congrArg (mfderiv 𝓘Q 𝓘Q phi (𝓹 g)) hX).trans
      (push_field_eval hact a g X).symm))
  rw [push_field_eval hact a g (N.cov X Y),
    connection_eval P hb hsub hact hker hα X Y g u hX,
    connection_eval P hb hsub hact hker hα _ _ (a * g) u' hX',
    liftedDerivative_left P hb hsub.1 hact α Y a g u]
  exact (frame_action (B := B) (H := H) hsub.1 hact a g _).symm


open Filter Specs.GeoEleven.GeodesicDefs

/-- Extend a section by multiplying it by a bump supported in its smooth domain. -/
private def extendSectionNear {q : G ⧸ H} (bump : SmoothBumpFunction 𝓘Q q)
    {S : Set (G ⧸ H)} (hS : IsOpen S) (hs : tsupport (⇑bump) ⊆ S)
    (Y : ∀ z : G ⧸ H, TangentSpace 𝓘Q z)
    (hY : ContMDiffOn 𝓘Q (𝓘Q).tangent ∞ (fun z => (⟨z, Y z⟩ : 𝓣)) S) : Field :=
  ⟨fun z => bump z • Y z, bump.contMDiff.contMDiffOn.smul_section_of_tsupport hS hs hY⟩

private theorem connection_curve
    (hsub : GeoEleven.SmoothSubmersion 𝓘G 𝓘Q 𝓹)
    (hact : Specs.GeoEleven.SmoothActions.SmoothLeftActionValue
      (E := E) (G := G) (M := G ⧸ H) 𝓘Q)
    (hker : (mfderiv 𝓘G 𝓘Q 𝓹 (1 : G)).toLinearMap.ker = 𝔥)
    {α : P.m →ₗ[ℝ] P.m →ₗ[ℝ] P.m} (hα : EquivariantValue P α)
    (g : ℝ → G) (v : ℝ → P.m) (t : ℝ)
    (hg : MDifferentiableAt 𝓘(ℝ) 𝓘G g t)
    (hv : DifferentiableAt ℝ (fun r => (show E from (v r).val)) t) :
    HasCovariantDerivativeAtValue (connection P hb hsub hact hker hα) (𝓹 ∘ g)
      (fun r => 𝓕 (g r) (v r)) t (𝓕 (g t) (curveValue P α g v t)) := by
  classical
  let z := g t
  let γ := 𝓹 ∘ g
  let q := γ t
  let V : ∀ r, TangentSpace 𝓘Q (γ r) := fun r => 𝓕 (g r) (v r)
  let W : ℝ → E := fun r => (v r).val
  let DG := (tangentSpaceCastModel 𝓘(ℝ) t).symm 1
  let u := mfderiv 𝓘(ℝ) 𝓘G g t DG
  let w := mfderiv 𝓘G 𝓘Q 𝓹 z u
  let N := connection P hb hsub hact hker hα
  have hπ : MDifferentiableAt 𝓘G 𝓘Q 𝓹 z := hsub.1.mdifferentiableAt (by simp)
  have hγ := hπ.comp t hg
  have hvel : HasCurveVelocityWithinAtValue γ univ t w := by
    refine ⟨mfderiv 𝓘(ℝ) 𝓘Q γ t, hγ.hasMFDerivAt.hasMFDerivWithinAt, ?_⟩
    exact mfderiv_comp_apply t hπ hg DG
  let Ucurve : ℝ → 𝓣 := fun r => ⟨γ r, V r⟩
  have hF : ContMDiff ((𝓘G).prod 𝓘G) (𝓘Q).tangent ∞
      (fun p : G × E => (⟨𝓹 p.1, 𝓕 p.1 p.2⟩ : 𝓣)) := by
    letI : ChartedSpace (E × E) (G × E) := prodChartedSpace E G E E
    rw [← modelWithCornersSelf_prod]
    exact smooth_framed (B := B) hsub.1 hact Prod.fst Prod.snd
      (by rw [modelWithCornersSelf_prod]; exact contMDiff_fst)
      (by rw [modelWithCornersSelf_prod]; exact contMDiff_snd)
  have hUcurve : MDifferentiableAt 𝓘(ℝ) (𝓘Q).tangent Ucurve t :=
    (hF.mdifferentiableAt (by simp)).comp t (hg.prodMk hv.mdifferentiableAt)
  let e := trivializationAt B (TangentSpace 𝓘Q) q
  let b := Module.finBasis ℝ B
  obtain ⟨cutoff⟩ := (inferInstance : Nonempty (SmoothBumpFunction 𝓘Q q))
  have he : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt B (TangentSpace 𝓘Q) q
  have hsup : tsupport (⇑cutoff) ⊆ e.baseSet := by
    simpa [e] using cutoff.tsupport_subset_chartAt_source
  have hev : ∀ᶠ p in 𝓝 q, p ∈ e.baseSet ∧ cutoff p = 1 :=
    (show ∀ᶠ p in 𝓝 q, p ∈ e.baseSet from e.open_baseSet.mem_nhds he).and cutoff.eventuallyEq_one
  obtain ⟨S, hSsub, hS, hq⟩ := eventually_nhds_iff.mp hev
  let Fld (i : Fin (Module.finrank ℝ B)) : Field :=
    extendSectionNear cutoff e.open_baseSet hsup (e.localFrame b i)
      (e.contMDiffOn_localFrame_baseSet (I := 𝓘Q) ∞ b i)
  let heFrame := e.isLocalFrameOn_localFrame_baseSet (n := ∞) 𝓘Q b
  have hEq (i : Fin (Module.finrank ℝ B)) (p : G ⧸ H) (hp : p ∈ S) :
      e.localFrame b i p = Fld i p := by
    change e.localFrame b i p = cutoff p • e.localFrame b i p
    rw [(hSsub p hp).2, one_smul]
  let hFFrame : IsSmoothTangentFrameOnValue Fld S :=
    (heFrame.mono (fun p hp => (hSsub p hp).1)).congr hEq
  let c (i : Fin (Module.finrank ℝ B)) (r : ℝ) := hFFrame.coeff i (γ r) (V r)
  have hNear : ∀ᶠ r in 𝓝 t, γ r ∈ S := hγ.continuousAt.eventually (hS.mem_nhds hq)
  have heDiff : ContMDiffAt (𝓘Q).tangent ((𝓘Q).prod 𝓘(ℝ, B)) ∞ e (Ucurve t) :=
    e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds (by
      rw [e.source_eq]
      exact he))
  have htr : MDifferentiableAt 𝓘(ℝ) ((𝓘Q).prod 𝓘(ℝ, B)) (fun r => e (Ucurve r)) t :=
    (heDiff.mdifferentiableAt (by simp)).comp t hUcurve
  have hc (i : Fin (Module.finrank ℝ B)) : DifferentiableAt ℝ (c i) t := by
    have hL : DifferentiableAt ℝ (fun r => b.coord i (e (Ucurve r)).2) t :=
      (b.coord i).toContinuousLinearMap.differentiableAt.comp t
        ((mdifferentiableAt_snd.comp t htr).differentiableAt)
    apply hL.congr_of_eventuallyEq
    filter_upwards [hNear] with r hr
    have hr' : γ r ∈ e.baseSet := (hSsub _ hr).1
    have hFR : hFFrame.toBasisAt hr = e.basisAt b hr' := by
      ext j
      rw [IsLocalFrameOn.toBasisAt_coe, ← hEq j (γ r) hr,
        e.localFrame_apply_of_mem_baseSet b hr']
    change hFFrame.coeff i (γ r) (V r) = b.coord i (e (Ucurve r)).2
    rw [IsLocalFrameOn.coeff, dite_eq_left hr, hFR]
    rfl
  refine ⟨w, hvel, S, Fld, hFFrame, hS, hq, fun i => deriv (c i) t,
    fun i => (hc i).hasDerivAt.hasDerivWithinAt, ?_⟩
  let T (i : Fin (Module.finrank ℝ B)) : G → E := fun k =>
    (fieldCoordinates P hb (Fld i) k).val
  have hT (i : Fin (Module.finrank ℝ B)) :
      HasDerivAt (T i ∘ g) (mvfderiv 𝓘G (T i) z u) t := by
    have hTi : MDifferentiableAt 𝓘G 𝓘G (T i) z :=
      (smooth_coordinates P hb hsub.1 hact (Fld i)).mdifferentiableAt (by simp)
    have hD := mfderiv_comp_apply (I := 𝓘(ℝ)) (I' := 𝓘G) (I'' := 𝓘G) t hTi hg DG
    rw [mfderiv_eq_fderiv] at hD
    exact ((hTi.comp t hg).differentiableAt.hasDerivAt).congr_deriv hD
  have hExp (r : ℝ) (hr : γ r ∈ S) :
      v r = ∑ i, c i r • fieldCoordinates P hb (Fld i) (g r) := by
    apply (hb (g r)).injective
    let L := (𝓕 (g r)).toLinearMap.comp P.m.subtype
    change V r = L (∑ i, c i r • fieldCoordinates P hb (Fld i) (g r))
    rw [map_sum]
    simp_rw [map_smul]
    have heval (i : Fin (Module.finrank ℝ B)) :
        L (fieldCoordinates P hb (Fld i) (g r)) = Fld i (γ r) :=
      frame_coordinates P hb _ _
    simp_rw [heval]
    let K : ∀ p : G ⧸ H, TangentSpace 𝓘Q p := fun _ => (show B from V r)
    exact hFFrame.coeff_sum_eq K hr
  have hDer := HasDerivAt.fun_sum
    (u := Finset.univ) (fun i _ => (hc i).hasDerivAt.smul (hT i))
  have hDerW : HasDerivAt W
      (∑ i, (c i t • mvfderiv 𝓘G (T i) z u + deriv (c i) t • T i z)) t := by
    apply hDer.congr_of_eventuallyEq
    filter_upwards [hNear] with r hr
    let L := (tangentSpaceCastModel 𝓘G (1 : G)).toLinearMap.comp P.m.subtype
    change L (v r) = ∑ i, c i r • L (fieldCoordinates P hb (Fld i) (g r))
    rw [hExp r hr, map_sum]
    simp_rw [map_smul]
  let U (j : Fin (Module.finrank ℝ B)) := horizontalLift P hb (Fld j) z
  let u₀ := ∑ j, hFFrame.coeff j q w • U j
  have hu₀ : mfderiv 𝓘G 𝓘Q 𝓹 z u₀ = w := by
    rw [map_sum]
    simp_rw [map_smul]
    have hp (j : Fin (Module.finrank ℝ B)) : mfderiv 𝓘G 𝓘Q 𝓹 z (U j) = Fld j q :=
      horizontalLift_projects P hb (Fld j) z
    simp_rw [hp]
    let K : ∀ p : G ⧸ H, TangentSpace 𝓘Q p := fun _ => (show B from w)
    exact (hFFrame.coeff_sum_eq K hq).symm
  have hCov (i : Fin (Module.finrank ℝ B)) :
      𝓕 z (liftedDerivative P hb α (Fld i) z u) =
        ∑ j, hFFrame.coeff j q w • N.cov (Fld j) (Fld i) q := by
    rw [liftedDerivative_same_tangent P hb hsub.1 hact hker α (Fld i) z u u₀ hu₀.symm,
      ← directionLinear_apply]
    unfold u₀
    rw [map_sum, map_sum]
    simp_rw [map_smul, directionLinear_apply]
    exact Finset.sum_congr rfl fun j _ => congrArg (fun x : TangentSpace 𝓘Q q => hFFrame.coeff j q w • x)
      (connection_eval P hb hsub hact hker hα (Fld j) (Fld i) z (U j)
        (horizontalLift_projects P hb (Fld j) z)).symm
  change 𝓕 z ((show E from deriv W t) + (show E from connectionForm P α (θ z (fun _ => u)) (v t))) =
    ∑ i, (deriv (c i) t • Fld i q + c i t • ∑ j, hFFrame.coeff j q w • N.cov (Fld j) (Fld i) q)
  simp_rw [← hCov]
  change 𝓕 z ((show E from deriv W t) + (show E from connectionForm P α (θ z (fun _ => u)) (v t))) =
    ∑ i, (deriv (c i) t • Fld i q + c i t • (show TangentSpace 𝓘Q q from 𝓕 z (liftedDerivative P hb α (Fld i) z u)))
  -- The two Leibniz terms in the derivative of the finite expansion give the
  -- differentiated coefficients and the derivatives of its frame members.
  let C := connectionForm P α (θ z (fun _ => u))
  let L₁ : E →L[ℝ] TangentSpace 𝓘Q q :=
    (𝓕 z).comp (tangentSpaceCastModel 𝓘G (1 : G)).symm.toContinuousLinearMap
  let L₂ : 𝔤 →L[ℝ] TangentSpace 𝓘Q q := 𝓕 z
  have hC : C (v t) = ∑ i, c i t • C (fieldCoordinates P hb (Fld i) z) := by
    rw [hExp t hq, map_sum]
    simp_rw [map_smul]
    rfl
  have hsplit : 𝓕 z ((show E from deriv W t) + (show E from C (v t))) =
      L₁ (deriv W t) + L₂ (C (v t)) := L₁.map_add _ _
  rw [hsplit]
  change L₁ (deriv W t) + L₂ (C (v t)) =
    ∑ i, (deriv (c i) t • Fld i q + c i t • L₂ (liftedDerivative P hb α (Fld i) z u))
  rw [hDerW.deriv, hC, map_sum, map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have heval : L₁ (T i z) = Fld i q := frame_coordinates P hb z _
  have hL : L₂ (liftedDerivative P hb α (Fld i) z u) =
      L₁ (mvfderiv 𝓘G (T i) z u) + L₂ (C (fieldCoordinates P hb (Fld i) z)) :=
    L₁.map_add _ _
  rw [map_add, map_smul, map_smul, heval, map_smul, hL, smul_add]
  abel


end SmoothFrame

end Frame


theorem nomizuConstruction : nomizuConstructionType := by
  classical
  intro E₀ G₀ _ _ _ _ _ _ _ _ _ _ H₀ P₀
  obtain ⟨hT2, hSC, A, B, hA, _, chartQ, mQ, _, hsub, hs, hsurj, hker, _⟩ :=
    exists_cosetIsotropy (E := E₀) H₀ P₀.isClosed
  let := hT2
  let := hSC
  let := chartQ
  let := mQ
  obtain ⟨_, _, K, C, chartH, chartQ', _, lH, hinc, _⟩ :=
    cosetPrincipalBundle (E := E₀) H₀ P₀.isClosed
  let := chartH
  let := lH
  let pr : G₀ → G₀ ⧸ H₀ := QuotientGroup.mk
  let I₀ := 𝓘(ℝ, E₀)
  let J₀ := 𝓘(ℝ, B)
  have hker' : (mfderiv I₀ J₀ pr (1 : G₀)).toLinearMap.ker =
      subgroupLieSubmoduleValue (E := E₀) H₀ := by
    change (mfderiv I₀ J₀ pr (1 : G₀)).toLinearMap.ker = A at hker
    rw [hker]
    apply SetLike.coe_injective
    exact hA.trans (subgroupLieSubmodule_eq_directions (E := E₀) H₀ P₀.isClosed).symm
  let hb (g : G₀) := frame_bijective P₀ hsub.1 hs hsurj hker' g
  refine ⟨hT2, hSC, B, K, chartQ, chartH, mQ, lH, hinc.1.1, hsub, hs, hb, ?_⟩
  have hConn : ∀ α : {α : P₀.m →ₗ[ℝ] P₀.m →ₗ[ℝ] P₀.m // EquivariantValue P₀ α},
      ∃ conn : Specs.GeoEleven.AffineDefs.AffineConnectionValue (M := G₀ ⧸ H₀) J₀,
        RealizesValue P₀ α.val hs hb conn := by
    intro α
    refine ⟨connection P₀ hb hsub hs hker' α.property,
      connection_invariant P₀ hb hsub hs hker' α.property,
      (fun g u X Y => connection_eval P₀ hb hsub hs hker' α.property X Y g u), ?_⟩
    exact connection_curve P₀ hb hsub hs hker' α.property
  choose conn hconn using hConn
  refine ⟨conn, fun α => ⟨hconn α, ?_⟩⟩
  intro g h v t hg hh hv
  have hh' : MDifferentiableAt 𝓘(ℝ) I₀ (fun r => (h r : G₀)) t :=
    (hinc.1.1.mdifferentiableAt (by simp)).comp t hh
  obtain ⟨hFrame, hDerivative, _⟩ :=
    curve_lift_independent P₀ α.property hsub.1 hker' hg hh' hv
  exact ⟨hFrame, hDerivative⟩

end GeoEleven.NomizuConstruction
