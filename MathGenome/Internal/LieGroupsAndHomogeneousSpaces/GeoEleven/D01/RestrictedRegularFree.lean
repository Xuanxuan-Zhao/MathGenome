import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.RestrictedRegularFree
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.RegularCentralizer
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.RestrictedWeyl
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.RestrictedCompactForm

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.RegularCentralizer
open scoped ContDiff Manifold TensorProduct

noncomputable section

namespace GeoEleven.D01.RestrictedRegularFree

open Specs.GeoEleven Specs.GeoEleven.AutomorphismLie
open Specs.GeoEleven.D01.RestrictedRegularFree
open Specs.GeoEleven.D01.RegularCentralizer (RegularCentralizerType)
open Specs.GeoEleven.D01.RestrictedCompactForm (formValue lieOfUnit)
open Specs.GeoEleven.D01.RestrictedWeyl (cartanSubgroupValue cartanActionValue)
open Specs.GeoEleven.C05.Complexification (space)
open Specs.GeoEleven.C05.ComplexLieBaseChange (map)
open LieAlgebrasAndRepresentations.RealForms (tensorIm tensorIm_tmul)

attribute [local instance] coordinateNorm coordinateNormedSpace endComplete

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

universe u v

/-- A normalizer representative fixing a regular vector fixes the entire
subspace, by the centralizer of its imaginary multiple in the compact form. -/
theorem restrictedRegularFree_conditional (regularCentralizer : RegularCentralizerType.{u}) :
    RestrictedRegularFreeType.{u, v} := by
  intro E G _ _ _ _ _ _ _ _ _ _ _
  dsimp only
  let L := GroupLieAlgebra 𝓘(ℝ, E) G
  letI : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  letI := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  intro d hCenter A hAd a hMax H hReg
  let K := cartanSubgroupValue d A
  let ρ := cartanActionValue d A
  have hIncl : identityComponentValue L ≤ automorphismsValue L :=
    Subgroup.map_subtype_le _
  let B := (Subgroup.inclusion hIncl).comp A
  obtain ⟨r, _, hr⟩ :=
    RestrictedCompactForm.restriction (E := E) (G := G) d hCenter B hAd
  obtain ⟨h, hh, T, c, m, g, _, e, _, S, _, _, _, hmem, _, _, hfix⟩ :=
    regularCentralizer L d a hMax H hReg
  let M := ↥(formValue d)
  change ∀ w : RestrictedWeyl.WeylGroup ρ a, RestrictedWeyl.action ρ a w H = H → w = 1
  intro w
  refine QuotientGroup.induction_on w ?_
  intro n hn
  rw [RestrictedWeyl.action_mk ρ a] at hn
  let k : K := n.val
  have hk : (A k.val).val.val (H : L) = (H : L) := by
    have h := congrArg (fun X : a => (X : L)) hn
    rwa [RestrictedWeyl.restriction_apply ρ a, RestrictedWeyl.cartanAction_apply d A] at h
  have hImag (X : L) (x : M) (hx : (x : space L) = Complex.I ⊗ₜ[ℝ] X) :
      ((r k).val.val x : space L) = Complex.I ⊗ₜ[ℝ] ((A k.val).val.val X) := by
    rw [hr k x, hx]
    rfl
  have hComm := (hmem (r k)).2 (Subtype.ext ((hImag H h hh).trans (by rw [hk, hh])))
  apply (QuotientGroup.eq_one_iff n).2
  apply (RestrictedWeyl.mem_centralizerInNormalizer_iff ρ a n).2
  intro X
  have hx : Complex.I ⊗ₜ[ℝ] (X : L) ∈ formValue d :=
    (RestrictedCompactForm.mem_form d _).2
      ⟨0, ⟨X, hMax.1 X.prop⟩, by simp⟩
  let x : M := ⟨_, hx⟩
  have hFixed := hfix (r k) hComm x ⟨X, rfl⟩
  have hTensor :
      Complex.I ⊗ₜ[ℝ] ((A k.val).val.val (X : L)) = Complex.I ⊗ₜ[ℝ] (X : L) :=
    (hImag X x rfl).symm.trans (congrArg (fun z : M => (z : space L)) hFixed)
  rw [RestrictedWeyl.cartanAction_apply d A]
  simpa only [tensorIm_tmul, Complex.I_im, one_smul] using congrArg (tensorIm L) hTensor

end GeoEleven.D01.RestrictedRegularFree

universe v8_closure_aecc0dc623a8e416_u0 v8_closure_aecc0dc623a8e416_u1
theorem _root_.«GeoEleven».«D01».«RestrictedRegularFree».«restrictedRegularFree» : _root_.«Specs».«GeoEleven».«D01».«RestrictedRegularFree».«RestrictedRegularFreeType».{v8_closure_aecc0dc623a8e416_u0, v8_closure_aecc0dc623a8e416_u1} :=
  @_root_.«GeoEleven».«D01».«RestrictedRegularFree».«restrictedRegularFree_conditional».{v8_closure_aecc0dc623a8e416_u0, v8_closure_aecc0dc623a8e416_u1} (@_root_.«GeoEleven».«D01».«RegularCentralizer».«regularCentralizer».{v8_closure_aecc0dc623a8e416_u0})
