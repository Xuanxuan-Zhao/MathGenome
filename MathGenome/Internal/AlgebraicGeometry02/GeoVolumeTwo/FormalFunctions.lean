import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.FormalFunctions
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ZCoh
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FormalFunctions
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineBaseChangeTensorSections
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Nakayama
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Specs.SchemeFoundations.FormalFunctions
open Specs.SchemeFoundations.CohomologyAdicFiltration
open Specs.SchemeFoundations.ReesCohomologyFiniteness
open scoped AlgebraicGeometry TensorProduct

universe u
noncomputable section
namespace GeoVolumeTwo.FormalFunctions

theorem formalFunctions : Specs.GeoVolumeTwo.FormalFunctions.formalFunctions.{u} :=
  SchemeFoundations.FormalFunctions.formalFunctions

theorem formalFunctionsRing : Specs.GeoVolumeTwo.FormalFunctions.formalFunctionsRing.{u} :=
  SchemeFoundations.FormalFunctions.formalFunctionsRing

theorem localVanishing : Specs.GeoVolumeTwo.FormalFunctions.localVanishing.{u} := by
  intro A _ _ I hI M _ _ _ h
  have hs : (⊤ : Submodule A M) ≤ I • (⊤ : Submodule A M) := by
    intro x _
    have hx := congrArg (AdicCompletion.eval I M 1)
      (Subsingleton.elim (AdicCompletion.of I M x) 0)
    rw [AdicCompletion.eval_of, map_zero, pow_one] at hx
    exact (Submodule.Quotient.mk_eq_zero _).mp hx
  have hz := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I _ Module.Finite.fg_top hs
    (by rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]; exact IsLocalRing.le_maximalIdeal hI)
  refine ⟨fun x y => sub_eq_zero.mp ?_⟩
  have hx : x - y ∈ (⊤ : Submodule A M) := trivial
  rw [hz] at hx
  exact hx

open private moduleHom_ext_affine thickeningIsClosedImmersion from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FormalFunctions
open private coherent_isQuasicoherent from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open private isQuasicoherent_pullback_of_affine from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.ArithmeticCohomologyBaseChange

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A)
  (I : Ideal A) (F : X.Modules) (m : ℕ)

private abbrev reduction :=
  (Scheme.Modules.pullbackPushforwardAdjunction (thickeningι f I m)).unit.app F

set_option backward.isDefEq.respectTransparency false in
private theorem affineReduction [F.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) :
    letI : Module A Γ(F,U) := Module.compHom _ (baseSection f U).hom
    ∃ e : Γ((Scheme.Modules.pullback (thickeningι f I m)).obj F,
        thickeningι f I m ⁻¹ᵁ U) ≃+ Γ(F,U) ⧸ ((I ^ m) • (⊤ : Submodule A Γ(F,U))),
      ∀ x : Γ(F,U), e ((reduction f I F m).app U x) = Submodule.Quotient.mk x := by
  let : Module A Γ(F,U) := Module.compHom _ (baseSection f U).hom
  let φ := CommRingCat.ofHom (Ideal.Quotient.mk (I ^ m))
  let := thickeningIsClosedImmersion f I m
  obtain ⟨e, he⟩ := SchemeFoundations.AffineBaseChangeTensorSections.baseChangeSections
    (φ := φ) (p := thickeningι f I m) (IsPullback.of_hasPullback f (Spec.map φ)) hU F inferInstance
  refine ⟨e.trans (TensorProduct.quotTensorEquivQuotSMul Γ(F,U) (I ^ m)).toAddEquiv, fun x => ?_⟩
  have h := he 1 x
  rw [map_one, one_smul] at h
  exact (congrArg (TensorProduct.quotTensorEquivQuotSMul Γ(F,U) (I ^ m)) h).trans
    (TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul _ _)

variable [F.IsQuasicoherent]

set_option backward.isDefEq.respectTransparency false in
private theorem reductionEpi : Epi (reduction f I F m) where
  left_cancellation g k h := by
    apply moduleHom_ext_affine
    intro U hU
    let : Module A Γ(F,U) := Module.compHom _ (baseSection f U).hom
    obtain ⟨e, he⟩ := affineReduction f I F m hU
    ext y
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (e y)
    have hy : (reduction f I F m).app U x = y := e.injective ((he x).trans hx)
    rw [← hy]
    exact congrArg (fun t : F ⟶ _ => t.app U x) h

set_option backward.isDefEq.respectTransparency false in
private theorem power_reduction : powerι f I F m ≫ reduction f I F m = 0 := by
  apply (cancel_epi (factorThruImage (powerAction f I F m))).mp
  rw [image.fac_assoc, comp_zero]
  apply Sigma.hom_ext
  intro a
  rw [powerAction, Sigma.ι_comp_desc_assoc, comp_zero]
  apply moduleHom_ext_affine
  intro U hU
  let : Module A Γ(F,U) := Module.compHom _ (baseSection f U).hom
  obtain ⟨e, he⟩ := affineReduction f I F m hU
  ext x
  change (reduction f I F m).app U (a.val • (x : Γ(F,U))) = 0
  apply e.injective
  rw [he, map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul a.property trivial)

set_option backward.isDefEq.respectTransparency false in
private theorem kernel_reduction {N : X.Modules} (g : F ⟶ N) (hg : powerι f I F m ≫ g = 0) :
    kernel.ι (reduction f I F m) ≫ g = 0 := by
  have ha : powerAction f I F m ≫ g = 0 := by
    rw [← image.fac (powerAction f I F m), Category.assoc, hg, comp_zero]
  apply moduleHom_ext_affine
  intro U hU
  let : Module A Γ(F,U) := Module.compHom _ (baseSection f U).hom
  obtain ⟨e, he⟩ := affineReduction f I F m hU
  let : Module A Γ(N,U) := Module.compHom _ (baseSection f U).hom
  let p : Γ(F,U) →ₗ[A] Γ(N,U) :=
    { toFun := fun x => g.app U x
      map_add' := fun x y => map_add (g.app U).hom x y
      map_smul' := fun a x => Scheme.Modules.Hom.app_smul g (baseSection f U a) x }
  have kill : (I ^ m : Ideal A) • (⊤ : Submodule A Γ(F,U)) ≤ p.ker := by
    refine Submodule.smul_le.mpr fun a ha' x _ => ?_
    have hv := congrArg (fun t => Sigma.ι (fun _ : (I ^ m : Ideal A) => F) ⟨a, ha'⟩ ≫ t) ha
    simp only [powerAction, Sigma.ι_comp_desc_assoc, comp_zero] at hv
    exact congrArg (fun t : F ⟶ N => t.app U x) hv
  ext x
  let y : Γ(F,U) := (kernel.ι (reduction f I F m)).app U x
  have hy : (reduction f I F m).app U y = 0 :=
    congrArg (fun t => (Scheme.Modules.Hom.app t U) x) (kernel.condition (reduction f I F m))
  apply kill (show y ∈ (I ^ m : Ideal A) • (⊤ : Submodule A Γ(F,U)) from ?_)
  exact (Submodule.Quotient.mk_eq_zero _).mp ((he y).symm.trans ((congrArg e hy).trans (map_zero e)))

theorem thickeningComparison : Specs.GeoVolumeTwo.FormalFunctions.thickeningComparison.{u} := by
  intro A X f I F hF m
  let i := thickeningι f I m
  let : IsClosedImmersion i := thickeningIsClosedImmersion f I m
  let : F.IsQuasicoherent := coherent_isQuasicoherent hF
  constructor
  · let r := reduction f I F m
    let : Epi r := reductionEpi f I F m
    have hc : IsColimit (CokernelCofork.ofπ r (power_reduction f I F m)) := by
      refine CokernelCofork.IsColimit.ofπ' r _ (fun g hg => ?_)
      have h := kernel_reduction f I F m g hg
      exact ⟨Abelian.epiDesc r g h, Abelian.comp_epiDesc r g h⟩
    exact ⟨IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel _) hc,
      IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel (powerι f I F m))
        hc WalkingParallelPair.one⟩
  · obtain ⟨L, hL⟩ := ZCoh.affineComparison i ⊤
    exact ⟨L, hL _ (isQuasicoherent_pullback_of_affine i F)⟩

end GeoVolumeTwo.FormalFunctions
