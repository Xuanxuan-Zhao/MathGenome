import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteLocallyFreeDualTensor
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFrameAffine
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.QCoh
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeDifferentialRamification
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry TensorProduct
open Specs.SchemeFoundations.RepresentableProjectivePoints
open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)
open Specs.GeoVolumeTwo.EtaLineSections
open private affine_pullback_sections from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeDifferentialRamification
open private affineSectionEquiv from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.QuasiCoherentAffineTest
open private shrink from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.QCoh
universe u
noncomputable section
namespace GeoVolumeTwo.EtaFrameAffine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {A B : CommRingCat.{u}} {X Y : Scheme.{u}}

/-- The quotient by the extended ideal already factors through the pullback. -/
lemma nilpotentOfCartesian {R S : CommRingCat.{u}} {φ : A ⟶ B}
    (hs : Function.Surjective φ.hom) (hn : IsNilpotent (RingHom.ker φ.hom))
    (f : R ⟶ S) {p : Spec R ⟶ Spec A} {q : Spec S ⟶ Spec B}
    (H : IsPullback (Spec.map f) q p (Spec.map φ)) :
    IsNilpotent (RingHom.ker f.hom) := by
  obtain ⟨a, rfl⟩ := Spec.map_surjective p
  let I := Ideal.map a.hom (RingHom.ker φ.hom)
  let D := CommRingCat.of (R ⧸ I)
  let m : R ⟶ D := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let l := Ideal.Quotient.lift (RingHom.ker φ.hom) (m.hom.comp a.hom)
    (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx))
  let b : B ⟶ D := CommRingCat.ofHom
    (l.comp (RingHom.quotientKerEquivOfSurjective hs).symm.toRingHom)
  have hw : a ≫ m = φ ≫ b := by
    ext x
    change m.hom (a.hom x) = l ((RingHom.quotientKerEquivOfSurjective hs).symm (φ.hom x))
    rw [RingHom.quotientKerEquivOfSurjective_symm_apply]
    rfl
  have hc : Spec.map m ≫ Spec.map a = Spec.map b ≫ Spec.map φ := by
    rw [← Spec.map_comp, ← Spec.map_comp, hw]
  obtain ⟨d, hd⟩ := Spec.map_surjective (H.lift _ _ hc)
  have he : f ≫ d = m := Spec.map_injective (by rw [Spec.map_comp, hd, H.lift_fst])
  have hk : RingHom.ker f.hom ≤ I := by
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change m.hom x = 0
    rw [← he]
    change d.hom (f.hom x) = 0
    rw [RingHom.mem_ker.mp hx, map_zero]
  obtain ⟨n, hn⟩ := hn
  refine ⟨n, le_bot_iff.mp ((pow_le_pow_left' hk n).trans ?_)⟩
  change (Ideal.map a.hom (RingHom.ker φ.hom)) ^ n ≤ ⊥
  rw [← Ideal.map_pow, hn, Ideal.zero_eq_bot, Ideal.map_bot]

lemma tensorKernel {R S M : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] (hs : Function.Surjective (algebraMap R S))
    (x : M) (hx : (1 : S) ⊗ₜ[R] x = 0) :
    x ∈ RingHom.ker (algebraMap R S) • (⊤ : Submodule R M) := by
  let I := RingHom.ker (algebraMap R S)
  let e : (R ⧸ I) ≃ₐ[R] S :=
    Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R S) hs
  have h := congrArg (TensorProduct.congr e.symm.toLinearEquiv (LinearEquiv.refl R M)) hx
  rw [TensorProduct.congr_tmul, map_zero, LinearEquiv.refl_apply,
    AlgEquiv.toLinearEquiv_apply, map_one] at h
  apply (Submodule.Quotient.mk_eq_zero _).mp
  rw [← TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I x, h, map_zero]


lemma finiteProjective (G : X.Modules) (hg : IsFiniteLocallyFree G)
    {U : X.Opens} (hu : IsAffineOpen U) :
    Module.Finite Γ(X,U) Γ(G,U) ∧ Module.Projective Γ(X,U) Γ(G,U) := by
  have := SchemeFoundations.FiniteLocallyFreeDualTensor.finiteLocallyFree_isQuasicoherent G hg
  let j := hu.fromSpec
  let R := Γ(X,U)
  let M := (moduleSpecΓFunctor (R := R)).obj (G.restrict j)
  let α : tilde M ≅ G.restrict j := asIso (G.restrict j).fromTildeΓ
  have hl : IsFiniteLocallyFree (tilde M) := by
    intro x
    obtain ⟨W,hx,n,hw⟩ := hg (j x)
    let V := j ⁻¹ᵁ W
    have h : Set.range (V.ι ≫ j) ⊆ Set.range W.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨y,rfl⟩
      exact y.property
    obtain ⟨d⟩ := shrink (E := G) (d := n) h hw
    exact ⟨V,hx,n,⟨(Scheme.Modules.restrictFunctor V.ι).mapIso α ≪≫
      ((Scheme.Modules.restrictFunctorComp V.ι j).app G).symm ≪≫ d⟩⟩
  obtain ⟨hf,hp⟩ := (QCoh.finiteFree R M).mp hl
  let e : M ≃ₗ[R] Γ(G,U) := affineSectionEquiv G hu
  exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv e⟩

lemma chartNil {φ : A ⟶ B} {p : X ⟶ Spec A}
    (hs : Function.Surjective φ.hom) (hn : IsNilpotent (RingHom.ker φ.hom))
    (T : BaseExtension p φ) {U : X.Opens} (hu : IsAffineOpen U)
    (hv : IsAffineOpen (T.projection ⁻¹ᵁ U)) :
    IsNilpotent (RingHom.ker (T.projection.appLE U _ le_rfl).hom) := by
  have h := IsOpenImmersion.isPullback (Spec.map (T.projection.appLE U _ le_rfl))
    hv.fromSpec hu.fromSpec T.projection
    (IsAffineOpen.SpecMap_appLE_fromSpec T.projection hu hv le_rfl).symm
    (by rw [hu.opensRange_fromSpec, hv.opensRange_fromSpec])
  exact nilpotentOfCartesian hs hn _ (h.paste_vert T.cartesian)

open private pullbackSection_res from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors
open SchemeFoundations.LineBundleSpecs (restrictSection)

theorem reduction : Specs.GeoVolumeTwo.EtaFrameAffine.reduction.{u} := by
  intro A B _ _ _ _ φ hs hn T G hg F e r v w hred U V h hu
  subst V
  have hi : IsClosedImmersion T.projection :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) T.cartesian.flip
      (IsClosedImmersion.spec_of_surjective φ hs)
  let V := T.projection ⁻¹ᵁ U
  have hv : IsAffineOpen V := hu.preimage T.projection
  let f := (T.projection.appLE U V le_rfl).hom
  have hf : Function.Surjective f := by
    have h := T.projection.app_surjective U hu
    rw [Scheme.Hom.app_eq_appLE] at h
    exact h
  obtain ⟨hfin,hproj⟩ := finiteProjective G hg hu
  refine ⟨hfin,hproj,hf,chartNil hs hn T hu hv,?_⟩
  have hq := SchemeFoundations.FiniteLocallyFreeDualTensor.finiteLocallyFree_isQuasicoherent G hg
  let := f.toAlgebra
  obtain ⟨d,hd⟩ := affine_pullback_sections T.projection G hq hv hu le_rfl
  let g : Γ(G,U) →+ Γ(F,V) :=
    { toFun := fun x => e.hom.app V (d (1 ⊗ₜ x))
      map_zero' := by rw [TensorProduct.tmul_zero, map_zero, map_zero]
      map_add' := by intro x y; rw [TensorProduct.tmul_add, map_add, map_add] }
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x hx
    apply tensorKernel (R := Γ((line A).left,U)) (S := Γ(T.scheme,V)) hf x
    apply d.injective
    apply (ConcreteCategory.bijective_of_isIso (e.hom.app V)).1
    rw [map_zero, map_zero]
    exact hx
  · intro a x
    change e.hom.app V (d (1 ⊗ₜ (a • x))) = f a • e.hom.app V (d (1 ⊗ₜ x))
    rw [← Scheme.Modules.Hom.app_smul, ← map_smul, ← TensorProduct.smul_tmul,
      TensorProduct.smul_tmul', Algebra.smul_def]
    rfl
  · intro j
    change e.hom.app V (d (1 ⊗ₜ restrictSection (homOfLE le_top) (w j))) = _
    have hid (x : Γ(T.coefficient G,V)) :
        restrictSection (homOfLE (le_refl V)) x = x := by
      change (T.coefficient G).presheaf.map (𝟙 (Opposite.op V)) x = x
      rw [CategoryTheory.Functor.map_id]
      rfl
    rw [hd, hid, pullbackSection_res, ← hred]
    exact PresheafOfModules.naturality_apply e.hom.val (homOfLE (le_top : V ≤ ⊤)).op
      (pullSection T.projection (w j))

end GeoVolumeTwo.EtaFrameAffine
