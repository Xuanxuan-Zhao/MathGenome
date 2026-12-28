import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.AbelianTest
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C04_02
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

open CategoryTheory CategoryTheory.Limits

namespace JointFoundations.FND08

universe v u v' u'

theorem leftModulesAbelian (R : Type u) [Ring R] :
    Nonempty (Abelian (ModuleCat.{v} R)) :=
  ⟨ModuleCat.abelian⟩

/-- Applied to the kernel and range, this supplies the concrete coimage and image. -/
theorem submoduleQuotientPair {R : Type u} [Ring R] {M : ModuleCat.{v} R}
    (S : Submodule R M) :
    ShortExactPair (ModuleCat.ofHom S.subtype) (ModuleCat.ofHom S.mkQ) := by
  let i := ModuleCat.ofHom S.subtype
  let p := ModuleCat.ofHom S.mkQ
  have h : Function.Exact i.hom p.hom := LinearMap.exact_subtype_mkQ S
  exact ⟨by ext x; exact h.apply_apply_eq_zero x,
    ⟨ModuleCat.isLimitKernelFork i p h S.subtype_injective⟩,
    ⟨ModuleCat.isColimitCokernelCofork i p h S.mkQ_surjective⟩⟩

theorem moduleFactorization {R : Type u} [Ring R] {M N : ModuleCat.{v} R} (f : M ⟶ N) :
    Nonempty (IsLimit (ModuleCat.kernelCone f)) ∧
    Nonempty (IsColimit (ModuleCat.cokernelCocone f)) ∧
    ∃ e : ModuleCat.of R (M ⧸ f.hom.ker) ≅ ModuleCat.of R f.hom.range,
      ModuleCat.ofHom f.hom.ker.mkQ ≫ e.hom ≫ ModuleCat.ofHom f.hom.range.subtype = f ∧
      ∀ x : M, (e.hom (f.hom.ker.mkQ x) : f.hom.range).val = f x := by
  refine ⟨⟨ModuleCat.kernelIsLimit f⟩, ⟨ModuleCat.cokernelIsColimit f⟩,
    (LinearMap.quotKerEquivRange f.hom).toModuleIso, ?_, fun x => rfl⟩
  ext x
  rfl

theorem shortExactPair_iff {C : Type u} [Category.{v} C] [Abelian C]
    (S : ShortComplex C) : ShortExactPair S.f S.g ↔ S.ShortExact := by
  constructor
  · rintro ⟨_, hk, hc⟩
    obtain ⟨he, hm⟩ := S.exact_and_mono_f_iff_f_is_kernel.mpr hk
    exact ShortComplex.ShortExact.mk' he hm (S.exact_and_epi_g_iff_g_is_cokernel.mpr hc).2
  · intro h
    exact ⟨S.zero, ⟨h.fIsKernel⟩, ⟨h.gIsCokernel⟩⟩

theorem exactIffPreservesPairs {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive] :
    IsExactFunctor F ↔ ∀ {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z),
      ShortExactPair i p → ShortExactPair (F.map i) (F.map p) := by
  -- The two TFAEs extend preservation from short exact sequences to
  -- arbitrary arrows via the coimage projection and image inclusion respectively.
  have left := (Functor.preservesFiniteLimits_tfae F).out 3 1
  have right := (Functor.preservesFiniteColimits_tfae F).out 3 1
  constructor
  · rintro ⟨hk, hc⟩ X Y Z i p h
    let S := ShortComplex.mk i p h.choose
    have hs := (shortExactPair_iff S).mp h
    obtain ⟨he, hm⟩ := left.mp hk S hs
    exact (shortExactPair_iff (S.map F)).mpr
      (ShortComplex.ShortExact.mk' he hm (right.mp hc S hs).2)
  · intro h
    have H (S : ShortComplex C) (hs : S.ShortExact) : (S.map F).ShortExact :=
      (shortExactPair_iff (S.map F)).mp (h S.f S.g ((shortExactPair_iff S).mpr hs))
    exact ⟨left.mpr fun S hs => ⟨(H S hs).exact, (H S hs).mono_f⟩,
      right.mpr fun S hs => ⟨(H S hs).exact, (H S hs).epi_g⟩⟩

end JointFoundations.FND08
