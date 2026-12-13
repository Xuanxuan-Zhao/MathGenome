import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaSpreadRegularElement
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.GenericFreeness
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section
open scoped TensorProduct nonZeroDivisors
open TensorProduct
universe u
namespace GeoVolumeTwo
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

private lemma freeOpen (R A : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing A] [Algebra R A] [Algebra.FiniteType R A] :
    ∃ s : R, s ≠ 0 ∧ Module.Free (Localization.Away s) (Localization.Away s ⊗[R] A) := by
  obtain ⟨s, hs, h⟩ := SchemeFoundations.genericFreeness R A A
  refine ⟨s, hs, ?_⟩
  have he : Module.compHom A (algebraMap R A) = (inferInstance : Module R A) :=
    Module.ext' _ _ fun r a => (Algebra.smul_def r a).symm
  rw [he] at h
  have : Module.Free (Localization.Away s) (LocalizedModule (Submonoid.powers s) A) := h
  exact Module.Free.of_equiv (IsLocalizedModule.isBaseChange (Submonoid.powers s)
    (Localization.Away s) (LocalizedModule.mkLinearMap (Submonoid.powers s) A)).equiv.symm

private lemma splitAfterChange {Q : Type u} [AddCommGroup Q] [Module R Q]
    (f : A →ₗ[R] A) (g : A →ₗ[R] Q) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hex : Function.Exact f g)
    (S L : Type u) [CommRing S] [Algebra R S] [Module.Flat R S]
    [Module.Free S (S ⊗[R] Q)] [Field L] [Algebra R L] [Algebra S L]
    [IsScalarTower R S L] : Function.Injective (f.baseChange L) := by
  have hi : Function.Injective (f.baseChange S) :=
    Module.Flat.lTensor_preserves_injective_linearMap f hf
  have hs : Function.Surjective (g.baseChange S) := LinearMap.lTensor_surjective S hg
  have he : Function.Exact (f.baseChange S) (g.baseChange S) := lTensor_exact S hex hg
  obtain ⟨p, hp⟩ := ((he.split_tfae hi hs).out 1 2).mp
    ((g.baseChange S).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs))
  have hj : Function.Injective ((f.baseChange S).baseChange L) := by
    apply LinearMap.injective_of_comp_eq_id _ (p.baseChange L)
    rw [← LinearMap.baseChange_comp, hp, LinearMap.baseChange_id]
  rw [LinearMap.baseChange_baseChange] at hj
  let e := AlgebraTensorModule.cancelBaseChange R S L L A
  intro x y h
  apply e.symm.injective
  apply hj
  change e.symm (f.baseChange L (e (e.symm x))) = e.symm (f.baseChange L (e (e.symm y)))
  rw [e.apply_symm_apply, e.apply_symm_apply, h]

private lemma localizationInjective (L : Type u) [Field L] [Algebra R L] (t : A)
    (hi : Function.Injective ((LinearMap.mul R A t).baseChange L)) :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id L L)
      (IsScalarTower.toAlgHom R A (Localization.Away t))) := by
  let c := (1 : L) ⊗ₜ[R] t
  have hm (x : L ⊗[R] A) : (LinearMap.mul R A t).baseChange L x = c * x := by
    induction x using TensorProduct.inductionOn with
    | tmul l a =>
      rw [LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rfl
    | add x y hx hy => rw [map_add, hx, hy, mul_add]
  have reg (x : L ⊗[R] A) (h : c * x = 0) : x = 0 := hi (by rw [hm, h, map_zero])
  have hc : c ∈ (L ⊗[R] A)⁰ :=
    mem_nonZeroDivisors_iff.mpr ⟨reg, fun x h => reg x ((mul_comm c x).trans h)⟩
  let e := IsLocalization.Away.tensorProductEquivTMulRight R L t (Localization.Away t)
  let j := Algebra.TensorProduct.map (AlgHom.id L L)
    (IsScalarTower.toAlgHom R A (Localization.Away t))
  have he (x : L ⊗[R] A) : e (j x) = algebraMap _ (Localization.Away c) x := by
    induction x using TensorProduct.inductionOn with
    | tmul l a =>
      exact IsLocalization.Away.tensorProductEquivTMulRight_tmul A t (Localization.Away t) l a
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  intro x y h
  apply IsLocalization.injective (Localization.Away c) (Submonoid.powers_le.mpr hc)
  rw [← he, ← he]
  exact congrArg e h

private lemma nontrivialFiber [IsDomain R] [Module.Flat R A] [Nontrivial A]
    (s : R) (hs : s ≠ 0)
    [Module.Free (Localization.Away s) (Localization.Away s ⊗[R] A)]
    (L : Type u) [Field L] [Algebra R L] (h : algebraMap R L s ≠ 0) :
    Nontrivial (L ⊗[R] A) := by
  let S := Localization.Away s
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr
    (IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors hs))
  have : Nontrivial (S ⊗[R] A) := (Module.Flat.tensorProduct_mk_injective R A S).nontrivial
  let : Algebra S L := (IsLocalization.Away.lift (S := S) s (isUnit_iff_ne_zero.mpr h)).toAlgebra
  have : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun r =>
    (IsLocalization.Away.lift_eq (S := S) s (isUnit_iff_ne_zero.mpr h) r).symm
  exact (AlgebraTensorModule.cancelBaseChange R S L L A).symm.toEquiv.nontrivial

/-- After shrinking, the open where t is invertible detects equality on
every field fibre, and the fibres are nonempty. -/
theorem spreadRegularElement (R A : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing A] [Algebra R A] [Algebra.Smooth R A]
    [IsDomain (FractionRing R ⊗[R] A)] (t : A)
    (ht : (1 : FractionRing R) ⊗ₜ[R] t ≠ 0) :
    ∃ s : R, s ≠ 0 ∧ ∀ (L : Type u) [Field L] [Algebra R L],
      algebraMap R L s ≠ 0 → Nontrivial (L ⊗[R] A) ∧
      Function.Injective (Algebra.TensorProduct.map (AlgHom.id L L)
        (IsScalarTower.toAlgHom R A (Localization.Away t))) := by
  have hA : Nontrivial A := ⟨t, 0, fun h => ht (by rw [h, tmul_zero])⟩
  let f := LinearMap.mul R A t
  have hf : Function.Injective f := by
    intro a b hab
    apply Module.Flat.tensorProduct_mk_injective R A (FractionRing R)
    apply mul_left_cancel₀ ht
    change _ * ((1 : FractionRing R) ⊗ₜ[R] a) = _ * ((1 : FractionRing R) ⊗ₜ[R] b)
    change t * a = t * b at hab
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hab]
  let I : Ideal A := Ideal.span {t}
  let g := (Ideal.Quotient.mkₐ R I).toLinearMap
  have hex : Function.Exact f g := by
    intro a
    change Ideal.Quotient.mk I a = 0 ↔ ∃ b, t * b = a
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact exists_congr fun b => eq_comm
  obtain ⟨r, hr, hrA⟩ := freeOpen R A
  obtain ⟨s, hs, hsQ⟩ := freeOpen R (A ⧸ I)
  refine ⟨r * s, mul_ne_zero hr hs, fun L _ _ h => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at h
  refine ⟨nontrivialFiber r hr L h.1, localizationInjective L t ?_⟩
  let S := Localization.Away s
  let : Algebra S L := (IsLocalization.Away.lift (S := S) s (isUnit_iff_ne_zero.mpr h.2)).toAlgebra
  have : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun x =>
    (IsLocalization.Away.lift_eq (S := S) s (isUnit_iff_ne_zero.mpr h.2) x).symm
  exact splitAfterChange f g hf (Ideal.Quotient.mkₐ_surjective R I) hex S L

end GeoVolumeTwo
