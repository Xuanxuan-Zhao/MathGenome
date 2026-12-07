import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.WeakNullstellensatz
import Mathlib.RingTheory.Jacobson.Ring

namespace SchemeFoundations.WeakNullstellensatz

universe u v

open Ideal

theorem maximal_quotient_finite :
    Specs.SchemeFoundations.WeakNullstellensatz.maximal_quotient_finite.{u, v} := by
  intro k A _ _ _ _ m hm
  let : m.IsMaximal := hm
  let := Ideal.Quotient.field m
  exact finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)

theorem maximal_quotient_algebraMap_bijective :
    Specs.SchemeFoundations.WeakNullstellensatz.maximal_quotient_algebraMap_bijective.{u, v} := by
  intro k A _ _ _ _ _ m hm
  let : m.IsMaximal := hm
  let := Ideal.Quotient.field m
  have := maximal_quotient_finite k A m hm
  have : Algebra.IsIntegral k (A ⧸ m) := Algebra.IsIntegral.of_finite k (A ⧸ m)
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

private theorem algHom_eq_of_ker_eq {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {f g : A →ₐ[k] k} (h : RingHom.ker f.toRingHom = RingHom.ker g.toRingHom) : f = g := by
  ext a
  have hmem : a - algebraMap k A (f a) ∈ RingHom.ker f.toRingHom := by
    rw [RingHom.mem_ker]
    change f (a - algebraMap k A (f a)) = 0
    rw [map_sub, f.commutes, Algebra.algebraMap_self_apply, sub_self]
  rw [h, RingHom.mem_ker] at hmem
  change g (a - algebraMap k A (f a)) = 0 at hmem
  rw [map_sub, g.commutes, Algebra.algebraMap_self_apply, sub_eq_zero] at hmem
  exact hmem.symm

theorem algHom_maximalSpectrum :
    Specs.SchemeFoundations.WeakNullstellensatz.algHom_maximalSpectrum.{u, v} := by
  intro k A _ _ _ _ _
  let kernel (f : A →ₐ[k] k) : MaximalSpectrum A :=
    ⟨RingHom.ker f.toRingHom, RingHom.ker_isMaximal_of_surjective f.toRingHom
      (fun c => ⟨algebraMap k A c, f.commutes c⟩)⟩
  let residueEquiv (m : MaximalSpectrum A) : k ≃ₐ[k] A ⧸ m.asIdeal :=
    AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ m.asIdeal))
      (maximal_quotient_algebraMap_bijective k A m.asIdeal m.isMaximal)
  let lift (m : MaximalSpectrum A) : A →ₐ[k] k :=
    (residueEquiv m).symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m.asIdeal)
  have right_inv (m : MaximalSpectrum A) : kernel (lift m) = m := by
    apply MaximalSpectrum.ext
    apply Ideal.ext
    intro a
    rw [RingHom.mem_ker]
    change (residueEquiv m).symm (Ideal.Quotient.mk m.asIdeal a) = 0 ↔ a ∈ m.asIdeal
    rw [map_eq_zero_iff _ (residueEquiv m).symm.injective, Ideal.Quotient.eq_zero_iff_mem]
  have left_inv (f : A →ₐ[k] k) : lift (kernel f) = f :=
    algHom_eq_of_ker_eq (congrArg MaximalSpectrum.asIdeal (right_inv (kernel f)))
  exact ⟨⟨kernel, lift, left_inv, right_inv⟩, fun _ => rfl,
    fun m => ⟨residueEquiv m, fun _ => rfl, rfl⟩⟩

theorem point_maximalSpectrum :
    Specs.SchemeFoundations.WeakNullstellensatz.point_maximalSpectrum.{u} := by
  intro k _ _ n
  let evalEquiv : (Fin n → k) ≃ (MvPolynomial (Fin n) k →ₐ[k] k) :=
    { toFun := MvPolynomial.aeval
      invFun := fun f i => f (MvPolynomial.X i)
      left_inv := fun x => funext (MvPolynomial.aeval_X x)
      right_inv := fun f => (MvPolynomial.aeval_unique f).symm }
  obtain ⟨e, he, _⟩ := algHom_maximalSpectrum k (MvPolynomial (Fin n) k)
  exact ⟨evalEquiv.trans e, fun x => he (MvPolynomial.aeval x)⟩

end SchemeFoundations.WeakNullstellensatz
