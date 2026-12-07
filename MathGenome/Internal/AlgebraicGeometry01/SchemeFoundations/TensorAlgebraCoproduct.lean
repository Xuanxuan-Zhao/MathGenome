import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.TensorAlgebraCoproduct

open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)

namespace SchemeFoundations.TensorAlgebraCoproduct

open Specs.SchemeFoundations.TensorAlgebraCoproduct (extendScalars)

variable (R A B : Type*) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

theorem tensorProduct_structureFormulas :
    Specs.SchemeFoundations.TensorAlgebraCoproduct.structureFormulas R A B :=
  ⟨Algebra.TensorProduct.tmul_mul_tmul, rfl, fun _ => rfl, fun _ => rfl⟩

variable (C : Type*) [CommRing C] in
/-- The canonical insertions give the coproduct in commutative algebras. -/
theorem tensorProduct_coproduct [Algebra R C] :
    Specs.SchemeFoundations.TensorAlgebraCoproduct.coproduct R A B C := by
  intro u v
  let commute (a : A) (b : B) : Commute (u a) (v b) := mul_comm _ _
  refine ⟨Algebra.TensorProduct.lift u v commute, ?_, ?_, ?_, ?_⟩
  · exact Algebra.TensorProduct.lift_comp_includeLeft u v commute
  · exact Algebra.TensorProduct.lift_comp_includeRight' u v commute
  · exact Algebra.TensorProduct.lift_tmul u v commute
  · intro g hgA hgB
    apply Algebra.TensorProduct.ext
    · exact hgA.trans (Algebra.TensorProduct.lift_comp_includeLeft u v commute).symm
    · exact hgB.trans (Algebra.TensorProduct.lift_comp_includeRight' u v commute).symm

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable (S : Type*) [CommRing S] [Algebra R S]

private theorem extendScalars_tmul (f : A →ₐ[R] B) (a : A) (s : S) :
    extendScalars S f (a ⊗ₜ[R] s) = f a ⊗ₜ[R] s :=
  rfl

/-- The comparison intertwines the two coproduct insertions over the new base. -/
theorem tensorProduct_baseChangeComparison :
    Specs.SchemeFoundations.TensorAlgebraCoproduct.baseChangeComparison R A B S := by
  let swapFactors :
      (A ⊗[R] S) ⊗[S] (B ⊗[R] S) ≃ₐ[S] (S ⊗[R] A) ⊗[S] (S ⊗[R] B) :=
    Algebra.TensorProduct.congr
      (Algebra.TensorProduct.commRight R S A).symm (Algebra.TensorProduct.commRight R S B).symm
  let e := swapFactors.trans <|
    (Algebra.TensorProduct.cancelBaseChange R S S (S ⊗[R] A) B).trans <|
    (Algebra.TensorProduct.assoc R R S S A B).trans (Algebra.TensorProduct.commRight R S (A ⊗[R] B))
  have he (a : A) (b : B) (s t : S) :
      e ((a ⊗ₜ[R] s) ⊗ₜ[S] (b ⊗ₜ[R] t)) = (a ⊗ₜ[R] b) ⊗ₜ[R] (s * t) := by
    simp only [e, swapFactors, AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply,
      Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.commRight_symm_tmul,
      Algebra.TensorProduct.cancelBaseChange_tmul, TensorProduct.smul_tmul',
      Algebra.TensorProduct.assoc_tmul, Algebra.TensorProduct.commRight_tmul, smul_eq_mul,
      mul_comm t s]
  refine ⟨e, ?_, ?_, he⟩
  · apply AlgHom.restrictScalars_injective R
    apply Algebra.TensorProduct.ext'
    intro a s
    change e ((a ⊗ₜ[R] s) ⊗ₜ[S] (1 : B ⊗[R] S)) =
      extendScalars S (includeLeft : A →ₐ[R] A ⊗[R] B) (a ⊗ₜ[R] s)
    rw [Algebra.TensorProduct.one_def, he, mul_one, extendScalars_tmul, Algebra.TensorProduct.includeLeft_apply]
  · apply AlgHom.restrictScalars_injective R
    apply Algebra.TensorProduct.ext'
    intro b t
    change e ((1 : A ⊗[R] S) ⊗ₜ[S] (b ⊗ₜ[R] t)) =
      extendScalars S (includeRight : B →ₐ[R] A ⊗[R] B) (b ⊗ₜ[R] t)
    rw [Algebra.TensorProduct.one_def, he, one_mul, extendScalars_tmul, Algebra.TensorProduct.includeRight_apply]

variable (C : Type*) [CommRing C] [Algebra S C]

/-- Extension of scalars preserves this coproduct for arbitrary commutative bases. -/
theorem tensorProduct_baseChangedCoproduct :
    Specs.SchemeFoundations.TensorAlgebraCoproduct.baseChangedCoproduct R A B S C := by
  intro u v
  obtain ⟨e, heA, heB, _⟩ := tensorProduct_baseChangeComparison R A B S
  obtain ⟨f, hfA, hfB, _, hUnique⟩ :=
    tensorProduct_coproduct S (A ⊗[R] S) (B ⊗[R] S) C u v
  refine ⟨f.comp e.symm.toAlgHom, ⟨?_, ?_⟩, ?_⟩
  · rw [← heA, ← AlgHom.comp_assoc, AlgHom.comp_assoc f _ _, AlgEquiv.symm_comp,
      AlgHom.comp_id, hfA]
  · rw [← heB, ← AlgHom.comp_assoc, AlgHom.comp_assoc f _ _, AlgEquiv.symm_comp,
      AlgHom.comp_id, hfB]
  · intro g hg
    have hge : g.comp e.toAlgHom = f :=
      hUnique _ (by rw [AlgHom.comp_assoc, heA, hg.1]) (by rw [AlgHom.comp_assoc, heB, hg.2])
    rw [← hge, AlgHom.comp_assoc, AlgEquiv.comp_symm, AlgHom.comp_id]

end SchemeFoundations.TensorAlgebraCoproduct
