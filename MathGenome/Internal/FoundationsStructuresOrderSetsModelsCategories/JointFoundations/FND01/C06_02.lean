import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.C06_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.Transport
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.QuotientOperations
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.C01_04

open UniversalAlgebra UniversalAlgebra.QuotientAlgebraSpec

universe s u v

namespace JointFoundations.FND01.Transport

variable {S : Signature.{s}} {X : Type u} {Y : Type v} (e : X ≃ Y) (A : Algebra S X)

theorem closedSubsets :
    ∃ F : Subuniverse A ≃ Subuniverse (operations e A),
      (∀ U, (F U).val = e '' U.val) ∧
      (∀ V, (F.symm V).val = e ⁻¹' V.val) ∧
      (∀ U V, U.val ⊆ V.val → (F U).val ⊆ (F V).val) ∧
      (∀ U V, U.val ⊆ V.val → (F.symm U).val ⊆ (F.symm V).val) := by
  let direct : Subuniverse A → Subuniverse (operations e A) := fun U =>
    ⟨e '' U.val, by
      intro f y hy
      refine ⟨A.op f (e.symm ∘ y), U.property f _ ?_, rfl⟩
      intro i
      obtain ⟨x, hx, hxy⟩ := hy i
      simpa only [Function.comp_apply, ← hxy, Equiv.symm_apply_apply] using hx⟩
  let inverse : Subuniverse (operations e A) → Subuniverse A := fun V =>
    ⟨e ⁻¹' V.val, by
      intro f x hx
      change e (A.op f x) ∈ V.val
      rw [(operationsIff e A _).mp rfl f x]
      exact V.property f _ hx⟩
  refine ⟨⟨direct, inverse, fun U => Subtype.ext (Set.preimage_image_eq U.val e.injective),
    fun V => Subtype.ext (Set.image_preimage_eq V.val e.surjective)⟩,
    fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · exact fun _ _ h => Set.image_mono h
  · exact fun _ _ h => Set.preimage_mono h

private theorem class_op {M : Algebra S X} (R : Congruence M) (f : S.Symbol)
    (x : Fin (S.arity f) → X) :
    (quotientAlgebraValue R).op f (Quotient.mk R.toSetoid ∘ x) =
      Quotient.mk R.toSetoid (M.op f x) :=
  ((quotientMapValue R).map_op' f x).symm

theorem compatibleQuotients (R : Congruence A) :
    ∃ T : Congruence (operations e A), T.r = Relations.transport e R.r ∧
      ∃ E : AlgIso (quotientAlgebraValue R) (quotientAlgebraValue T),
        (∀ x, E (Quotient.mk R.toSetoid x) = Quotient.mk T.toSetoid (e x)) ∧
        (∀ y, E.toEquiv.symm (Quotient.mk T.toSetoid y) = Quotient.mk R.toSetoid (e.symm y)) := by
  let T : Congruence (operations e A) :=
    { r := Relations.transport e R.r
      iseqv := ⟨fun y => R.iseqv.refl (e.symm y),
        fun h => R.iseqv.symm h, fun h k => R.iseqv.trans h k⟩
      compatible := by
        intro f a b h
        simp only [Relations.transport, operations, Equiv.symm_apply_apply]
        exact R.compatible f (e.symm ∘ a) (e.symm ∘ b) h }
  let F : Quotient R.toSetoid ≃ Quotient T.toSetoid :=
    { toFun := Quotient.lift (fun x => Quotient.mk T.toSetoid (e x)) (by
        intro x y h
        apply Quotient.sound
        change R.r (e.symm (e x)) (e.symm (e y))
        simpa only [Equiv.symm_apply_apply] using h)
      invFun := Quotient.lift (fun y => Quotient.mk R.toSetoid (e.symm y))
        (fun _ _ h => Quotient.sound h)
      left_inv := fun q => Quotient.inductionOn q fun x =>
        congrArg (Quotient.mk R.toSetoid) (e.symm_apply_apply x)
      right_inv := fun q => Quotient.inductionOn q fun y =>
        congrArg (Quotient.mk T.toSetoid) (e.apply_symm_apply y) }
  refine ⟨T, rfl, ⟨F, ?_⟩, fun _ => rfl, fun _ => rfl⟩
  intro f q
  obtain ⟨x, rfl⟩ := QuotientOperations.tuple_surjective R.toSetoid (S.arity f) q
  change F ((quotientAlgebraValue R).op f (Quotient.mk R.toSetoid ∘ x)) =
    (quotientAlgebraValue T).op f (Quotient.mk T.toSetoid ∘ (e ∘ x))
  rw [class_op, class_op]
  exact congrArg (Quotient.mk T.toSetoid) ((operationsIff e A _).mp rfl f x)

end JointFoundations.FND01.Transport
