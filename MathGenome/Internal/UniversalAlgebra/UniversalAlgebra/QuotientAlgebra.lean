import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.QuotientAlgebra

universe s u

namespace UniversalAlgebra.Congruence

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A}

/-- The induced algebra on the quotient set of a congruence. -/
def quotientAlgebra (θ : Congruence M) : Algebra S (Quotient θ.toSetoid) where
  op σ q := Quotient.finLiftOn (S := fun _ => θ.toSetoid) q
    (fun a => Quotient.mk θ.toSetoid (M.op σ a))
    (fun a b h => Quotient.sound (θ.compatible σ a b h))

@[simp]
theorem quotientAlgebra_op_mk (θ : Congruence M) (σ : S.Symbol)
    (a : Fin (S.arity σ) → A) :
    θ.quotientAlgebra.op σ (fun i => Quotient.mk θ.toSetoid (a i)) =
      Quotient.mk θ.toSetoid (M.op σ a) := by
  unfold quotientAlgebra
  simp only [Quotient.finLiftOn_mk]

/-- The class map as a homomorphism to the induced algebra. -/
def quotientMap (θ : Congruence M) : Hom M θ.quotientAlgebra where
  toFun := Quotient.mk θ.toSetoid
  map_op' σ a := (θ.quotientAlgebra_op_mk σ a).symm

@[simp]
theorem quotientMap_apply (θ : Congruence M) (a : A) :
    θ.quotientMap a = Quotient.mk θ.toSetoid a :=
  rfl

theorem quotientMap_surjective (θ : Congruence M) : Function.Surjective θ.quotientMap :=
  Quotient.mk_surjective

theorem quotientMap_eq_iff (θ : Congruence M) (a b : A) :
    θ.quotientMap a = θ.quotientMap b ↔ θ a b :=
  Quotient.eq

/-- An interpretation on the quotient set is forced by preservation under the class map. -/
theorem quotientAlgebra_unique (θ : Congruence M) {N : Algebra S (Quotient θ.toSetoid)}
    (f : Hom M N) (hf : ∀ a, f a = Quotient.mk θ.toSetoid a) :
    N = θ.quotientAlgebra := by
  suffices h : N.op = θ.quotientAlgebra.op by
    exact congrArg (fun op => (⟨op⟩ : Algebra S (Quotient θ.toSetoid))) h
  funext σ q
  refine Quotient.induction_on_fintype_pi (S := fun _ => θ.toSetoid) q (fun a => ?_)
  rw [θ.quotientAlgebra_op_mk]
  have h : N.op σ (fun i => f (a i)) = f (M.op σ a) := (f.map_op' σ a).symm
  simpa only [hf] using h

theorem quotient_nonempty (θ : Congruence M) (hA : Nonempty A) :
    Nonempty (Quotient θ.toSetoid) :=
  hA.map θ.quotientMap

theorem quotient_one_element_of_total (θ : Congruence M) (hA : Nonempty A)
    (hθ : ∀ a b : A, θ a b) :
    Nonempty (Quotient θ.toSetoid) ∧ Subsingleton (Quotient θ.toSetoid) := by
  refine ⟨θ.quotient_nonempty hA, ⟨?_⟩⟩
  intro x y
  obtain ⟨a, rfl⟩ := θ.quotientMap_surjective x
  obtain ⟨b, rfl⟩ := θ.quotientMap_surjective y
  exact (θ.quotientMap_eq_iff a b).mpr (hθ a b)

end UniversalAlgebra.Congruence
