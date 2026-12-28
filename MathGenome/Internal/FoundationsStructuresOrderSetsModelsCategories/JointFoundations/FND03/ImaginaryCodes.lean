import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ImaginaryCodes

open FirstOrder FirstOrder.Language
open JointFoundations.FND03.Sorted
universe u v w z

namespace JointFoundations.FND03.Imaginary

/-- Uniform in the real model, hence in particular available on all models
of any complete theory with infinite models. -/
def expand (L : Language.{u,v}) (M : Type w) [L.Structure M] [Nonempty M] :
    Sorted.Model.{max u v,max u v,w} (signature L) :=
  expansion L M

variable {L : Language.{u,v}} {M : Type w} [L.Structure M]

def canonical (p : Template L) (b : Fin p.params → M) : Code p M :=
  Quotient.mk (sameSet p M) b

def member (p : Template L) (c : Code p M) (x : Fin p.objects → M) : Prop :=
  decode p c x

theorem code_eq (p : Template L) (b c : Fin p.params → M) :
    project p b = project p c ↔ ∀ x, p.formula.Realize (Sum.elim x b) ↔
      p.formula.Realize (Sum.elim x c) :=
  @Quotient.eq _ (sameSet p M) b c

theorem code_surjective (p : Template L) : Function.Surjective (project (M := M) p) := by
  intro c
  exact Quotient.exists_rep c

theorem member_project (p : Template L) (b : Fin p.params → M) (x : Fin p.objects → M) :
    x ∈ decode p (project p b) ↔ p.formula.Realize (Sum.elim x b) :=
  Iff.rfl

/-- The fibers of an equivalence relation are exactly its classes.
This realizes every real definable equivalence quotient in the signature. -/
theorem equivalence_code {n : ℕ} (E : L.Formula (Fin n ⊕ Fin n))
    (h : Equivalence (fun x y : Fin n → M => E.Realize (Sum.elim x y))) (b c : Fin n → M) :
    project ⟨n,n,E⟩ b = project ⟨n,n,E⟩ c ↔ E.Realize (Sum.elim b c) := by
  rw [code_eq]
  exact ⟨fun e => (e b).mp (h.refl b),
    fun e _ => ⟨fun a => h.trans a e, fun a => h.trans a (h.symm e)⟩⟩

variable [Nonempty M]

def aclEq (A : Set (Point L M)) : Set (Point L M) :=
  {b | ∃ φ, b.2 ∈ solutions A b.1 φ ∧ (solutions A b.1 φ).Finite}

variable {I : Type z}

def typeOfTuple (A : Set (Point L M)) (τ : I → Kind L)
    (b : Assignment (expansion L M) τ) : Set (Over A τ) :=
  tupleType A τ b

def isCompleteType (A : Set (Point L M)) (τ : I → Kind L) (p : Set (Over A τ)) : Prop :=
  consistent A τ p ∧ ∀ q, p ⊆ q → consistent A τ q → q ⊆ p

end JointFoundations.FND03.Imaginary
