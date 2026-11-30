import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.GeneratedCongruences
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.CompleteSublattice

universe s u i

namespace UniversalAlgebra.Congruence

open Relation

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A}

/-- The inclusion order is complete because arbitrary intersections are congruences. -/
instance instCompleteLattice : CompleteLattice (Congruence M) :=
  @completeLatticeOfInf (Congruence M) inferInstance ⟨intersection⟩
    (fun C => ⟨fun θ hθ => (le_intersection_iff C _).1 le_rfl θ hθ,
      fun φ hφ => (le_intersection_iff C φ).2 hφ⟩)

theorem sInf_rel_iff (C : Set (Congruence M)) (a b : A) :
    sInf C a b ↔ ∀ θ ∈ C, θ a b :=
  intersection_rel C a b

theorem toSetoid_sInf (C : Set (Congruence M)) :
    (sInf C).toSetoid = sInf (Congruence.toSetoid '' C) := by
  apply Setoid.ext
  intro a b
  rw [Setoid.sInf_iff]
  rw [sInf_rel_iff]
  constructor
  · intro h E hE
    obtain ⟨θ, hθ, hE⟩ := hE
    rw [← hE]
    exact h θ hθ
  · intro h θ hθ
    exact h θ.toSetoid ⟨θ, hθ, rfl⟩

private theorem setoid_sSup_image_rel_iff (C : Set (Congruence M)) (a b : A) :
    (sSup (Congruence.toSetoid '' C) : Setoid A) a b ↔
      ReflTransGen (fun x y => ∃ θ ∈ C, θ x y) a b := by
  rw [Setoid.sSup_eq_eqvGen]
  change EqvGen (fun x y => ∃ E ∈ Congruence.toSetoid '' C, E x y) a b ↔ _
  have edges : (fun x y => ∃ E ∈ Congruence.toSetoid '' C, (E : Setoid A) x y) =
      (fun x y => ∃ θ ∈ C, θ x y) := by
    funext x y
    exact propext
      ⟨fun ⟨_, ⟨θ, hθ, rfl⟩, h⟩ => ⟨θ, hθ, h⟩,
        fun ⟨θ, hθ, h⟩ => ⟨θ.toSetoid, ⟨θ, hθ, rfl⟩, h⟩⟩
  let : Std.Symm (fun x y => ∃ θ ∈ C, θ x y) :=
    ⟨fun _ _ ⟨θ, hθ, h⟩ => ⟨θ, hθ, θ.toSetoid.symm' h⟩⟩
  rw [edges, EqvGen.eqvGen_eq_reflTransGen]

/-- A finite-arity operation that preserves each congruence in the family
sends coordinatewise chains of their edges to a chain of the same kind. -/
private theorem map_fin_chains (C : Set (Congruence M)) {n : ℕ}
    (f : (Fin n → A) → A)
    (preserves : ∀ θ ∈ C, ∀ a b, (∀ j, θ (a j) (b j)) → θ (f a) (f b))
    (a b : Fin n → A)
    (h : ∀ j, ReflTransGen (fun x y => ∃ θ ∈ C, θ x y) (a j) (b j)) :
    ReflTransGen (fun x y => ∃ θ ∈ C, θ x y) (f a) (f b) := by
  induction n with
  | zero =>
      have hab : a = b := funext fun j => Fin.elim0 j
      subst b
      exact ReflTransGen.refl
  | succ n ih =>
      have headStep : ReflTransGen (fun x y => ∃ θ ∈ C, θ x y)
          (f (Fin.cons (a 0) (Fin.tail a))) (f (Fin.cons (b 0) (Fin.tail a))) := by
        refine ReflTransGen.lift (fun x => f (Fin.cons x (Fin.tail a))) ?_ _ _ (h 0)
        rintro x y ⟨θ, hθ, hxy⟩
        refine ⟨θ, hθ, preserves θ hθ _ _ ?_⟩
        intro j
        cases j using Fin.cases with
        | zero => simpa using hxy
        | succ j => simp
      have tailSteps : ReflTransGen (fun x y => ∃ θ ∈ C, θ x y)
          (f (Fin.cons (b 0) (Fin.tail a))) (f (Fin.cons (b 0) (Fin.tail b))) := by
        refine ih (fun rest => f (Fin.cons (b 0) rest)) ?_ (Fin.tail a) (Fin.tail b)
          (fun j => h j.succ)
        intro θ hθ rest rest' hrest
        apply preserves θ hθ
        intro j
        cases j using Fin.cases with
        | zero => simpa only [Fin.cons_zero] using θ.toSetoid.refl' (b 0)
        | succ j => simpa using hrest j
      simpa only [Fin.cons_self_tail] using headStep.trans tailSteps

/-- The forgetful map sends joins to the joins of the underlying equivalence relations. -/
theorem toSetoid_sSup (C : Set (Congruence M)) :
    (sSup C).toSetoid = sSup (Congruence.toSetoid '' C) := by
  have compatibleJoin : Compatible M (sSup (Congruence.toSetoid '' C) : Setoid A).r := by
    intro σ a b h
    exact (setoid_sSup_image_rel_iff C _ _).2
      (map_fin_chains C (M.op σ) (fun θ _ => θ.compatible σ) a b
        (fun j => (setoid_sSup_image_rel_iff C _ _).1 (h j)))
  let joined : Congruence M := ofSetoid (sSup (Congruence.toSetoid '' C)) compatibleJoin
  have equalJoin : sSup C = joined := by
    apply le_antisymm
    · apply sSup_le
      intro θ hθ
      change θ.toSetoid ≤ sSup (Congruence.toSetoid '' C)
      exact le_sSup ⟨θ, hθ, rfl⟩
    · change sSup (Congruence.toSetoid '' C) ≤ (sSup C).toSetoid
      apply sSup_le
      rintro _ ⟨θ, hθ, rfl⟩
      exact le_sSup hθ
  rw [equalJoin]
  rfl

/-- The setoids underlying congruences form a complete sublattice of all setoids. -/
theorem exists_completeSublattice (M : Algebra S A) :
    ∃ L : CompleteSublattice (Setoid A),
      (L : Set (Setoid A)) = Set.range (Congruence.toSetoid (M := M)) := by
  let carrier := Set.range (Congruence.toSetoid (M := M))
  refine ⟨CompleteSublattice.mk' carrier ?_ ?_, rfl⟩
  · intro T hT
    let C := Congruence.toSetoid (M := M) ⁻¹' T
    have himage : Congruence.toSetoid '' C = T := Set.image_preimage_eq_of_subset hT
    exact ⟨sSup C, (toSetoid_sSup C).trans (congrArg sSup himage)⟩
  · intro T hT
    let C := Congruence.toSetoid (M := M) ⁻¹' T
    have himage : Congruence.toSetoid '' C = T := Set.image_preimage_eq_of_subset hT
    exact ⟨sInf C, (toSetoid_sInf C).trans (congrArg sInf himage)⟩

/-- Membership in a join means that a finite chain of edges joins the entries. -/
theorem sSup_rel_iff (C : Set (Congruence M)) (a b : A) :
    sSup C a b ↔ ReflTransGen (fun x y => ∃ θ ∈ C, θ x y) a b := by
  rw [toSetoid_sSup]
  exact setoid_sSup_image_rel_iff C a b

theorem iInf_rel_iff {I : Sort i} (C : I → Congruence M) (a b : A) :
    (⨅ j, C j) a b ↔ ∀ j, C j a b := by
  rw [iInf, sInf_rel_iff]
  simp

theorem iSup_rel_iff {I : Sort i} (C : I → Congruence M) (a b : A) :
    (⨆ j, C j) a b ↔ ReflTransGen (fun x y => ∃ j, C j x y) a b := by
  rw [iSup, sSup_rel_iff]
  have edges : (fun x y => ∃ θ ∈ Set.range C, θ x y) =
      (fun x y => ∃ j, C j x y) := by
    funext x y
    simp
  rw [edges]

@[simp] theorem inf_rel_iff (θ φ : Congruence M) (a b : A) :
    (θ ⊓ φ) a b ↔ θ a b ∧ φ a b := by
  rw [← sInf_pair, sInf_rel_iff]
  simp

theorem sup_rel_iff (θ φ : Congruence M) (a b : A) :
    (θ ⊔ φ) a b ↔ ReflTransGen (fun x y => θ x y ∨ φ x y) a b := by
  rw [← sSup_pair, sSup_rel_iff]
  have edges : (fun x y => ∃ ψ ∈ ({θ, φ} : Set (Congruence M)), ψ x y) =
      (fun x y => θ x y ∨ φ x y) := by
    funext x y
    simp [Set.mem_insert_iff, or_and_right, exists_or]
  rw [edges]

theorem top_eq_total (M : Algebra S A) : (⊤ : Congruence M) = total M := by
  change intersection ∅ = total M
  exact intersection_empty M

theorem bot_eq_diagonal (M : Algebra S A) : (⊥ : Congruence M) = diagonal M := by
  apply le_antisymm bot_le
  intro a b hab
  cases (diagonal_rel M a b).1 hab
  exact (⊥ : Congruence M).toSetoid.refl' a

@[simp] theorem top_rel (a b : A) : (⊤ : Congruence M) a b := by
  rw [top_eq_total]
  exact total_rel M a b

@[simp] theorem bot_rel_iff (a b : A) : (⊥ : Congruence M) a b ↔ a = b := by
  rw [bot_eq_diagonal, diagonal_rel]

end UniversalAlgebra.Congruence
