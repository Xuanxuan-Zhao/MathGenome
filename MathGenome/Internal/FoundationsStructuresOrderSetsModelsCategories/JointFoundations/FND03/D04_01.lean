import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.SortedLos
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.D04_01

namespace JointFoundations.FND03.Sorted
open Filter
universe u v w z i

theorem elementaryStar {L : Signature.{u,v}} {I : Type i} (U : Ultrafilter I)
    (M : Model.{u,v,w} L) {V : Type z} {τ : V → L.S} (φ : Formula L τ)
    (ρ : Assignment M τ) :
    (∀ s, Function.Injective (diagonal U (S := M.D s))) ∧
    (Holds (ultrapower U M) φ (fun x => diagonal U (ρ x)) ↔ Holds M φ ρ) :=
  ⟨fun _ => diagonal_injective U, holds_diagonal U M φ ρ⟩

variable {I : Type i} (U : Ultrafilter I) {S : Type w}

theorem starClass_rep (x : Star U S) :
    starClass U (rep U.toFilter x) = x :=
  @Quotient.out_eq _ (productSetoid U.toFilter (fun _ => S)) x

private theorem subset_coords [Nonempty S] (A B : I → Set S)
    (h : represented U (starClass U A) ⊆ represented U (starClass U B)) :
    ∀ᶠ j in U.toFilter, A j ⊆ B j := by
  by_contra hn
  have hd := Ultrafilter.eventually_not.mpr hn
  let x := fun j => Classical.epsilon fun s : S => s ∈ A j ∧ s ∉ B j
  have hx : ∀ᶠ j in U.toFilter, x j ∈ A j ∧ x j ∉ B j := by
    exact hd.mono fun j hj => Classical.epsilon_spec (Set.not_subset.mp hj)
  have ha := (mem_represented I U S x A).mpr (hx.mono fun _ h => h.1)
  exact (Ultrafilter.eventually_not.mp (hx.mono fun _ h => h.2))
    ((mem_represented I U S x B).mp (h ha))

theorem faithfulRepresentation [Nonempty S] :
    Function.Injective (represented U (S := S)) ∧
    ∀ (x : I → S) (A : I → Set S),
      starClass U x ∈ represented U (starClass U A) ↔ ∀ᶠ j in U.toFilter, x j ∈ A j := by
  refine ⟨?_, mem_represented I U S⟩
  intro A B
  rw [← starClass_rep U A, ← starClass_rep U B]
  intro h
  apply (class_eq I U.toFilter (fun _ => Set S) _ _).mpr
  exact ((subset_coords U _ _ h.subset).and (subset_coords U _ _ h.symm.subset)).mono
    fun _ e => Set.Subset.antisymm e.1 e.2

theorem internal_coords (A : I → Set S) :
    Internal U {x : Star U S | ∀ᶠ j in U.toFilter, rep U.toFilter x j ∈ A j} := by
  refine ⟨starClass U A, ?_⟩
  ext x
  have e := mem_represented I U S (rep U.toFilter x) A
  rw [starClass_rep] at e
  exact e

theorem internalBoolean :
    Internal U (∅ : Set (Star U S)) ∧ Internal U (Set.univ : Set (Star U S)) ∧
    ∀ A : Set (Star U S), Internal U A → Internal U Aᶜ ∧
      ∀ B, Internal U B → Internal U (A ∩ B) ∧ Internal U (A ∪ B) := by
  refine ⟨?_, ?_, ?_⟩
  · convert internal_coords U (fun _ => (∅ : Set S)) using 1
    ext x
    exact (eventually_const (f := U.toFilter) (p := False)).symm
  · simpa using internal_coords U (fun _ => (Set.univ : Set S))
  rintro _ ⟨A, rfl⟩
  constructor
  · convert internal_coords U (fun j => (rep U.toFilter A j)ᶜ) using 1
    ext x
    exact Ultrafilter.eventually_not.symm
  rintro _ ⟨B, rfl⟩
  constructor
  · convert internal_coords U (fun j => rep U.toFilter A j ∩ rep U.toFilter B j) using 1
    ext x
    exact eventually_and.symm
  · convert internal_coords U (fun j => rep U.toFilter A j ∪ rep U.toFilter B j) using 1
    ext x
    exact Ultrafilter.eventually_or.symm

theorem internalDefinable {L : Signature.{u,v}} {I : Type i} (U : Ultrafilter I)
    (M : Model.{u,v,w} L) {V : Type z} {τ : V → L.S} {s : L.S}
    (φ : Formula L (extend τ s)) (ρ : Assignment (ultrapower U M) τ) :
    Internal U {x : Star U (M.D s) | Holds (ultrapower U M) φ (push _ ρ (s := s) x)} := by
  let a : I → Assignment M τ := fun j y => rep U.toFilter (ρ y) j
  convert internal_coords U (fun j => {b : M.D s | Holds M φ (push M (a j) (s := s) b)}) using 1
  ext x
  let b := fun j => push M (a j) (s := s) (rep U.toFilter x j)
  have he : (fun y => starClass U (fun j => b j y)) =
      push (ultrapower U M) ρ (s := s) x := by
    funext y
    cases y with
    | none => exact starClass_rep U x
    | some y => exact starClass_rep U (ρ y)
  change Holds _ φ (push (ultrapower U M) ρ (s := s) x) ↔ _
  rw [← he]
  exact holds_ultraproduct U (fun _ => M) φ b

theorem boundedSemantics {L : Signature.{u,v}} (M : Model.{u,v,w} L) {V : Type z}
    {τ : V → L.S} (ρ : Assignment M τ) {Γ : List L.S} {s : L.S} (η : Bound M Γ)
    (g p : BFormula L τ (s :: Γ)) :
    (Satisfies M ρ (g.bex p) η ↔ ∃ x : M.D s,
      Satisfies M ρ g (cons M x η) ∧ Satisfies M ρ p (cons M x η)) ∧
    (Satisfies M ρ (g.ball p) η ↔ ∀ x : M.D s,
      Satisfies M ρ g (cons M x η) → Satisfies M ρ p (cons M x η)) := by
  simp [BFormula.bex, BFormula.ball, BFormula.all, BFormula.conj, BFormula.neg, Satisfies]

/-- The selected membership guard tests the internal subset, even when
the element level is itself a tagged sum. -/
theorem levelMem_star (S : Type w) [Nonempty S] {n : ℕ}
    (d : Fin n → Level) (s t : Fin n) (h : d t = .power (d s))
    (x : I → Level.carrier S (d s)) (A : I → Level.carrier S (d t)) :
    (ultrapower U (levelModel S d)).rel (levelMem S d s t h)
      (pair (ultrapower U (levelModel S d)) (s := s) (t := t)
        (starClass U x) (starClass U A)) ↔
    starClass U x ∈ represented U (starClass U (fun j =>
      (show Set (Level.carrier S (d s)) from cast (congrArg (Level.carrier S) h) (A j)))) := by
  let P : PowerSort (levelModel S d) s :=
    { power := t
      sets := Equiv.cast (congrArg (Level.carrier S) h)
      mem := levelMem S d s t h
      correct := fun _ _ => Iff.rfl }
  exact P.ultrapower_mem U x A

theorem levelTransfer (S : Type w) [Nonempty S] {n : ℕ}
    (d : Fin n → Level) {V : Type z} {τ : V → Fin n}
    (φ : Formula (levelLanguage S d) τ) (ρ : Assignment (levelModel S d) τ) :
    Holds (ultrapower U (levelModel S d)) φ (fun x => diagonal U (ρ x)) ↔
      Holds (levelModel S d) φ ρ :=
  holds_diagonal U (levelModel S d) φ ρ

end JointFoundations.FND03.Sorted
