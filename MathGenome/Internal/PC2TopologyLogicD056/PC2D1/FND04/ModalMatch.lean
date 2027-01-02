import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ModalMatch
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ModalInvariant

namespace PC2D1.FND04.Modal.Model

universe u v

variable {S : Set Atom} {M : Model.{u}} {N : Model.{v}}

private theorem distinguish {x : M.W} {y : N.W} (h : ¬ Agree S M N x y) :
    ∃ A : Formula, A.over S ∧ M.Sat x A ∧ ¬ N.Sat y A := by
  by_contra hn
  apply h
  intro A ha
  constructor
  · intro hx
    exact Classical.byContradiction fun hy => hn ⟨A, ha, hx, hy⟩
  · intro hy
    by_contra hx
    refine hn ⟨.neg A, ?_, ?_, ?_⟩
    · simpa only [Formula.over, Formula.atoms] using ha
    · rwa [Sat]
    · rw [Sat]
      exact fun hny => hny hy

private theorem separateFinite {x : M.W} (s : Set N.W) (hs : s.Finite)
    (h : ∀ y ∈ s, ¬ Agree S M N x y) :
    ∃ A : Formula, A.over S ∧ M.Sat x A ∧ ∀ y ∈ s, ¬ N.Sat y A := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨.top, by simp [Formula.over, Formula.atoms], by simp [Sat], by simp⟩
  | @insert y t _ _ ih =>
    obtain ⟨A, ha, hx, hy⟩ := distinguish (h y (Set.mem_insert y t))
    obtain ⟨B, hb, hx', ht⟩ := ih (fun z hz => h z (Set.mem_insert_of_mem _ hz))
    refine ⟨.conj A B, ?_, ?_, ?_⟩
    · intro p hp
      simp only [Formula.atoms, Finset.mem_union] at hp
      exact hp.elim (ha p) (hb p)
    · rw [Sat]
      exact ⟨hx, hx'⟩
    · intro z hz
      rw [Sat]
      intro hab
      rcases Set.mem_insert_iff.mp hz with rfl | hzt
      · exact hy hab.1
      · exact ht z hzt hab.2

private theorem matchSuccessor {x x' : M.W} {y : N.W}
    (h : Agree S M N x y) (hf : {z | N.R y z}.Finite) (e : M.R x x') :
    ∃ y', N.R y y' ∧ Agree S M N x' y' := by
  by_contra hn
  obtain ⟨A, ha, hx, hy⟩ := separateFinite (M := M) (N := N) (S := S) (x := x')
    _ hf (fun z hz he => hn ⟨z, hz, he⟩)
  have hb : (Formula.box (.neg A)).over S := by
    simpa only [Formula.over, Formula.atoms] using ha
  have hnbox : N.Sat y (.box (.neg A)) := by
    simp only [Sat]
    exact hy
  have hm := (h _ hb).mpr hnbox
  simp only [Sat] at hm
  exact hm x' e hx

theorem generated_agree_bisimulation (S : Set Atom) (M : Model.{u}) (N : Model.{v})
    (w : M.W) (z : N.W)
    (hm : ∀ x : (M.generated w).W, {x' | (M.generated w).R x x'}.Finite)
    (hn : ∀ y : (N.generated z).W, {y' | (N.generated z).R y y'}.Finite) :
    Bisimulation S (M.generated w) (N.generated z)
      (Agree S (M.generated w) (N.generated z)) := by
  intro x y h
  refine ⟨?_, fun _ e => matchSuccessor h (hn y) e, ?_⟩
  · intro p hp
    simpa only [Sat] using h (.atom p) (by simpa [Formula.over, Formula.atoms] using hp)
  · intro y' e
    have h' : Agree S (N.generated z) (M.generated w) y x :=
      fun A ha => (h A ha).symm
    obtain ⟨x', ex, he⟩ := matchSuccessor h' (hm x) e
    exact ⟨x', ex, fun A ha => (he A ha).symm⟩

end PC2D1.FND04.Modal.Model
