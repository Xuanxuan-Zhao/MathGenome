import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ModalInvariant

namespace PC2D1.FND04.Modal.Model

universe u v

theorem Bisimulation.agree {S : Set Atom} {M : Model.{u}} {N : Model.{v}}
    {Z : M.W → N.W → Prop} (h : Bisimulation S M N Z)
    {x : M.W} {y : N.W} (hxy : Z x y) : Agree S M N x y := by
  intro A hA
  induction A generalizing x y with
  | atom p =>
    simp only [Sat]
    exact (h x y hxy).1 p (hA p (by simp [Formula.atoms]))
  | bot | top => simp only [Sat]
  | neg A ih =>
    simp only [Sat]
    exact not_congr (ih hxy (by simpa only [Formula.over, Formula.atoms] using hA))
  | conj A B iA iB | disj A B iA iB | imp A B iA iB | iff A B iA iB =>
    simp only [Formula.over, Formula.atoms, Finset.mem_union] at hA
    have ha := iA hxy (fun p hp => hA p (.inl hp))
    have hb := iB hxy (fun p hp => hA p (.inr hp))
    simp only [Sat, ha, hb]
  | box A ih =>
    have ha : A.over S := by simpa only [Formula.over, Formula.atoms] using hA
    simp only [Sat]
    constructor
    · intro hx y' hy'
      obtain ⟨x', hx', hz⟩ := (h x y hxy).2.2 y' hy'
      exact (ih hz ha).mp (hx x' hx')
    · intro hy x' hx'
      obtain ⟨y', hy', hz⟩ := (h x y hxy).2.1 x' hx'
      exact (ih hz ha).mpr (hy y' hy')

theorem generated_sat (M : Model.{u}) (w : M.W) (x : ↥(M.reachable w)) (A : Formula) :
    (M.generated w).Sat x A ↔ M.Sat x.val A := by
  let Z : ↥(M.reachable w) → M.W → Prop := fun a b => a.val = b
  have h : Bisimulation Set.univ (M.generated w) M Z := by
    intro a b hab
    change a.val = b at hab
    subst b
    refine ⟨fun _ _ => Iff.rfl, ?_, ?_⟩
    · intro a' e
      exact ⟨a'.val, e, rfl⟩
    · intro b' e
      exact ⟨⟨b', Relation.ReflTransGen.tail a.property e⟩, e, rfl⟩
  exact h.agree (x := x) (y := x.val) rfl A (fun _ _ => Set.mem_univ _)

end PC2D1.FND04.Modal.Model
