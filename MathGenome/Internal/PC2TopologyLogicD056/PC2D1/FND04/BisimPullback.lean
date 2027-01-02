import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.BisimPullback

namespace PC2D1.FND04.BisimPullback

open PC2D1.FND04.Modal

universe u v

def model (S T : Set Atom) (M : Model.{u}) (N : Model.{v})
    (Z : M.W → N.W → Prop) (hne : ∃ x y, Z x y) : Model.{max u v} :=
  pairModel S T M N Z hne

theorem overlap (S T : Set Atom) (M : Model.{u}) (N : Model.{v})
    (Z : M.W → N.W → Prop) (hne : ∃ x y, Z x y) (h : Model.Bisimulation (S ∩ T) M N Z) :
    let P := pairModel S T M N Z hne
    ∀ (a : P.W) (p : Atom), p ∈ S ∩ T →
      (a.val.1 ∈ M.val p ↔ a.val.2 ∈ N.val p) := by
  intro P a p hp
  exact (h _ _ a.property).1 p hp

theorem leftPreserves (S T : Set Atom) (M : Model.{u}) (N : Model.{v})
    (Z : M.W → N.W → Prop) (hne : ∃ x y, Z x y) (_h : Model.Bisimulation (S ∩ T) M N Z) :
    let P := pairModel S T M N Z hne
    ∀ a b : P.W, P.R a b → M.R a.val.1 b.val.1 := by
  intro P a b e
  exact e.1

theorem leftLifts (S T : Set Atom) (M : Model.{u}) (N : Model.{v})
    (Z : M.W → N.W → Prop) (hne : ∃ x y, Z x y) (h : Model.Bisimulation (S ∩ T) M N Z) :
    let P := pairModel S T M N Z hne
    ∀ (a : P.W) (x : M.W), M.R a.val.1 x →
      ∃ b : P.W, P.R a b ∧ b.val.1 = x := by
  intro P a x hx
  obtain ⟨y, hy, hz⟩ := (h _ _ a.property).2.1 x hx
  exact ⟨⟨(x,y),hz⟩, ⟨hx,hy⟩, rfl⟩

theorem leftVal (S T : Set Atom) (M : Model.{u}) (N : Model.{v})
    (Z : M.W → N.W → Prop) (hne : ∃ x y, Z x y) (h : Model.Bisimulation (S ∩ T) M N Z) :
    let P := pairModel S T M N Z hne
    ∀ p ∈ S, P.val p = (fun a : P.W => a.val.1) ⁻¹' M.val p := by
  intro P p hp
  apply Set.ext
  intro a
  constructor
  · rintro (⟨_, hx⟩ | ⟨ht, hy⟩)
    · exact hx
    · exact (overlap S T M N Z hne h a p ⟨hp,ht⟩).mpr hy
  · exact fun hx => Or.inl ⟨hp,hx⟩

theorem leftGraph (S T : Set Atom) (M : Model.{u}) (N : Model.{v})
    (Z : M.W → N.W → Prop) (hne : ∃ x y, Z x y) (h : Model.Bisimulation (S ∩ T) M N Z) :
    let P := pairModel S T M N Z hne
    Model.Bisimulation S P M (fun a x => a.val.1 = x) := by
  intro P a x hx
  subst x
  refine ⟨?_, ?_, leftLifts S T M N Z hne h a⟩
  · intro p hp
    exact Set.ext_iff.mp (leftVal S T M N Z hne h p hp) a
  · intro b e
    exact ⟨b.val.1, leftPreserves S T M N Z hne h a b e, rfl⟩

theorem rightPreserves (S T : Set Atom) (M : Model.{u}) (N : Model.{v})
    (Z : M.W → N.W → Prop) (hne : ∃ x y, Z x y) (_h : Model.Bisimulation (S ∩ T) M N Z) :
    let P := pairModel S T M N Z hne
    ∀ a b : P.W, P.R a b → N.R a.val.2 b.val.2 := by
  intro P a b e
  exact e.2

theorem rightLifts (S T : Set Atom) (M : Model.{u}) (N : Model.{v})
    (Z : M.W → N.W → Prop) (hne : ∃ x y, Z x y) (h : Model.Bisimulation (S ∩ T) M N Z) :
    let P := pairModel S T M N Z hne
    ∀ (a : P.W) (x : N.W), N.R a.val.2 x →
      ∃ b : P.W, P.R a b ∧ b.val.2 = x := by
  intro P a y hy
  obtain ⟨x, hx, hz⟩ := (h _ _ a.property).2.2 y hy
  exact ⟨⟨(x,y),hz⟩, ⟨hx,hy⟩, rfl⟩

theorem rightVal (S T : Set Atom) (M : Model.{u}) (N : Model.{v})
    (Z : M.W → N.W → Prop) (hne : ∃ x y, Z x y) (h : Model.Bisimulation (S ∩ T) M N Z) :
    let P := pairModel S T M N Z hne
    ∀ p ∈ T, P.val p = (fun a : P.W => a.val.2) ⁻¹' N.val p := by
  intro P p hp
  apply Set.ext
  intro a
  constructor
  · rintro (⟨hs, hx⟩ | ⟨_, hy⟩)
    · exact (overlap S T M N Z hne h a p ⟨hs,hp⟩).mp hx
    · exact hy
  · exact fun hy => Or.inr ⟨hp,hy⟩

theorem rightGraph (S T : Set Atom) (M : Model.{u}) (N : Model.{v})
    (Z : M.W → N.W → Prop) (hne : ∃ x y, Z x y) (h : Model.Bisimulation (S ∩ T) M N Z) :
    let P := pairModel S T M N Z hne
    Model.Bisimulation T P N (fun a x => a.val.2 = x) := by
  intro P a x hx
  subst x
  refine ⟨?_, ?_, rightLifts S T M N Z hne h a⟩
  · intro p hp
    exact Set.ext_iff.mp (rightVal S T M N Z hne h p hp) a
  · intro b e
    exact ⟨b.val.2, rightPreserves S T M N Z hne h a b e, rfl⟩

end PC2D1.FND04.BisimPullback
