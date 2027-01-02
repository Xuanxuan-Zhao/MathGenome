import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.SimpleConstruction
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_01

namespace PC2D1.FND05.SimpleConstruction
open Enumeration EnumConversions

/-- Search codes pair s x with x ≤ s. On these codes the pairing orders
stages first, then candidates within a stage. -/
private theorem selection :
    ∃ f : ℕ → Part ℕ, Partrec f ∧
      (∀ e x, x ∈ f e → 2 * e < x ∧ x ∈ W e) ∧
      (∀ e, (∃ x ∈ W e, 2 * e < x) → (f e).Dom) := by
  classical
  let R := fun z : ℕ × ℕ =>
    2 * z.1 < z.2.unpair.2 ∧ z.2.unpair.2 ∈ WStage z.1 z.2.unpair.1
  have hr : PrimrecPred R :=
    (Primrec.nat_lt.comp (Primrec.nat_mul.comp (.const 2) .fst)
      (.comp .snd (.comp .unpair .snd))).and
      (stagesProof.1.comp (.pair .fst (.comp .unpair .snd)))
  let p := fun e u => Part.some (decide (R (e,u)))
  have hp : Partrec₂ p := hr.decide.to_comp
  let f := fun e => (Nat.rfind (p e)).map (fun u => u.unpair.2)
  have out : Computable (fun z : ℕ × ℕ => z.2.unpair.2) :=
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)).to_comp
  refine ⟨f, (Partrec.rfind hp).map out.to₂, ?_, ?_⟩
  · intro e x hx
    obtain ⟨u, hu, rfl⟩ := (Part.mem_map_iff _).mp hx
    have h : R (e,u) := by simpa [p] using Nat.rfind_spec hu
    refine ⟨h.1, ?_⟩
    rw [← (stagesProof.2 e).2.2]
    exact Set.mem_iUnion.mpr ⟨u.unpair.1,h.2⟩
  · rintro e ⟨x,hx,lt⟩
    rw [← (stagesProof.2 e).2.2] at hx
    obtain ⟨s,hs⟩ := Set.mem_iUnion.mp hx
    change (Nat.rfind (p e)).Dom
    refine Nat.rfind_dom.mpr ⟨Nat.pair s x, ?_, fun {_} _ => trivial⟩
    simp [p, R, lt, hs]

theorem existsSimple : Spec.existsSimple := by
  classical
  obtain ⟨f,hf,sound,complete⟩ := selection
  let S := {x | ∃ e, x ∈ f e}
  have bound : ∀ (n : ℕ) (t : Finset ℕ), (∀ x ∈ t, x ∈ S ∧ x ≤ 2 * n) → t.card ≤ n := by
    intro n t ht
    let g := fun x => if h : x ∈ S then Classical.choose h else 0
    have hg (x) (hx : x ∈ t) : x ∈ f (g x) := by
      have h := (ht x hx).1
      rw [show g x = Classical.choose h by simp [g,h]]
      exact Classical.choose_spec h
    rw [← Finset.card_range n]
    apply Finset.card_le_card_of_injOn g
    · intro x hx
      apply Finset.mem_range.mpr
      have := (sound _ _ (hg x hx)).1
      have := (ht x hx).2
      omega
    · intro x hx y hy heq
      exact Part.mem_unique (heq ▸ hg x hx : x ∈ f (g y)) (hg y hy)
  refine ⟨S, ⟨(C02_01.presentations S).2.1.mpr ⟨f,hf,rfl⟩, ?_, ?_⟩,
    ⟨f,hf,rfl,sound,complete⟩, bound⟩
  · intro hfin
    let c := hfin.toFinset
    let n := c.card
    have h := bound n (Finset.range (2*n+1) \ c) (by
      intro x hx
      obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hx
      exact ⟨by simpa [c] using h₂, Nat.le_of_lt_succ (Finset.mem_range.mp h₁)⟩)
    have lower := Finset.le_card_sdiff c (Finset.range (2*n+1))
    rw [Finset.card_range] at lower
    omega
  · intro e he
    have hd := complete e (not_bddAbove_iff.mp (mt BddAbove.finite he) (2*e))
    obtain ⟨x,hx⟩ := Part.dom_iff_mem.mp hd
    exact ⟨x, ⟨e,hx⟩, (sound e x hx).2⟩

end PC2D1.FND05.SimpleConstruction
