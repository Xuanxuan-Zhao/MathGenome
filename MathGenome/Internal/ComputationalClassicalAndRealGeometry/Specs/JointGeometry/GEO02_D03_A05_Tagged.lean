import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A05_Compress

namespace Specs.JointGeometry.Amplifier

open WordDefs (Word Joined length)

noncomputable section

/-- The ordinary levels have linear alphabet and rule counts and uniformly short sides. -/
def TaggedSizeBounds : Prop :=
  ∀ r, Fintype.card (TaggedAlphabet r) = 10 * (r + 1) ∧
    (taggedRules r).length = 4 + 10 * r ∧
    ∀ p ∈ taggedRules r, length p.1 ≤ 5 ∧ length p.2 ≤ 5

/-- The induction interface on the original alphabet. -/
def AllTaggedEndpoints : Prop := ∀ r, TaggedEndpoints r

/-- The full set of reachable words having an outer state, with arbitrary passive cargo.
The reverse alternative is possible exactly when the requisite copies of the active
counted letter are present, as expressed by the word decomposition there. -/
def TaggedPassiveEndpoints : Prop :=
  ∀ (r : ℕ) (β : Type) (t : Fin 2) (i : Fin 4) (w : Word (TaggedAlphabet r))
    (a : Word β) (z : Word (TaggedAlphabet r ⊕ β)),
    Counted r w →
    (∃ u : Fin 2, z (Sum.inl (lowerState r u)) ≠ 0) →
    let lift := fun q : Word (TaggedAlphabet r) =>
      q.embDomain (Function.Embedding.inl (β := β)) + a.embDomain Function.Embedding.inr
    let power := Finsupp.single (taggedTop r (b i)) (exponent r)
    Joined (withPassiveRules β (taggedRules r)) (lift (endpoint r t i w)) z ↔
      z = lift (endpoint r t i w) ∨
      (t = 0 ∧ z = lift (endpoint r 1 i (w + power))) ∨
      (t = 1 ∧ ∃ w', Counted r w' ∧ w = w' + power ∧ z = lift (endpoint r 0 i w'))

end
end Specs.JointGeometry.Amplifier
