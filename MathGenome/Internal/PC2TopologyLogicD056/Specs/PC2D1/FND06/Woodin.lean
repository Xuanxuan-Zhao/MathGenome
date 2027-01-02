import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.SeedOrdinal

open JointFoundations.FND02
open PC2D1.FND06.PreExtender PC2D1.FND06.ExtenderTruth
universe u w
namespace PC2D1.FND06.Woodin

variable {V : Type u} {B : Base V V}

/-- The inverse collapse on α, given by a ground set graph of representative
pairs. The predecessor equation tests *all* representatives, so the range
is an initial segment even if α exceeds the support. -/
def Segment (E : Short B) (α : V) (e : Below B.r α → Rep B) : Prop :=
  (∃ g, Core.graphOn B.r g α ∧ ∀ i, ∃ p,
    Core.graphValue B.r g i.val p ∧ pairCode (e i) p) ∧
  ∀ i y, atom E B.s y (e i) ↔
    ∃ k, B.r k.val i.val ∧ atom E Eq y (e k)

/-- A name for X must have exactly the members indexed by X. -/
def Contains (E : Short B) {α : V} (e : Below B.r α → Rep B) (X : V) : Prop :=
  ∃ x, ∀ y, atom E B.s y x ↔ ∃ i, B.r i.val X ∧ atom E Eq y (e i)

/-- Read membership in the image of q using constant representatives. -/
def InImage (E : Short B) (x : Rep B) (q : V) : Prop :=
  ∀ f : Fn B, (∀ i, value f i = q) → ∀ a, atom E B.s x (f,a)

def Witness (E : Extender B) (H α : V) : Prop :=
  ∃ (D : V) (e : Below B.r α → Rep B),
    (∀ x, B.r x D ↔ B.r x H ∧ B.r x B.κ) ∧ Segment E.toShort α e ∧
    (∀ i, InImage E.toShort (e i) B.κ) ∧
    (∀ ξ, B.r ξ α → ∀ X, Core.setIncl B.r X ξ → Contains E.toShort e X) ∧
    ∀ i, InImage E.toShort (e i) D ↔ B.r i.val H

def StrongBelow (r : V → V → Prop) (δ H κ : V) : Prop :=
  Core.isInitial r δ ∧ Core.setIncl r H δ ∧ r κ δ ∧
  ∀ α, r α δ → ∃ B : Base V V, B.r = r ∧ UniverseBase B ∧ B.κ = κ ∧
    ∃ E : Extender B, Witness E H α

def IsWoodin (r : V → V → Prop) (δ : V) : Prop :=
  Core.isInitial r δ ∧ (∃ ω, Core.Omega.leastInductive r ω ∧ r ω δ) ∧
    ∀ H, Core.setIncl r H δ → ∃ κ, StrongBelow r δ H κ

namespace Expected
def strongType := ∀ {V : Type u}, (V → V → Prop) → V → V → V → Prop
def woodinType := ∀ {V : Type u}, (V → V → Prop) → V → Prop

/-- Verification in the Scott quotient. ClassCodes supplies the internal
least-rank names and set restrictions. Seeds identify the critical point. -/
def interpretation : Prop :=
  ∀ {V : Type u} [Nonempty V] {B : Base V V}, UniverseBase B →
  SetTheory.models B.r Core.ZFC → ∀ (E : Extender B) (H α : V), Witness E H α →
  ∀ rank : Rep B → Ordinal.{w},
  let S := E.toShort
  let R := edge S rank
  ClassCodes S rank ∧
  ∃ (j : V → Ult S rank) (I : Fn B) (D : V) (e : Below B.r α → Ult S rank),
    (letI : Nonempty (Ult S rank) := ⟨j B.cut⟩
     SetTheory.elementary B.r R j) ∧
    SeedOrdinal.Conclusions S rank j I ∧
    (∀ x, B.r x D ↔ B.r x H ∧ B.r x B.κ) ∧
    (∀ i y, R y (e i) ↔ ∃ k, B.r k.val i.val ∧ y = e k) ∧
    (∀ i, R (e i) (j B.κ)) ∧
    (∀ ξ, B.r ξ α → ∀ X, Core.setIncl B.r X ξ →
      ∃ x, ∀ y, R y x ↔ ∃ i, B.r i.val X ∧ y = e i) ∧
    ∀ i, R (e i) (j D) ↔ B.r i.val H
end Expected
end PC2D1.FND06.Woodin
