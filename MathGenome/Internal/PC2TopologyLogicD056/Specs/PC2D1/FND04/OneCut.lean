import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.EraseBottom

namespace PC2D1.FND04.OneCut
open FirstOrder PC2D1.FND04.FOL Sequents
universe u v

/-- The single-cut budget from FND04-C01-04, indexed by rank and height sum. -/
def budget : Nat → Nat → Nat
  | 0 => fun s => s + 1
  | r+1 => Nat.rec 1 fun s b =>
      let u := b + s + 2
      u + budget r (u + budget r (2*u))

namespace Expected

def cutK : Prop := ∀ {L : Language.{u,v}} [DecidableEq (Pure L)]
    {Γ Δ Ξ Λ : Context L} {D : Pure L} (p : LKFree Γ (insert D Δ))
    (q : LKFree (insert D Ξ) Λ) (r s : Nat), D.rank ≤ r → p.height + q.height ≤ s →
    ∃ w : LKFree (Γ ∪ Ξ) (Δ ∪ Λ), w.height ≤ budget r s

def cutJ : Prop := ∀ {L : Language.{u,v}} [DecidableEq (Pure L)]
    {Γ Ξ : Context L} {D C : Pure L} (p : LJFree Γ D)
    (q : LJFree (insert D Ξ) C) (r s : Nat), D.rank ≤ r → p.height + q.height ≤ s →
    ∃ w : LJFree (Γ ∪ Ξ) C, w.height ≤ budget r s

def effectiveK : Prop := Nonempty (∀ {L : Language.{u,v}} [DecidableEq (Pure L)]
    {Γ Δ Ξ Λ : Context L} {D : Pure L} (p : LKFree Γ (insert D Δ))
    (q : LKFree (insert D Ξ) Λ) (r s : Nat), D.rank ≤ r → p.height + q.height ≤ s →
    {w : LKFree (Γ ∪ Ξ) (Δ ∪ Λ) // w.height ≤ budget r s})

def effectiveJ : Prop := Nonempty (∀ {L : Language.{u,v}} [DecidableEq (Pure L)]
    {Γ Ξ : Context L} {D C : Pure L} (p : LJFree Γ D)
    (q : LJFree (insert D Ξ) C) (r s : Nat), D.rank ≤ r → p.height + q.height ≤ s →
    {w : LJFree (Γ ∪ Ξ) C // w.height ≤ budget r s})

end Expected
end PC2D1.FND04.OneCut
