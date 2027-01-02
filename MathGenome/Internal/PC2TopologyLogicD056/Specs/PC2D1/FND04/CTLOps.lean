import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Paths
import Mathlib.Order.FixedPoints
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Data.Nat.Find

namespace PC2D1.FND04.CTLOps

open Modal Paths
universe u

def pre (F : Frame) (S : Set F.W) : Set F.W :=
  {x | ∃ y, F.R x y ∧ y ∈ S}

def untilOp (F : Frame) (P Q : Set F.W) : Set F.W →o Set F.W where
  toFun S := Q ∪ (P ∩ pre F S)
  monotone' := by
    intro S T h x hx
    rcases hx with q | ⟨p, y, e, s⟩
    · exact Or.inl q
    · exact Or.inr ⟨p, y, e, h s⟩

def alwaysOp (F : Frame) (P : Set F.W) : Set F.W →o Set F.W where
  toFun S := P ∩ pre F S
  monotone' := by
    rintro S T h x ⟨p, y, e, s⟩
    exact ⟨p, y, e, h s⟩

namespace Expected

/-- Only positions zero through n of a are prescribed. -/
def extendPath : Prop :=
  ∀ (F : Frame.{u}), Serial F → ∀ (a : ℕ → F.W) (n : ℕ),
    (∀ i, i < n → F.R (a i) (a (i+1))) →
      ∃ π, FromState F (a 0) π ∧ ∀ i, i ≤ n → π i = a i

def untilNow : Prop :=
  ∀ (F : Frame.{u}), Serial F → ∀ (P Q : Set F.W),
    Q ⊆ SomePath F (UntilOn P Q) ∩ EveryPath F (UntilOn P Q)

def exNext : Prop :=
  ∀ (F : Frame.{u}), Serial F → ∀ P : Set F.W, SomePath F (NextOn P) = pre F P

def allNext : Prop :=
  ∀ (F : Frame.{u}), Serial F → ∀ P : Set F.W,
    EveryPath F (NextOn P) = {x | ∀ y, F.R x y → y ∈ P}

def exUntil : Prop :=
  ∀ (F : Frame.{u}), Serial F → ∀ P Q : Set F.W,
    SomePath F (UntilOn P Q) = (untilOp F P Q).lfp

def exAlways : Prop :=
  ∀ (F : Frame.{u}), Serial F → ∀ P : Set F.W,
    SomePath F (AlwaysOn P) = (alwaysOp F P).gfp

def complAllUntil : Prop :=
  ∀ (F : Frame.{u}), Serial F → ∀ P Q : Set F.W,
    (EveryPath F (UntilOn P Q))ᶜ =
      SomePath F (AlwaysOn Qᶜ) ∪ SomePath F (UntilOn Qᶜ (Pᶜ ∩ Qᶜ))

def complAllAlways : Prop :=
  ∀ (F : Frame.{u}), Serial F → ∀ P : Set F.W,
    (EveryPath F (AlwaysOn P))ᶜ = SomePath F (UntilOn Set.univ Pᶜ)

end Expected
end PC2D1.FND04.CTLOps
