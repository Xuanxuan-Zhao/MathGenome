import MathGenome.Internal.Specs.D05.M15.ExteriorPairing.AlternatingForms

/-! R057-D05-365. Laws of the unnormalized product in arbitrary dimension. -/
namespace Specs.NotesR057.D05.U365
open Specs.D05.M15.ExteriorPairing.AlternatingForms
universe u v

def shuffle_assoc : Prop := ∀ {K : Type u} {V : Type v} [Field K]
    [AddCommGroup V] [Module K V] (p q r : ℕ)
    (B : Form K V p) (C : Form K V q) (D : Form K V r),
    (shuffleProduct (shuffleProduct B C) D).domDomCongr (finCongr (Nat.add_assoc p q r)) =
      shuffleProduct B (shuffleProduct C D)

def shuffle_comm : Prop := ∀ {K : Type u} {V : Type v} [Field K]
    [AddCommGroup V] [Module K V] (p q : ℕ) (B : Form K V p) (C : Form K V q),
    shuffleProduct B C = (-1 : K) ^ (p*q) •
      (shuffleProduct C B).domDomCongr (finCongr (Nat.add_comm q p))

def shuffle_zero_left : Prop := ∀ {K : Type u} {V : Type v} [Field K]
    [AddCommGroup V] [Module K V] (p : ℕ) (A : Form K V 0) (B : Form K V p),
    (shuffleProduct A B).domDomCongr (finCongr (Nat.zero_add p)) = A Fin.elim0 • B

def shuffle_zero_right : Prop := ∀ {K : Type u} {V : Type v} [Field K]
    [AddCommGroup V] [Module K V] (p : ℕ) (B : Form K V p) (A : Form K V 0),
    (shuffleProduct B A).domDomCongr (finCongr (Nat.add_zero p)) = A Fin.elim0 • B

end Specs.NotesR057.D05.U365
