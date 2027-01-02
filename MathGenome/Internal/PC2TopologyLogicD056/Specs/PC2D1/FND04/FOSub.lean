import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.FOL

namespace PC2D1.FND04.FOL.SubExpected
open FirstOrder Function
universe u v w

def free : Prop := ∀ {L : Language.{u,v}} {e : Bool} (a : Formula L e) (σ : Nat → Term L) (y : Nat),
    y ∈ (a.subst σ).fv ↔ ∃ x ∈ a.fv, y ∈ (σ x).varFinset

def congruence : Prop := ∀ {L : Language.{u,v}} {e : Bool} (a b : Formula L e) (σ τ : Nat → Term L),
    a.Alpha b → (∀ x ∈ a.fv, σ x = τ x) → (a.subst σ).Alpha (b.subst τ)

def identity : Prop := ∀ {L : Language.{u,v}} {e : Bool} (a : Formula L e),
    a.subst Language.Term.var = a

def composition : Prop := ∀ {L : Language.{u,v}} {e : Bool} (a : Formula L e) (σ τ : Nat → Term L),
    ((a.subst σ).subst τ).Alpha (a.subst fun x => (σ x).subst τ)

def rename : Prop := ∀ {L : Language.{u,v}} {e : Bool} (a : Formula L e) (x y : Nat),
    y ∉ a.fv.erase x →
    (a.all x).Alpha ((a.inst x (.var y)).all y) ∧
    (a.ex x).Alpha ((a.inst x (.var y)).ex y)

def commute : Prop := ∀ {L : Language.{u,v}} {e : Bool} (a : Formula L e) (x y : Nat)
    (r : Term L) (σ : Nat → Term L), (∀ z ∈ a.fv.erase x, y ∉ (σ z).varFinset) →
    ((a.inst x r).subst σ).Alpha ((a.subst (update σ x (.var y))).inst y (r.subst σ))

def rank : Prop := ∀ {L : Language.{u,v}} {e : Bool} (a : Formula L e) (σ : Nat → Term L),
    (a.subst σ).rank = a.rank

def signed : Prop := ∀ {L : Language.{u,v}} {e : Bool} {s t : Sign} {a b : Formula L e},
    SignedInstance s a t b → ∀ σ : Nat → Term L, SignedInstance s (a.subst σ) t (b.subst σ)

def trans : Prop := ∀ {L : Language.{u,v}} {e : Bool} {s t p : Sign} {a b c : Formula L e},
    SignedInstance s a t b → SignedInstance t b p c → SignedInstance s a p c

def termDep : Prop := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    (r : Term L) (ρ η : Nat → M), (∀ x ∈ r.varFinset, ρ x = η x) → r.realize ρ = r.realize η

def dep : Prop := ∀ {L : Language.{u,v}} {e : Bool} {M : Type w} [L.Structure M] [Nonempty M]
    (a : Formula L e) (ρ η : Nat → M), (∀ x ∈ a.fv, ρ x = η x) → (a.Realize ρ ↔ a.Realize η)

def eval : Prop := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    (r : Term L) (σ : Nat → Term L) (ρ : Nat → M),
    (r.subst σ).realize ρ = r.realize (fun x => (σ x).realize ρ)

def sat : Prop := ∀ {L : Language.{u,v}} {e : Bool} {M : Type w} [L.Structure M] [Nonempty M]
    (a : Formula L e) (σ : Nat → Term L) (ρ : Nat → M),
    (a.subst σ).Realize ρ ↔ a.Realize (fun x => (σ x).realize ρ)

end PC2D1.FND04.FOL.SubExpected
