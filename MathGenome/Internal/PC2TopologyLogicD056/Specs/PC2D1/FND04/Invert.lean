import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Sequents

namespace PC2D1.FND04.Invert.Expected
open FirstOrder PC2D1.FND04.FOL Sequents
universe u v

def lkConjL : Prop :=
  ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] (Γ Δ : Context L) (A B : Pure L)
    (p : LKFree Γ Δ),
    Formula.conj A B ∈ Γ →
    ∃ q : LKFree (insert A (insert B Γ)) Δ, q.height ≤ p.height

def lkConjR : Prop :=
  ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] (Γ Δ : Context L) (A B : Pure L)
    (p : LKFree Γ Δ),
    Formula.conj A B ∈ Δ →
    (∃ q : LKFree Γ (insert A Δ), q.height ≤ p.height) ∧
    (∃ q : LKFree Γ (insert B Δ), q.height ≤ p.height)

def lkDisjL : Prop :=
  ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] (Γ Δ : Context L) (A B : Pure L)
    (p : LKFree Γ Δ),
    Formula.disj A B ∈ Γ →
    (∃ q : LKFree (insert A Γ) Δ, q.height ≤ p.height) ∧
    (∃ q : LKFree (insert B Γ) Δ, q.height ≤ p.height)

def lkDisjR : Prop :=
  ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] (Γ Δ : Context L) (A B : Pure L)
    (p : LKFree Γ Δ),
    Formula.disj A B ∈ Δ →
    ∃ q : LKFree Γ (insert A (insert B Δ)), q.height ≤ p.height

def lkImpL : Prop :=
  ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] (Γ Δ : Context L) (A B : Pure L)
    (p : LKFree Γ Δ),
    Formula.imp A B ∈ Γ →
    (∃ q : LKFree Γ (insert A Δ), q.height ≤ p.height) ∧
    (∃ q : LKFree (insert B Γ) Δ, q.height ≤ p.height)

def lkImpR : Prop :=
  ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] (Γ Δ : Context L) (A B : Pure L)
    (p : LKFree Γ Δ),
    Formula.imp A B ∈ Δ →
    ∃ q : LKFree (insert A Γ) (insert B Δ), q.height ≤ p.height

def lkAllL : Prop :=
  ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] (Γ Δ : Context L) (x : Nat) (A : Pure L)
    (p : LKFree Γ Δ),
    Formula.all x A ∈ Γ →
    ∀ t : Term L,
    ∃ q : LKFree (insert (A.inst x t) Γ) Δ, q.height ≤ p.height

def lkAllR : Prop :=
  ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] (Γ Δ : Context L) (x : Nat) (A : Pure L)
    (p : LKFree Γ Δ),
    Formula.all x A ∈ Δ →
    ∀ a : Nat, a ∉ params Γ ∪ params Δ →
    ∃ q : LKFree Γ (insert (A.inst x (.var a)) Δ), q.height ≤ p.height

def lkExL : Prop :=
  ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] (Γ Δ : Context L) (x : Nat) (A : Pure L)
    (p : LKFree Γ Δ),
    Formula.ex x A ∈ Γ →
    ∀ a : Nat, a ∉ params Γ ∪ params Δ →
    ∃ q : LKFree (insert (A.inst x (.var a)) Γ) Δ, q.height ≤ p.height

def lkExR : Prop :=
  ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] (Γ Δ : Context L) (x : Nat) (A : Pure L)
    (p : LKFree Γ Δ),
    Formula.ex x A ∈ Δ →
    ∀ t : Term L,
    ∃ q : LKFree Γ (insert (A.inst x t) Δ), q.height ≤ p.height

def ljConjL : Prop :=
  ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] (Γ : Context L) (C : Pure L) (A B : Pure L)
    (p : LJFree Γ C),
    Formula.conj A B ∈ Γ →
    ∃ q : LJFree (insert A (insert B Γ)) C, q.height ≤ p.height

def ljConjR : Prop :=
  ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] (Γ : Context L) (A B : Pure L)
    (p : LJFree Γ (Formula.conj A B)),
    (∃ q : LJFree Γ A, q.height ≤ p.height) ∧
    (∃ q : LJFree Γ B, q.height ≤ p.height)

def ljDisjL : Prop :=
  ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] (Γ : Context L) (C : Pure L) (A B : Pure L)
    (p : LJFree Γ C),
    Formula.disj A B ∈ Γ →
    (∃ q : LJFree (insert A Γ) C, q.height ≤ p.height) ∧
    (∃ q : LJFree (insert B Γ) C, q.height ≤ p.height)

def ljImpL : Prop :=
  ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] (Γ : Context L) (C : Pure L) (A B : Pure L)
    (p : LJFree Γ C),
    Formula.imp A B ∈ Γ →
    ∃ q : LJFree (insert B Γ) C, q.height ≤ p.height

def ljImpR : Prop :=
  ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] (Γ : Context L) (A B : Pure L)
    (p : LJFree Γ (Formula.imp A B)),
    ∃ q : LJFree (insert A Γ) B, q.height ≤ p.height

def ljAllL : Prop :=
  ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] (Γ : Context L) (C : Pure L) (x : Nat) (A : Pure L)
    (p : LJFree Γ C),
    Formula.all x A ∈ Γ →
    ∀ t : Term L,
    ∃ q : LJFree (insert (A.inst x t) Γ) C, q.height ≤ p.height

def ljAllR : Prop :=
  ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] (Γ : Context L) (x : Nat) (A : Pure L)
    (p : LJFree Γ (Formula.all x A)),
    ∀ a : Nat, a ∉ params Γ ∪ (Formula.all x A).fv →
    ∃ q : LJFree Γ (A.inst x (.var a)), q.height ≤ p.height

def ljExL : Prop :=
  ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] (Γ : Context L) (C : Pure L) (x : Nat) (A : Pure L)
    (p : LJFree Γ C),
    Formula.ex x A ∈ Γ →
    ∀ a : Nat, a ∉ params Γ ∪ C.fv →
    ∃ q : LJFree (insert (A.inst x (.var a)) Γ) C, q.height ≤ p.height

end PC2D1.FND04.Invert.Expected
