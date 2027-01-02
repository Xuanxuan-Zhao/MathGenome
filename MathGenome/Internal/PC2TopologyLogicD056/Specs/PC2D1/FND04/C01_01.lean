import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Sequents
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.FOSub

namespace PC2D1.FND04.Structural
open FirstOrder PC2D1.FND04.FOL Sequents
universe u v
variable {L : Language.{u,v}} [DecidableEq (Pure L)] {c : Bool}

def eigenK {Γ : Context L} {T : Context L} : LK c Γ T → List Nat
  | .leaf _ => []
  | .conjL _ p | .disjR _ p | .impR _ p | .allL _ _ p | .exR _ _ p => eigenK p
  | .allR _ a _ p | .exL _ a _ p => a :: eigenK p
  | .conjR _ p q | .disjL _ p q | .impL _ p q | .cut _ _ p q =>
    eigenK p ++ eigenK q

def eigenJ {Γ : Context L} {T : Pure L} : LJ c Γ T → List Nat
  | .leaf _ => []
  | .conjL _ p | .disjR₁ p | .disjR₂ p | .impR p | .allL _ _ p | .exR _ p => eigenJ p
  | .allR a _ p | .exL _ a _ p => a :: eigenJ p
  | .conjR p q | .disjL _ p q | .impL _ p q | .cut _ _ p q =>
    eigenJ p ++ eigenJ q

def FreshList (S : Finset Nat) (l : List Nat) := l.Nodup ∧ ∀ a ∈ l, a ∉ S

def Covers (σ : Nat → Term L) (Γ Ξ : Context L) :=
  ∀ ⦃A⦄, A ∈ Γ → ∃ B ∈ Ξ, (A.subst σ).Alpha B

namespace Expected
def transportK : Prop := ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] {c : Bool}
    {Γ Δ Ξ Λ : Context L}
    (p : LK c Γ Δ) (σ : Nat → Term L) (S : Finset Nat),
    Covers σ Γ Ξ → Covers σ Δ Λ → ∃ q : LK c Ξ Λ,
      q.height = p.height ∧ FreshList S (eigenK q)

def weakenK : Prop := ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] {c : Bool}
    {Γ Δ Ξ Λ : Context L}
    (p : LK c Γ Δ) (S : Finset Nat),
    Γ ⊆ Ξ → Δ ⊆ Λ → ∃ q : LK c Ξ Λ,
      q.height = p.height ∧ FreshList S (eigenK q)

def substituteK : Prop := ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] {c : Bool}
    {Γ Δ : Context L}
    (p : LK c Γ Δ) (σ : Nat → Term L) (S : Finset Nat),
    ∃ q : LK c (Γ.image (fun A => A.subst σ)) (Δ.image (fun A => A.subst σ)),
      q.height = p.height ∧ FreshList S (eigenK q)

def identityK : Prop := ∀ {L : Language.{u,v}} [DecidableEq (Pure L)]
    {Γ Δ : Context L} {A : Pure L}, A ∈ Γ → A ∈ Δ → Nonempty (LKFree Γ Δ)

def transportJ : Prop := ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] {c : Bool}
    {Γ Ξ : Context L} {C D : Pure L}
    (p : LJ c Γ C) (σ : Nat → Term L) (S : Finset Nat),
    Covers σ Γ Ξ → (C.subst σ).Alpha D → ∃ q : LJ c Ξ D,
      q.height = p.height ∧ FreshList S (eigenJ q)

def weakenJ : Prop := ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] {c : Bool}
    {Γ Ξ : Context L} {C : Pure L}
    (p : LJ c Γ C) (S : Finset Nat),
    Γ ⊆ Ξ → ∃ q : LJ c Ξ C,
      q.height = p.height ∧ FreshList S (eigenJ q)

def substituteJ : Prop := ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] {c : Bool}
    {Γ : Context L} {C : Pure L}
    (p : LJ c Γ C) (σ : Nat → Term L) (S : Finset Nat),
    ∃ q : LJ c (Γ.image (fun A => A.subst σ)) (C.subst σ),
      q.height = p.height ∧ FreshList S (eigenJ q)

def identityJ : Prop := ∀ {L : Language.{u,v}} [DecidableEq (Pure L)]
    {Γ : Context L} {A : Pure L}, A ∈ Γ → Nonempty (LJFree Γ A)

end Expected
end PC2D1.FND04.Structural
