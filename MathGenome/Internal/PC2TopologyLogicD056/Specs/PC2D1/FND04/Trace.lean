import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Sequents

namespace PC2D1.FND04.Trace
open FirstOrder PC2D1.FND04.FOL PC2D1.FND04.Sequents
universe u v
variable {L : Language.{u,v}}

/-- Signed descendants of the end sequent, including the end entries themselves. -/
def Below (Γ Δ : Context L) (s : Sign) (A : Pure L) : Prop :=
  ∃ t B, (match t with
    | Sign.neg => B ∈ Γ
    | Sign.pos => B ∈ Δ) ∧ SignedInstance t B s A

def Side (P : Sign → Pure L → Prop) (s : Sign) (Γ : Context L) : Prop :=
  ∀ A ∈ Γ, P s A

variable [DecidableEq (Pure L)] {b : Bool}

/-- Test each sequent, including leaves and both premises of branching rules. -/
def throughoutLK (P : Sign → Pure L → Prop) {Γ Δ : Context L} (d : LK b Γ Δ) : Prop :=
  (Side P .neg Γ ∧ Side P .pos Δ) ∧
  match d with
  | .leaf _ => True
  | .conjL _ p | .disjR _ p | .impR _ p | .allL _ _ p | .exR _ _ p
  | .allR _ _ _ p | .exL _ _ _ p => throughoutLK P p
  | .conjR _ p q | .disjL _ p q | .impL _ p q | .cut _ _ p q =>
    throughoutLK P p ∧ throughoutLK P q

def throughoutLJ (P : Sign → Pure L → Prop) {Γ : Context L} {C : Pure L}
    (d : LJ b Γ C) : Prop :=
  (Side P .neg Γ ∧ P .pos C) ∧
  match d with
  | .leaf _ => True
  | .conjL _ p | .disjR₁ p | .disjR₂ p | .impR p | .allL _ _ p | .exR _ p
  | .allR _ _ p | .exL _ _ _ p => throughoutLJ P p
  | .conjR p q | .disjL _ p q | .impL _ p q | .cut _ _ p q =>
    throughoutLJ P p ∧ throughoutLJ P q

namespace Expected
def lk : Prop := ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] {Γ Δ : Context L}
    (d : LKFree Γ Δ), throughoutLK (Below Γ Δ) d

def lj : Prop := ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] {Γ : Context L} {C : Pure L}
    (d : LJFree Γ C), throughoutLJ (Below Γ {C}) d
end Expected
end PC2D1.FND04.Trace
