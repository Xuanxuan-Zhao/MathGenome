import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.FOL

namespace PC2D1.FND04.Sequents
open FirstOrder PC2D1.FND04.FOL
universe u v
variable {L : Language.{u,v}}

/-- Syntactic equality, given equality tests for the two families of symbols. -/
instance formulaDecEq [∀ n, DecidableEq (L.Functions n)]
    [∀ n, DecidableEq (L.Relations n)] {e : Bool} : DecidableEq (Formula L e)
  | @Formula.atom _ _ m r ts, @Formula.atom _ _ n s us =>
    if h : m = n then
      decidable_of_iff (r = h ▸ s ∧ ∀ i : Fin m, ts i = us (Fin.cast h i)) (by
        subst h
        simp [funext_iff])
    else .isFalse (by simp [h])
  | .equal _ t s, .equal _ u v => decidable_of_iff (t = u ∧ s = v) (by simp)
  | .bot, .bot => .isTrue rfl
  | .conj a b, .conj d f =>
    letI : DecidableEq (Formula L e) := formulaDecEq
    decidable_of_iff (a = d ∧ b = f) (by simp)
  | .disj a b, .disj d f =>
    letI : DecidableEq (Formula L e) := formulaDecEq
    decidable_of_iff (a = d ∧ b = f) (by simp)
  | .imp a b, .imp d f =>
    letI : DecidableEq (Formula L e) := formulaDecEq
    decidable_of_iff (a = d ∧ b = f) (by simp)
  | .all a b, .all d f =>
    letI : DecidableEq (Formula L e) := formulaDecEq
    decidable_of_iff (a = d ∧ b = f) (by simp)
  | .ex a b, .ex d f =>
    letI : DecidableEq (Formula L e) := formulaDecEq
    decidable_of_iff (a = d ∧ b = f) (by simp)
  | .equal .., .atom ..
  | .bot .., .atom ..
  | .conj .., .atom ..
  | .disj .., .atom ..
  | .imp .., .atom ..
  | .all .., .atom ..
  | .ex .., .atom .. => .isFalse (by simp)
  | .atom .., .equal ..
  | .bot .., .equal ..
  | .conj .., .equal ..
  | .disj .., .equal ..
  | .imp .., .equal ..
  | .all .., .equal ..
  | .ex .., .equal .. => .isFalse (by simp)
  | .atom .., .bot ..
  | .equal .., .bot ..
  | .conj .., .bot ..
  | .disj .., .bot ..
  | .imp .., .bot ..
  | .all .., .bot ..
  | .ex .., .bot .. => .isFalse (by simp)
  | .atom .., .conj ..
  | .equal .., .conj ..
  | .bot .., .conj ..
  | .disj .., .conj ..
  | .imp .., .conj ..
  | .all .., .conj ..
  | .ex .., .conj .. => .isFalse (by simp)
  | .atom .., .disj ..
  | .equal .., .disj ..
  | .bot .., .disj ..
  | .conj .., .disj ..
  | .imp .., .disj ..
  | .all .., .disj ..
  | .ex .., .disj .. => .isFalse (by simp)
  | .atom .., .imp ..
  | .equal .., .imp ..
  | .bot .., .imp ..
  | .conj .., .imp ..
  | .disj .., .imp ..
  | .all .., .imp ..
  | .ex .., .imp .. => .isFalse (by simp)
  | .atom .., .all ..
  | .equal .., .all ..
  | .bot .., .all ..
  | .conj .., .all ..
  | .disj .., .all ..
  | .imp .., .all ..
  | .ex .., .all .. => .isFalse (by simp)
  | .atom .., .ex ..
  | .equal .., .ex ..
  | .bot .., .ex ..
  | .conj .., .ex ..
  | .disj .., .ex ..
  | .imp .., .ex ..
  | .all .., .ex .. => .isFalse (by simp)

abbrev Context (L : Language.{u,v}) := Finset (Pure L)

def params (Γ : Context L) := Γ.biUnion Formula.fv

def atomic : Pure L → Bool
  | .atom .. => true
  | _ => false

variable [DecidableEq (Pure L)]

def closes (Γ Δ : Context L) : Prop :=
  Formula.bot ∈ Γ ∨ ∃ A ∈ Γ, atomic A = true ∧ A ∈ Δ

instance closesDecidable (Γ Δ : Context L) : Decidable (closes Γ Δ) := by
  unfold closes
  infer_instance

/-- LK with cumulative premises. A cut node stores both original contexts
on each side and its cut formula, even if their unions overlap. -/
inductive LK (cuts : Bool) : Context L → Context L → Type (max u v) where
  | leaf {Γ Δ} (h : closes Γ Δ) : LK cuts Γ Δ
  | conjL {Γ Δ A B} (h : Formula.conj A B ∈ Γ)
      (p : LK cuts (insert A (insert B Γ)) Δ) : LK cuts Γ Δ
  | conjR {Γ Δ A B} (h : Formula.conj A B ∈ Δ)
      (p : LK cuts Γ (insert A Δ)) (q : LK cuts Γ (insert B Δ)) : LK cuts Γ Δ
  | disjL {Γ Δ A B} (h : Formula.disj A B ∈ Γ)
      (p : LK cuts (insert A Γ) Δ) (q : LK cuts (insert B Γ) Δ) : LK cuts Γ Δ
  | disjR {Γ Δ A B} (h : Formula.disj A B ∈ Δ)
      (p : LK cuts Γ (insert A (insert B Δ))) : LK cuts Γ Δ
  | impL {Γ Δ A B} (h : Formula.imp A B ∈ Γ)
      (p : LK cuts Γ (insert A Δ)) (q : LK cuts (insert B Γ) Δ) : LK cuts Γ Δ
  | impR {Γ Δ A B} (h : Formula.imp A B ∈ Δ)
      (p : LK cuts (insert A Γ) (insert B Δ)) : LK cuts Γ Δ
  | allL {Γ Δ x A} (h : Formula.all x A ∈ Γ) (t : Term L)
      (p : LK cuts (insert (A.inst x t) Γ) Δ) : LK cuts Γ Δ
  | allR {Γ Δ x A} (h : Formula.all x A ∈ Δ) (a : Nat)
      (fresh : a ∉ params Γ ∪ params Δ)
      (p : LK cuts Γ (insert (A.inst x (.var a)) Δ)) : LK cuts Γ Δ
  | exL {Γ Δ x A} (h : Formula.ex x A ∈ Γ) (a : Nat)
      (fresh : a ∉ params Γ ∪ params Δ)
      (p : LK cuts (insert (A.inst x (.var a)) Γ) Δ) : LK cuts Γ Δ
  | exR {Γ Δ x A} (h : Formula.ex x A ∈ Δ) (t : Term L)
      (p : LK cuts Γ (insert (A.inst x t) Δ)) : LK cuts Γ Δ
  | cut {Γ Δ Ξ Λ} (allowed : cuts = true) (D : Pure L)
      (p : LK cuts Γ (insert D Δ)) (q : LK cuts (insert D Ξ) Λ) :
      LK cuts (Γ ∪ Ξ) (Δ ∪ Λ)

/-- LJ with a single target. The two right disjunction constructors
record the chosen branch even if the disjuncts coincide. -/
inductive LJ (cuts : Bool) : Context L → Pure L → Type (max u v) where
  | leaf {Γ C} (h : closes Γ {C}) : LJ cuts Γ C
  | conjL {Γ C A B} (h : Formula.conj A B ∈ Γ)
      (p : LJ cuts (insert A (insert B Γ)) C) : LJ cuts Γ C
  | conjR {Γ A B} (p : LJ cuts Γ A) (q : LJ cuts Γ B) : LJ cuts Γ (.conj A B)
  | disjL {Γ C A B} (h : Formula.disj A B ∈ Γ)
      (p : LJ cuts (insert A Γ) C) (q : LJ cuts (insert B Γ) C) : LJ cuts Γ C
  | disjR₁ {Γ A B} (p : LJ cuts Γ A) : LJ cuts Γ (.disj A B)
  | disjR₂ {Γ A B} (p : LJ cuts Γ B) : LJ cuts Γ (.disj A B)
  | impL {Γ C A B} (h : Formula.imp A B ∈ Γ)
      (p : LJ cuts Γ A) (q : LJ cuts (insert B Γ) C) : LJ cuts Γ C
  | impR {Γ A B} (p : LJ cuts (insert A Γ) B) : LJ cuts Γ (.imp A B)
  | allL {Γ C x A} (h : Formula.all x A ∈ Γ) (t : Term L)
      (p : LJ cuts (insert (A.inst x t) Γ) C) : LJ cuts Γ C
  | allR {Γ x} {A : Pure L} (a : Nat)
      (fresh : a ∉ params Γ ∪ (Formula.all x A).fv)
      (p : LJ cuts Γ (A.inst x (.var a))) : LJ cuts Γ (.all x A)
  | exL {Γ x A} {C : Pure L} (h : Formula.ex x A ∈ Γ) (a : Nat)
      (fresh : a ∉ params Γ ∪ C.fv)
      (p : LJ cuts (insert (A.inst x (.var a)) Γ) C) : LJ cuts Γ C
  | exR {Γ x} {A : Pure L} (t : Term L)
      (p : LJ cuts Γ (A.inst x t)) : LJ cuts Γ (.ex x A)
  | cut {Γ Ξ C} (allowed : cuts = true) (D : Pure L)
      (p : LJ cuts Γ D) (q : LJ cuts (insert D Ξ) C) : LJ cuts (Γ ∪ Ξ) C

variable {cuts : Bool}

def LK.height {Γ Δ : Context L} : LK cuts Γ Δ → Nat
  | .leaf _ => 0
  | .conjL _ p | .disjR _ p | .impR _ p | .allL _ _ p | .exR _ _ p
  | .allR _ _ _ p | .exL _ _ _ p => p.height + 1
  | .conjR _ p q | .disjL _ p q | .impL _ p q | .cut _ _ p q =>
    max p.height q.height + 1

def LJ.height {Γ : Context L} {C : Pure L} : LJ cuts Γ C → Nat
  | .leaf _ => 0
  | .conjL _ p | .disjR₁ p | .disjR₂ p | .impR p | .allL _ _ p | .exR _ p
  | .allR _ _ p | .exL _ _ _ p => p.height + 1
  | .conjR p q | .disjL _ p q | .impL _ p q | .cut _ _ p q =>
    max p.height q.height + 1

abbrev LKFree (Γ Δ : Context L) := LK false Γ Δ
abbrev LJFree (Γ : Context L) (C : Pure L) := LJ false Γ C

namespace Expected
def formulaDecEqType := {L : Language.{u,v}} → [∀ n, DecidableEq (L.Functions n)] →
    [∀ n, DecidableEq (L.Relations n)] → {e : Bool} → DecidableEq (Formula L e)
def ContextType := Language.{u,v} → Type (max u v)
def paramsType := {L : Language.{u,v}} → Context L → Finset Nat
def atomicType := {L : Language.{u,v}} → Pure L → Bool
def closesType := {L : Language.{u,v}} → Context L → Context L → Prop
def closesDecidableType := {L : Language.{u,v}} → [DecidableEq (Pure L)] →
    (Γ Δ : Context L) → Decidable (closes Γ Δ)
def LKType := {L : Language.{u,v}} → [DecidableEq (Pure L)] →
    Bool → Context L → Context L → Type (max u v)
def LJType := {L : Language.{u,v}} → [DecidableEq (Pure L)] →
    Bool → Context L → Pure L → Type (max u v)
def LKValue := @LK
def LJValue := @LJ
def LK_heightType := {L : Language.{u,v}} → [DecidableEq (Pure L)] →
    {b : Bool} → {Γ Δ : Context L} → LK b Γ Δ → Nat
def LJ_heightType := {L : Language.{u,v}} → [DecidableEq (Pure L)] →
    {b : Bool} → {Γ : Context L} → {C : Pure L} → LJ b Γ C → Nat
def LKFreeType := {L : Language.{u,v}} → [DecidableEq (Pure L)] →
    Context L → Context L → Type (max u v)
def LJFreeType := {L : Language.{u,v}} → [DecidableEq (Pure L)] →
    Context L → Pure L → Type (max u v)
end Expected
end PC2D1.FND04.Sequents
