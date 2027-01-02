import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.FOL

/-! FND-04 C01. Named proof trees. The two Boolean parameters of typing
are independent: e selects the language with logical equality, k permits RAA.
Proof labels and individual variables have separate scopes. -/
namespace PC2D1.FND04.Deductions
open FirstOrder PC2D1.FND04.FOL
universe u v
variable {L : Language.{u,v}} {e : Bool}

abbrev Context (L : Language.{u,v}) (e : Bool) := List (Nat × Formula L e)

def Distinct (Γ : Context L e) := (Γ.map Prod.fst).Nodup
def Available (i : Nat) (Γ : Context L e) := i ∉ Γ.map Prod.fst
def Fresh (a : Nat) (Γ : Context L e) := ∀ h ∈ Γ, a ∉ h.2.fv

/-- The syntax before checking. A quantifier annotation x,B records the
matrix with its object-language binder. The eigenbinder a of gen or
unpack is local to the body proof, never the major premise. -/
inductive Tree (L : Language.{u,v}) (e : Bool) where
  | hyp (i : Nat)
  | pair (p q : Tree L e)
  | fst (p : Tree L e)
  | snd (p : Tree L e)
  | inl (p : Tree L e) (B : Formula L e)
  | inr (A : Formula L e) (p : Tree L e)
  | split (d : Tree L e) (i : Nat) (p : Tree L e) (j : Nat) (q : Tree L e)
  | lam (i : Nat) (A : Formula L e) (p : Tree L e)
  | app (p q : Tree L e)
  | abort (C : Formula L e) (p : Tree L e)
  | gen (x : Nat) (B : Formula L e) (a : Nat) (p : Tree L e)
  | spec (p : Tree L e) (t : Term L)
  | pack (x : Nat) (B : Formula L e) (t : Term L) (p : Tree L e)
  | unpack (d : Tree L e) (a i : Nat) (p : Tree L e)
  | raa (i : Nat) (A : Formula L e) (p : Tree L e)
  | refl (enabled : e = true) (t : Term L)
  | replace (enabled : e = true) (x : Nat) (B : Formula L e) (d p : Tree L e)

/-- Checking in an available context. Use a distinct context at the root.
Alpha changes the representative of a formula without a proof node. -/
inductive Checks (k : Bool) : Context L e → Tree L e → Formula L e → Prop where
  | hyp {Γ i A} : (i,A) ∈ Γ → Checks k Γ (.hyp i) A
  | pair {Γ p q A B} : Checks k Γ p A → Checks k Γ q B → Checks k Γ (.pair p q) (.conj A B)
  | fst {Γ p A B} : Checks k Γ p (.conj A B) → Checks k Γ (.fst p) A
  | snd {Γ p A B} : Checks k Γ p (.conj A B) → Checks k Γ (.snd p) B
  | inl {Γ p A B} : Checks k Γ p A → Checks k Γ (.inl p B) (.disj A B)
  | inr {Γ p A B} : Checks k Γ p B → Checks k Γ (.inr A p) (.disj A B)
  | split {Γ d i p j q A B C} : Checks k Γ d (.disj A B) →
      Available i Γ → Checks k ((i,A)::Γ) p C →
      Available j Γ → Checks k ((j,B)::Γ) q C → Checks k Γ (.split d i p j q) C
  | lam {Γ i A p B} : Available i Γ → Checks k ((i,A)::Γ) p B →
      Checks k Γ (.lam i A p) (.imp A B)
  | app {Γ p q A B} : Checks k Γ p (.imp A B) → Checks k Γ q A → Checks k Γ (.app p q) B
  | abort {Γ C p} : Checks k Γ p .bot → Checks k Γ (.abort C p) C
  | gen {Γ x B a p} : Fresh a Γ → a ∉ (Formula.all x B).fv →
      Checks k Γ p (B.inst x (.var a)) → Checks k Γ (.gen x B a p) (.all x B)
  | spec {Γ p x B} (t : Term L) : Checks k Γ p (.all x B) →
      Checks k Γ (.spec p t) (B.inst x t)
  | pack {Γ x a t p} : Checks k Γ p (Formula.inst a x t) →
      Checks k Γ (.pack x a t p) (.ex x a)
  | unpack {Γ d x B a i p C} : Checks k Γ d (.ex x B) → Fresh a Γ →
      a ∉ (Formula.ex x B).fv → a ∉ Formula.fv C → Available i Γ →
      Checks k ((i,B.inst x (.var a))::Γ) p C → Checks k Γ (.unpack d a i p) C
  | raa {Γ i A p} : k = true → Available i Γ →
      Checks k ((i,Formula.neg A)::Γ) p .bot → Checks k Γ (.raa i A p) A
  | refl {Γ} (h : e = true) (t : Term L) : Checks k Γ (.refl h t) (.equal h t t)
  | replace {Γ x B d p t s} (h : e = true) : Checks k Γ d (.equal h t s) →
      Checks k Γ p (Formula.inst B x t) → Checks k Γ (.replace h x B d p) (B.inst x s)
  | alpha {Γ p A B} : Checks k Γ p A → Formula.Alpha A B → Checks k Γ p B

def Typed (k : Bool) (Γ : Context L e) (p : Tree L e) (A : Formula L e) :=
  Distinct Γ ∧ Checks k Γ p A

def Deduction (k : Bool) (Γ : Context L e) (A : Formula L e) :=
  {p : Tree L e // Typed k Γ p A}

/-- Arbitrary sets, even with infinitely many parameters. Eigenconditions
are checked only on the finite labelled support. -/
def Derives (k : Bool) (S : Set (Formula L e)) (A : Formula L e) :=
  ∃ Γ : Context L e, (∀ h ∈ Γ, h.2 ∈ S) ∧ Nonempty (Deduction k Γ A)

namespace Tree

/-- A common finite avoidance set for both sorts. Object binders inside
formulas are already handled by Formula.subst. -/
def names : Tree L e → Finset Nat
  | .hyp i => {i}
  | .pair p q | .app p q => p.names ∪ q.names
  | .fst p | .snd p => p.names
  | .inl p A | .inr A p | .abort A p => A.fv ∪ p.names
  | .split d i p j q => insert i (insert j (d.names ∪ p.names ∪ q.names))
  | .lam i A p | .raa i A p => insert i (A.fv ∪ p.names)
  | .gen x B a p => insert a (insert x (B.fv ∪ p.names))
  | .spec p t => p.names ∪ t.varFinset
  | .pack x B t p => insert x (B.fv ∪ t.varFinset ∪ p.names)
  | .unpack d a i p => insert a (insert i (d.names ∪ p.names))
  | .refl _ t => t.varFinset
  | .replace _ x B d p => insert x (B.fv ∪ d.names ∪ p.names)

/-- Substitute through a matrix annotation, binding its distinguished slot
just as in the quantifier clause of Formula.subst. -/
def matrix (x : Nat) (B : Formula L e) (σ : Nat → Term L) : Nat × Formula L e :=
  let y := B.binderName x σ
  (y, B.subst (Function.update σ x (.var y)))

/-- Simultaneous traversal with an external fresh supply starting at n.
A label maps to a whole proof, a parameter to a term. Updates are local
to exactly the branches under the corresponding binder. -/
def splice : Tree L e → (Nat → Tree L e) → (Nat → Term L) → Nat → Tree L e
  | .hyp i, ρ, _, _ => ρ i
  | .pair p q, ρ, σ, n => .pair (p.splice ρ σ n) (q.splice ρ σ n)
  | .fst p, ρ, σ, n => .fst (p.splice ρ σ n)
  | .snd p, ρ, σ, n => .snd (p.splice ρ σ n)
  | .inl p A, ρ, σ, n => .inl (p.splice ρ σ n) (A.subst σ)
  | .inr A p, ρ, σ, n => .inr (A.subst σ) (p.splice ρ σ n)
  | .split d i p j q, ρ, σ, n =>
    .split (d.splice ρ σ n) n (p.splice (Function.update ρ i (.hyp n)) σ (n+1))
      n (q.splice (Function.update ρ j (.hyp n)) σ (n+1))
  | .lam i A p, ρ, σ, n =>
    .lam n (A.subst σ) (p.splice (Function.update ρ i (.hyp n)) σ (n+1))
  | .app p q, ρ, σ, n => .app (p.splice ρ σ n) (q.splice ρ σ n)
  | .abort A p, ρ, σ, n => .abort (A.subst σ) (p.splice ρ σ n)
  | .gen x B a p, ρ, σ, n =>
    let m := matrix x B σ
    .gen m.1 m.2 n (p.splice ρ (Function.update σ a (.var n)) (n+1))
  | .spec p t, ρ, σ, n => .spec (p.splice ρ σ n) (t.subst σ)
  | .pack x B t p, ρ, σ, n =>
    let m := matrix x B σ
    .pack m.1 m.2 (t.subst σ) (p.splice ρ σ n)
  | .unpack d a i p, ρ, σ, n =>
    .unpack (d.splice ρ σ n) n n
      (p.splice (Function.update ρ i (.hyp n)) (Function.update σ a (.var n)) (n+1))
  | .raa i A p, ρ, σ, n =>
    .raa n (A.subst σ) (p.splice (Function.update ρ i (.hyp n)) σ (n+1))
  | .refl h t, _, σ, _ => .refl h (t.subst σ)
  | .replace h x B d p, ρ, σ, n =>
    let m := matrix x B σ
    .replace h m.1 m.2 (d.splice ρ σ n) (p.splice ρ σ n)

/-- p[q/i] in the target open context Γ. Include unused assumptions
in the avoidance set for weakening. Disjoint scopes may reuse names. -/
def graft (p : Tree L e) (i : Nat) (q : Tree L e) (Γ : Context L e) : Tree L e :=
  let avoid := Γ.foldr (fun h s => insert h.1 (h.2.fv ∪ s)) (p.names ∪ q.names)
  p.splice (Function.update Tree.hyp i q) FirstOrder.Language.Term.var (avoid.sup id + 1)

end Tree

namespace Expected
def ContextType := Language.{u,v} → Bool → Type (max u v)
def DistinctType := {L : Language.{u,v}} → {e : Bool} → Context L e → Prop
def AvailableType := {L : Language.{u,v}} → {e : Bool} → Nat → Context L e → Prop
def FreshType := {L : Language.{u,v}} → {e : Bool} → Nat → Context L e → Prop
def TreeType := Language.{u,v} → Bool → Type (max u v)
def TreeValue := @PC2D1.FND04.Deductions.Tree
def ChecksType := {L : Language.{u,v}} → {e : Bool} → Bool → Context L e → Tree L e → Formula L e → Prop
def ChecksValue := @PC2D1.FND04.Deductions.Checks
def TypedType := {L : Language.{u,v}} → {e : Bool} → Bool → Context L e → Tree L e → Formula L e → Prop
def DeductionType := {L : Language.{u,v}} → {e : Bool} → Bool → Context L e → Formula L e → Type (max u v)
def DerivesType := {L : Language.{u,v}} → {e : Bool} → Bool → Set (Formula L e) → Formula L e → Prop
def Tree_namesType := {L : Language.{u,v}} → {e : Bool} → Tree L e → Finset Nat
def Tree_matrixType := {L : Language.{u,v}} → {e : Bool} → Nat → Formula L e → (Nat → Term L) → Nat × Formula L e
def Tree_spliceType := {L : Language.{u,v}} → {e : Bool} → Tree L e → (Nat → Tree L e) → (Nat → Term L) → Nat → Tree L e
def Tree_graftType := {L : Language.{u,v}} → {e : Bool} → Tree L e → Nat → Tree L e → Context L e → Tree L e
end Expected
end PC2D1.FND04.Deductions
