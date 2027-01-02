import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C06_04

namespace PC2D1.FND04.Negative
open FirstOrder FOL Deductions
universe u v
variable {L : Language.{u,v}} {e : Bool}

def translated (Γ : Context L e) : Context L e :=
  Γ.map fun h => (h.1, translate h.2)

/-- Rule annotations of a deduction retained as data for structural recursion.
The tree index includes the original assumption labels and eigenparameters. -/
inductive Trace (k : Bool) : Context L e → Tree L e → Formula L e → Type (max u v) where
  | hyp {Γ i A} : (i,A) ∈ Γ → Trace k Γ (.hyp i) A
  | pair {Γ p q A B} : Trace k Γ p A → Trace k Γ q B → Trace k Γ (.pair p q) (.conj A B)
  | fst {Γ p A B} : Trace k Γ p (.conj A B) → Trace k Γ (.fst p) A
  | snd {Γ p A B} : Trace k Γ p (.conj A B) → Trace k Γ (.snd p) B
  | inl {Γ p A B} : Trace k Γ p A → Trace k Γ (.inl p B) (.disj A B)
  | inr {Γ p A B} : Trace k Γ p B → Trace k Γ (.inr A p) (.disj A B)
  | split {Γ d i p j q A B C} : Trace k Γ d (.disj A B) →
      Available i Γ → Trace k ((i,A)::Γ) p C →
      Available j Γ → Trace k ((j,B)::Γ) q C → Trace k Γ (.split d i p j q) C
  | lam {Γ i A p B} : Available i Γ → Trace k ((i,A)::Γ) p B →
      Trace k Γ (.lam i A p) (.imp A B)
  | app {Γ p q A B} : Trace k Γ p (.imp A B) → Trace k Γ q A → Trace k Γ (.app p q) B
  | abort {Γ C p} : Trace k Γ p .bot → Trace k Γ (.abort C p) C
  | gen {Γ x B a p} : Fresh a Γ → a ∉ (Formula.all x B).fv →
      Trace k Γ p (B.inst x (.var a)) → Trace k Γ (.gen x B a p) (.all x B)
  | spec {Γ p x B} (t : Term L) : Trace k Γ p (.all x B) →
      Trace k Γ (.spec p t) (B.inst x t)
  | pack {Γ x a t p} : Trace k Γ p (Formula.inst a x t) →
      Trace k Γ (.pack x a t p) (.ex x a)
  | unpack {Γ d x B a i p C} : Trace k Γ d (.ex x B) → Fresh a Γ →
      a ∉ (Formula.ex x B).fv → a ∉ Formula.fv C → Available i Γ →
      Trace k ((i,B.inst x (.var a))::Γ) p C → Trace k Γ (.unpack d a i p) C
  | raa {Γ i A p} : k = true → Available i Γ →
      Trace k ((i,Formula.neg A)::Γ) p .bot → Trace k Γ (.raa i A p) A
  | refl {Γ} (h : e = true) (t : Term L) : Trace k Γ (.refl h t) (.equal h t t)
  | replace {Γ x B d p t s} (h : e = true) : Trace k Γ d (.equal h t s) →
      Trace k Γ p (Formula.inst B x t) → Trace k Γ (.replace h x B d p) (B.inst x s)
  | alpha {Γ p A B} : Trace k Γ p A → Formula.Alpha A B → Trace k Γ p B

namespace Expected
def annotations : Prop := ∀ {L : Language.{u,v}} {e k : Bool}
    {Γ : Context L e} {p A}, Checks k Γ p A ↔ Nonempty (Trace k Γ p A)

def effective : Prop := ∀ {L : Language.{u,v}} {e : Bool},
  Nonempty (∀ {Γ : Context L e} {p A}, Distinct Γ → Trace true Γ p A →
    Deduction false (translated Γ) (translate A))

def labelled : Prop := ∀ {L : Language.{u,v}} {e : Bool} (Γ : Context L e) (A : Formula L e),
  Nonempty (Deduction true Γ A) ↔ Nonempty (Deduction false (translated Γ) (translate A))

def consequence : Prop := ∀ {L : Language.{u,v}} {e : Bool} (S : Set (Formula L e)) (A : Formula L e),
  Derives true S A ↔ Derives false (translate '' S) (translate A)
end Expected
end PC2D1.FND04.Negative
