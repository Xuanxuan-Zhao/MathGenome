import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C01_10

namespace PC2D1.FND04.Frames
open FirstOrder PC2D1.FND04.FOL PC2D1.FND04.Deductions
universe u v
variable {L : Language.{u,v}}
local notation "F" => Formula L false
local notation "V" => Language.Term.var

/-- Typing with two additional records: undischarged labelled leaves and
all node formulas (including representatives at alpha conversions). -/
inductive Record : Context L false → Tree L false → F → Context L false → List (F) → Prop where
  | hyp {Γ i A} : (i,A) ∈ Γ → Record Γ (.hyp i) A [(i,A)] [A]
  | pair {Γ p q A B U W S R} : Record Γ p A U S → Record Γ q B W R →
      Record Γ (.pair p q) (.conj A B) (U ++ W) (.conj A B :: (S ++ R))
  | fst {Γ p A B U S} : Record Γ p (.conj A B) U S → Record Γ (.fst p) A U (A::S)
  | snd {Γ p A B U S} : Record Γ p (.conj A B) U S → Record Γ (.snd p) B U (B::S)
  | inl {Γ p A B U S} : Record Γ p A U S → Record Γ (.inl p B) (.disj A B) U (.disj A B::S)
  | inr {Γ p A B U S} : Record Γ p B U S → Record Γ (.inr A p) (.disj A B) U (.disj A B::S)
  | split {Γ d i p j q A B C U W Z S R H} : Record Γ d (.disj A B) U S →
      Available i Γ → Record ((i,A)::Γ) p C W R →
      Available j Γ → Record ((j,B)::Γ) q C Z H →
      Record Γ (.split d i p j q) C (U ++ W.filter (·.1 != i) ++ Z.filter (·.1 != j))
        (C :: (S ++ R ++ H))
  | lam {Γ i A p B U S} : Available i Γ → Record ((i,A)::Γ) p B U S →
      Record Γ (.lam i A p) (.imp A B) (U.filter (·.1 != i)) (.imp A B::S)
  | app {Γ p q A B U W S R} : Record Γ p (.imp A B) U S → Record Γ q A W R →
      Record Γ (.app p q) B (U ++ W) (B :: (S ++ R))
  | abort {Γ C p U S} : Record Γ p .bot U S → Record Γ (.abort C p) C U (C::S)
  | gen {Γ x B a p U S} : Fresh a Γ → a ∉ (Formula.all x B).fv →
      Record Γ p (B.inst x (V a)) U S → Record Γ (.gen x B a p) (.all x B) U (.all x B::S)
  | spec {Γ p x B U S} (t : Term L) : Record Γ p (.all x B) U S →
      Record Γ (.spec p t) (B.inst x t) U (B.inst x t::S)
  | pack {Γ x a t p U S} : Record Γ p (Formula.inst a x t) U S →
      Record Γ (.pack x a t p) (.ex x a) U (.ex x a::S)
  | unpack {Γ d x B a i p C U W S R} : Record Γ d (.ex x B) U S → Fresh a Γ →
      a ∉ (Formula.ex x B).fv → a ∉ Formula.fv C → Available i Γ →
      Record ((i,B.inst x (V a))::Γ) p C W R →
      Record Γ (.unpack d a i p) C (U ++ W.filter (·.1 != i)) (C :: (S ++ R))
  | alpha {Γ p A B U S} : Record Γ p A U S → Formula.Alpha A B → Record Γ p B U (B::S)

def Analytic {L : Language.{u,v}} (U : Context L false) (A D : Pure L) :=
  (∃ s, SignedInstance .pos A s D) ∨ ∃ h ∈ U, ∃ s, SignedInstance .neg h.2 s D

namespace Expected
def normalization : Prop :=
  ∀ {L : Language.{u,v}} {Γ : Context L false} {p A},
    Typed false Γ p A → NormalReduct Γ A p

def recorded : Prop :=
  ∀ {L : Language.{u,v}} {Γ : Context L false} {p A},
    Checks false Γ p A → ∃ U S, Record Γ p A U S

def subformula : Prop :=
  ∀ {L : Language.{u,v}} {Γ : Context L false} {p A U S},
    Record Γ p A U S → Normal p → ∀ D ∈ S, Analytic U A D
end Expected
end PC2D1.FND04.Frames
