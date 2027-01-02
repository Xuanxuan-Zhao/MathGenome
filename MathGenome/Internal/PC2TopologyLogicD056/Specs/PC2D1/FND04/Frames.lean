import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Insertion

namespace PC2D1.FND04.Frames
open FirstOrder Function PC2D1.FND04.FOL PC2D1.FND04.Deductions
universe u v
variable {L : Language.{u,v}}
local notation "V" => Language.Term.var
local notation "T" => Tree L false
local notation "G" => Context L false
local notation "F" => Formula L false
local notation "J" => @Checks L false false

inductive Frame (L : Language.{u,v}) where
  | fst | snd
  | app (q : Tree L false)
  | spec (t : Term L)
  | split (i : Nat) (p : Tree L false) (j : Nat) (q : Tree L false)
  | unpack (a i : Nat) (p : Tree L false)
  | abort (C : Pure L)

def plug : Frame L → T → T
  | .fst, d => .fst d
  | .snd, d => .snd d
  | .app q, d => .app d q
  | .spec t, d => .spec d t
  | .split i p j q, d => .split d i p j q
  | .unpack a i p, d => .unpack d a i p
  | .abort C, d => .abort C d

inductive Fits (Γ : G) : Frame L → F → F → Prop where
  | fst {A B} : Fits Γ .fst (.conj A B) A
  | snd {A B} : Fits Γ .snd (.conj A B) B
  | app {A B q} : J Γ q A → Fits Γ (.app q) (.imp A B) B
  | spec {x B} (t) : Fits Γ (.spec t) (.all x B) (B.inst x t)
  | split {i p j q A B C} : Available i Γ → J ((i,A)::Γ) p C →
      Available j Γ → J ((j,B)::Γ) q C → Fits Γ (.split i p j q) (.disj A B) C
  | unpack {a i p x B C} : Fresh a Γ → a ∉ (Formula.ex x B).fv → a ∉ Formula.fv C →
      Available i Γ → J ((i,B.inst x (.var a))::Γ) p C →
      Fits Γ (.unpack a i p) (.ex x B) C
  | abort {C} : Fits Γ (.abort C) .bot C
  | conv {E A B C D} : Fits Γ E A B → Formula.Alpha C A → Formula.Alpha B D → Fits Γ E C D

/-- Shape predicates on trees. Use with Typed false for deductions. -/
inductive Shape : Bool → T → Prop where
  | hyp {i} : Shape true (.hyp i)
  | fst {p} : Shape true p → Shape true (.fst p)
  | snd {p} : Shape true p → Shape true (.snd p)
  | app {p q} : Shape true p → Shape false q → Shape true (.app p q)
  | spec {p t} : Shape true p → Shape true (.spec p t)
  | neutral {p} : Shape true p → Shape false p
  | pair {p q} : Shape false p → Shape false q → Shape false (.pair p q)
  | inl {p B} : Shape false p → Shape false (.inl p B)
  | inr {p A} : Shape false p → Shape false (.inr A p)
  | lam {i A p} : Shape false p → Shape false (.lam i A p)
  | gen {x B a p} : Shape false p → Shape false (.gen x B a p)
  | pack {x B t p} : Shape false p → Shape false (.pack x B t p)
  | split {d i p j q} : Shape true d → Shape false p → Shape false q →
      Shape false (.split d i p j q)
  | unpack {d a i p} : Shape true d → Shape false p → Shape false (.unpack d a i p)
  | abort {d C} : Shape true d → Shape false (.abort C d)

abbrev Neutral (p : T) := Shape true p
abbrev Normal (p : T) := Shape false p

/-- Host binders begin at n, binders of inserted copies at n+n. -/
def insertProof (p : T) (i : Nat) (q : T) (σ : Nat → Term L) (n : Nat) :=
  p.splice (update Tree.hyp i (q.splice Tree.hyp V (n+n))) σ n

def branch (p : T) (i : Nat) (σ : Nat → Term L) (n : Nat) :=
  p.splice (update Tree.hyp i (.hyp n)) σ (n+1)

/-- Refresh the local scopes of the moved elimination. -/
def refresh (n : Nat) : Frame L → Frame L
  | .app q => .app (q.splice Tree.hyp V n)
  | .split i p j q => .split n (branch p i V n) n (branch q j V n)
  | .unpack a i p => .unpack n n (branch p i (single a (.var n)) n)
  | E => E

/-- One marked contraction in a deduction, with a supply parameter.
Each constructor records only input premises. -/
inductive Move : G → T → F → (Nat → T) → Prop where
  | fstPair {Γ p q A B} : J Γ p A → J Γ q B → Move Γ (.fst (.pair p q)) A (fun _ => p)
  | sndPair {Γ p q A B} : J Γ p A → J Γ q B → Move Γ (.snd (.pair p q)) B (fun _ => q)
  | beta {Γ i A p q B} : Available i Γ → J ((i,A)::Γ) p B → J Γ q A →
      Move Γ (.app (.lam i A p) q) B (insertProof p i q V)
  | left {Γ i j A B d p q C} : J Γ d A → Available i Γ → J ((i,A)::Γ) p C →
      Available j Γ → J ((j,B)::Γ) q C →
      Move Γ (.split (.inl d B) i p j q) C (insertProof p i d V)
  | right {Γ i j A B d p q C} : J Γ d B → Available i Γ → J ((i,A)::Γ) p C →
      Available j Γ → J ((j,B)::Γ) q C →
      Move Γ (.split (.inr A d) i p j q) C (insertProof q j d V)
  | universal {Γ x B a p} (t) : Fresh a Γ → a ∉ (Formula.all x B).fv →
      J Γ p (B.inst x (.var a)) →
      Move Γ (.spec (.gen x B a p) t) (B.inst x t) (p.splice Tree.hyp (single a t))
  | existential {Γ x B t d a i p C} : J Γ d (Formula.inst B x t) → Fresh a Γ →
      a ∉ (Formula.ex x B).fv → a ∉ Formula.fv C → Available i Γ →
      J ((i,B.inst x (.var a))::Γ) p C →
      Move Γ (.unpack (.pack x B t d) a i p) C (insertProof p i d (single a t))
  | casesThrough {Γ E d i p j q A B C D} : J Γ d (.disj A B) →
      Available i Γ → J ((i,A)::Γ) p C → Available j Γ → J ((j,B)::Γ) q C →
      Fits Γ E C D → Move Γ (plug E (.split d i p j q)) D
        (fun n => .split d n (plug (refresh (n+n) E) (branch p i V n)) n (plug (refresh (n+n) E) (branch q j V n)))
  | unpackThrough {Γ E d x B a i p C D} : J Γ d (.ex x B) → Fresh a Γ →
      a ∉ (Formula.ex x B).fv → a ∉ Formula.fv C → Available i Γ →
      J ((i,B.inst x (.var a))::Γ) p C → Fits Γ E C D →
      Move Γ (plug E (.unpack d a i p)) D
        (fun n => .unpack d n n (plug (refresh (n+n) E) (branch p i (single a (.var n)) n)))
  | collapse {Γ E d C D} : J Γ d .bot → Fits Γ E C D →
      Move Γ (plug E (.abort C d)) D (fun _ => .abort D d)
  | major {Γ E p A B r} : Move Γ p A r → Fits Γ E A B →
      Move Γ (plug E p) B (fun n => plug E (r n))
  | minor {Γ p q A B r} : J Γ p (.imp A B) → Move Γ q A r →
      Move Γ (.app p q) B (fun n => .app p (r n))
  | pairL {Γ p q A B r} : Move Γ p A r → J Γ q B →
      Move Γ (.pair p q) (.conj A B) (fun n => .pair (r n) q)
  | pairR {Γ p q A B r} : J Γ p A → Move Γ q B r →
      Move Γ (.pair p q) (.conj A B) (fun n => .pair p (r n))
  | inl {Γ p A B r} : Move Γ p A r → Move Γ (.inl p B) (.disj A B) (fun n => .inl (r n) B)
  | inr {Γ p A B r} : Move Γ p B r → Move Γ (.inr A p) (.disj A B) (fun n => .inr A (r n))
  | lam {Γ i A p B r} : Available i Γ → Move ((i,A)::Γ) p B r →
      Move Γ (.lam i A p) (.imp A B) (fun n => .lam i A (r n))
  | gen {Γ x B a p r} : Fresh a Γ → a ∉ (Formula.all x B).fv →
      Move Γ p (B.inst x (.var a)) r → Move Γ (.gen x B a p) (.all x B) (fun n => .gen x B a (r n))
  | pack {Γ x B t p r} : Move Γ p (Formula.inst B x t) r →
      Move Γ (.pack x B t p) (.ex x B) (fun n => .pack x B t (r n))
  | splitL {Γ d i p j q A B C r} : J Γ d (.disj A B) →
      Available i Γ → Move ((i,A)::Γ) p C r → Available j Γ → J ((j,B)::Γ) q C →
      Move Γ (.split d i p j q) C (fun n => .split d i (r n) j q)
  | splitR {Γ d i p j q A B C r} : J Γ d (.disj A B) →
      Available i Γ → J ((i,A)::Γ) p C → Available j Γ → Move ((j,B)::Γ) q C r →
      Move Γ (.split d i p j q) C (fun n => .split d i p j (r n))
  | unpackBody {Γ d x B a i p C r} : J Γ d (.ex x B) → Fresh a Γ →
      a ∉ (Formula.ex x B).fv → a ∉ Formula.fv C → Available i Γ →
      Move ((i,B.inst x (.var a))::Γ) p C r →
      Move Γ (.unpack d a i p) C (fun n => .unpack d a i (r n))
  | alpha {Γ p A B r} : Move Γ p A r → Formula.Alpha A B → Move Γ p B r

/-- Actual instances use a fresh supply beyond all names in the input
and open assumptions. -/
def Step (Γ : G) (C : F) (p q : T) :=
  ∃ r n, Move Γ p C r ∧ q = r n ∧
    (∀ x ∈ p.names ∪ C.fv, x < n) ∧
    (∀ h ∈ Γ, h.1 < n ∧ ∀ x ∈ h.2.fv, x < n) ∧
    Typed false Γ q C

namespace Expected
def preservation : Prop := ∀ {L : Language.{u,v}} {Γ : Context L false} {p C r},
  Distinct Γ → Move Γ p C r → Typed false Γ p C ∧
    ∃ b : Nat, ∀ n ≥ b, Typed false Γ (r n) C ∧ Step Γ C p (r n)
def substitution : Prop := ∀ {L : Language.{u,v}} {p : Tree L false} {k}, Shape k p →
  ∀ (σ : Nat → Term L) (n : Nat), Shape k (p.splice Tree.hyp σ n)
end Expected
end PC2D1.FND04.Frames

namespace PC2D1.FND04.Frames.Expected
open FirstOrder PC2D1.FND04.Deductions PC2D1.FND04.FOL
universe u v
def FrameType := Language.{u,v} → Type (max u v)
def plugType := {L : Language.{u,v}} → Frame L → Tree L false → Tree L false
def FitsType := {L : Language.{u,v}} → Context L false → Frame L → Pure L → Pure L → Prop
def ShapeType := {L : Language.{u,v}} → Bool → Tree L false → Prop
def NeutralType := {L : Language.{u,v}} → Tree L false → Prop
def NormalType := {L : Language.{u,v}} → Tree L false → Prop
def insertProofType := {L : Language.{u,v}} → Tree L false → Nat → Tree L false → (Nat → Term L) → Nat → Tree L false
def branchType := {L : Language.{u,v}} → Tree L false → Nat → (Nat → Term L) → Nat → Tree L false
def refreshType := {L : Language.{u,v}} → Nat → Frame L → Frame L
def MoveType := {L : Language.{u,v}} → Context L false → Tree L false → Pure L → (Nat → Tree L false) → Prop
def StepType := {L : Language.{u,v}} → Context L false → Pure L → Tree L false → Tree L false → Prop
end PC2D1.FND04.Frames.Expected
def PC2D1.FND04.Frames.Expected.FrameValue := @PC2D1.FND04.Frames.Frame
def PC2D1.FND04.Frames.Expected.FitsValue := @PC2D1.FND04.Frames.Fits
def PC2D1.FND04.Frames.Expected.ShapeValue := @PC2D1.FND04.Frames.Shape
def PC2D1.FND04.Frames.Expected.MoveValue := @PC2D1.FND04.Frames.Move
