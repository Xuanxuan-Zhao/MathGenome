import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Deductions

namespace PC2D1.FND04.Intuitionistic
universe u v

inductive Formula (P : Type u) where
  | atom (p : P)
  | bot
  | conj (A B : Formula P)
  | disj (A B : Formula P)
  | imp (A B : Formula P)
  deriving DecidableEq

variable {P : Type u}

def Formula.neg (A : Formula P) := A.imp .bot
def Formula.top : Formula P := .imp .bot .bot

/-- Letters are nullary relations. -/
def language (P : Type u) : FirstOrder.Language.{0,u} where
  Functions := fun _ => Empty
  Relations := fun n => match n with
    | 0 => P
    | _ + 1 => PEmpty

def embed : Formula P → FOL.Pure (language P)
  | .atom p => .atom (n := 0) p Fin.elim0
  | .bot => .bot
  | .conj A B => .conj (embed A) (embed B)
  | .disj A B => .disj (embed A) (embed B)
  | .imp A B => .imp (embed A) (embed B)

abbrev Context (P : Type u) := List (Nat × Formula P)
abbrev Tree (P : Type u) := Deductions.Tree (language P) false

def embedContext (Γ : Context P) : Deductions.Context (language P) false :=
  Γ.map fun h => (h.1, embed h.2)

/-- Restrict the rules at every node, including intermediate formulas. -/
inductive Checks : Context P → Tree P → Formula P → Prop where
  | hyp {Γ i A} : (i,A) ∈ Γ → Checks Γ (.hyp i) A
  | pair {Γ p q A B} : Checks Γ p A → Checks Γ q B → Checks Γ (.pair p q) (.conj A B)
  | fst {Γ p A B} : Checks Γ p (.conj A B) → Checks Γ (.fst p) A
  | snd {Γ p A B} : Checks Γ p (.conj A B) → Checks Γ (.snd p) B
  | inl {Γ p A B} : Checks Γ p A → Checks Γ (.inl p (embed B)) (.disj A B)
  | inr {Γ p A B} : Checks Γ p B → Checks Γ (.inr (embed A) p) (.disj A B)
  | split {Γ d i p j q A B C} : Checks Γ d (.disj A B) →
      Deductions.Available i (embedContext Γ) → Checks ((i,A)::Γ) p C →
      Deductions.Available j (embedContext Γ) → Checks ((j,B)::Γ) q C →
      Checks Γ (.split d i p j q) C
  | lam {Γ i A p B} : Deductions.Available i (embedContext Γ) →
      Checks ((i,A)::Γ) p B → Checks Γ (.lam i (embed A) p) (.imp A B)
  | app {Γ p q A B} : Checks Γ p (.imp A B) → Checks Γ q A → Checks Γ (.app p q) B
  | abort {Γ C p} : Checks Γ p .bot → Checks Γ (.abort (embed C) p) C

def Derives (S : Set (Formula P)) (A : Formula P) :=
  ∃ Γ : Context P, (∀ h ∈ Γ, h.2 ∈ S) ∧ Deductions.Distinct (embedContext Γ) ∧
    ∃ p : Tree P, Checks Γ p A

variable {W : Type v} [Preorder W]

def Upward (U : Set W) : Prop := ∀ ⦃w v : W⦄, w ≤ v → w ∈ U → v ∈ U

def implication (U V : Set W) : Set W := {w | ∀ v, w ≤ v → v ∈ U → v ∈ V}

structure Valuation (P : Type u) (W : Type v) [Preorder W] [Nonempty W] where
  atoms : P → Set W
  upward : ∀ p, Upward (atoms p)

variable [Nonempty W]

def forcing (V : Valuation P W) : Formula P → Set W
  | .atom p => V.atoms p
  | .bot => ∅
  | .conj A B => forcing V A ∩ forcing V B
  | .disj A B => forcing V A ∪ forcing V B
  | .imp A B => implication (forcing V A) (forcing V B)

def LocalConsequence (V : Valuation P W) (S : Set (Formula P)) (C : Formula P) : Prop :=
  ∀ w : W, (∀ A ∈ S, w ∈ forcing V A) → w ∈ forcing V C

namespace Expected
def FormulaValue := @PC2D1.FND04.Intuitionistic.Formula
def FormulaType := Type u → Type u
def negType := {P : Type u} → Formula P → Formula P
def topType := {P : Type u} → Formula P
def languageType := Type u → FirstOrder.Language.{0,u}
def embedType := {P : Type u} → Formula P → FOL.Pure (language P)
def ContextType := Type u → Type u
def TreeType := Type u → Type u
def embedContextType := {P : Type u} → Context P → Deductions.Context (language P) false
def ChecksValue := @PC2D1.FND04.Intuitionistic.Checks
def ChecksType := {P : Type u} → Context P → Tree P → Formula P → Prop
def DerivesType := {P : Type u} → Set (Formula P) → Formula P → Prop
def UpwardType := {W : Type v} → [Preorder W] → Set W → Prop
def implicationType := {W : Type v} → [Preorder W] → Set W → Set W → Set W
def ValuationValue := @PC2D1.FND04.Intuitionistic.Valuation
def ValuationType := Type u → (W : Type v) → [Preorder W] → [Nonempty W] → Type (max u v)
def forcingType := {P : Type u} → {W : Type v} → [Preorder W] → [Nonempty W] →
  Valuation P W → Formula P → Set W
def LocalConsequenceType := {P : Type u} → {W : Type v} → [Preorder W] → [Nonempty W] →
  Valuation P W → Set (Formula P) → Formula P → Prop
def checksEmbed : Prop := ∀ {P : Type u} {Γ : Context P} {p : Tree P} {A : Formula P},
  Checks Γ p A → Deductions.Checks false (embedContext Γ) p (embed A)
end Expected
end PC2D1.FND04.Intuitionistic
