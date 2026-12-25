import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_WordDefs
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange

/-! The word systems of GEO02-D03-A05, with the paper's indices 1–4
represented by 0–3 in Lean. Rule pairs are reversible via `WordDefs.Step`. -/

namespace Specs.JointGeometry.Amplifier

open WordDefs (Word)

universe u v
noncomputable section

def ExponentType := ℕ → ℕ

def exponent (r : ℕ) : ℕ := 2 ^ (2 ^ r : ℕ)

def LevelLetterType := Type

/-- Two states, four tags, and four counted letters in an ordinary level. -/
abbrev LevelLetter := Fin 2 ⊕ (Fin 4 ⊕ Fin 4)

def StateLetterType := LevelLetter

def s : LevelLetter := Sum.inl 0

def f : LevelLetter := Sum.inl 1

def IndexedLetterType := Fin 4 → LevelLetter

def c (i : Fin 4) : LevelLetter := Sum.inr (Sum.inl i)

def b (i : Fin 4) : LevelLetter := Sum.inr (Sum.inr i)

def AlphabetType := ℕ → Type

/-- The ordinary system at level `r` contains levels 0 through `r`. -/
abbrev TaggedAlphabet (r : ℕ) := Fin (r + 1) × LevelLetter

/-- The system with final level `r` contains `r` ordinary levels
and two extra states. Its rules are defined for `r ≥ 1`. -/
abbrev FinalAlphabet (r : ℕ) := (Fin r × LevelLetter) ⊕ Fin 2

def TaggedTopType := (r : ℕ) → LevelLetter → TaggedAlphabet r

def taggedTop (r : ℕ) (a : LevelLetter) : TaggedAlphabet r := (Fin.last r, a)

def TaggedLowerType := (r : ℕ) → TaggedAlphabet r ↪ TaggedAlphabet (r + 1)

/-- Inclusion of all the preceding ordinary levels into the next one. -/
def taggedLower (r : ℕ) : TaggedAlphabet r ↪ TaggedAlphabet (r + 1) :=
  Fin.castSuccEmb.prodMap (Function.Embedding.refl _)

def FinalLowerType := (r : ℕ) → TaggedAlphabet r ↪ FinalAlphabet (r + 1)

def finalLower (r : ℕ) : TaggedAlphabet r ↪ FinalAlphabet (r + 1) :=
  Function.Embedding.inl

def FinalStateType := (r : ℕ) → FinalAlphabet r

def finalS (r : ℕ) : FinalAlphabet r := Sum.inr 0

def finalF (r : ℕ) : FinalAlphabet r := Sum.inr 1

def LiftRulesType :=
  {α : Type u} → {β : Type v} → (α ↪ β) →
    List (Word α × Word α) → List (Word β × Word β)

/-- Transport a rule list along an alphabet embedding, assigning zero counts
to all letters outside the image. -/
def liftRules {α : Type u} {β : Type v} (e : α ↪ β)
    (rules : List (Word α × Word α)) : List (Word β × Word β) :=
  rules.map fun p => (p.1.embDomain e, p.2.embDomain e)

def WithPassiveRulesType :=
  {α : Type u} → (β : Type v) → List (Word α × Word α) →
    List (Word (α ⊕ β) × Word (α ⊕ β))

/-- Extend by an arbitrary disjoint alphabet of passive letters in the right summand.
In particular any finite alphabet of unused letters can be added this way. -/
def withPassiveRules {α : Type u} (β : Type v)
    (rules : List (Word α × Word α)) : List (Word (α ⊕ β) × Word (α ⊕ β)) :=
  liftRules Function.Embedding.inl rules

local notation "letter" => (fun a => Finsupp.single a (1 : ℕ))

def BaseRulesType := List (Word (TaggedAlphabet 0) × Word (TaggedAlphabet 0))

def baseRules : BaseRulesType :=
  List.ofFn fun i : Fin 4 =>
    (letter (taggedTop 0 s) + letter (taggedTop 0 (c i)),
      letter (taggedTop 0 f) + letter (taggedTop 0 (c i)) +
        Finsupp.single (taggedTop 0 (b i)) 2)

def LinkRulesType :=
  {α : Type u} → (LevelLetter → α) → α → α → List (Word α × Word α)

/-- The six common rules, using the preceding level's letters and the two new states. -/
def linkRules {α : Type u} (lower : LevelLetter → α) (S F : α) :
    List (Word α × Word α) :=
  let sc := fun i => letter (lower s) + letter (lower (c i))
  let fc := fun i => letter (lower f) + letter (lower (c i))
  [(letter S, sc 0),
    (fc 0, sc 1),
    (fc 1 + letter (lower (b 0)), fc 2 + letter (lower (b 3))),
    (sc 2, sc 1),
    (sc 2, fc 3),
    (sc 3, letter F)]

def TaggedTopRulesType :=
  (r : ℕ) → List (Word (TaggedAlphabet (r + 1)) × Word (TaggedAlphabet (r + 1)))

/-- The new rules at ordinary level `r + 1`, including the four tagged trades. -/
def taggedTopRules (r : ℕ) :
    List (Word (TaggedAlphabet (r + 1)) × Word (TaggedAlphabet (r + 1))) :=
  let lower := fun a => taggedLower r (taggedTop r a)
  let upper := taggedTop (r + 1)
  linkRules lower (upper s) (upper f) ++
    List.ofFn fun i : Fin 4 =>
      let context := letter (lower f) + letter (lower (c 1)) + letter (upper (c i))
      (context + letter (lower (b 1)),
        context + letter (upper (b i)) + letter (lower (b 2)))

def TaggedRulesType := (r : ℕ) → List (Word (TaggedAlphabet r) × Word (TaggedAlphabet r))

def taggedRules : TaggedRulesType
  | 0 => baseRules
  | r + 1 => liftRules (taggedLower r) (taggedRules r) ++ taggedTopRules r

def FinalRulesType :=
  (r : ℕ) → List (Word (FinalAlphabet (r + 1)) × Word (FinalAlphabet (r + 1)))

/-- The new rules at final level `r + 1`, including the single untagged trade. -/
def finalTopRules (r : ℕ) :
    List (Word (FinalAlphabet (r + 1)) × Word (FinalAlphabet (r + 1))) :=
  let lower := fun a => finalLower r (taggedTop r a)
  let context := letter (lower f) + letter (lower (c 1))
  linkRules lower (finalS (r + 1)) (finalF (r + 1)) ++
    [(context + letter (lower (b 1)), context + letter (lower (b 2)))]

/-- For a positive final level, the argument is the preceding level number. -/
def finalRules (r : ℕ) :
    List (Word (FinalAlphabet (r + 1)) × Word (FinalAlphabet (r + 1))) :=
  liftRules (finalLower r) (taggedRules r) ++ finalTopRules r

def ExponentSucc : Prop := ∀ r : ℕ, exponent (r + 1) = exponent r ^ 2

def TaggedAlphabetCard : Prop :=
  ∀ r : ℕ, Fintype.card (TaggedAlphabet r) = (r + 1) * 10

def FinalAlphabetCard : Prop :=
  ∀ r : ℕ, Fintype.card (FinalAlphabet r) = 10 * r + 2

def TaggedRulesLength : Prop := ∀ r : ℕ, (taggedRules r).length = 4 + 10 * r

def FinalRulesLength : Prop := ∀ r : ℕ, (finalRules r).length = 11 + 10 * r

def PassiveLetterUnused : Prop :=
  ∀ {α : Type u} {β : Type v} (rules : List (Word α × Word α))
    (p : Word (α ⊕ β) × Word (α ⊕ β)), p ∈ withPassiveRules β rules →
      ∀ a : β, p.1 (Sum.inr a) = 0 ∧ p.2 (Sum.inr a) = 0

end

end Specs.JointGeometry.Amplifier
