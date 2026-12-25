import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A05_Levels

namespace Specs.JointGeometry.Amplifier

open WordDefs (Word Step Path Joined)

noncomputable section

/-- Words supported on the preceding level's counted letters. -/
def Counted (r : ℕ) (w : Word (TaggedAlphabet r)) : Prop :=
  ∀ x, w x ≠ 0 → ∃ i, x = taggedTop r (b i)

def lowerState (r : ℕ) (t : Fin 2) : TaggedAlphabet r :=
  taggedTop r (Sum.inl t)

abbrev letter {α : Type*} (x : α) : Word α := Finsupp.single x 1

def endpoint (r : ℕ) (t : Fin 2) (i : Fin 4) (w : Word (TaggedAlphabet r)) :
    Word (TaggedAlphabet r) :=
  letter (lowerState r t) + letter (taggedTop r (c i)) + w

def HasState (r : ℕ) (w : Word (TaggedAlphabet r)) : Prop :=
  ∃ t, w (lowerState r t) ≠ 0

/-- The preceding-level induction hypothesis. Passive coordinates can be
adjoined independently: every step preserves them and projects to a step
of the original system, and any original step lifts with them fixed. -/
def TaggedEndpoints (r : ℕ) : Prop :=
  (∀ i w, Counted r w →
    Joined (taggedRules r) (endpoint r 0 i w)
      (endpoint r 1 i (w + Finsupp.single (taggedTop r (b i)) (exponent r)))) ∧
  (∀ t i w z, Counted r w → HasState r z →
    Joined (taggedRules r) (endpoint r t i w) z →
      z = endpoint r t i w ∨
      (t = 0 ∧ z = endpoint r 1 i (w + Finsupp.single (taggedTop r (b i)) (exponent r))) ∨
      (t = 1 ∧ ∃ w', Counted r w' ∧
        w = w' + Finsupp.single (taggedTop r (b i)) (exponent r) ∧ z = endpoint r 0 i w'))

def shortcutRules (r : ℕ) :
    List (Word (TaggedAlphabet r) × Word (TaggedAlphabet r)) :=
  List.ofFn fun i => (endpoint r 0 i 0,
    endpoint r 1 i (Finsupp.single (taggedTop r (b i)) (exponent r)))

def taggedCompressedRules (r : ℕ) :=
  liftRules (taggedLower r) (shortcutRules r) ++ taggedTopRules r

def finalCompressedRules (r : ℕ) :=
  liftRules (finalLower r) (shortcutRules r) ++ finalTopRules r

def taggedStates (r : ℕ) : Fin 2 ↪ TaggedAlphabet r :=
  ⟨lowerState r, by intro a b h; exact Sum.inl.inj (congrArg Prod.snd h)⟩

def finalStates (r : ℕ) : Fin 2 ↪ FinalAlphabet r := Function.Embedding.inr

variable {α : Type*} {r : ℕ}

def HasUpper (upper : Fin 2 ↪ α) (w : Word α) : Prop :=
  ∃ t, w (upper t) ≠ 0

def AtBoundary (lower : TaggedAlphabet r ↪ α) (upper : Fin 2 ↪ α) (w : Word α) :
    Prop :=
  HasUpper upper w ∨ ∃ t, w (lower (lowerState r t)) ≠ 0

/-- Cargo at a retained vertex can consist of preceding counted letters
and higher or passive letters, with the higher states excluded. -/
def Cargo (lower : TaggedAlphabet r ↪ α) (upper : Fin 2 ↪ α) (w : Word α) :
    Prop :=
  ∀ x, w x ≠ 0 →
    (x ∉ Set.range lower ∧ x ∉ Set.range upper) ∨
    ∃ i, x = lower (taggedTop r (b i))

/-- The complete control word at a retained vertex: one upper state or one
preceding state with a unique preceding tag. -/
def control (lower : TaggedAlphabet r ↪ α) (upper : Fin 2 ↪ α) :
    Fin 2 ⊕ (Fin 2 × Fin 4) → Word α
  | .inl t => letter (upper t)
  | .inr (t, i) => (endpoint r t i 0).embDomain lower

def Clean (lower : TaggedAlphabet r ↪ α) (upper : Fin 2 ↪ α) (w : Word α) :
    Prop :=
  ∃ k a, Cargo lower upper a ∧ w = control lower upper k + a

def Compression (lower : TaggedAlphabet r ↪ α) (upper : Fin 2 ↪ α)
    (full reduced : List (Word α × Word α)) : Prop :=
  (∀ t a z vertices,
    (∀ x, a x ≠ 0 → x ∉ Set.range lower ∧ x ∉ Set.range upper) →
    HasUpper upper z → Path full (letter (upper t) + a) z vertices →
    ∃ kept, Path reduced (letter (upper t) + a) z kept ∧ kept.Sublist vertices ∧
      (∀ w ∈ kept, Clean lower upper w) ∧
      (∀ w ∈ vertices, AtBoundary lower upper w → w ∈ kept)) ∧
  (∀ u v kept, Path reduced u v kept →
    ∃ vertices, Path full u v vertices ∧ kept.Sublist vertices)

def taggedCompression : Prop :=
  ∀ r, TaggedEndpoints r → ∀ β : Type,
    Compression ((taggedLower r).trans (Function.Embedding.inl (β := β)))
      ((taggedStates (r + 1)).trans Function.Embedding.inl)
      (withPassiveRules β (taggedRules (r + 1)))
      (withPassiveRules β (taggedCompressedRules r))

def finalCompression : Prop :=
  ∀ r, TaggedEndpoints r → ∀ β : Type,
    Compression ((finalLower r).trans (Function.Embedding.inl (β := β)))
      ((finalStates (r + 1)).trans Function.Embedding.inl)
      (withPassiveRules β (finalRules r))
      (withPassiveRules β (finalCompressedRules r))

end

end Specs.JointGeometry.Amplifier
