import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A05_Levels
import Mathlib.Logic.Relation

/-! The compressed level of GEO02-D03-A05. The active top tag, inactive
top counts and passive word are fixed parameters of a tagged component.
The recorded upper multiplicity is that of the active counted letter. -/

namespace Specs.JointGeometry.Amplifier.Passages

inductive Box
  | S | F | s1 | s2 | s3 | s4 | f1 | f2 | f3 | f4
  deriving DecidableEq

structure Config where
  box : Box
  n1 : ℕ
  n2 : ℕ
  n3 : ℕ
  n4 : ℕ
  upper : ℕ
  deriving DecidableEq

def endS (m : ℕ) : Config := ⟨.S, 0, 0, 0, 0, m⟩
def endF (m : ℕ) : Config := ⟨.F, 0, 0, 0, 0, m⟩

def boundary (p : Box) (e k m : ℕ) : Config := ⟨p, e - k, 0, 0, k, m⟩

def tradeAmount (tagged : Bool) : ℕ := if tagged then 1 else 0

/-- The six links, four preceding-level macro moves, and the active trade.
The variables in each constructor are the unchanged context counts. -/
inductive Forward (e : ℕ) (tagged : Bool) : Config → Config → Prop
  | enterS (a b c d m : ℕ) :
      Forward e tagged ⟨.S,a,b,c,d,m⟩ ⟨.s1,a,b,c,d,m⟩
  | enterMiddle (a b c d m : ℕ) :
      Forward e tagged ⟨.f1,a,b,c,d,m⟩ ⟨.s2,a,b,c,d,m⟩
  | transfer (a b c d m : ℕ) :
      Forward e tagged ⟨.f2,a+1,b,c,d,m⟩ ⟨.f3,a,b,c,d+1,m⟩
  | reset (a b c d m : ℕ) :
      Forward e tagged ⟨.s3,a,b,c,d,m⟩ ⟨.s2,a,b,c,d,m⟩
  | exitMiddle (a b c d m : ℕ) :
      Forward e tagged ⟨.s3,a,b,c,d,m⟩ ⟨.f4,a,b,c,d,m⟩
  | exitF (a b c d m : ℕ) :
      Forward e tagged ⟨.s4,a,b,c,d,m⟩ ⟨.F,a,b,c,d,m⟩
  | macro1 (a b c d m : ℕ) :
      Forward e tagged ⟨.s1,a,b,c,d,m⟩ ⟨.f1,a+e,b,c,d,m⟩
  | macro2 (a b c d m : ℕ) :
      Forward e tagged ⟨.s2,a,b,c,d,m⟩ ⟨.f2,a,b+e,c,d,m⟩
  | macro3 (a b c d m : ℕ) :
      Forward e tagged ⟨.s3,a,b,c,d,m⟩ ⟨.f3,a,b,c+e,d,m⟩
  | macro4 (a b c d m : ℕ) :
      Forward e tagged ⟨.s4,a,b,c,d,m⟩ ⟨.f4,a,b,c,d+e,m⟩
  | trade (a b c d m : ℕ) :
      Forward e tagged ⟨.f2,a,b+1,c,d,m⟩
        ⟨.f2,a,b,c+1,d,m+tradeAmount tagged⟩

def Step (e : ℕ) (tagged : Bool) (x y : Config) : Prop :=
  Forward e tagged x y ∨ Forward e tagged y x

abbrev Joined (e : ℕ) (tagged : Bool) :=
  Relation.ReflTransGen (Step e tagged)

def Path (e : ℕ) (tagged : Bool) (x y : Config) (vertices : List Config) : Prop :=
  vertices.head? = some x ∧ vertices.getLast? = some y ∧ vertices.IsChain (Step e tagged)

def sums (e : ℕ) : Box → ℕ × ℕ
  | .S | .F | .s1 | .s4 => (0, 0)
  | .s2 | .s3 | .f1 | .f4 => (e, 0)
  | .f2 | .f3 => (e, e)

def HasSums (e : ℕ) (x : Config) : Prop :=
  x.n1 + x.n4 = (sums e x.box).1 ∧ x.n2 + x.n3 = (sums e x.box).2

def CountTable : Prop :=
  ∀ (e : ℕ) (tagged : Bool) (x y : Config),
    Joined e tagged x y → HasSums e x → HasSums e y ∧ y.n4 ≤ e

def EntryExit : Prop :=
  ∀ (e : ℕ) (tagged : Bool) (x y : Config),
    HasSums e x → Step e tagged x y →
      (x.box = .f1 → y.box = .s2 → x.n4 = 0 → y = boundary .s2 e 0 x.upper) ∧
      (x.box = .f4 → y.box = .s4 → x = boundary .f4 e e y.upper)

def BoundaryInvariant : Prop :=
  ∀ (e : ℕ) (x y : Config),
    (x.box = .s2 ∨ x.box = .s3) → (y.box = .s2 ∨ y.box = .s3) →
    HasSums e x → Joined e true x y →
    (x.upper : ℤ) - (e : ℤ) * x.n4 = (y.upper : ℤ) - (e : ℤ) * y.n4

/-- The output of a whole passage gains e active letters in the tagged case. -/
def ForwardPassage : Prop :=
  ∀ (e k m : ℕ) (tagged : Bool), k < e →
    Joined e tagged (boundary .s2 e k m)
      (boundary .s3 e (k + 1) (m + e * tradeAmount tagged))

def TaggedEndpoints : Prop :=
  ∀ (e m n : ℕ),
    (Joined e true (endS m) (endF n) ↔ n = m + e ^ 2) ∧
    (Joined e true (endF n) (endS m) ↔ n = m + e ^ 2) ∧
    (Joined e true (endS m) (endS n) ↔ m = n) ∧
    (Joined e true (endF m) (endF n) ↔ m = n)

def FinalPassages : Prop :=
  ∀ e : ℕ, Joined e false (endS 0) (endF 0) ∧
    ∀ vertices, Path e false (endS 0) (endF 0) vertices →
      boundary .s2 e 0 0 ∈ vertices

end Specs.JointGeometry.Amplifier.Passages

namespace Specs.JointGeometry.Amplifier.Passages

open WordDefs (Word)
noncomputable section

local notation "one" => (fun a => Finsupp.single a (1 : ℕ))

/-- State index 0 is S, 1 is F, 2 is s, and 3 is f. -/
def Box.state : Box → Fin 4
  | .S => 0
  | .F => 1
  | .s1 | .s2 | .s3 | .s4 => 2
  | .f1 | .f2 | .f3 | .f4 => 3

def Box.tag : Box → Option (Fin 4)
  | .S | .F => none
  | .s1 | .f1 => some 0
  | .s2 | .f2 => some 1
  | .s3 | .f3 => some 2
  | .s4 | .f4 => some 3

def Config.count (x : Config) (i : Fin 4) : ℕ :=
  if i = 0 then x.n1 else if i = 1 then x.n2 else if i = 2 then x.n3 else x.n4

/-- An alphabet for the visible letters, separating the state, lower tag,
lower counter, upper counter, and all other letters. -/
abbrev VisibleLetter (β : Type*) := Fin 4 ⊕ (Fin 4 ⊕ (Fin 4 ⊕ β))

def stateLetter {β : Type*} (i : Fin 4) : VisibleLetter β := .inl i
def tagLetter {β : Type*} (i : Fin 4) : VisibleLetter β := .inr (.inl i)
def countLetter {β : Type*} (i : Fin 4) : VisibleLetter β := .inr (.inr (.inl i))
def upperLetter {β : Type*} (i : β) : VisibleLetter β := .inr (.inr (.inr i))

def boxWord {β : Type*} (p : Box) : Word (VisibleLetter β) :=
  one (stateLetter p.state) + ((p.tag).elim 0 fun i => one (tagLetter i))

def counterWord {β : Type*} (x : Config) : Word (VisibleLetter β) :=
  Finsupp.single (countLetter 0) x.n1 + Finsupp.single (countLetter 1) x.n2 +
    Finsupp.single (countLetter 2) x.n3 + Finsupp.single (countLetter 3) x.n4

def meterWord {β : Type*} (active : Option β) (m : ℕ) : Word (VisibleLetter β) :=
  active.elim 0 fun j => Finsupp.single (upperLetter j) m

def configWord {β : Type*} (active : Option β) (x : Config) : Word (VisibleLetter β) :=
  boxWord x.box + counterWord x + meterWord active x.upper

/-- The ten nontrade rules, in the same order as the six links followed by
the four lower macro moves. Configurations on a rule side have no context. -/
def regularTemplates (e : ℕ) : List (Config × Config) :=
  [(⟨.S,0,0,0,0,0⟩, ⟨.s1,0,0,0,0,0⟩),
   (⟨.f1,0,0,0,0,0⟩, ⟨.s2,0,0,0,0,0⟩),
   (⟨.f2,1,0,0,0,0⟩, ⟨.f3,0,0,0,1,0⟩),
   (⟨.s3,0,0,0,0,0⟩, ⟨.s2,0,0,0,0,0⟩),
   (⟨.s3,0,0,0,0,0⟩, ⟨.f4,0,0,0,0,0⟩),
   (⟨.s4,0,0,0,0,0⟩, ⟨.F,0,0,0,0,0⟩),
   (⟨.s1,0,0,0,0,0⟩, ⟨.f1,e,0,0,0,0⟩),
   (⟨.s2,0,0,0,0,0⟩, ⟨.f2,0,e,0,0,0⟩),
   (⟨.s3,0,0,0,0,0⟩, ⟨.f3,0,0,e,0,0⟩),
   (⟨.s4,0,0,0,0,0⟩, ⟨.f4,0,0,0,e,0⟩)]

def tradeTemplate (t : Bool) : Config × Config :=
  (⟨.f2,0,1,0,0,0⟩, ⟨.f2,0,0,1,0,tradeAmount t⟩)

def addCounts (x d : Config) : Config :=
  ⟨x.box, x.n1 + d.n1, x.n2 + d.n2, x.n3 + d.n3, x.n4 + d.n4, x.upper + d.upper⟩

def templates (e : ℕ) (t : Bool) : List (Config × Config) :=
  regularTemplates e ++ [tradeTemplate t]

def visibleRules {β : Type*} (e : ℕ) (active : Option β) :
    List (Word (VisibleLetter β) × Word (VisibleLetter β)) :=
  (templates e active.isSome).map fun p => (configWord active p.1, configWord active p.2)

def IsFrame {β : Type*} (active : Option β) (w : Word (VisibleLetter β)) : Prop :=
  (∀ i, w (stateLetter i) = 0) ∧ (∀ i, w (tagLetter i) = 0) ∧
  (∀ i, w (countLetter i) = 0) ∧ (∀ i ∈ active, w (upperLetter i) = 0)

def StepCorrespondence : Prop :=
  ∀ {β : Type} (e : ℕ) (active : Option β) (x : Config) (w frame : Word (VisibleLetter β)),
    IsFrame active frame →
    (WordDefs.Step (visibleRules e active) (configWord active x + frame) w ↔
      ∃ y, Step e active.isSome x y ∧ configWord active y + frame = w)

abbrev UpperCountsAndTags := Fin 4 ⊕ Fin 4

def taggedCatalyst (i : Fin 4) : Word (VisibleLetter UpperCountsAndTags) :=
  one (upperLetter (.inr i))

def taggedConfigWord (i : Fin 4) (x : Config) : Word (VisibleLetter UpperCountsAndTags) :=
  configWord (some (.inl i)) x + taggedCatalyst i

def regularRules {β : Type*} (e : ℕ) :
    List (Word (VisibleLetter β) × Word (VisibleLetter β)) :=
  (regularTemplates e).map fun p => (configWord none p.1, configWord none p.2)

def taggedTrade (i : Fin 4) :
    Word (VisibleLetter UpperCountsAndTags) × Word (VisibleLetter UpperCountsAndTags) :=
  (taggedConfigWord i (tradeTemplate true).1, taggedConfigWord i (tradeTemplate true).2)

def taggedVisibleRules (e : ℕ) :
    List (Word (VisibleLetter UpperCountsAndTags) × Word (VisibleLetter UpperCountsAndTags)) :=
  regularRules e ++ List.ofFn taggedTrade

def IsTaggedFrame (i : Fin 4) (frame : Word (VisibleLetter UpperCountsAndTags)) : Prop :=
  IsFrame (some (.inl i)) frame ∧ ∀ j : Fin 4, frame (upperLetter (.inr j)) = 0

def TaggedStepCorrespondence : Prop :=
  ∀ (e : ℕ) (i : Fin 4) (x : Config) (w frame : Word (VisibleLetter UpperCountsAndTags)),
    IsTaggedFrame i frame →
    (WordDefs.Step (taggedVisibleRules e) (taggedConfigWord i x + frame) w ↔
      ∃ y, Step e true x y ∧ taggedConfigWord i y + frame = w)

def namedState {α : Type*} (lower : LevelLetter → α) (S F : α) (i : Fin 4) : α :=
  if i = 0 then S else if i = 1 then F else if i = 2 then lower s else lower f

def finalLetterName : VisibleLetter Empty → LevelLetter ⊕ Fin 2
  | .inl i => namedState Sum.inl (.inr 0) (.inr 1) i
  | .inr (.inl i) => .inl (c i)
  | .inr (.inr (.inl i)) => .inl (b i)
  | .inr (.inr (.inr i)) => nomatch i

def taggedLetterName : VisibleLetter UpperCountsAndTags → LevelLetter ⊕ LevelLetter
  | .inl i => namedState Sum.inl (.inr s) (.inr f) i
  | .inr (.inl i) => .inl (c i)
  | .inr (.inr (.inl i)) => .inl (b i)
  | .inr (.inr (.inr (.inl i))) => .inr (b i)
  | .inr (.inr (.inr (.inr i))) => .inr (c i)

def finalLetterEmbedding : VisibleLetter Empty ↪ LevelLetter ⊕ Fin 2 where
  toFun := finalLetterName
  inj' := by
    change ∀ i j : VisibleLetter Empty, finalLetterName i = finalLetterName j → i = j
    decide

def taggedLetterEmbedding : VisibleLetter UpperCountsAndTags ↪ LevelLetter ⊕ LevelLetter where
  toFun := taggedLetterName
  inj' := by
    change ∀ i j : VisibleLetter UpperCountsAndTags, taggedLetterName i = taggedLetterName j → i = j
    let : Fintype (VisibleLetter UpperCountsAndTags) := inferInstance
    let : DecidableEq (VisibleLetter UpperCountsAndTags) := inferInstance
    let : DecidableEq (LevelLetter ⊕ LevelLetter) := inferInstance
    decide

def finalLevelEmbedding (r : ℕ) : VisibleLetter Empty ↪ FinalAlphabet (r + 1) :=
  finalLetterEmbedding.trans
    ((⟨taggedTop r, fun _ _ h => congrArg Prod.snd h⟩ : LevelLetter ↪ TaggedAlphabet r).sumMap
      (Function.Embedding.refl (Fin 2)))

def taggedLevelEmbedding (r : ℕ) :
    VisibleLetter UpperCountsAndTags ↪ TaggedAlphabet (r + 1) :=
  taggedLetterEmbedding.trans
    ⟨Sum.elim (fun a => taggedLower r (taggedTop r a)) (taggedTop (r + 1)), by
      intro x y h
      cases x <;> cases y
      · exact congrArg Sum.inl (congrArg Prod.snd h)
      · have hn := congrArg (fun z : TaggedAlphabet (r + 1) => z.1.val) h
        change r = r + 1 at hn
        omega
      · have hn := congrArg (fun z : TaggedAlphabet (r + 1) => z.1.val) h
        change r + 1 = r at hn
        omega
      · exact congrArg Sum.inr (congrArg Prod.snd h)⟩

def macroRules {α : Type*} (e : ℕ) (lower : LevelLetter → α) :
    List (Word α × Word α) :=
  List.ofFn fun j : Fin 4 =>
    (one (lower s) + one (lower (c j)),
      one (lower f) + one (lower (c j)) + Finsupp.single (lower (b j)) e)

def TaggedRuleBridge : Prop :=
  ∀ (r : ℕ) (p : Word (TaggedAlphabet (r + 1)) × Word (TaggedAlphabet (r + 1))),
    p ∈ liftRules (taggedLevelEmbedding r) (taggedVisibleRules (exponent r)) ↔
    p ∈ taggedTopRules r ++
      macroRules (exponent r) (fun a => taggedLower r (taggedTop r a))

def FinalRuleBridge : Prop :=
  ∀ (r : ℕ) (p : Word (FinalAlphabet (r + 1)) × Word (FinalAlphabet (r + 1))),
    p ∈ liftRules (finalLevelEmbedding r) (visibleRules (exponent r) (none : Option Empty)) ↔
    p ∈ finalTopRules r ++
      macroRules (exponent r) (fun a => finalLower r (taggedTop r a))

def taggedCompressedRules (r : ℕ) :
    List (Word (TaggedAlphabet (r + 1)) × Word (TaggedAlphabet (r + 1))) :=
  taggedTopRules r ++ macroRules (exponent r) (fun a => taggedLower r (taggedTop r a))

def finalCompressedRules (r : ℕ) :
    List (Word (FinalAlphabet (r + 1)) × Word (FinalAlphabet (r + 1))) :=
  finalTopRules r ++ macroRules (exponent r) (fun a => finalLower r (taggedTop r a))

def taggedEncode (r : ℕ) (i : Fin 4) (frame : Word (VisibleLetter UpperCountsAndTags))
    (outside : Word (TaggedAlphabet (r+1))) (x : Config) : Word (TaggedAlphabet (r+1)) :=
  (taggedConfigWord i x + frame).embDomain (taggedLevelEmbedding r) + outside

def finalEncode (r : ℕ) (x : Config) : Word (FinalAlphabet (r+1)) :=
  (configWord (none : Option Empty) x).embDomain (finalLevelEmbedding r)

def TaggedLevelStep : Prop :=
  ∀ (r : ℕ) (i : Fin 4) (frame : Word (VisibleLetter UpperCountsAndTags))
    (outside : Word (TaggedAlphabet (r+1))) (x : Config) (w : Word (TaggedAlphabet (r+1))),
    IsTaggedFrame i frame → (∀ a, outside (taggedLevelEmbedding r a) = 0) →
    (WordDefs.Step (taggedCompressedRules r) (taggedEncode r i frame outside x) w ↔
      ∃ y, Step (exponent r) true x y ∧ taggedEncode r i frame outside y = w)

def FinalLevelStep : Prop :=
  ∀ (r : ℕ) (x : Config) (w : Word (FinalAlphabet (r+1))),
    WordDefs.Step (finalCompressedRules r) (finalEncode r x) w ↔
      ∃ y, Step (exponent r) false x y ∧ finalEncode r y = w

def FinalWordPassages : Prop :=
  ∀ r : ℕ,
    let lower := fun a => finalLower r (taggedTop r a)
    let S : Word (FinalAlphabet (r+1)) := one (finalS (r+1))
    let F : Word (FinalAlphabet (r+1)) := one (finalF (r+1))
    WordDefs.Joined (finalCompressedRules r) S F ∧
      ∀ vertices, WordDefs.Path (finalCompressedRules r) S F vertices →
        one (lower s) + one (lower (c 1)) + Finsupp.single (lower (b 0)) (exponent r) ∈ vertices

def TaggedLevelJoined : Prop :=
  ∀ (r : ℕ) (i : Fin 4) (frame : Word (VisibleLetter UpperCountsAndTags))
    (outside : Word (TaggedAlphabet (r+1))) (x : Config) (w : Word (TaggedAlphabet (r+1))),
    IsTaggedFrame i frame → (∀ a, outside (taggedLevelEmbedding r a) = 0) →
    (WordDefs.Joined (taggedCompressedRules r) (taggedEncode r i frame outside x) w ↔
      ∃ y, Joined (exponent r) true x y ∧ taggedEncode r i frame outside y = w)

def TaggedWordEndpoints : Prop :=
  ∀ (r : ℕ) (i : Fin 4) (frame : Word (VisibleLetter UpperCountsAndTags))
    (outside : Word (TaggedAlphabet (r+1))) (m n : ℕ),
    IsTaggedFrame i frame → (∀ a, outside (taggedLevelEmbedding r a) = 0) →
    let S := fun k => taggedEncode r i frame outside (endS k)
    let F := fun k => taggedEncode r i frame outside (endF k)
    (WordDefs.Joined (taggedCompressedRules r) (S m) (F n) ↔ n = m + exponent (r+1)) ∧
    (WordDefs.Joined (taggedCompressedRules r) (F n) (S m) ↔ n = m + exponent (r+1)) ∧
    (WordDefs.Joined (taggedCompressedRules r) (S m) (S n) ↔ m = n) ∧
    (WordDefs.Joined (taggedCompressedRules r) (F m) (F n) ↔ m = n)

end

end Specs.JointGeometry.Amplifier.Passages
