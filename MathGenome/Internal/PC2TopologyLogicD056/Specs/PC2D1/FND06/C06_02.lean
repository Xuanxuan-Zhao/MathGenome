import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalPlays
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C06_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01

universe u
namespace PC2D1.FND06.OpenGame
open GameRules FND05.SequenceTrees
open scoped List

abbrev opponent := C06_01.other

def OpenFor {A : Type u} (G : Game A) (P : Player) :=
  ∀ x ∈ body G.tree, Wins G P x → ∃ s, x ∈ cylinder s ∧
    ∀ y ∈ body G.tree, y ∈ cylinder s → Wins G P y

def Expected.dichotomy : Prop :=
  ∀ {A : Type u} (G : Game A) (P : Player), OpenFor G P → ∀ p : Subgame G,
    (∃ S, WinningAt G p P S) ∨
    ∃ Q S, QuasistrategyAt G p (opponent P) Q ∧ WinningAt G p (opponent P) S ∧
      S.val ⊆ Q.val ∧ (∀ x ∈ body Q, Wins G (opponent P) x) ∧
      ∀ s ∈ Q.val, p.val <+: s → ∀ a, ∀ h : s ++ [a] ∈ G.tree.val,
        (s ++ [a] ∈ Q.val ↔ ¬ ∃ R, WinningAt G ⟨s ++ [a],h⟩ P R)

def Expected.determined : Prop :=
  ∀ {A : Type u} (G : Game A), OpenFor G .I ∨ OpenFor G .II → Determined G

open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega InternalPlays.Meaning
variable {M : Type u} (E : M → M → Prop)

/-- Membership in the union of all stages indexed strictly below i. -/
def beforeStage (f i s : M) := ∃ j y, E j i ∧ graphValue E f j y ∧ E s y

def target (w a t b p s : M) :=
  ∀ x, branch E w a t x → cyl E w a x s → wins E b p x

def advance (w t p s n : M) (D : M → Prop) :=
  (E n p → ∃ r, E r t ∧ child E w n s r ∧ D r) ∧
  (¬ E n p → ∀ r, E r t → child E w n s r → D r)

def step (w a t b p s : M) (D : M → Prop) :=
  target E w a t b p s ∨ D s ∨ ∃ n, word E w a n s ∧ advance E w t p s n D

/-- Each stage applies the inflationary operator to the union so far.
The stage at i is already stable. -/
def Marking (w a t b p h f i d : M) :=
  isOrdSet E h ∧ graphOn E f h ∧
  (∀ j y, E j h → graphValue E f j y → ∀ s, E s y ↔
    E s t ∧ step E w a t b p s (beforeStage E f j)) ∧
  E i h ∧ graphValue E f i d ∧
  ∀ s, E s d ↔ E s t ∧ step E w a t b p s (fun r => E r d)

def Expected.stabilize : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), modelsZF E →
    ∀ w a t b p, ∃ h f i d, Marking E w a t b p h f i d ∧
      ∃ pow, (∀ y, E y pow ↔ incl E y t) ∧ ¬ injectsInto E h pow

/-- A single internal strategy specified by the allowed child nodes at every
history, including those that its own earlier decisions would exclude. -/
def Policy (w a t p c : M) :=
  ∀ s n, E s t → word E w a n s → E n p →
    ∃! r, E r t ∧ child E w n s r ∧ E r c

def FollowsFrom (w p c m x : M) :=
  ∀ n k r, E n w → incl E m n → E n p → nextSet E n k → isRestriction E x k r → E r c

def OpenInternal (w a t b p : M) :=
  ∀ x, branch E w a t x → wins E b p x →
    ∃ s, E s t ∧ cyl E w a x s ∧ target E w a t b p s

def Solution (w a t b p : M) :=
  ∃ h f i d c, Marking E w a t b p h f i d ∧ Policy E w a t p c ∧
    (∀ s m, E s d → word E w a m s → ∀ x, branch E w a t x →
      isRestriction E x m s → FollowsFrom E w p c m x → wins E b p x) ∧
    ∀ z, voidSet E z →
      (E z d → hasWin E w a t b p) ∧
      (¬ E z d → ∃ q Q S, opposite E w p q ∧ quasi E w a t q Q ∧
        winning E w a t b q S ∧ incl E S Q ∧
        (∀ x, branch E w a Q x → wins E b q x) ∧
        ∀ s n, E s Q → word E w a n s → ∀ r, E r t → child E w n s r →
          (E r Q ↔ ¬ E r d))

def Expected.internal : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), modelsZF E →
    ∀ w a t b, game E w a t b → ((∃ r, wellOrdersSet E a r) ∨ Core.satisfies E Core.choiceAx default) →
      ((openRel E w a t b ∨ closedRel E w a t b) → InternalPlays.Meaning.determined E w a t b) ∧
      ∀ p, alternates E w p → OpenInternal E w a t b p → Solution E w a t b p

def TwoMove (w a t b : M) :=
  ∀ z o, voidSet E z → nextSet E z o → ∀ x y, branch E w a t x → branch E w a t y →
    (∀ i, i = z ∨ i = o → ∀ v, graphValue E x i v ↔ graphValue E y i v) →
    (E x b ↔ E y b)

def Expected.clopen : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), modelsZF E →
    ∀ w a t b, game E w a t b → TwoMove E w a t b →
      openRel E w a t b ∧ closedRel E w a t b

def Expected.choice : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), modelsZF E →
    (∀ w a t b, game E w a t b → TwoMove E w a t b → InternalPlays.Meaning.determined E w a t b) →
    Core.satisfies E Core.choiceAx default
end PC2D1.FND06.OpenGame
