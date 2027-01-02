import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.WeakRanks

namespace PC2D1.FND06.WeakOpen
open JointFoundations.FND02
open JointFoundations.FND02.Core (graphValue graphOn setIncl kuratowski)
open GameRules (Player)
variable {M : Type} (E : M → M → Prop)

/-- Cumulative power iteration, with an external finite number of steps. -/
def Supply : ℕ → M → Prop
  | 0, _ => True
  | n+1, a => ∃ b, (∀ x, E x b ↔ E x a ∨ setIncl E x a) ∧ Supply n b

def Inj (a b f : M) : Prop :=
  graphOn E f a ∧ (∀ x, E x a → ∃ y, E y b ∧ graphValue E f x y) ∧
    ∀ x y z, graphValue E f x z → graphValue E f y z → x = y

/-- Edges point from an element to a strict predecessor. -/
def WO (a r : M) : Prop :=
  (∀ z, E z r → ∃ x, E x a ∧ ∃ y, E y a ∧ kuratowski E x y z) ∧
  (∀ x, E x a → ¬ graphValue E r x x) ∧
  (∀ x, E x a → ∀ y, E y a → x = y ∨ graphValue E r x y ∨ graphValue E r y x) ∧
  (∀ x y z, graphValue E r x y → graphValue E r y z → graphValue E r x z) ∧
  ∀ d, setIncl E d a → (∃ x, E x d) → ∃ x, E x d ∧ ∀ y, E y d → ¬ graphValue E r x y

def Iso (a r b s : M) : Prop :=
  ∃ f, Inj E a b f ∧ (∀ y, E y b → ∃ x, E x a ∧ graphValue E f x y) ∧
    ∀ x y u v, graphValue E f x u → graphValue E f y v →
      (graphValue E r x y ↔ graphValue E s u v)

def OrderClass (t a r c : M) : Prop :=
  ∀ z, E z c ↔ ∃ b s, kuratowski E b s z ∧ setIncl E b t ∧ WO E b s ∧ Iso E a r b s

def Hartogs (t h l : M) : Prop :=
  WO E h l ∧ (¬ ∃ f, Inj E h t f) ∧
  (∀ c, E c h ↔ ∃ a r, setIncl E a t ∧ WO E a r ∧ OrderClass E t a r c) ∧
  ∀ c, E c h → ∀ d, E d h → (graphValue E l c d ↔
    ∃ a r b s x p q, (∃ z, E z c ∧ kuratowski E a r z) ∧
      (∃ z, E z d ∧ kuratowski E b s z) ∧ E x a ∧
      (∀ y, E y p ↔ E y a ∧ graphValue E r x y) ∧
      (∀ z, E z q ↔ E z r ∧ ∃ u, E u p ∧ ∃ v, E v p ∧ kuratowski E u v z) ∧
      Iso E b s p q)

variable [Nonempty M]
def Turn (P : Player) (w x : M) := Core.satisfies E (WeakTheory.turn P w x) id
def Child (x y : M) := Core.satisfies E (WeakTheory.step x y) id
def Branch (w a t x : M) := Core.satisfies E (WeakTheory.play w a t x) id
def Hits (u x : M) := Core.satisfies E (WeakTheory.hit u x) id

def Add (P : Player) (w t u : M) (B : M → Prop) (x : M) :=
  Hits E u x ∨ B x ∨
    (Turn E P w x ∧ ∃ y, E y t ∧ Child E x y ∧ B y) ∨
    (¬ Turn E P w x) ∧ ∀ y, E y t → Child E x y → B y

def Earlier (l g i x : M) :=
  ∃ j b, graphValue E l i j ∧ graphValue E g j b ∧ E x b

def Marking (P : Player) (w t u h l g b : M) :=
  graphOn E g h ∧
  (∀ i, E i h → ∃ d, graphValue E g i d ∧
    ∀ x, E x d ↔ E x t ∧ Add E P w t u (Earlier E l g i) x) ∧
  (∃ i, E i h ∧ graphValue E g i b ∧ ∀ x, E x b ↔ Earlier E l g i x) ∧
  (∀ x, E x b ↔ E x t ∧ Add E P w t u (fun y => E y b) x)

/-- A strategy starting at x includes the forced history through x. -/
def WinsFrom (P : Player) (w a t x : M) (goal : M → Prop) :=
  ∃ s, E x s ∧ setIncl E s t ∧ Core.satisfies E (WeakTheory.pruned w a s) id ∧
    (∀ y, E y s → setIncl E x y →
      (Turn E P w y → ∀ z, E z s → Child E y z → ∀ v, E v s → Child E y v → z = v) ∧
      (¬ Turn E P w y → ∀ z, E z t → Child E y z → E z s)) ∧
    (∀ y, E y s → setIncl E y x ∨ setIncl E x y) ∧
    ∀ p, Branch E w a s p → goal p

def other : Player → Player | .I => .II | .II => .I

def Safe (P : Player) (w a t u b x : M) :=
  ∃ s, (∀ y, E y s ↔ E y t ∧ (setIncl E y x ∨
      (setIncl E x y ∧ ∀ z, E z t → setIncl E x z → setIncl E z y → ¬ E z b))) ∧
    Core.satisfies E (WeakTheory.pruned w a s) id ∧
    (∀ p, Branch E w a s p → ¬ Hits E u p) ∧
    ∀ y, E y s → setIncl E x y → ∀ z, E z t → Child E y z →
      (E z s ↔ ¬ E z b) ∧ (Turn E P w y → E z s) ∧
      (¬ E z s → WinsFrom E P w a t z (Hits E u))

namespace Expected
def hartogs : Prop :=
  ∀ (M : Type) [Nonempty M] (E : M → M → Prop), SetTheory.models E WeakTheory.base →
    ∀ t, Supply E 12 t → ∃ h l, Hartogs E t h l

def openGame : Prop :=
  ∀ (M : Type) [Nonempty M] (E : M → M → Prop), SetTheory.models E WeakTheory.base →
    ∀ (P : Player) w a t u, Supply E 12 t → Core.satisfies E (WeakTheory.omega w) id →
    Core.satisfies E (WeakTheory.pruned w a t) id → setIncl E u t →
    ∃ h l g b, Hartogs E t h l ∧ Marking E P w t u h l g b ∧
      ∀ x, E x t →
        (E x b → WinsFrom E P w a t x (Hits E u)) ∧
        (¬ E x b → WinsFrom E (other P) w a t x (fun p => ¬ Hits E u p) ∧
          Safe E P w a t u b x)
end Expected
end PC2D1.FND06.WeakOpen
