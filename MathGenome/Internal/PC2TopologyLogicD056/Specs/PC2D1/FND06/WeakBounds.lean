import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.WeakOpen

namespace PC2D1.FND06.WeakBounds
open JointFoundations.FND02 WeakOpen
open JointFoundations.FND02.Core (graphValue graphOn setIncl kuratowski)
open GameRules (Player)
variable {M : Type} (E : M → M → Prop)

/-- Only the standard finite initial stretches of a block are needed. -/
def Block (d r : M) :=
  ∀ n : ℕ, ∃ p : ℕ → M, p 0 = d ∧ setIncl E (p n) r ∧
    ∀ i < n, ∀ x, E x (p (i+1)) ↔ E x (p i) ∨ setIncl E x (p i)

def Rel (a b f : M) :=
  ∀ z, E z f → ∃ i, E i a ∧ ∃ y, E y b ∧ kuratowski E i y z

def Past (l i f g : M) :=
  ∀ j, graphValue E l i j → ∀ y, graphValue E f j y ↔ graphValue E g j y

def Initial (h l b c g : M) :=
  graphOn E g c ∧ setIncl E c h ∧ Rel E c b g ∧
    ∀ i, E i c → ∀ j, graphValue E l i j → E j c

variable [Nonempty M]
def Rule {n : ℕ} (q : Form (Option (Option (Option (Fin n))))) (v : Fin n → M)
    (i g y : M) :=
  Core.satisfies E q (fun z => z.elim y (fun a => a.elim g (fun j => j.elim i v)))

def Valid (R : M → M → M → Prop) (g : M) :=
  ∀ i y, graphValue E g i y → R i g y

def Strat (P : Player) (w a t s : M) :=
  Core.satisfies E (WeakTheory.strategy P w a t s) id

def Depth (x m : M) := ∃ n, Core.satisfies E (Core.domain x n) id ∧ setIncl E n m

def Agree (m s t : M) := ∀ x, Depth E x m → (E x s ↔ E x t)

def Projects (s p x y : M) :=
  ∀ z, E z s → setIncl E z x → ∃ v, graphValue E p z v ∧ setIncl E v y

def Transfer (P : Player) (w a t b s p d f : M) :=
  (∃ c, graphOn E f c ∧ ∀ x, E x c ↔ Strat E P w b s x) ∧
  (∀ x y, graphValue E f x y → Strat E P w a t y ∧ Agree E d x y ∧
    ∀ v, Branch E w a y v → ∃ u, Branch E w b x u ∧ Projects E s p u v) ∧
  ∀ m, E m w → ∀ x y x' y', graphValue E f x y → graphValue E f x' y' →
    Agree E m x x' → Agree E m y y'

def Cover (w a t b s p d f g : M) :=
  Core.satisfies E (WeakTheory.pruned w b s) id ∧ Agree E d s t ∧ graphOn E p s ∧
  (∀ x y, graphValue E p x y → E y t ∧ (Depth E x d → x = y) ∧
    (∀ n, Core.satisfies E (Core.domain x n) id ↔ Core.satisfies E (Core.domain y n) id) ∧
    ∀ z v, graphValue E p z v → setIncl E z x → setIncl E v y) ∧
  Transfer E .I w a t b s p d f ∧ Transfer E .II w a t b s p d g

/-- All projections have the same truth value, witnessed by two open tests. -/
def Decides (w a t u b s p yes no : M) :=
  setIncl E yes s ∧ setIncl E no s ∧
  ∀ x, Branch E w b s x → (∃ y, Branch E w a t y ∧ Projects E s p x y) ∧
    ∀ y, Branch E w a t y → Projects E s p x y →
      (Hits E yes x ↔ Hits E u y) ∧ (Hits E no x ↔ ¬ Hits E u y)

namespace Expected
def recursion : Prop :=
  ∀ (M : Type) [Nonempty M] (E : M → M → Prop), SetTheory.models E WeakTheory.base →
  ∀ h l b, WO E h l → ∀ {n : ℕ} (q : Form (Option (Option (Option (Fin n))))) (v : Fin n → M),
  let R := Rule E q v
  (∀ i, E i h → ∀ c g, Initial E h l b c g → ∀ c' g', Initial E h l b c' g' →
    Past E l i g g' → ∀ y, R i g y ↔ R i g' y) →
  (∀ i, E i h → ∀ c g, Initial E h l b c g → Valid E R g →
    (∀ j, E j c ↔ graphValue E l i j) → ∃! y, E y b ∧ R i g y) →
  ∃ g, Initial E h l b h g ∧ Valid E R g

def wellOrder : Prop :=
  ∀ (M : Type) [Nonempty M] (E : M → M → Prop), SetTheory.models E WeakTheory.base →
  ∀ d r, Block E d r → ∃ h l o, Hartogs E d h l ∧ WO E d o ∧ E h r ∧ E l r ∧ E o r

def bounds : Prop :=
  ∀ (M : Type) [Nonempty M] (E : M → M → Prop), SetTheory.models E WeakTheory.base →
  ∀ d r, Block E d r → ∀ a b, setIncl E a d → setIncl E b d →
    (∀ x, setIncl E x a → E x r) ∧ (∀ f, Rel E a b f → E f r) ∧
    (∃ p, E p r ∧ (∀ x, E x p ↔ setIncl E x a) ∧
      ∀ f, Rel E p p f → E f r) ∧
    ∀ P w u, ∃ h l g z, Hartogs E a h l ∧ Marking E P w a u h l g z ∧
      E h r ∧ E l r ∧ E g r ∧ E z r

def clopen : Prop :=
  ∀ (M : Type) [Nonempty M] (E : M → M → Prop), SetTheory.models E WeakTheory.base →
  ∀ w a t u d r, Block E d r → setIncl E t d → Core.satisfies E (WeakTheory.omega w) id →
  Core.satisfies E (WeakTheory.pruned w a t) id → setIncl E u t →
  ∃ P s, E s r ∧ Strat E P w a t s ∧ ∀ x, Branch E w a s x →
    (match P with | .I => Hits E u x | .II => ¬ Hits E u x)

/-- Switch to node tokens before starting the tower. No hereditary bound on T. -/
def tokens : Prop :=
  ∀ (M : Type) [Nonempty M] (E : M → M → Prop), SetTheory.models E WeakTheory.base →
  ∀ w a t u d r z, Block E d r → setIncl E t d → setIncl E w d →
  Core.satisfies E (WeakTheory.omega w) id → Core.satisfies E (WeakTheory.pruned w a t) id →
  setIncl E u t → (∀ x, ¬ E x z) →
  ∃ s p f g v, Cover E w a t t s p z f g ∧ setIncl E v s ∧
    E s r ∧ E p r ∧ E f r ∧ E g r ∧ E v r ∧
    ∀ x, Branch E w t s x → (∃ y, Branch E w a t y ∧ Projects E s p x y) ∧
      ∀ y, Branch E w a t y → Projects E s p x y → (Hits E v x ↔ Hits E u y)

/-- m ranges over all internally even levels (2k), including zero. -/
def successor : Prop :=
  ∀ (M : Type) [Nonempty M] (E : M → M → Prop), SetTheory.models E WeakTheory.base →
  ∀ w a t u d r m e, Block E d r → setIncl E a d → setIncl E w d → setIncl E t d →
  Core.satisfies E (WeakTheory.omega w) id → Core.satisfies E (WeakTheory.pruned w a t) id →
  setIncl E u t → Core.satisfies E (WeakTheory.evenLevels w e) id → E m e →
  ∃ b s p f g yes no, Cover E w a t b s p m f g ∧ Decides E w a t u b s p yes no ∧
    E b r ∧ E s r ∧ E p r ∧ E f r ∧ E g r ∧ E yes r ∧ E no r ∧
    setIncl E b r ∧ setIncl E s r ∧
    ∀ x, Branch E w b s x → E x r
end Expected
end PC2D1.FND06.WeakBounds
