import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.WeakBounds
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.WeakCodes

namespace PC2D1.FND06.WeakLimits
open JointFoundations.FND02 WeakOpen WeakBounds
open JointFoundations.FND02.Core (graphOn graphValue setIncl)
variable {M : Type} (E : M → M → Prop)
local notation "G" => graphValue

def LimitOrder (h l : M) :=
  WO E h l ∧ (∃ i, E i h) ∧ ∀ i, E i h → ∃ j, G E l j i

def Cofinal (w h l i c : M) :=
  graphOn E c w ∧
  (∀ n j, G E c n j → E j h ∧ ((∀ x, ¬ E x n) → j = i)) ∧
  (∀ n m j k, E n m → G E c n j → G E c m k → G E l k j) ∧
  ∀ j, E j h → ∃ n k, E n w ∧ G E c n k ∧ G E l k j

/-- K assigns the step numbers. D records the guaranteed depths (normally 2k).
Only the lower bound k ≤ D is needed. -/
def Schedule (w h K D : M) :=
  Inj E h w K ∧ graphOn E D h ∧
  ∀ i k d, G E K i k → G E D i d → E d w ∧ setIncl E k d

def Late (h l D m i : M) :=
  E i h ∧ ∀ j d, G E D j d → E d m → G E l i j

def Quiet (l D m i j : M) :=
  ∀ k d, G E D k d → E d m → (k = i ∨ G E l k i) → G E l j k → False

def Row (F j i f : M) := ∃ g, G E F j g ∧ G E g i f

def Commutes (u v f : M) :=
  ∀ x y z, G E u x y → G E v y z → G E f x z

variable [Nonempty M]
def Fixed (m s t p f g : M) :=
  Agree E m s t ∧ (∀ x y, G E p x y → Depth E x m → x = y) ∧
  (∀ x y, G E f x y → Agree E m x y) ∧ (∀ x y, G E g x y → Agree E m x y)

/-- h is the entire predecessor segment at a limit. d contains all previous
letters, nodes and integer codes. Rows are indexed by the later stage. -/
structure Tower (w h l K D d A T P F U : M) : Prop where
  order : LimitOrder E h l
  schedule : Schedule E w h K D
  alph : graphOn E A h
  trees : graphOn E T h
  bounded : ∀ i a t, G E A i a → G E T i t →
    setIncl E a d ∧ setIncl E t d ∧ Core.satisfies E (WeakTheory.pruned w a t) id
  maps : ∀ i j, G E l j i → ∃! p, Row E P j i p
  first : ∀ i j, G E l j i → ∃! f, Row E F j i f
  second : ∀ i j, G E l j i → ∃! g, Row E U j i g
  covers : ∀ i j a t b s p f g, G E l j i → G E A i a → G E T i t →
    G E A j b → G E T j s → Row E P j i p → Row E F j i f → Row E U j i g →
    (∃ z, (∀ x, ¬ E x z) ∧ Cover E w a t b s p z f g) ∧
    ∀ m, E m w → Quiet E l D m i j → Fixed E m s t p f g
  compose : ∀ V, V = P ∨ V = F ∨ V = U → ∀ i j k u v f,
    G E l k j → G E l j i → Row E V k j u → Row E V j i v → Row E V k i f →
    Commutes E u v f

/-- Bound both individual maps and their indexed graphs in the fresh block. -/
def Family (h r v : M) :=
  graphOn E v h ∧ E v r ∧ ∀ i y, G E v i y → E y r

def Extension (w h l D d r A T P F U s p f g : M) :=
  setIncl E s d ∧ E s r ∧ Family E h r p ∧ Family E h r f ∧ Family E h r g ∧
  (∀ i a t q u v, G E A i a → G E T i t → G E p i q → G E f i u → G E g i v →
    (∃ z, (∀ x, ¬ E x z) ∧ Cover E w a t d s q z u v) ∧
    ∀ m, E m w → (∀ j n, G E D j n → E n m → G E l i j) → Fixed E m s t q u v) ∧
  ∀ V v, (V = P ∧ v = p) ∨ (V = F ∧ v = f) ∨ (V = U ∧ v = g) →
    ∀ i j x y z, G E l j i → G E v j x → Row E V j i y → G E v i z → Commutes E x y z

namespace Expected
def assign : Prop :=
  ∀ (M : Type) [Nonempty M] (E : M → M → Prop) w h,
    Core.satisfies E (WeakCodes.countable w h) id → ∃ K, Inj E h w K

def stabilization : Prop :=
  ∀ (M : Type) [Nonempty M] (E : M → M → Prop), SetTheory.models E WeakTheory.base →
  ∀ w h l K D, Core.satisfies E (WeakTheory.omega w) id →
    LimitOrder E h l → Schedule E w h K D → ∀ m, E m w → ∃ i, Late E h l D m i

def sequence : Prop :=
  ∀ (M : Type) [Nonempty M] (E : M → M → Prop), SetTheory.models E WeakTheory.base →
  ∀ w h l K, Core.satisfies E (WeakTheory.omega w) id →
    LimitOrder E h l → Inj E h w K → ∀ i, E i h → ∃ c, Cofinal E w h l i c

def limit : Prop :=
  ∀ (M : Type) [Nonempty M] (E : M → M → Prop), SetTheory.models E WeakTheory.base →
  ∀ w h l K D d r A T P F U, Core.satisfies E (WeakTheory.omega w) id →
    Block E d r → setIncl E w d → setIncl E h d →
    Tower E w h l K D d A T P F U → ∃ s p f g, Extension E w h l D d r A T P F U s p f g
end Expected
end PC2D1.FND06.WeakLimits
