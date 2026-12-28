import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Stationarity
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CofinalSequences

universe w
namespace JointFoundations.FND02.Core
variable {M : Type w} (E : M → M → Prop)

def isLimitOrdinal (a : M) := isOrdSet E a ∧ OrdinalRec.limitAt E a

def meetsTails (a s : M) :=
  ∀ x, E x a → ∃ y, E y a ∧ E y s ∧ (E x y ∨ x = y)

def isClub (a s : M) := isLimitOrdinal E a ∧ setIncl E s a ∧
  (∀ d, E d a → isLimitOrdinal E d → meetsTails E d s → E d s) ∧ meetsTails E a s

def isStationary (a s : M) := setIncl E s a ∧ isLimitOrdinal E a ∧
  ∀ c, isClub E a c → ∃ x, E x c ∧ E x s

def isDiagonal (k f t : M) := isOrdSet E k ∧ graphOn E f k ∧
  ∀ d, E d t ↔ E d k ∧ ∀ i, E i d → ∃ c, graphValue E f i c ∧ E d c

def regularUncountable (k : M) := isInitial E k ∧ isCofinality E k k ∧
  ∃ o, Omega.leastInductive E o ∧ E o k

end JointFoundations.FND02.Core

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02

def clubRealize_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (a f t : α),
  (satisfies E (club a t) s ↔ isClub E (s a) (s t)) ∧
  (satisfies E (stationary a t) s ↔ isStationary E (s a) (s t)) ∧
  (satisfies E (diagonalIntersection a f t) s ↔ isDiagonal E (s a) (s f) (s t))

def clubIntersections_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → satisfies E choiceAx default → ∀ k, regularUncountable E k →
  (∀ I l f, isCardOf E I l → E l k → graphOn E f I →
    (∀ i c, graphValue E f i c → isClub E k c) →
    ∃ t, (∀ d, E d t ↔ E d k ∧ ∀ i c, graphValue E f i c → E d c) ∧ isClub E k t) ∧
  (∀ f, graphOn E f k → (∀ i c, graphValue E f i c → isClub E k c) →
    ∃ t, isDiagonal E k f t ∧ isClub E k t) ∧
  (∀ b, graphOn E b k → (∀ i y, graphValue E b i y → E y k) →
    ∃ t, (∀ d, E d t ↔ E d k ∧ isLimitOrdinal E d ∧
      ∀ i y, E i d → graphValue E b i y → E y d) ∧ isClub E k t) ∧
  (∀ s c, isStationary E k s → isClub E k c →
    ∃ t, (∀ d, E d t ↔ E d s ∧ E d c) ∧ isStationary E k t) ∧
  (∀ I l f, isCardOf E I l → E l k → graphOn E f I →
    (∀ i s, graphValue E f i s → setIncl E s k ∧ ¬ isStationary E k s) →
    ∃ t, (∀ d, E d t ↔ ∃ i s, graphValue E f i s ∧ E d s) ∧
      setIncl E t k ∧ ¬ isStationary E k t)

end Specs.JointFoundations.FND02
