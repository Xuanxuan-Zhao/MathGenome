import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalDescentCopy

open JointFoundations.FND02 JointFoundations.FND02.Core Core.Truth Core.Omega Codes
universe u
namespace PC2D1.FND06.InternalCopyTruth.Stack
open InternalIteration
variable {M : Type u} {E : M → M → Prop} {o : M}
def Table (E : M → M → Prop) (P k m r : M) :=
  graphOn E r k ∧ ∀ i s, graphValue E r i s → Into E s m P

def Slot (E : M → M → Prop) (p k W d w r i x : M) :=
  ∃ j f a, E j d ∧ graphValue E w j a ∧ Name E W f a x ∧
    ∀ t z s l, Tuple E p k d t z → graphValue E r z s → graphValue E t j l →
      ∃ y, graphValue E f l y ∧ graphValue E s i y

def Follows (E : M → M → Prop) (p k W d w r m u : M) :=
  ∀ i, E i m → ∀ x, graphValue E u i x → Slot E p k W d w r i x

def Aligned (E : M → M → Prop) (o P S p k φ W d w z l m r t u v : M) :=
  E d o ∧ Tuple E p φ d w z ∧ Table E P k o r ∧ Table E P k m t ∧
  Into E u o S ∧ Into E v m S ∧
  Follows E p k W d w r l u ∧ Follows E p k W d w t m v

def AtRow (E : M → M → Prop) (r t i : M) (R : M → M → Prop) :=
  ∃ s h, graphValue E r i s ∧ graphValue E t i h ∧ R s h

def Counter (E : M → M → Prop) (L c m s h y : M) :=
  ∃ h', appended E h m y h' ∧ ¬ Holds E L c s h'

def BadRow (E : M → M → Prop) (L c m r t i y : M) :=
  AtRow E r t i (fun s h => Counter E L c m s h y)

def CounterChoice (I : Machine E o) (P S p k φ W L : M) :=
  ∀ (c n : Num E o) d w z l r t u v, setIncl E (width I c).val l →
    Aligned E o P S p k φ W d w z l n.val r t u v →
    let R := BadRow E L c.val n.val r t
    (∃ X, E X P ∧ ∀ i, E i X ↔ E i k ∧ ∃ y, E y P ∧ R i y) ∧
    ∃ g, E g P ∧ graphOn E g k ∧ ∀ i, E i k →
      (∃ y, E y P ∧ R i y) → ∀ y, graphValue E g i y → R i y
end PC2D1.FND06.InternalCopyTruth.Stack

namespace PC2D1.FND06.InternalMatrixChoice.Expected
open InternalIteration InternalCuts InternalDescentDiagram InternalDescentCopy InternalCopyTruth.Stack
def choice : Prop :=
  ∀ {V : Type u} [Nonempty V] (e : V → V → Prop), SetTheory.models e Core.ZFC →
  ∀ o, leastInductive e o → ∀ tree rows, OmegaTree e o tree → Diagram e o tree rows →
  ∀ (I : Machine e o) (pr : Programs), I.Laws → I.represents pr →
  (∀ A B f, Embedding e I A B f → Instances e A B f) →
  ∀ v H T q₀ t D, Reduction e I pr tree rows v H T q₀ t D →
  ∀ i j P σ, e i o → Next e i j → History e I t D i P σ →
  ∀ b k r g β A C U J γ B Y Z O d Q G X M N P' s π,
    Active e t i b k r g → Row e D i β A C U J → Row e D b γ B Y Z O →
    Row e D j d Q G X M → graphValue e P i N → graphValue e P b P' →
    graphValue e σ i s → graphValue e σ b π →
  ∀ l φ F,
    (graphValue e s k l ∧ graphValue e π k l ∧ graphValue e s r φ ∧ graphValue e s g F) →
    StepData e I k r g β A B d Q C U J → Target e I A N s → Target e I B P' π →
    Fragment e (fun x => e x N) N l → Fragment e (fun x => e x P') P' l →
    Legal e (fun x => e x N) (fun x => e x P') o l φ F → e o P' →
    (∀ x, e x B → setIncl e x k → ∀ y, graphValue e π x y ↔ graphValue e s x y) →
    (∀ f, graphOn e f l → (∀ i y, graphValue e f i y → setIncl e y l) → (e f P' ↔ e f N)) →
    (∃ p, e p N ∧ Coding e p l ∧ Coding e p φ ∧
      Preserves e (fun x => e x N) o p l φ F ∧ Complete e (fun _ => True) o p l φ F) →
  ∀ W S L K, InternalIteration.Collapse e P' l φ F W →
    (Core.transSet e S ∧ ∀ x, e x S ↔ ∃ f a, Name e W f a x) →
    (∀ x y, graphValue e L x y ↔ e x P' ∧
      ∃ f, Name e W f l y ∧ ∀ i, e i l → graphValue e f i x) →
    Into e L P' S → Into e K U S →
    (∀ f a x h b, Name e C f a x → graphValue e π f h → graphValue e s a b →
      ∃ y, Name e W h b y ∧ graphValue e K x y) →
    (∀ x y z w, graphValue e K x y → graphValue e K z w →
      (x = z ↔ y = w) ∧ (e x z ↔ e y w)) →
  ∀ p₀ p₁, e p₀ B → e p₁ P' → graphValue e π p₀ p₁ → Coding e p₀ k → Coding e p₁ l →
    (∀ q, e q A → Coding e q k → Coding e q r → Preserves e (fun x => e x A) o q k r g →
      ∀ a R, Membership e B a → Graph I false B a B R → CounterChoice I B U q k r C R) ∧
    (∀ h, e h N → Coding e h l → Coding e h φ → Preserves e (fun x => e x N) o h l φ F →
      ∀ a R, Membership e P' a → Graph I false P' a P' R → CounterChoice I P' S h l φ W R)
end PC2D1.FND06.InternalMatrixChoice.Expected
