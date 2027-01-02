import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalDescentCopy

open JointFoundations.FND02 JointFoundations.FND02.Core Core.Truth Core.Omega Codes
universe u
namespace PC2D1.FND06.InternalCopyTruth
open InternalIteration InternalCuts InternalDescentDiagram InternalDescentCopy
variable {M : Type u} {E : M → M → Prop} {o : M} [Nonempty M]

def Related (E : M → M → Prop) (f s t : M) :=
  ∀ i x y, graphValue E s i x → graphValue E f x y → graphValue E t i y

def arity (I : Machine E o) (c : Num E o) := I.ops.succ (width I c)

def Reads (E : M → M → Prop) (d fs t s : M) :=
  ∀ i, E i d → ∃ f j x, graphValue E fs i f ∧ graphValue E t i j ∧
    graphValue E f j x ∧ graphValue E s i x

def TruthSet (I : Machine E o) (p : Programs) (P a k q : M)
    (c : Num E o) (fs X : M) :=
  setIncl E X k ∧ ∀ t z s, Tuple E q k (arity I c).val t z →
    Into E s o P → Reads E (arity I c).val fs t s →
    (E z X ↔ TrueAt E p false P a P c.val s)

def CorrespondingSets (I : Machine E o) (p : Programs) (B k q P l h π : M) :=
  ∀ a b, Membership E B a → Membership E P b →
    ∀ c, I.accepts false I.ops.zero c →
    let d := (arity I c).val
    ∀ fs hs, Into E fs d B → Into E hs d P → Related E π fs hs →
    (∀ i f, graphValue E fs i f → graphOn E f k) →
    (∀ i f, graphValue E hs i f → graphOn E f l) →
    ∃ X X', graphValue E π X X' ∧ TruthSet I p B a k q c fs X ∧ TruthSet I p P b l h c hs X'

namespace Expected
def transfer : Prop :=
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
  ∀ q h, e q A → e h N → Coding e q k → Coding e q r → Coding e h l → Coding e h φ →
    CorrespondingSets I pr B k q P' l h π
end Expected
end PC2D1.FND06.InternalCopyTruth
