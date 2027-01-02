import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalDescentCopy

open JointFoundations.FND02 JointFoundations.FND02.Core Core.Truth Core.Omega Codes
universe u
namespace PC2D1.FND06.InternalCriticalSchemes
open InternalIteration InternalCuts InternalDescentDiagram InternalDescentCopy
def SchemesAt {V : Type u} [Nonempty V] (e : V → V → Prop) {o : V}
    (I : Machine e o) (pr : Programs) (R δ : V) : Prop :=
  ∀ a, Membership e R a → ∀ c : Num e o, I.accepts false I.ops.zero c →
  ∀ u, Into e u o R → ∀ i j : Num e o,
  let H := fun x y => ∃ v, Into e v o R ∧ graphValue e v i.val x ∧ graphValue e v j.val y ∧
    (∀ n, e n o → n ≠ i.val → n ≠ j.val → ∀ z, graphValue e v n z ↔ graphValue e u n z) ∧
    TrueAt e pr false R a R c.val v
  (i = j → ∃ X, e X R ∧ ∀ x, e x X ↔ e x δ ∧ H x x) ∧
  (i ≠ j → ∃ f, e f R ∧ graphOn e f δ ∧
    ∀ x, e x δ → (∃ y, e y R ∧ H x y) → ∀ y, graphValue e f x y → H x y)

namespace Expected
def schemes : Prop :=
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
    SchemesAt e I pr B k ∧ SchemesAt e I pr P' l
end Expected
end PC2D1.FND06.InternalCriticalSchemes
