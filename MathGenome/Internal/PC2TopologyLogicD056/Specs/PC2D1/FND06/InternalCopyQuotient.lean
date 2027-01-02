import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalDescentCopy

open JointFoundations.FND02 JointFoundations.FND02.Core Core.Truth Core.Omega Codes
universe u
namespace PC2D1.FND06.InternalCopyQuotient
open InternalIteration InternalCuts InternalDescentDiagram InternalDescentCopy

def Expected.quotient : Prop :=
  ∀ {V : Type u} [Nonempty V] (e : V → V → Prop), SetTheory.models e Core.ZFC →
  ∀ o, leastInductive e o → ∀ tree rows, OmegaTree e o tree → Diagram e o tree rows →
  ∀ (I : Machine e o) (p : Programs), I.Laws → I.represents p →
  (∀ A B f, Embedding e I A B f → Instances e A B f) →
  ∀ v H T q t D, Reduction e I p tree rows v H T q t D →
  ∀ i j P σ, e i o → Next e i j → History e I t D i P σ →
  ∀ b k r g β A C U J γ B Y Z O d Q G X M N P' s π,
    Active e t i b k r g → Row e D i β A C U J → Row e D b γ B Y Z O →
    Row e D j d Q G X M → graphValue e P i N → graphValue e P b P' →
    graphValue e σ i s → graphValue e σ b π →
  ∀ l φ F, graphValue e s k l → graphValue e π k l → graphValue e s r φ →
    graphValue e s g F → StepData e I k r g β A B d Q C U J →
    Target e I A N s → Target e I B P' π →
    Fragment e (fun x => e x N) N l → Fragment e (fun x => e x P') P' l →
    Legal e (fun x => e x N) (fun x => e x P') o l φ F → e o P' →
    (∀ x, e x B → setIncl e x k → ∀ y, graphValue e π x y ↔ graphValue e s x y) →
    (∀ f, graphOn e f l → (∀ i y, graphValue e f i y → setIncl e y l) →
      (e f P' ↔ e f N)) →
    (∃ p, e p N ∧ Coding e p l ∧ Coding e p φ ∧
      Preserves e (fun x => e x N) o p l φ F ∧ Complete e (fun _ => True) o p l φ F) →
    ∃ W, InternalIteration.Collapse e P' l φ F W

end PC2D1.FND06.InternalCopyQuotient
