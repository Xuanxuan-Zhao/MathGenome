import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.DescentHullSizes

open JointFoundations.FND02 JointFoundations.FND02.Core Core.Truth Core.Omega
universe u
namespace PC2D1.FND06.DescentHullClosure
open DescentHullSizes InternalIteration InternalCuts InternalDescentDiagram
namespace Expected
def closure : Prop :=
  ∀ {M : Type u} [Nonempty M] (e : M → M → Prop), SetTheory.models e Core.ZFC →
  ∀ o, leastInductive e o → ∀ S φ X δ R,
    Core.transSet e S → Closed e o S → LocalTheory e S →
    Inaccessible e (fun x => e x S) o φ → Level e (fun x => e x S) φ X →
    e φ δ → Regular e (fun x => e x S) o δ → Level e (fun x => e x S) δ R →
    Fragment e (fun x => e x S) R φ → Core.transSet e R → Closed e o R →
    setIncl e X R → e φ R → (∃ q, e q S ∧ Coding e q φ) →
    (∀ A B, e A S → e B S → ∃ C, e C S ∧ ∀ x, e x C ↔ e x A ∧ e x B) →
    Indexed e S φ X →
    (∃ Y, e Y S ∧ (∀ f, e f Y ↔ Into e f o φ) ∧ Indexed e S φ Y) →
    ∀ F u h, Operation e o S R F → e u R → e h R →
    ∃ H, e H S ∧ setIncl e H R ∧ setIncl e X H ∧ e φ H ∧ e u H ∧ e h H ∧
      Closed e o H ∧ Stable e o F H ∧ Indexed e S φ H
end Expected
end PC2D1.FND06.DescentHullClosure
