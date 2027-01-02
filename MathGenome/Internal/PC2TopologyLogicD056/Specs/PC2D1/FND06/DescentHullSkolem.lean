import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.DescentHullSizes

open JointFoundations.FND02 JointFoundations.FND02.Core Core.Truth Core.Omega Codes
universe u
namespace PC2D1.FND06.DescentHullSkolem
open InternalIteration InternalCuts InternalDescentDiagram DescentHullSizes

namespace Expected
def skolem : Prop :=
  ∀ {M : Type u} [Nonempty M] (e : M → M → Prop), SetTheory.models e Core.ZFC →
  ∀ o, leastInductive e o → ∀ S φ X δ R,
    Core.transSet e S → Closed e o S → LocalTheory e S →
    Inaccessible e (fun x => e x S) o φ → Level e (fun x => e x S) φ X →
    e φ δ → Regular e (fun x => e x S) o δ → Level e (fun x => e x S) δ R →
    Fragment e (fun x => e x S) R φ → Core.transSet e R → Closed e o R →
    setIncl e X R → e φ R → (∃ q, e q S ∧ Coding e q φ) →
    ∀ (I : Machine e o) (p : Programs), I.Laws → I.represents p →
    ∃ F, Operation e o S R F ∧ ∀ H, e H S → setIncl e H R → setIncl e X H →
      e φ H → Closed e o H → Stable e o F H →
      ∃ a, Membership e R a ∧ Hull.Elementary I p H R a
end Expected
end PC2D1.FND06.DescentHullSkolem
