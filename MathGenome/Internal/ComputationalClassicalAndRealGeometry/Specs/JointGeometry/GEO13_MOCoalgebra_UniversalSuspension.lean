import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOCoalgebra

noncomputable section

namespace JointGeometry.MOCoalgebra.Specs

open MO.Specs
open EMSpaces.Specs (F₂)
open SpaceCofibers.Specs (pullback)
open MOClasses.Specs (evaluate)

/-- The ordinary suspension diagram for the normalized evaluations at successive
universal Thom stages. -/
def UniversalSuspensionNatural (W : StableModel) : Prop :=
  ∀ n q, ∃ s, IsSuspension W (thomStage n) ((n : ℤ) + q) s ∧
    ∀ x : W.M q,
      s (W.b n q (evaluate W.E (EM.Specs.spectrum W.D) n q x)) =
        pullback F₂ ((n : ℤ) + q + 1) (W.maps n)
          (degreeCast (thomStage (n + 1)) (by omega)
            (W.b (n + 1) q (evaluate W.E (EM.Specs.spectrum W.D) (n + 1) q x)))

namespace Expected

def stableStageModel : Prop :=
  ∃ W : StableModel, UniversalSuspensionNatural W ∧
    (∀ (q : ℤ) (n : ℕ), q ≤ n →
      Function.Bijective (fun x => W.b n q (evaluate W.E (EM.Specs.spectrum W.D) n q x))) ∧
    ∀ x : Grade W 0, ∃ t : F₂, x = t • W.u

end Expected

end JointGeometry.MOCoalgebra.Specs
