import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperIntersectionTorCycle
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalProjectiveMorphisms

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Specs.SchemeFoundations.RationalInvarianceOfProperProducts

open _root_.SchemeFoundations.ChowCycleSpecs
open Specs.SchemeFoundations.ClassicalProjectiveMorphisms (ClassicallyProjective)
open Specs.SchemeFoundations.ProperIntersectionTorCycle (CyclesMeetProperly cycleProduct)

/-- A proper Tor product with a rationally trivial cycle is rationally trivial.
The cycles have arbitrary graded dimensions. The Noetherian structure used in
their Chow groups is supplied by the smooth projective variety. -/
def rationalInvarianceType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [Smooth p], ClassicallyProjective p →
    ∀ n : ℕ, topologicalKrullDim X = (n : WithBot ℕ∞) →
    ∃ hX : IsNoetherian X,
      letI := hX
      ∀ {r s : ℤ} (α : Cycles X r) (β : Cycles X s),
        α ∈ RationalEquivalence X r →
        CyclesMeetProperly n α β →
        cycleProduct n α β ∈ RationalEquivalence X (r + s - n)

end Specs.SchemeFoundations.RationalInvarianceOfProperProducts
