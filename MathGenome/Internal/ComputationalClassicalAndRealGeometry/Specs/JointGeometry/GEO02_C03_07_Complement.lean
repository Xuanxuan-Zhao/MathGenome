import Mathlib.Logic.Relation
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_FGLMDefs

namespace Specs.GEO02.FGLMComplement

open JointGeometry.FGLM
open Specs.GEO02.FGLMDefs

universe u v

/-- For the state reached when the queue empties, the accepted monomials
are the complement of the multiples of relation heads. The heads at
any two distinct list positions are incomparable under divisibility. -/
def completedRunComplement : Prop :=
  ∀ {K : Type u} {n D : ℕ} [Field K]
    {input : Input.{u, v} K n D} {final : State K n D},
    _root_.Relation.ReflTransGen (fun before after : State K n D =>
      ∃ outcome : TestOutcome K n before.accepted.length, stepValue input before outcome after)
      (initialValue K n D) final →
    final.frontier = [] →
    (∀ a : Monomial n, (∃ s ∈ final.accepted, s.monomial = a) ↔
      ∀ g ∈ final.relations, ¬ g.head ≤ a) ∧
    final.relations.Pairwise (fun g h => ¬ g.head ≤ h.head ∧ ¬ h.head ≤ g.head)

end Specs.GEO02.FGLMComplement
