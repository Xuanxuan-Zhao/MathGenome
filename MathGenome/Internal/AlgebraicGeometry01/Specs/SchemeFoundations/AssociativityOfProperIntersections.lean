import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperIntersectionTorCycle

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.AssociativityOfProperIntersections

open _root_.SchemeFoundations.ChowCycleSpecs
open Specs.SchemeFoundations.ProperIntersectionTorCycle

variable {P : Scheme.{u}}

/-- The union of the integral closures appearing with nonzero coefficient. -/
def cycleSupport {r : ℤ} (a : Cycles P r) : Set P :=
  ⋃ x ∈ a.support, closure ({x.1} : Set P)

/-- The bounds are imposed on the geometric intersections of the input
supports, including components whose cycle coefficients may later cancel. -/
def associativityType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {P : Scheme.{u}} [IsIntegral P]
    (p : P ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p] [IsSeparated p]
    (n : ℕ), topologicalKrullDim P = (n : WithBot ℕ∞) →
    ∀ {r s t : ℤ} (a : Cycles P r) (b : Cycles P s) (c : Cycles P t),
    CyclesMeetProperly n a b →
    CyclesMeetProperly n a c →
    CyclesMeetProperly n b c →
    ProperIn (cycleSupport a ∩ cycleSupport b ∩ cycleSupport c) (r + s - n + t - n) →
    letI : IsNoetherian P := by
      have := LocallyOfFiniteType.isLocallyNoetherian p
      have := QuasiCompact.compactSpace_of_compactSpace p
      constructor
    let left := cycleProduct n (cycleProduct n a b) c
    let right := cycleProduct n a (cycleProduct n b c)
    CyclesMeetProperly n (cycleProduct n a b) c ∧
      CyclesMeetProperly n a (cycleProduct n b c) ∧
      toCycle left = toCycle right ∧
      (cycleSupport a ∩ cycleSupport b ∩ cycleSupport c = ∅ → left = 0 ∧ right = 0)

end Specs.SchemeFoundations.AssociativityOfProperIntersections
