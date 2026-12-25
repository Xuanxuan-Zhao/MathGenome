import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_08_Projection
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_08_Stack
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_07

namespace JointGeometry.Specs.CADLift

open CAD VariableBlocks
open _root_.Specs.JointGeometry.GEO13_Cylinders (stackCell)
open scoped BigOperators

/-- Members of the derivative closure whose specialization is nonzero somewhere on the base. -/
noncomputable def activeMembers {n : ℕ} (fs : Finset (RationalPolynomial (n + 1)))
    (base : CAD.Cell n) : Finset (RationalPolynomial (n + 1)) := by
  classical
  exact (derivativeClosure fs).filter fun p => ∃ x : base.carrier, specializeLastValue x.val p ≠ 0

/-- Each member of the derivative closure is nullified throughout the base or has a
fixed degree and a nonvanishing leading coefficient throughout the base. -/
def memberDegreesStatement : Prop :=
  ∀ {n : ℕ} (fs : Finset (RationalPolynomial (n + 1))) (base : CAD.Cell n),
    SignInvariantOn (project fs) base.carrier →
    ∀ p ∈ derivativeClosure fs,
      (∀ x : base.carrier, specializeLastValue x.val p = 0) ∨
      ∃ d : ℕ, ∀ x : base.carrier,
        (specializeLastValue x.val p).natDegree = d ∧
        (specializeLastValue x.val p).coeff d ≠ 0

/-- The specialization of the product of exactly the active members is nonzero,
has fixed degree and has a constant number of distinct complex roots. The
product is one if every member is nullified. -/
def activeProductStatement : Prop :=
  ∀ {n : ℕ} (fs : Finset (RationalPolynomial (n + 1))) (base : CAD.Cell n),
    SignInvariantOn (project fs) base.carrier →
    let p := ∏ f ∈ activeMembers fs base, f
    ∃ d m : ℕ, ∀ x : base.carrier,
      specializeLastValue x.val p ≠ 0 ∧
      (specializeLastValue x.val p).natDegree = d ∧
      ((specializeLastValue x.val p).rootSet ℂ).ncard = m

/-- The stack cuts enumerate exactly the distinct real roots of the active
product, with constant incidence for active members and constant signs of
the derivative closure on every section and sector. -/
def liftStatement : Prop :=
  ∀ {n : ℕ} (fs : Finset (RationalPolynomial (n + 1))) (base : CAD.Cell n),
    IsConnected base.carrier → SignInvariantOn (project fs) base.carrier →
    ∃ s : CAD.Stack base,
      (∀ x : base.carrier,
        Set.range (fun i => s.cut i x) =
          (specializeLastValue x.val (∏ f ∈ activeMembers fs base, f)).rootSet ℝ) ∧
      (∀ p ∈ activeMembers fs base, ∀ i, ∀ x y : base.carrier,
        (specializeLastValue x.val p).eval (s.cut i x) = 0 ↔
        (specializeLastValue y.val p).eval (s.cut i y) = 0) ∧
      ∀ i, SignInvariantOn (derivativeClosure fs) (stackCell s i).carrier

end JointGeometry.Specs.CADLift
