import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Topology.Order.Basic

namespace Specs.GEO13_BoxIdentity

universe u

/-- A nonzero polynomial has a nonzero value in each nonempty open box. -/
def NonzeroOnOpenBox : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : ℕ}
    (p : MvPolynomial (Fin n) F) (a b : Fin n → F), p ≠ 0 →
    (Set.univ.pi (fun i => Set.Ioo (a i) (b i))).Nonempty →
    ∃ x ∈ Set.univ.pi (fun i => Set.Ioo (a i) (b i)), MvPolynomial.eval x p ≠ 0

/-- The nonvanishing locus is dense in the product of the order topologies. -/
def DenseNonvanishing : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [TopologicalSpace F] [OrderTopology F] {n : ℕ}
    (p : MvPolynomial (Fin n) F), p ≠ 0 →
    Dense {x : Fin n → F | MvPolynomial.eval x p ≠ 0}

end Specs.GEO13_BoxIdentity
