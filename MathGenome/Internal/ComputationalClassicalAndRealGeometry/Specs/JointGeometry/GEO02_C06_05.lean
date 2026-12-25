import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Basic.Sign.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.OrdConnected

namespace JointGeometry.GEO02_C06_05

open Set

/-- The derivative closure, including the original polynomials and all higher derivatives.
Zero derivatives are retained and have identically zero sign. -/
def derivativeClosure (F : Set (Polynomial ℝ)) : Set (Polynomial ℝ) :=
  {q | ∃ p ∈ F, ∃ n : ℕ, (Polynomial.derivative^[n]) p = q}

/-- The signs indexed by the polynomials in a family. -/
noncomputable def signVector (H : Set (Polynomial ℝ)) (x : ℝ) : H → SignType :=
  fun p => SignType.sign (p.val.eval x)

/-- The real roots of the nonzero members of a polynomial family. -/
def rootCuts (H : Set (Polynomial ℝ)) : Set ℝ :=
  {x | ∃ p ∈ H, p ≠ 0 ∧ p.eval x = 0}

/-- A root belongs to its singleton section. A nonroot belongs to the sector of
points reachable along a closed interval avoiding the cuts. This includes the
unbounded sectors and the whole line when the cuts are empty. -/
noncomputable def rootCell (R : Set ℝ) (x : ℝ) : Set ℝ := by
  classical
  exact if x ∈ R then {x} else {y | Disjoint (uIcc x y) R}

end JointGeometry.GEO02_C06_05

namespace JointGeometry.GEO02_C06_05.Specs

open Set

def FiniteDerivativeClosure : Prop :=
  ∀ F : Set (Polynomial ℝ), F.Finite → (derivativeClosure F).Finite

def FiniteDerivativeRootCuts : Prop :=
  ∀ F : Set (Polynomial ℝ), F.Finite → (rootCuts (derivativeClosure F)).Finite

def DerivativeSignIntervals : Prop :=
  ∀ F : Set (Polynomial ℝ), F.Finite →
    ∀ σ : derivativeClosure F → SignType,
      OrdConnected {x : ℝ | signVector (derivativeClosure F) x = σ}

def DerivativeSignsDistinguishCells : Prop :=
  ∀ F : Set (Polynomial ℝ), F.Finite → ∀ x : ℝ,
    {y : ℝ | signVector (derivativeClosure F) y = signVector (derivativeClosure F) x} =
      rootCell (rootCuts (derivativeClosure F)) x

end JointGeometry.GEO02_C06_05.Specs
