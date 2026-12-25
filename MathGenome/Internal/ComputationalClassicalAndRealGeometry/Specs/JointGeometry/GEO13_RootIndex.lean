import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Syntax
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Instances.Real.Lemmas

namespace Specs.JointGeometry.GEO13_RootIndex

open Polynomial JointGeometry.OrderedRing
open scoped Topology

/-- A polynomial in the root coordinate with polynomial parameter coefficients. -/
abbrev Family (n : ℕ) := Polynomial (MvPolynomial (Fin n) ℝ)

noncomputable def specialize {n : ℕ} (P : Family n) (x : Fin n → ℝ) : ℝ[X] :=
  P.map (MvPolynomial.eval x)

/-- The distinct real roots of a nonzero specialization. -/
noncomputable def realRoots {n : ℕ} (P : Family n) (x : Fin n → ℝ) : Finset ℝ := by
  classical
  exact (specialize P x).roots.toFinset

/-- Zero-based order index of a root, given by the number of distinct smaller roots. -/
noncomputable def rootIndex {n : ℕ} (P : Family n) (x : Fin n → ℝ) (z : ℝ) : ℕ := by
  classical
  exact ((realRoots P x).filter (· < z)).card

def degreeOn {n : ℕ} (P : Family n) (U : Set (Fin n → ℝ)) (d : ℕ) : Prop :=
  ∀ x ∈ U, (specialize P x).natDegree = d

def simpleOn {n : ℕ} (P : Family n) (U : Set (Fin n → ℝ)) : Prop :=
  ∀ x ∈ U, ∀ z : ℝ, (specialize P x).IsRoot z → (specialize P x).derivative.eval z ≠ 0

/-- The graph of the root with index `k`, over the points where it exists. -/
def indexedRootGraph {n : ℕ} (P : Family n) (U : Set (Fin n → ℝ)) (k : ℕ) :
    Set (Fin (n + 1) → ℝ) :=
  {w | w ∘ Fin.castSucc ∈ U ∧ (specialize P (w ∘ Fin.castSucc)).IsRoot (w (Fin.last n)) ∧
    rootIndex P (w ∘ Fin.castSucc) (w (Fin.last n)) = k}

def IndexedRootGraphSemialgebraic : Prop :=
  ∀ {n : ℕ} (P : Family n) {U : Set (Fin n → ℝ)} {d : ℕ},
    IsSemialgebraic U → 0 < d → degreeOn P U d →
    ∀ k : ℕ, IsSemialgebraic (indexedRootGraph P U k)

def RealRootCountLocallyConstant : Prop :=
  ∀ {n : ℕ} (P : Family n) {U : Set (Fin n → ℝ)} {d : ℕ},
    IsOpen U → 0 < d → degreeOn P U d → simpleOn P U →
    ∀ a ∈ U, ∀ᶠ x in 𝓝 a, (realRoots P x).card = (realRoots P a).card

def ContinuousBranchIndexLocallyConstant : Prop :=
  ∀ {n : ℕ} (P : Family n) {U : Set (Fin n → ℝ)} {d : ℕ},
    IsOpen U → 0 < d → degreeOn P U d → simpleOn P U →
    ∀ f : U → ℝ, Continuous f → (∀ x : U, (specialize P x).IsRoot (f x)) →
    ∀ a : U, ∀ᶠ x : U in 𝓝 a, rootIndex P x.val (f x) = rootIndex P a.val (f a)

end Specs.JointGeometry.GEO13_RootIndex
