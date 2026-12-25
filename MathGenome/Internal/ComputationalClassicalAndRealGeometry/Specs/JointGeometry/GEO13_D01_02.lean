import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Syntax
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Instances.Real.Lemmas

namespace Specs.GEO13_D01_02

open JointGeometry.OrderedRing Filter
open scoped Topology

/-- Standard real coordinates, with the output in the last coordinate of the graph.
The ambient representative of the function is tested only on the open domain. -/
def AlgebraicCharacterization : Prop :=
  ∀ {n : ℕ} {U : Set (Fin n → ℝ)} (f : (Fin n → ℝ) → ℝ),
    IsOpen U → IsSemialgebraic U → AnalyticOnNhd ℝ f U →
      (IsSemialgebraicMap (S := U) (fun x (_ : Fin 1) => f x.val) ↔
        ∃ P : MvPolynomial (Fin (n + 1)) ℝ, P ≠ 0 ∧
          ∀ x ∈ U, MvPolynomial.eval (Fin.snoc x (f x)) P = 0)

/-- A real analytic branch with local polynomial relations has semialgebraic graph
on its entire open semialgebraic coordinate chart. -/
def LocallyNashBranch : Prop :=
  ∀ {n : ℕ} {U : Set (Fin n → ℝ)} (f : (Fin n → ℝ) → ℝ),
    IsOpen U → IsSemialgebraic U → AnalyticOnNhd ℝ f U →
    (∀ x ∈ U, ∃ P : MvPolynomial (Fin (n + 1)) ℝ, P ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, MvPolynomial.eval (Fin.snoc y (f y)) P = 0) →
    IsSemialgebraicMap (S := U) (fun x (_ : Fin 1) => f x.val)

end Specs.GEO13_D01_02
