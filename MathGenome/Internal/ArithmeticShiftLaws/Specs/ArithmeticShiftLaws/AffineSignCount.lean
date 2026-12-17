import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.Dimension.Finite

open scoped BigOperators

namespace ArithmeticShiftLaws.AffineSignCount

/-- The possible observations with an admissible parameter. -/
noncomputable def traces {X A : Type*} [Fintype A]
    (admissible : X → Prop) (observation : X → A) : Finset A := by
  classical
  exact Finset.univ.filter fun a => ∃ x, admissible x ∧ observation x = a

/-- The sign test with equality on the false side. -/
noncomputable def positiveSign (r : ℝ) : Bool := by
  classical
  exact decide (0 < r)

/-- The negative and positive tests jointly record the three possible signs. -/
noncomputable def threeWaySign (r : ℝ) : Bool × Bool :=
  (positiveSign (-r), positiveSign r)

/-- The sum of binomial coefficients through the ambient dimension. -/
def regionBound (m h : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (h + 1), m.choose k

namespace Specs

def StrictRegions : Prop := by
  classical
  exact
    ∀ {V ι : Type} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
      [Fintype ι] (f : ι → V →ᵃ[ℝ] ℝ),
      (traces (fun x => ∀ i, f i x ≠ 0) (fun x i => positiveSign (f i x))).card ≤
        regionBound (Fintype.card ι) (Module.finrank ℝ V)

def StrictTests : Prop := by
  classical
  exact
    ∀ {V ι : Type} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
      [Fintype ι] (f : ι → V →ᵃ[ℝ] ℝ),
      (traces (fun _ => True) (fun x i => positiveSign (f i x))).card ≤
        (Module.finrank ℝ V + 1) * (Fintype.card ι + 1) ^ Module.finrank ℝ V

def ThreeWaySigns : Prop := by
  classical
  exact
    ∀ {V ι : Type} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
      [Fintype ι] (f : ι → V →ᵃ[ℝ] ℝ),
      (traces (fun _ => True) (fun x i => threeWaySign (f i x))).card ≤
        (Module.finrank ℝ V + 1) * (2 * Fintype.card ι + 1) ^ Module.finrank ℝ V

def PrimeThresholds : Prop :=
  ∀ d : ℕ, ∃ C : ℕ, ∀ (l : ℕ) (P : Finset ℕ),
    2 ≤ l → (∀ p ∈ P, p.Prime ∧ l ≤ p ∧ p < 2 * l) →
    ∀ a : P → Fin d → ℝ,
      (traces (fun t : (Fin d → ℝ) × ℝ × ℝ => 0 ≤ t.2.2)
        (fun t p => positiveSign
          (|∑ j : Fin d, t.1 j * a p j - t.2.1 * Real.log (p.val : ℝ)| -
           t.2.2))).card ≤ C * l ^ (d + 2)

end Specs
end ArithmeticShiftLaws.AffineSignCount
