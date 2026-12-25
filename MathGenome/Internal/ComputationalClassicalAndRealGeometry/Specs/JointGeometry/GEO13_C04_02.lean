import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CellGeometry
import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Polynomial.Order
import Mathlib.Analysis.Real.Sqrt

namespace Specs.JointGeometry.GEO13_C04_02

open Set GEO13_OMin GEO13_CellGeometry

universe u v w

/-- Maximality in the shared sense. Definability is a conclusion. -/
abbrev IsDefinableComponent {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [IsRealClosed F] (E : Expansion.{u,v,w} F) {n : ℕ} (X C : Set (Fin n → F)) : Prop :=
  IsDefinablyConnectedComponent E X C

/-- The definably connected components of a definable set form a finite set;
each component is definable and definably path connected. -/
def componentsStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {n : ℕ} (X : Set (Fin n → F)), Definable E X →
      {C | IsDefinableComponent E X C}.Finite ∧
      (∀ C, IsDefinableComponent E X C → Definable E C ∧ DefinablyPathConnected E C) ∧
      ∀ x ∈ X, ∃! C, IsDefinableComponent E X C ∧ x ∈ C

/-- One finite bound applies to the numbers of components in all fibers. -/
def uniformComponentsStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {m n : ℕ} (A : Set (Fin (m + n) → F)), Definable E A →
      ∃ N : ℕ, ∀ p : Fin m → F,
        {C | IsDefinableComponent E (slice p A) C}.encard ≤ (N : ℕ∞)

/-- The actual real field satisfies the shared real-closed-field interface. -/
theorem realIsRealClosed : IsRealClosed ℝ := by
  apply IsRealClosed.of_linearOrderedField
  · intro x hx
    exact ⟨Real.sqrt x, by simpa [pow_two] using (Real.sq_sqrt hx).symm⟩
  · intro P hodd
    by_contra! hroot
    by_cases h : 0 ≤ P.leadingCoeff
    · have hp := P.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
        (x := 0) (fun y hy => (hroot y hy).elim) h
      have hn := P.zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg
        (x := 0) (fun y hy => (hroot y hy).elim) h
      rw [Int.negOnePow_odd _ (by simpa using hodd)] at hn
      simp at hn
      linarith
    · have hp := P.eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos
        (x := 0) (fun y hy => (hroot y hy).elim) (le_of_not_ge h)
      have hn := P.negOnePow_mul_eval_lt_zero_of_lt_roots_of_leadingCoeff_nonpos
        (x := 0) (fun y hy => (hroot y hy).elim) (le_of_not_ge h)
      rw [Int.negOnePow_odd _ (by simpa using hodd)] at hn
      simp at hn
      linarith

/-- Over the reals, the definably connected components coincide with the ordinary
connected components in the subspace topology. -/
def realComponentsStatement : Prop :=
  letI := realIsRealClosed
  ∀ (E : Expansion.{0,v,w} ℝ), IsOMinimal E →
    ∀ {n : ℕ} (X : Set (Fin n → ℝ)), Definable E X →
      ∀ C, IsDefinableComponent E X C ↔
        ∃ x : X, C = Subtype.val '' connectedComponent x

end Specs.JointGeometry.GEO13_C04_02
