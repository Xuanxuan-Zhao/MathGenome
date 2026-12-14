import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvRectangle
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvShift
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvRankData
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvMixedData

open scoped BigOperators

namespace LocalUniformity.InvIsolateSpec

noncomputable section

open InvSizeSpec InvRankDataSpec InvShiftSpec
open InvRectangleSpec (interval)
open InvMixedDataSpec (mixedDifference)

/-- All integer points of the symmetric shift interval. -/
def shifts (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- The correlation before the first Cauchy–Schwarz step. The first factor
carries the translated interval restriction. -/
def preCauchyStatement.{u,v} : Prop :=
  ∀ t C : ℕ, 2 ≤ t → ∃ D L : ℕ, ∀ (A : ℝ) (N : ℕ), 2 ≤ A → LongEnough A L N →
    ∀ (f : IntegerSequence) (H : Finset ℕ) (φ : ShiftTest.{u,v} t),
      OneBoundedOnSegment N f → H ⊆ initialSegment N → Dense A C H.card N →
      φ.IsControlled A C →
      (∀ h ∈ H, ∃ B : Nilsequence.{u,v} (t - 1), B.IsControlled A C ∧
        LargeMean A C (finiteAverage (initialSegment N) fun n =>
          derivative N f h n * φ.eval h n * B.eval n)) →
      ∃ h : ℤ, h.toNat ∈ H ∧ h ∈ interval N ∧
      ∃ (b₁ b₂ b₃ : ℤ → ℤ → ℂ) (r : ℤ → ℤ → ℤ → ℂ),
        (∀ k n, ‖b₁ k n‖ ≤ 1 ∧ ‖b₂ k n‖ ≤ 1 ∧ ‖b₃ k n‖ ≤ 1) ∧
        (∀ x n, n + x ∉ interval N → b₁ x n = 0) ∧
        (∀ x y, ControlledTest.{u,v} A D (t - 2) (r x y)) ∧
        LargeMean A D (finiteAverage (shifts N) fun x =>
          finiteAverage (shifts N) fun y => finiteAverage (interval N) fun n =>
            φ.eval (h + y) (n + x) * r x y n * b₁ x n * b₂ y n * b₃ (x + y) n)

/-- Isolation of the mixed difference (i-mixed) for the same shift test as
in the post-reduction correlation. -/
def isolateStatement.{u,v} : Prop :=
  ∀ t C : ℕ, 2 ≤ t → ∃ D L : ℕ, ∀ (A : ℝ) (N : ℕ), 2 ≤ A → LongEnough A L N →
    ∀ (f : IntegerSequence) (H : Finset ℕ) (φ : ShiftTest.{u,v} t),
      OneBoundedOnSegment N f → H ⊆ initialSegment N → Dense A C H.card N →
      φ.IsControlled A C →
      (∀ h ∈ H, ∃ B : Nilsequence.{u,v} (t - 1), B.IsControlled A C ∧
        LargeMean A C (finiteAverage (initialSegment N) fun n =>
          derivative N f h n * φ.eval h n * B.eval n)) →
      ∃ h z y₀ y₀' : ℤ,
        h.toNat ∈ H ∧ h ∈ interval N ∧ |z| ≤ 3 * (N : ℤ) ∧
        y₀ ∈ shifts N ∧ y₀' ∈ shifts N ∧
        ∃ r : ℤ → ℤ → ℤ → ℂ,
          (∀ y ∈ shifts N, ∀ y' ∈ shifts N, ControlledTest.{u,v} A D (t - 2) (r y y')) ∧
          precision A D ≤ finiteAverage (shifts N) (fun y =>
            finiteAverage (shifts N) fun y' =>
              ‖finiteAverage (interval N) (fun n =>
                mixedDifference φ.eval h z y₀ y₀' y y' n * r y y' n)‖)

end

end LocalUniformity.InvIsolateSpec
