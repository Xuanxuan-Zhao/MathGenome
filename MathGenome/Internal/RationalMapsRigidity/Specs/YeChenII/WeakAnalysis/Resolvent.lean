import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.MultiplierL2
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.WeakTest

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace YeChenII.ResolventSpec

open DiskSpec QcSpec MultiplierL2Spec

/-- The equation in (L^2), expressed on representatives. -/
def Solves (S : PlaneL2 →ₗᵢ[ℂ] PlaneL2) (b β : ℂ → ℂ) (u : PlaneL2) : Prop :=
  ∀ᵐ z ∂planeArea, u z = b z + β z * S u z

/-- Existence of all iterated real weak derivatives through the given order
as elements of the global (L^2) space. -/
def HasSobolevOrder : ℕ → PlaneL2 → Prop
  | 0, _ => True
  | n + 1, u => ∀ e : ℂ, ∃ v : PlaneL2, HasWeakPartial univ e u v ∧ HasSobolevOrder n v

def solve_type : Prop :=
  ∀ (S : PlaneL2 →ₗᵢ[ℂ] PlaneL2) (_ : HasBeurlingSymbol S)
    (b β : ℂ → ℂ) (k : ℝ),
    ∀ (hb : ContDiff ℝ ∞ b) (hb' : HasCompactSupport b),
    ContDiff ℝ ∞ β → HasCompactSupport β →
    (∀ z, ‖β z‖ ≤ k) → k < 1 →
    let hb₂ : MemLp b 2 planeArea := by
      unfold planeArea
      exact hb.continuous.memLp_of_hasCompactSupport hb'
      ∃ u : PlaneL2, Solves S b β u ∧
        (∀ v : PlaneL2, Solves S b β v → v = u) ∧
        (∀ᵐ z ∂planeArea, z ∉ tsupport b ∪ tsupport β → u z = 0) ∧
        ‖u‖ ≤ ‖hb₂.toLp b‖ / (1 - k)

def commutes_weak_partial_type : Prop :=
  ∀ (S : PlaneL2 →ₗᵢ[ℂ] PlaneL2), HasBeurlingSymbol S →
    ∀ (e : ℂ) (u v : PlaneL2),
      HasWeakPartial univ e u v → HasWeakPartial univ e (S u) (S v)

def all_orders_type : Prop :=
  ∀ (S : PlaneL2 →ₗᵢ[ℂ] PlaneL2), HasBeurlingSymbol S →
    ∀ (b β : ℂ → ℂ) (k : ℝ),
      ContDiff ℝ ∞ b → HasCompactSupport b →
      ContDiff ℝ ∞ β → HasCompactSupport β →
      (∀ z, ‖β z‖ ≤ k) → k < 1 →
      ∀ u : PlaneL2, Solves S b β u → ∀ n, HasSobolevOrder n u

abbrev Solves_type := (PlaneL2 →ₗᵢ[ℂ] PlaneL2) → (ℂ → ℂ) → (ℂ → ℂ) → PlaneL2 → Prop
abbrev HasSobolevOrder_type := ℕ → PlaneL2 → Prop

end YeChenII.ResolventSpec
