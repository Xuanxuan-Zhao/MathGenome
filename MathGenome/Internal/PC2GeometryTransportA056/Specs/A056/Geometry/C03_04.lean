import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GSimplexSharp

namespace A056.Geometry.C03_04Spec
universe u
open Finset

/-- Halfspaces are intrinsic weak affine inequalities. Multiply through by
the positive denominator to count labels without rounding. -/
def centerpoint : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {m : ℕ} [NeZero m] (x : Fin m → V),
    let A := affineSpan ℝ (Set.range x)
    let y : Fin m → A := fun i => ⟨x i, subset_affineSpan ℝ _ (Set.mem_range_self i)⟩
    ∃ c : A, c.val ∈ convexHull ℝ (Set.range x) ∧
      ∀ (f : A →ᵃ[ℝ] ℝ) (t : ℝ), t ≤ f c →
        m ≤ (univ.filter fun i => t ≤ f (y i)).card * (affineDim (Set.range x) + 1)

/-- With d+1 labels, no candidate anywhere can force more than one.
The cutting functional is nonconstant in positive dimension. -/
def centerpoint_sharp : Prop :=
  ∀ d : ℕ, ∃ x : Fin (d + 1) → E d, affineDim (Set.range x) = d ∧
    ∀ c : E d, ∃ (f : E d →ᵃ[ℝ] ℝ) (t : ℝ), t ≤ f c ∧
      (d = 0 ∨ ∃ i j, f (x i) ≠ f (x j)) ∧
      (univ.filter fun i => t ≤ f (x i)).card ≤ 1

end A056.Geometry.C03_04Spec
