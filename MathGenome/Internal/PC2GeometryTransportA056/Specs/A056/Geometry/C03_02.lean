import Mathlib.Analysis.Convex.Radon
import Mathlib.Data.Real.Basic

universe u v w
namespace A056.Geometry.C03_02Spec

def labelledRadon : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {ι : Type v} [Fintype ι] {d : ℕ}, Module.finrank ℝ V ≤ d →
    Fintype.card ι = d + 2 → ∀ f : ι → V,
    ∃ I : Set ι, I.Nonempty ∧ Iᶜ.Nonempty ∧
      (convexHull ℝ (f '' I) ∩ convexHull ℝ (f '' Iᶜ)).Nonempty

/-- In an affine space, test hull membership in coordinates based at any origin o. -/
def affineLabelledRadon : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {P : Type w} [AddTorsor V P] {ι : Type v} [Fintype ι] {d : ℕ},
    Module.finrank ℝ V ≤ d → Fintype.card ι = d + 2 → ∀ (f : ι → P) (o : P),
    ∃ I : Set ι, I.Nonempty ∧ Iᶜ.Nonempty ∧ ∃ x : P,
      x -ᵥ o ∈ convexHull ℝ ((fun i => f i -ᵥ o) '' I) ∩
        convexHull ℝ ((fun i => f i -ᵥ o) '' Iᶜ)

end A056.Geometry.C03_02Spec
