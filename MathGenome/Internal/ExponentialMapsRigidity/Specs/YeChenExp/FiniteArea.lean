import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Julia
import Mathlib.Logic.Equiv.Set

open Set Filter Function MeasureTheory
open scoped Topology

namespace Specs.YeChenExp.FiniteArea

open Base

/-- Each Borel subset is covered modulo planar area zero by its positive images
inside an injective forward-invariant Borel set. -/
def positive_iterate_images_cover_ae_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → Julia.J c = univ →
    ∀ Y : Set ℂ, MeasurableSet Y → MapsTo (Exp.f c) Y Y → InjOn (Exp.f c) Y →
      ∀ X : Set ℂ, MeasurableSet X → X ⊆ Y →
        planeArea (X \ ⋃ n : ℕ, (Exp.f c)^[n + 1] '' X) = 0

/-- Forward recurrence for planar area restricted to the invariant set, with
returns at arbitrarily large times in every neighborhood. -/
def ae_forward_recurrent_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → Julia.J c = univ →
    ∀ Y : Set ℂ, MeasurableSet Y → MapsTo (Exp.f c) Y Y → InjOn (Exp.f c) Y →
      ∀ᵐ x ∂planeArea.restrict Y,
        ∀ V ∈ 𝓝 x, ∀ N : ℕ, ∃ n : ℕ, N < n ∧ (Exp.f c)^[n] x ∈ V

/-- Backward recurrence under the inverse of the bijective restriction to
the invariant set. -/
def ae_backward_recurrent_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → Julia.J c = univ →
    ∀ (Y : Set ℂ), MeasurableSet Y → ∀ hY : BijOn (Exp.f c) Y Y,
      ∀ᵐ x ∂planeArea.restrict Y, ∀ hx : x ∈ Y,
        ∀ V ∈ 𝓝 x, ∀ N : ℕ, ∃ n : ℕ, N < n ∧
          ((((hY.equiv (Exp.f c)).symm : Y → Y)^[n] ⟨x, hx⟩ : Y) : ℂ) ∈ V

/-- At a nonperiodic point, a sufficiently small neighborhood excludes all
returns of positive time at most N, in either direction. Backward returns
are expressed by their forward image relation. -/
def nonperiodic_return_times_escape_type : Prop :=
  ∀ (c x : ℂ), (∀ n : ℕ, 0 < n → (Exp.f c)^[n] x ≠ x) →
    ∀ N : ℕ, ∃ V ∈ 𝓝 x, ∀ n : ℕ, 0 < n → n ≤ N →
      (Exp.f c)^[n] x ∉ V ∧ ∀ y ∈ V, (Exp.f c)^[n] y ≠ x

end Specs.YeChenExp.FiniteArea
