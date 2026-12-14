import MathGenome.Internal.LinearPDE.P201Specs.Common.SpatialInterfaces

open Set Metric MeasureTheory
open scoped ContDiff

namespace Geo0701.Specs

/-- On each ball compactly contained in the domain and at each Sobolev order,
the zeroth component of a Hilbert Sobolev class represents the given function. -/
def LocallyAllSobolevOrders {n : ℕ} (s : Set (P201Specs.Space n))
    (u : P201Specs.Space n → ℝ) : Prop :=
  ∀ (b : P201Specs.Space n) (r : ℝ), 0 < r → closure (ball b r) ⊆ s →
    ∀ m : ℕ, ∃ w : P201Specs.H ℝ ⟨ball b r, isOpen_ball⟩ m,
      (P201Specs.hUnderlying ⟨ball b r, isOpen_ball⟩ m w : P201Specs.Space n → ℝ)
        =ᵐ[volume.restrict (ball b r)] u

/-- The smooth representative on an open Euclidean ball is unique there and
agrees everywhere there with the original function if that function is continuous. -/
def AllOrdersSmooth : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (a : P201Specs.Space n) (R : ℝ) (u : P201Specs.Space n → ℝ),
    LocallyAllSobolevOrders (ball a R) u →
    ∃ v : P201Specs.Space n → ℝ, ContDiffOn ℝ ∞ v (ball a R) ∧
      v =ᵐ[volume.restrict (ball a R)] u ∧
      (∀ w : P201Specs.Space n → ℝ, ContDiffOn ℝ ∞ w (ball a R) →
        w =ᵐ[volume.restrict (ball a R)] u → EqOn w v (ball a R)) ∧
      (ContinuousOn u (ball a R) → EqOn u v (ball a R))

end Geo0701.Specs
