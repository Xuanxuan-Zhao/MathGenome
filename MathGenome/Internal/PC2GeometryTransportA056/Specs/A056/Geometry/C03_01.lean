import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GHulls
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

universe u
namespace A056.Geometry.C03_01Spec

def caratheodoryAffineDim : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {S : Set V}, S.Nonempty → ∀ {x : V}, x ∈ convexHull ℝ S →
    ∃ (ι : Type u) (_ : Fintype ι) (z : ι → V) (w : ι → ℝ),
      Set.range z ⊆ S ∧ AffineIndependent ℝ z ∧ Fintype.card ι ≤ affineDim S + 1 ∧
      (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧ (∑ i, w i • z i) = x

def caratheodorySharp : Prop :=
  ∀ d : ℕ, ∃ (S : Set (E d)) (x : E d), S.Nonempty ∧ S.Finite ∧ affineDim S = d ∧
    x ∈ convexHull ℝ S ∧ ∀ T ⊆ S, x ∈ convexHull ℝ T → d + 1 ≤ T.ncard

end A056.Geometry.C03_01Spec
