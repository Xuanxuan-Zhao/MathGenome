import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Geometry.Dyadic
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Maximal.LebesguePoint

/-! The function differentiation and approximate continuity in AN-06, Proposition 8.4,
including differentiation along the descendants used in Chapter 7. -/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace Specs.AN06.Maximal

open Specs.AN06.Geometry

def containingDyadicCubesType : Type :=
  ∀ {d : ℕ}, Point d → Filter (CubeValue d)

/-- A geometric half-open cube contains the point and has side tending to zero
from above. This filter allows cubes from any grid. -/
def containingDyadicCubes : containingDyadicCubesType := fun x =>
  𝓟 {Q | x ∈ dyadicBoxValue Q} ⊓ comap (fun Q => (Q.2 : ℝ)) (𝓝[>] (0 : ℝ))

/-- A centered ball of radius proportional to the side encloses the cube, with
an upper bound on the volume ratio depending only on the dimension. -/
def dyadicBoxBallComparisonType : Prop :=
  ∀ {d : ℕ} (Q : CubeValue d) (x : Point d), x ∈ dyadicBoxValue Q →
    dyadicBoxValue Q ⊆ ball x (((d : ℝ) + 1) * (Q.2 : ℝ)) ∧
      volume.real (ball x (((d : ℝ) + 1) * (Q.2 : ℝ))) ≤
        (2 * ((d : ℝ) + 1)) ^ d * volume.real (dyadicBoxValue Q)

def cubeAndDensityLimits {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Point d → F) (x : Point d) : Prop :=
  Tendsto (dyadicAverageValue (fun y => ‖f y - f x‖))
      (containingDyadicCubes x) (𝓝 0) ∧
    Tendsto (dyadicAverageValue f) (containingDyadicCubes x) (𝓝 (f x)) ∧
    ∀ η : ℝ, 0 < η →
      Tendsto (fun r : ℝ =>
        volume.real ({y | η < ‖f y - f x‖} ∩ ball x r) / volume.real (ball x r))
        (𝓝[>] (0 : ℝ)) (𝓝 0)

def dyadicDifferentiationAtLebesguePointType : Prop :=
  ∀ {d : ℕ} [NeZero d] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : Point d → F) (hf : LocallyIntegrable f volume) (x : Point d),
    IsLebesguePoint f hf x → cubeAndDensityLimits f x

/-- One conull set works simultaneously for the cube limits and all positive
thresholds of approximate continuity. -/
def aeDyadicDifferentiationType : Prop :=
  ∀ {d : ℕ} [NeZero d] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : Point d → F) (hf : LocallyIntegrable f volume),
    ∀ᵐ x ∂volume, IsLebesguePoint f hf x ∧ cubeAndDensityLimits f x

/-- The cubes at levels `k - n` in any dyadic grid give both limits. Starting
at the level of a cube containing `x` gives its successive descendants through
`x`. This includes the standard grid and the grid with an arbitrary top cube. -/
def dyadicGridDifferentiationAtLebesguePointType : Prop :=
  ∀ {d : ℕ} [NeZero d] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : Point d → F) (hf : LocallyIntegrable f volume) (x : Point d),
    IsLebesguePoint f hf x →
    ∀ (G : DyadicGridData d) (hG : IsDyadicGridValue G),
      let through := fun (k : ℤ) (n : ℕ) => dyadicContainingValue G hG (k - (n : ℤ)) x
      (∀ k : ℤ,
        Tendsto (fun n => dyadicAverageValue (fun y => ‖f y - f x‖) (G.cube (through k n)))
            atTop (𝓝 0) ∧
          Tendsto (fun n => dyadicAverageValue f (G.cube (through k n))) atTop (𝓝 (f x))) ∧
      ∀ q : G.Index, x ∈ dyadicBoxValue (G.cube q) →
        ∀ n : ℕ, dyadicAncestorValue G (through (G.level q) n) n = q

end Specs.AN06.Maximal
