import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Maximal.LebesguePoint
import Mathlib.MeasureTheory.Measure.NullMeasurable

/-! Differentiation by balls in AN-06, Theorem 1.7. -/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace Specs.AN06.Maximal

universe u

def containingBallsType : Type :=
  ∀ {d : ℕ}, Fourier.Euclidean d → Filter (Fourier.Euclidean d × ℝ)

/-- A pair consists of a center and a radius. The ball contains `x` and its positive
radius tends to zero. -/
def containingBalls : containingBallsType := fun x =>
  𝓟 {p | x ∈ ball p.1 p.2} ⊓ comap Prod.snd (𝓝[>] (0 : ℝ))

/-- A limit along `containingBalls x` gives convergence along every family of balls
eventually containing `x` whose radii tend to zero from above. -/
def tendstoAlongContainingBallsType : Prop :=
  ∀ {d : ℕ} {x : Fourier.Euclidean d} {ι : Type u} {l : Filter ι}
    (z : ι → Fourier.Euclidean d) (r : ι → ℝ)
    (_hr : Tendsto r l (𝓝[>] (0 : ℝ))) (_hx : ∀ᶠ i in l, x ∈ ball (z i) (r i)),
    Tendsto (fun i => (z i, r i)) l (containingBalls x)

/-- Both limits hold on a single set of full Lebesgue measure for the given `f`. -/
def aeDifferentiationByBallsType : Prop :=
  ∀ {d : ℕ} [NeZero d] {F : Type u} [NormedAddCommGroup F]
    (f : Fourier.Euclidean d → F) (hf : LocallyIntegrable f volume),
    ∀ᵐ x ∂volume, IsLebesguePoint f hf x ∧
      Tendsto (fun p : Fourier.Euclidean d × ℝ =>
        (volume.real (ball p.1 p.2))⁻¹ * ∫ y in ball p.1 p.2, ‖f y - f x‖ ∂volume)
        (containingBalls x) (𝓝 0)

/-- Null measurability expresses Lebesgue measurability, including sets in the
completion of the native Borel measure. The density limit is taken over all
shrinking balls containing the point, including centered balls. -/
def densityByBallsType : Prop :=
  ∀ {d : ℕ} [NeZero d] (s : Set (Fourier.Euclidean d)) (_hs : NullMeasurableSet s volume),
    let density := fun p : Fourier.Euclidean d × ℝ =>
      volume.real (s ∩ ball p.1 p.2) / volume.real (ball p.1 p.2)
    (∀ᵐ x ∂volume.restrict s, Tendsto density (containingBalls x) (𝓝 (1 : ℝ))) ∧
    (∀ᵐ x ∂volume.restrict sᶜ, Tendsto density (containingBalls x) (𝓝 (0 : ℝ)))

end Specs.AN06.Maximal
