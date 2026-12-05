import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.PoissonSquareEnergy

/-! The Poisson reproducing pairing on compactly supported mean-zero tests. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace Specs.FourierAN06.Hardy

open Specs.AN06.Fourier (Euclidean)
open Specs.AN06.Convolution (convolution)

def poissonReproducingKernelType := (d : ℕ) → ℝ → Euclidean d → ℝ

/-- The kernel of the endpoint term at scale `s`. -/
def poissonReproducingKernel : poissonReproducingKernelType :=
  fun d s z => poissonKernel d (2*s) z - poissonHeightDerivativeKernel d (2*s) z

def poissonBoundaryPairingType := {d : ℕ} → (Euclidean d → ℂ) → (Euclidean d → ℂ) → ℂ

/-- The boundary pairing is linear in its first input. -/
def poissonBoundaryPairing : poissonBoundaryPairingType :=
  fun b a => ∫ x, b x * star (a x)

def poissonWindowPairingType :=
  {d : ℕ} → (Euclidean d → ℂ) → (Euclidean d → ℂ) → ℝ → ℝ → ℂ

/-- The scale pairing restricted to an open finite window. -/
def poissonWindowPairing : poissonWindowPairingType := fun {d} b a ε R =>
  4 * ∫ t in Ioo ε R, poissonBoundaryPairing
    (convolution (poissonHeightDerivativeKernel d t) b)
    (convolution (poissonHeightDerivativeKernel d t) a) ∂poissonScaleMeasure

def poissonReproducingKernelFourierStatement : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {s : ℝ}, 0 < s →
    Integrable (poissonReproducingKernel d s) volume ∧
    (∫ z, poissonReproducingKernel d s z) = 1 ∧
    ∀ ξ : Euclidean d,
      P201Specs.fourierIntegral (fun z => (poissonReproducingKernel d s z : ℂ)) ξ =
        ((1 + 4 * Real.pi * s * ‖ξ‖ : ℝ) : ℂ) *
          (Real.exp (-4 * Real.pi * s * ‖ξ‖) : ℂ)

def poissonReproducingKernelApproximationStatement : Prop :=
  ∀ {d : ℕ}, 1 ≤ d →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 →
      (∫ z, ‖poissonReproducingKernel d s z‖) ≤ C) ∧
    ∀ δ : ℝ, 0 < δ →
      Tendsto (fun s => ∫ z in {z : Euclidean d | δ ≤ ‖z‖},
        ‖poissonReproducingKernel d s z‖) (𝓝[>] 0) (𝓝 0)

def poissonReproducingTestBoundsStatement : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {a : Euclidean d → ℂ},
    ContDiff ℝ ∞ a → HasCompactSupport a → (∫ x, a x) = 0 →
    (∀ x, Tendsto (fun s => convolution (poissonReproducingKernel d s) a x)
      (𝓝[>] 0) (𝓝 (a x))) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ x,
      ‖convolution (poissonReproducingKernel d s) a x‖ ≤ C * poissonWeight x) ∧
    (∃ C S : ℝ, 0 ≤ C ∧ 1 ≤ S ∧ ∀ s : ℝ, S ≤ s → ∀ x,
      ‖convolution (poissonReproducingKernel d s) a x‖ ≤ C / (s + ‖x‖) ^ (d+1))

def poissonFiniteWindowPairingStatement : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {b a : Euclidean d → ℂ},
    PoissonWeightedIntegrable b → ContDiff ℝ ∞ a → HasCompactSupport a →
    (∫ x, a x) = 0 → ∀ {ε R : ℝ}, 0 < ε → ε < R →
    Integrable (fun p : ℝ × Euclidean d =>
      convolution (poissonHeightDerivativeKernel d p.1) b p.2 *
        star (convolution (poissonHeightDerivativeKernel d p.1) a p.2))
      ((poissonScaleMeasure.restrict (Ioo ε R)).prod volume) ∧
    (∀ s ∈ ({ε, R} : Set ℝ), Integrable
      (fun x => b x * star (convolution (poissonReproducingKernel d s) a x)) volume) ∧
    poissonWindowPairing b a ε R = poissonBoundaryPairing b
      (fun x => convolution (poissonReproducingKernel d ε) a x -
        convolution (poissonReproducingKernel d R) a x)

def poissonImproperPairingStatement : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {b a : Euclidean d → ℂ},
    PoissonWeightedIntegrable b → ContDiff ℝ ∞ a → HasCompactSupport a →
    (∫ x, a x) = 0 →
    Tendsto (fun p : ℝ × ℝ => poissonWindowPairing b a p.1 p.2)
      ((𝓝[>] (0 : ℝ)) ×ˢ (atTop : Filter ℝ)) (𝓝 (poissonBoundaryPairing b a))

end Specs.FourierAN06.Hardy
