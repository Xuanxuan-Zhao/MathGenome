import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Testing.FormData
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Testing.ReproducingKernels
import Mathlib.MeasureTheory.Measure.Prod

/-! # Continuous paraproduct data (AN06-C06-06) -/

noncomputable section

open MeasureTheory

namespace Specs.FourierAN06.Paraproducts

open Specs.FourierAN06.Testing (Euclidean Test)
open _root_.FourierAN06.Testing.Reproducing (Kernel IsReal IsReproducingPair
  convolution scale scaleMeasure)

variable {d : ℕ}

/-- The fixed real smooth averaging bump of unit integral, represented as a Schwartz map. -/
def IsAveragingBump (φ : Kernel d) : Prop :=
  IsReal φ ∧ tsupport φ ⊆ Metric.closedBall 0 1 ∧ (∫ x, φ x ∂volume) = 1

/-- Choices of the reproducing pair and averaging bump in positive dimension. -/
structure Kernels (d : ℕ) where
  dimension_pos : 0 < d
  ψ : Kernel d
  Φ : Kernel d
  φ : Kernel d
  reproducing : IsReproducingPair ψ Φ
  averaging : IsAveragingBump φ

/-- A locally integrable complex representative of a paraproduct symbol. -/
abbrev Symbol (d : ℕ) :=
  {b : Euclidean d → ℂ // LocallyIntegrable b volume}

/-- The averaging convolution (P_t f). -/
def P (K : Kernels d) (t : ℝ) (f : Euclidean d → ℂ) : Euclidean d → ℂ :=
  convolution (scale K.φ t) f

/-- The mean-zero convolution (Q_t f). -/
def Q (K : Kernels d) (t : ℝ) (f : Euclidean d → ℂ) : Euclidean d → ℂ :=
  convolution (scale K.ψ t) f

/-- The integrand of the paraproduct pairing, with conjugation in the second test. -/
def pairingIntegrand (K : Kernels d) (b : Symbol d) (f g : Euclidean d → ℂ)
    (x : Euclidean d) (t : ℝ) : ℂ :=
  Q K t b.val x * P K t f x * star (Q K t g x)

/-- The defining iterated integral of the continuous paraproduct on tests. -/
def pairing (K : Kernels d) (b : Symbol d) (f g : Test d) : ℂ :=
  ∫ t, (∫ x, pairingIntegrand K b f g x t ∂volume) ∂scaleMeasure

/-- The measure (d\mu_b(x,t)=|Q_t b(x)|^2\,dx\,dt/t), carried by (t>0). -/
def paraproductMeasure (K : Kernels d) (b : Symbol d) : Measure (Euclidean d × ℝ) :=
  ((volume : Measure (Euclidean d)).prod scaleMeasure).withDensity
    (fun z => ENNReal.ofReal (‖Q K z.2 b.val z.1‖ ^ 2))

def isAveragingBumpType := ∀ {d : ℕ}, Kernel d → Prop
def kernelsType := ℕ → Type
def kernelsValue : kernelsType := Kernels
def symbolType := ℕ → Type
def convolutionType := ∀ {d : ℕ}, Kernels d → ℝ → (Euclidean d → ℂ) → (Euclidean d → ℂ)
def pairingIntegrandType :=
  ∀ {d : ℕ}, Kernels d → Symbol d → (Euclidean d → ℂ) → (Euclidean d → ℂ) →
    Euclidean d → ℝ → ℂ
def pairingType := ∀ {d : ℕ}, Kernels d → Symbol d → Test d → Test d → ℂ
def paraproductMeasureType := ∀ {d : ℕ}, Kernels d → Symbol d → Measure (Euclidean d × ℝ)

end Specs.FourierAN06.Paraproducts
