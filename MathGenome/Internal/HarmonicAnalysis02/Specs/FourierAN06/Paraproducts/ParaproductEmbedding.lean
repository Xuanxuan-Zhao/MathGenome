import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Paraproducts.ParaproductData
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Testing.CubeBMO
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! # The Carleson measure estimate and the bounded paraproduct -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace Specs.FourierAN06.Paraproducts

open Specs.AN06.Geometry (CubeValue cubeSetValue)
open Specs.FourierAN06.Testing (Test cubeBMOENormValue)
open _root_.FourierAN06.Testing.Reproducing (L2 scaleMeasure)

variable {d : ℕ}

/-- A smooth compactly supported test as an (L^2) class. -/
def testAsL2 (f : Test d) : L2 d :=
  (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).toLp f

/-- Positive scales have a uniform pointwise bound by the cube BMO seminorm. -/
def BMOConvolutionBound : Prop :=
  ∀ {d : ℕ} (K : Kernels d), ∃ C : ℝ, 0 < C ∧
    ∀ (b : Symbol d), cubeBMOENormValue b.val < ∞ →
      ∀ (t : ℝ), 0 < t → ∀ x, ‖Q K t b.val x‖ ≤ C * (cubeBMOENormValue b.val).toReal

/-- Carleson control on the box over every axis-parallel cube. -/
def ParaproductCarlesonBound : Prop :=
  ∀ {d : ℕ} (K : Kernels d), ∃ C : ℝ, 0 < C ∧
    ∀ (b : Symbol d), cubeBMOENormValue b.val < ∞ → ∀ I : CubeValue d,
      paraproductMeasure K b (cubeSetValue I ×ˢ Ioc 0 (I.2 : ℝ)) ≤
        ENNReal.ofReal C * cubeBMOENormValue b.val ^ 2 * volume (cubeSetValue I)

/-- The (L^2) embedding for the averaging convolution and the symbol measure. -/
def ParaproductEmbeddingBound : Prop :=
  ∀ {d : ℕ} (K : Kernels d), ∃ C : ℝ, 0 < C ∧
    ∀ (b : Symbol d), cubeBMOENormValue b.val < ∞ → ∀ f : L2 d,
      (∫⁻ z, ‖P K z.2 f z.1‖ₑ ^ (2 : ℕ) ∂paraproductMeasure K b) ≤
        ENNReal.ofReal C * cubeBMOENormValue b.val ^ 2 * ENNReal.ofReal (‖f‖ ^ 2)

/-- Absolute convergence of the defining integral for two (L^2) inputs. -/
def ParaproductIntegrable : Prop :=
  ∀ {d : ℕ} (K : Kernels d) (b : Symbol d), cubeBMOENormValue b.val < ∞ →
    ∀ f g : L2 d,
      Integrable (fun z => pairingIntegrand K b f g z.1 z.2)
        ((volume : Measure _).prod scaleMeasure)

/-- A bounded linear operator representing the integral on all of (L^2) and the
original pairing on tests. The inner product is conjugate linear in its first slot. -/
def ParaproductOperatorBound : Prop :=
  ∀ {d : ℕ} (K : Kernels d), ∃ C : ℝ, 0 < C ∧
    ∀ (b : Symbol d), cubeBMOENormValue b.val < ∞ →
      ∃ T : L2 d →L[ℂ] L2 d,
        ‖T‖ ≤ C * (cubeBMOENormValue b.val).toReal ∧
        (∀ f g : L2 d, ⟪g, T f⟫_ℂ =
          ∫ t, (∫ x, pairingIntegrand K b f g x t ∂volume) ∂scaleMeasure) ∧
        (∀ f g : Test d, ⟪testAsL2 g, T (testAsL2 f)⟫_ℂ = pairing K b f g)

end Specs.FourierAN06.Paraproducts
