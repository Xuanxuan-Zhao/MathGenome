import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Paraproducts.ParaproductEmbedding

/-! # The standard kernel and weak boundedness of a BMO paraproduct -/

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Specs.FourierAN06.Paraproducts

open Specs.FourierAN06.Testing (Euclidean StandardKernelForm Test WeakBoundedness
  cubeBMOENormValue)
open _root_.FourierAN06.Testing.Reproducing (L2 scale scaleMeasure)

variable {d : ℕ}

/-- The spatial kernel at a fixed scale. -/
def paraproductScaleKernel (K : Kernels d) (b : Symbol d) (t : ℝ)
    (x y : Euclidean d) : ℂ :=
  ∫ z, scale K.ψ t (x - z) * Q K t b.val z * scale K.φ t (z - y) ∂volume

/-- The scale integral giving the paraproduct kernel off the diagonal. -/
def paraproductKernelValue (K : Kernels d) (b : Symbol d) (x y : Euclidean d) : ℂ :=
  ∫ t, paraproductScaleKernel K b t x y ∂scaleMeasure

/-- The same paraproduct on (L^2) and on tests has a standard kernel of exponent
one and satisfies weak boundedness. The constants in the norm and kernel bounds
are uniform in the symbol, for fixed bumps and dimension. -/
def ParaproductStandardKernel : Prop :=
  ∀ {d : ℕ} (K : Kernels d), ∃ C : ℝ, 0 < C ∧
    ∀ (b : Symbol d), cubeBMOENormValue b.val < ∞ →
      ∃ (T : L2 d →L[ℂ] L2 d) (S : StandardKernelForm d),
        ‖T‖ ≤ C * (cubeBMOENormValue b.val).toReal ∧
        (∀ f g : L2 d, ⟪g, T f⟫_ℂ =
          ∫ t, (∫ x, pairingIntegrand K b f g x t ∂volume) ∂scaleMeasure) ∧
        (∀ f g : Test d,
          S f g = ⟪testAsL2 g, T (testAsL2 f)⟫_ℂ ∧ S f g = pairing K b f g) ∧
        S.α = 1 ∧
        (S.kernelConstant : ℝ) ≤ C * (cubeBMOENormValue b.val).toReal ∧
        (∀ x y, x ≠ y → S.kernel x y = paraproductKernelValue K b x y) ∧
        WeakBoundedness S.toTestForm

end Specs.FourierAN06.Paraproducts
