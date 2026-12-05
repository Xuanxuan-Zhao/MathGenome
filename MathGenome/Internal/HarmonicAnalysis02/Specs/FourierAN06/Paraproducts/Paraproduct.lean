import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Paraproducts.ParaproductKernel
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Testing.ConstantTests

/-! # BMO paraproducts (AN06-C06-06) -/

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Specs.FourierAN06.Paraproducts

open Specs.FourierAN06.Testing (Euclidean StandardKernelForm Test WeakBoundedness
  cubeBMOENormValue Cutoff meanZeroTests HasConstantTestLimit)
open _root_.FourierAN06.Testing.Reproducing (L2 scaleMeasure)

/-- The bounded operator, standard form, and both constant tests of the same
continuous BMO paraproduct. The bound is uniform in the symbol. -/
def BMOParaproduct : Prop :=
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
        WeakBoundedness S.toTestForm ∧
        (∀ (χ : Cutoff d) (g : meanZeroTests d),
          HasConstantTestLimit S.toTestForm χ g (∫ x, b.val x * star (g.val x) ∂volume) ∧
          HasConstantTestLimit S.toTestForm.adjoint χ g 0)

/-- Adding a constant to the symbol leaves its mean-zero convolution unchanged
at every scale in the paraproduct integral. -/
def ParaproductSymbolConstantInvariant : Prop :=
  ∀ {d : ℕ} (K : Kernels d) (b : Symbol d) (c : ℂ) (t : ℝ), 0 < t →
    ∀ x : Euclidean d, Q K t (fun y => b.val y + c) x = Q K t b.val x

end Specs.FourierAN06.Paraproducts
