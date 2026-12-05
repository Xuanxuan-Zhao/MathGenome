import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Testing.ConstantTests
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Testing.ReproducingKernels

/-! # The cancellative kernel estimate (AN06-C05-09) -/

namespace Specs.FourierAN06.Testing

open FourierAN06.Testing.Reproducing
open scoped NNReal

noncomputable section

/-- The translated, integral-scale dilate of a compactly supported smooth kernel. -/
def centeredDilate {d : ℕ} (ψ : Kernel d) (hψ : HasCompactSupport ψ)
    (s : ℝ) (x : Euclidean d) : Test d :=
  if hs : s = 0 then 0 else
    let e := (Homeomorph.subRight x).trans
      (Homeomorph.smulOfNeZero (α := Euclidean d) s⁻¹ (inv_ne_zero hs))
    { toFun := fun u => (s ^ d)⁻¹ • ψ (s⁻¹ • (u - x))
      contDiff' := ((ψ.smooth ⊤).comp ((contDiff_id.sub contDiff_const).const_smul s⁻¹)).const_smul _
      hasCompactSupport' := by
        change HasCompactSupport (((s ^ d)⁻¹ : ℝ) • ((ψ : Euclidean d → ℂ) ∘ e))
        exact (hψ.comp_isClosedEmbedding e.isClosedEmbedding).smul_left (f := fun _ => ((s ^ d)⁻¹ : ℝ))
      tsupport_subset' := Set.subset_univ _ }

def centeredDilateType := ∀ {d : ℕ} (ψ : Kernel d), HasCompactSupport ψ →
    ℝ → Euclidean d → Test d

theorem normalizedKernel_hasCompactSupport {d : ℕ} {ψ : Kernel d} (hψ : IsNormalizedKernel ψ) :
    HasCompactSupport ψ :=
  (isCompact_closedBall (0 : Euclidean d) 1).of_isClosed_subset isClosed_closure hψ.support

/-- Two constant-test cancellations and weak boundedness imply the scale and distance estimate. -/
def cancellativeKernelEstimateType : Prop :=
  ∀ {d : ℕ} (T : StandardKernelForm d), WeakBoundedness T.toTestForm →
    (∀ g : meanZeroTests d, constantTestAction T.toTestForm g = 0) →
    (∀ g : meanZeroTests d, adjointConstantTestAction T.toTestForm g = 0) →
    ∀ (ψ : Kernel d) (hψ : IsNormalizedKernel ψ) (η : ℝ), 0 < η → η < T.α → η < 1 →
      ∃ C : ℝ≥0, ∀ (s t : ℝ), 0 < s → 0 < t → ∀ (x y : Euclidean d),
        let A := max s t
        let a := min s t
        ‖T (centeredDilate ψ (normalizedKernel_hasCompactSupport hψ) t y) (centeredDilate ψ (normalizedKernel_hasCompactSupport hψ) s x)‖ ≤
          (C : ℝ) * (a / A) ^ η * (A ^ T.α / (A + ‖x - y‖) ^ ((d : ℝ) + T.α))

end

end Specs.FourierAN06.Testing
