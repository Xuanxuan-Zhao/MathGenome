import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SemiPairing
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
open MeasureTheory Filter
open scoped Topology
open Specs.AN06.Fourier (L2)
namespace JointExpansions.AN19.PacketResolution

variable {d : ℕ}

def packet (h : SemiParam) (w : Phase d) (y : E d) : ℂ :=
  ((Real.pi * h.val) ^ (-(d : ℝ) / 4) : ℝ) *
    Complex.exp ((-‖y - w.1‖ ^ 2 / (2 * h.val) : ℝ) +
      Complex.I * ((dot w.2 (y - (2 : ℝ)⁻¹ • w.1) / h.val : ℝ) : ℂ))

def packetMeasure (d : ℕ) (h : SemiParam) : Measure (Phase d) :=
  ENNReal.ofReal (((2 * Real.pi * h.val) ^ d)⁻¹) • volume.prod volume

def coefficient (h : SemiParam) (f : E d → ℂ) (w : Phase d) : ℂ :=
  l2Pairing f (packet h w)

def synthesis (h : SemiParam) (f : E d → ℂ) (R : ℝ) (y : E d) : ℂ :=
  ∫ w in Metric.closedBall (0 : Phase d) R, coefficient h f w * packet h w y
    ∂packetMeasure d h

def Expected.isometry : Prop := ∀ (d : ℕ) (h : SemiParam),
  ∃ V : L2 d →ₗᵢ[ℂ] Lp ℂ 2 (packetMeasure d h),
    (∀ f, ⇑(V f) =ᵐ[packetMeasure d h] coefficient h f) ∧
    (ContinuousLinearMap.adjoint V.toContinuousLinearMap).comp V.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (L2 d)

def Expected.reconstruction : Prop := ∀ (d : ℕ) (h : SemiParam) (f : SchwartzMap (E d) ℂ),
  ∃ S : ℝ → SchwartzMap (E d) ℂ, (∀ R, ⇑(S R) = synthesis h f R) ∧
    Tendsto S atTop (𝓝 f)

end JointExpansions.AN19.PacketResolution
