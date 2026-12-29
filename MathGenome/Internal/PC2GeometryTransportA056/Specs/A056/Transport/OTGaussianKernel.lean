import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTOUData

open MeasureTheory ProbabilityTheory
noncomputable section
namespace A056.OT.GaussianKernelSpec

def density : Prop :=
  ∀ {n : ℕ} (m : E n) (q : ℝ), 0 < q →
    (stdGaussian (E n)).map (fun g => m + Real.sqrt q • g) =
      volume.withDensity (fun x : E n =>
        ENNReal.ofReal ((2 * Real.pi * q) ^ (-(n : ℝ) / 2) *
          Real.exp (-‖x - m‖ ^ 2 / (2 * q))))

def secondMoment : Prop :=
  ∀ {n : ℕ} (m : E n) (q : ℝ),
    Integrable (fun x : E n => ‖x‖ ^ 2)
      ((stdGaussian (E n)).map (fun g => m + Real.sqrt q • g))

def byParts : Prop :=
  ∀ {n : ℕ} (i : Fin n) (ψ : E n → ℝ), ContDiff ℝ 1 ψ → HasCompactSupport ψ →
    (∫ x, x i * ψ x ∂stdGaussian (E n)) =
      ∫ x, fderiv ℝ ψ x (EuclideanSpace.single i 1) ∂stdGaussian (E n)

end A056.OT.GaussianKernelSpec
