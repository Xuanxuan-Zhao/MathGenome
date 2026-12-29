import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.DiskSobolevData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.SmoothConvolution
import MathGenome.Internal.LinearPDE.P201Specs.Common.SpatialInterfaces

noncomputable section
open MeasureTheory Metric
open scoped ContDiff
namespace A056.HarmonicKernelSpec
open Disk

def sphereMean : Prop :=
  ∀ {m q : ℕ} (D : Disk m) (u : E m → E q), D.IsHarmonic u →
    ∀ a r, 0 < r → closedBall a r ⊆ D.domain → ∀ j : Fin q,
      u a j = P201Specs.sphereAverage (fun y => u y j) a r

def radialMean : Prop :=
  ∀ {m q : ℕ} (D : Disk m) (u : E m → E q), D.IsHarmonic u →
    ∀ a r, 0 < r → closedBall a r ⊆ D.domain →
    ∀ K : E m → ℝ, ContDiff ℝ ∞ K → (∀ z w, ‖z‖ = ‖w‖ → K z = K w) →
    (∀ z, 0 ≤ K z) → tsupport K ⊆ closedBall 0 r → (∫ z, K z) = 1 →
    u a = Smoothing.byFunction D.domain u (fun y => K (a - y))

def weakRepresentative : Prop :=
  ∀ {m q : ℕ} (D : Disk m) (w : D.Pair q), w ∈ D.W12 q →
    (∀ (j : Fin q) (φ : E m → ℝ), D.IsTest φ →
      ∑ i : Fin m, (∫ x, w.snd x i j * partialD φ i x ∂D.measure) = 0) →
    ∃ u : E m → E q, D.IsHarmonic u ∧ w.fst =ᵐ[D.measure] u ∧
      w.snd =ᵐ[D.measure] jacobian u

def interiorBounds : Prop :=
  ∀ (m q : ℕ) (b : ℝ), 0 < b → ∃ C : ℝ, 0 < C ∧
    ∀ (D : Disk m), D.radius = b → ∀ u : E m → E q, D.IsHarmonic u →
    ∀ x ∈ ball D.center (b / 2),
    (MemLp u 2 D.measure → ‖u x‖ ≤ C * Real.sqrt (∫ y, ‖u y‖ ^ 2 ∂D.measure)) ∧
    (MemLp (jacobian u) 2 D.measure →
      ‖jacobian u x‖ + ‖(WithLp.toLp 2 (fun i : Fin m => jacobian (partialD u i) x) :
        PiLp 2 (fun _ : Fin m => Jacobian m q))‖ ≤
      C * Real.sqrt (∫ y, ‖jacobian u y‖ ^ 2 ∂D.measure))

end A056.HarmonicKernelSpec
