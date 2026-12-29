import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTInterpolation
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTDensityVersions
import Mathlib.Analysis.Convex.Function

open MeasureTheory Set
open scoped ENNReal Classical
noncomputable section
namespace A056.OT

def internalEnergy {d : ℕ} (U : ℝ → ℝ) (μ : Pp (E d) 2 (by norm_num)) : EReal :=
  let m : Measure (E d) := μ.law
  if m ≪ volume then
    integral volume (fun x => (U ((m.rnDeriv volume x).toReal) : EReal))
  else ⊤

namespace Spec

def internalEnergyType := ∀ {d : ℕ}, (ℝ → ℝ) → Pp (E d) 2 (by norm_num) → EReal

def energyDensity : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {U : ℝ → ℝ}, ContinuousOn U (Ici 0) →
    ∀ {C q : ℝ}, (d : ℝ) / (d + 2) < q → q < 1 →
    (∀ r : ℝ, 0 ≤ r → max (-U r) 0 ≤ C * (r + r ^ q)) →
    ∀ (μ : Pp (E d) 2 (by norm_num)) {w : E d → ℝ≥0∞},
    AEMeasurable w volume → volume.withDensity w = μ.law →
    Integrable (fun x => max (-U (w x).toReal) 0) ∧
    internalEnergy U μ ≠ ⊥ ∧
    internalEnergy U μ = integral volume (fun x => (U (w x).toReal : EReal))

def mccann : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {U : ℝ → ℝ}, ContinuousOn U (Ici 0) →
    ConvexOn ℝ (Ici 0) U → U 0 = 0 →
    let Ψ := fun s : ℝ => s ^ d * U ((s ^ d)⁻¹)
    ConvexOn ℝ (Ioi 0) Ψ → AntitoneOn Ψ (Ioi 0) →
    ∀ {C q : ℝ}, (d : ℝ) / (d + 2) < q → q < 1 →
    (∀ r : ℝ, 0 ≤ r → max (-U r) 0 ≤ C * (r + r ^ q)) →
    ∀ (μ ν : Pp (E d) 2 (by norm_num)) (γ : unitInterval → Pp (E d) 2 (by norm_num)),
    (μ.law : Measure (E d)) ≪ volume → (ν.law : Measure (E d)) ≪ volume →
    IsWpGeodesicFrom μ ν γ → KConvexAlong 0 (internalEnergy U) μ ν γ

end Spec
end A056.OT
