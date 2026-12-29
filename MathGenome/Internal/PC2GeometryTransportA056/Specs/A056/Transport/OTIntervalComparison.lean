import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTDistortion
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
open Set
namespace Specs.A056.Transport.Distortion

def interior_separation : Prop :=
  ∀ {κ a b x y : ℝ}, (0 < κ → b - a ≤ Real.pi / Real.sqrt κ) →
    x ∈ Ioo a b → y ∈ Ioo a b → 0 < κ → |x - y| < Real.pi / Real.sqrt κ

def s_add : Prop :=
  ∀ (κ x y : ℝ), s κ (x + y) =
    s κ x * deriv (s κ) y + deriv (s κ) x * s κ y

def green_nonneg : Prop :=
  ∀ {κ r z u : ℝ}, 0 < r → (0 < κ → r < Real.pi / Real.sqrt κ) →
    z ∈ Icc 0 r → u ∈ Icc 0 r →
    0 ≤ s κ (min z u) * s κ (r - max z u) / s κ r

def green_jump : Prop :=
  ∀ {κ r u : ℝ}, 0 < r → (0 < κ → r < Real.pi / Real.sqrt κ) →
    u ∈ Ioo 0 r →
    let G := fun z => s κ (min z u) * s κ (r - max z u) / s κ r
    ∃ l d : ℝ, HasDerivWithinAt G l (Iic u) u ∧ HasDerivWithinAt G d (Ici u) u ∧
      d - l = -1

def interval_comparison : Prop :=
  ∀ {κ a b : ℝ} {h : ℝ → ℝ}, (0 < κ → b - a ≤ Real.pi / Real.sqrt κ) →
    ContDiffOn ℝ 2 h (Ioo a b) →
    (∀ z ∈ Ioo a b, deriv (deriv h) z + κ * h z ≤ 0) →
    ∀ {x y t : ℝ}, x ∈ Ioo a b → y ∈ Ioo a b → t ∈ Icc 0 1 →
    sigma κ (1-t) |x-y| * h x + sigma κ t |x-y| * h y ≤ h ((1-t)*x+t*y)

end Specs.A056.Transport.Distortion
