import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Disk

noncomputable section
open Set Filter
open scoped Topology

namespace YeChenII.KoebeSpec

open DiskSpec

def NormalizedUnivalent_type := (ℂ → ℂ) → Prop

def NormalizedUnivalent : NormalizedUnivalent_type :=
  fun f => UnivalentOn unitDisk f ∧ f 0 = 0 ∧ deriv f 0 = 1

def koebePreSchwarzian_type : Prop :=
  ∀ f : ℂ → ℂ, NormalizedUnivalent f → ∀ z ∈ unitDisk,
    ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (iteratedDeriv 2 f z / (2 * deriv f z))
        - star z‖ ≤ 2

def koebeDerivative_type : Prop :=
  ∀ f : ℂ → ℂ, NormalizedUnivalent f → ∀ z ∈ unitDisk,
    (1 - ‖z‖) / (1 + ‖z‖) ^ 3 ≤ ‖deriv f z‖ ∧
    ‖deriv f z‖ ≤ (1 + ‖z‖) / (1 - ‖z‖) ^ 3

def koebeGrowth_type : Prop :=
  ∀ f : ℂ → ℂ, NormalizedUnivalent f → ∀ z ∈ unitDisk,
    ‖z‖ / (1 + ‖z‖) ^ 2 ≤ ‖f z‖ ∧ ‖f z‖ ≤ ‖z‖ / (1 - ‖z‖) ^ 2

/-- Sequential compactness for locally uniform convergence on the unit disk. -/
def koebeCompactness_type : Prop :=
  ∀ F : ℕ → ℂ → ℂ, (∀ n, NormalizedUnivalent (F n)) →
    ∃ (s : ℕ → ℕ) (f : ℂ → ℂ), StrictMono s ∧ NormalizedUnivalent f ∧
      TendstoLocallyUniformlyOn (F ∘ s) f atTop unitDisk

/-- Two-point distortion on any fixed concentric compact subdisk. -/
def koebeTwoPoint_type : Prop :=
  ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (F : ℂ → ℂ) (a : ℂ) (R : ℝ), 0 < R → UnivalentOn (disk a R) F →
      ∀ z ∈ Metric.closedBall a (ρ * R), ∀ w ∈ Metric.closedBall a (ρ * R),
        ‖deriv F w‖ / C ≤ ‖deriv F z‖ ∧
        ‖deriv F z‖ ≤ C * ‖deriv F w‖ ∧
        ‖deriv F w‖ * ‖z - w‖ / C ≤ ‖F z - F w‖ ∧
        ‖F z - F w‖ ≤ C * ‖deriv F w‖ * ‖z - w‖

/-- Complex derivative and secant ratios on the half subdisk, both based at w. -/
def koebeHalfDiskQuotients_type : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (F : ℂ → ℂ) (a : ℂ) (R : ℝ), 0 < R → UnivalentOn (disk a R) F →
      ∀ z ∈ Metric.closedBall a (R / 2), ∀ w ∈ Metric.closedBall a (R / 2),
        ‖deriv F z / deriv F w - 1‖ ≤ C * (‖z - w‖ / R) ∧
        (z ≠ w →
          ‖((F z - F w) / (z - w)) / deriv F w - 1‖ ≤ C * (‖z - w‖ / R))

end YeChenII.KoebeSpec
