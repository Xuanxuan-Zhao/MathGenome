import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Dyn
import Mathlib.Topology.PartialHomeomorph.Defs

namespace YeChenII.HiNoTrapSpec

open Set
open DiskSpec (S sphericalDist sphericalDisk)
open RatdefsSpec (Rat ratIterate)
open DynSpec (juliaSet)

/-- A proper closed spherical ball centered at a Julia point cannot map into
the corresponding open ball under a positive iterate. -/
def noTrap_sphericalBall_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d →
    ∀ {m : ℕ}, 0 < m → ∀ {x : S}, x ∈ juliaSet f →
      ∀ {r : ℝ}, 0 < r → {y : S | sphericalDist x y ≤ r} ≠ univ →
        ¬ MapsTo (ratIterate f m) {y : S | sphericalDist x y ≤ r} (sphericalDisk x r)

/-- A chart disk centered at a Julia point cannot have a compactly contained
image under a positive iterate. Images of coordinate sets are taken under the
inverse chart on its target. -/
def noTrap_chartDisk_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d →
    ∀ {m : ℕ}, 0 < m → ∀ {x : S}, x ∈ juliaSet f →
      ∀ (e : OpenPartialHomeomorph S ℂ), x ∈ e.source →
        ∀ {r : ℝ}, 0 < r → Metric.ball (e x) r ⊆ e.target →
          ¬ ∃ K : Set ℂ, IsCompact K ∧ K ⊆ Metric.ball (e x) r ∧
            MapsTo (ratIterate f m) (e.symm '' Metric.ball (e x) r) (e.symm '' K)

/-- Strict trapping of a closed disk in chart coordinates is also impossible. -/
def noTrap_closedChartDisk_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d →
    ∀ {m : ℕ}, 0 < m → ∀ {x : S}, x ∈ juliaSet f →
      ∀ (e : OpenPartialHomeomorph S ℂ), x ∈ e.source →
        ∀ {r : ℝ}, 0 < r → Metric.closedBall (e x) r ⊆ e.target →
          ¬ MapsTo (ratIterate f m) (e.symm '' Metric.closedBall (e x) r)
            (e.symm '' Metric.ball (e x) r)

end YeChenII.HiNoTrapSpec
