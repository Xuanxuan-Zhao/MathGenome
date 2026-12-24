import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Cycles
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Germs

noncomputable section

namespace YeChenII.LocalAttractSpec

open Set Filter
open scoped Topology
open DiskSpec (S sphericalDist sphericalDisk)
open RatdefsSpec (Rat ratIterate)
open DynSpec (HasExactPeriod forwardOrbit fatouSet IsPreperiodic)
open CyclesSpec (Cycle returnMultiplier returnMultiplierIn cycleMultiplier
  IsAttractingCycle IsParabolicCycle cycleBasin)

def multiplier_chart_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (a : S) (p : ℕ) (e : OpenPartialHomeomorph S ℂ),
    ratIterate f p a = a → GermSpec.ConformalChartAt (M := .sphere) e a →
    returnMultiplierIn e.toPartialEquiv f a p = returnMultiplier f a p

def multiplier_power_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (a : S) (p k : ℕ), ratIterate f p a = a →
    returnMultiplier f a (p * k) = returnMultiplier f a p ^ k

def multiplier_cycle_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} (C : Cycle f) {a : S} {p : ℕ},
    a ∈ C.val → HasExactPeriod f a p → returnMultiplier f a p = cycleMultiplier C

/-- The small closed return disk is trapped in the corresponding open disk.
Convergence of the returns is uniform even on the closed disk. -/
def attracting_return_disk_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (a : S) (p : ℕ),
    ratIterate f p a = a → ‖returnMultiplier f a p‖ < 1 →
    ∃ R > (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) R,
      MapsTo (ratIterate f p) {x | sphericalDist x a ≤ r} (sphericalDisk a r) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ x, sphericalDist x a ≤ r →
        sphericalDist (ratIterate f (p * n) x) a < ε

/-- Every basin point has a neighborhood with a single phase for the return
powers, and the other residue classes converge to the corresponding cycle points. -/
def attracting_basin_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} (C : Cycle f), IsAttractingCycle C →
    C.val ⊆ cycleBasin C ∧ IsOpen (cycleBasin C) ∧ cycleBasin C ⊆ fatouSet f ∧
    ∀ (x : S), x ∈ cycleBasin C → ∀ (a : S) (p : ℕ), a ∈ C.val →
      HasExactPeriod f a p →
      ∃ (U : Set S) (b : S), IsOpen U ∧ x ∈ U ∧ U ⊆ cycleBasin C ∧ b ∈ C.val ∧
        ∀ j < p, LimitSpec.TendstoLocallyUniformlyOn atTop sphericalDist (fun _ => U)
          (fun n => ratIterate f (p * n + j)) U (fun _ => ratIterate f j b)

def parabolic_tangent_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} (C : Cycle f), 2 ≤ d → IsParabolicCycle C →
    ∀ {a : S} {p : ℕ}, a ∈ C.val → HasExactPeriod f a p →
      ∃ k : ℕ, 0 < k ∧ ratIterate f (p * k) a = a ∧
        returnMultiplier f a (p * k) = 1 ∧ ¬ ratIterate f (p * k) =ᶠ[𝓝 a] id

def preperiodic_countable_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d → {x | IsPreperiodic f x}.Countable

def critical_grand_orbit_countable_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d →
    {x | ∃ (c : S), c ∈ DegreeDefsSpec.criticalSet univ f.val ∧
      ∃ m n : ℕ, ratIterate f m x = ratIterate f n c}.Countable

end YeChenII.LocalAttractSpec
