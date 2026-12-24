import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Disk
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Limitdefs
import Mathlib.Topology.UniformSpace.CompactConvergence

open Filter Set Metric
open scoped Topology

namespace YeChenII.RtCapSpec

abbrev D (r : ℝ) := DiskSpec.disk 0 r
abbrev DiskMap (r : ℝ) := C(D r, ℂ)

/-- A total representative of a map whose domain is the open disk. -/
noncomputable def value {r : ℝ} (f : DiskMap r) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ D r then f ⟨z, hz⟩ else 0

abbrev Triple := DiskMap 200 × DiskMap 6 × DiskMap 3

def family (τ : ℝ) : Set Triple := {p |
  let M := value p.1
  let U := value p.2.1
  let B := value p.2.2
  DiskSpec.UnivalentOn (D 200) M ∧
  (∀ z ∈ closedBall (0 : ℂ) 100, ‖M z - z‖ ≤ τ) ∧
  (∃ z ∈ closedBall (0 : ℂ) 100, ‖M z - z‖ = τ) ∧
  DiskSpec.HolomorphicOn (D 6) U ∧ U 0 = 0 ∧
  (∀ z ∈ D 6, ‖deriv U z - 1‖ ≤ 1 / 4) ∧
  DiskSpec.HolomorphicOn (D 3) B ∧
  (∀ z ∈ D 3, ‖B z‖ ≤ 2 * τ) ∧
  (∀ z ∈ D 3, M (U z) = U (z + B z))}

def familyCompact_type : Prop :=
  ∀ τ : ℝ, 0 < τ → τ < 1 / 100 → IsCompact (family τ)

def linePoint (upper : Bool) (x t : ℝ) : ℂ :=
  (x : ℂ) + (if upper then (t : ℂ) else (-t : ℂ)) * Complex.I

abbrev CapHeight := Icc (1 : ℝ) 2
abbrev CapAbscissa := Icc (0 : ℝ) 1

noncomputable def capMinimum (upper : Bool) (B : DiskMap 3) (t : CapHeight) : ℝ :=
  ⨅ x : CapAbscissa, ‖value B (linePoint upper x t)‖

noncomputable def capFunctional (upper : Bool) (B : DiskMap 3) : ℝ :=
  ⨆ t : CapHeight, capMinimum upper B t

def capFunctionalContinuous_type : Prop :=
  ∀ upper : Bool, Continuous (capFunctional upper)

def capFunctionalBound_type : Prop :=
  ∀ (upper : Bool) (B : DiskMap 3) (m : ℝ),
    m ≤ capFunctional upper B ↔
      ∃ t ∈ Icc (1 : ℝ) 2, ∀ x ∈ Icc (0 : ℝ) 1, m ≤ ‖value B (linePoint upper x t)‖

/-- The height witness gives a lower bound on the maximum of the horizontal
minima, for each of the two signs. -/
def IsCapBound (τ m : ℝ) : Prop :=
  0 < m ∧ (family τ = ∅ → m = 1) ∧
  ∀ p ∈ family τ, ∀ upper : Bool, ∃ t ∈ Icc (1 : ℝ) 2,
    ∀ x ∈ Icc (0 : ℝ) 1, m ≤ ‖value p.2.2 (linePoint upper x t)‖

def capBounds_type : Prop :=
  ∃ m : ℝ → ℝ, ∀ τ : ℝ, 0 < τ → τ < 1 / 100 → IsCapBound τ (m τ)

noncomputable def diskError (M : ℂ → ℂ) (R : ℝ) : ℝ :=
  sSup ((fun z => ‖M z - z‖) '' closedBall (0 : ℂ) R)

/-- An escaping natural-valued index is available in the ordinary limit and,
by outer projection, in the joint filter of two free ultrafilters. -/
def SlowParameterOn {ι : Type} (l : Filter ι) : Prop :=
  ∀ (θ : ι → ℝ) (M₀ : ι → ℂ → ℂ) (domains : ι → Set ℂ),
    (∀ᶠ i in l, 0 < θ i) → Tendsto θ l (𝓝 0) →
    (∀ i, DiskSpec.HolomorphicOn (domains i) (M₀ i)) →
    LimitSpec.TendstoLocallyUniformlyOn l dist domains M₀ univ id →
    ∀ m : ℝ → ℝ, (∀ τ : ℝ, 0 < τ → τ < 1 / 100 → IsCapBound τ (m τ)) →
    ∃ τ : ι → ℝ, (∀ i, 0 < τ i ∧ τ i < 1 / 100) ∧ Tendsto τ l (𝓝 0) ∧
      LimitSpec.ScaleIsLittleO l θ (m ∘ τ) ∧
      ∀ R > 0, LimitSpec.ScaleIsLittleO l (fun i => diskError (M₀ i) R) τ

def slowParameter_type : Prop :=
  ∀ {ι : Type} (l : Filter ι) (index : ι → ℕ), Tendsto index l atTop → SlowParameterOn l

def slowParameterLimits_type : Prop :=
  SlowParameterOn LimitSpec.ordinaryFilter ∧
    ∀ outer inner : LimitSpec.FreeUltrafilter,
      SlowParameterOn (LimitSpec.jointFilter (LimitSpec.freeFilter outer) (LimitSpec.freeFilter inner))

end YeChenII.RtCapSpec
