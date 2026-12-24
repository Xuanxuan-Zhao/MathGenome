import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MSingularSet

noncomputable section

open Filter Set
open scoped Topology

namespace Specs.YeChenExp.MRepresentatives

open Exp Limits Scales MRescale MSingularSet

def tendsto_cutoffTime_atTop_type : Prop :=
  ∀ (c : ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ) (δ : ℝ),
    c ≠ 0 → Recurs c → IsScale U r → 0 < δ →
    Tendsto (cutoffTime c r δ) (freeFilter U) atTop

def isClosed_singularSet_type : Prop :=
  ∀ (c : ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ) (t : ℕ → ℕ),
    IsClosed (singularSet c U r t)

/-- Representatives use positive times through the lag on an ultrafilter-large set.
The lag may be zero, and the representative has arbitrary values off that set. -/
def mem_singularSet_iff_exists_orbit_tendsto_type : Prop :=
  ∀ (c : ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ) (t : ℕ → ℕ) (z : ℂ),
    z ∈ singularSet c U r t ↔
      ∃ j : ℕ → ℕ, (∀ᶠ n in freeFilter U, 1 ≤ j n ∧ j n ≤ t n) ∧
        Tendsto (rescaledOrbit c r j) (freeFilter U) (𝓝 z)

def singularSet_disjoint_ball_type : Prop :=
  ∀ (c : ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ) (t : ℕ → ℕ) (δ : ℝ),
    Recurs c → IsScale U r → 0 < δ →
    (∀ᶠ n in freeFilter U, t n ≤ cutoffTime c r δ n) →
    Disjoint (singularSet c U r t) (Metric.ball (0 : ℂ) δ)

def eventually_orbit_avoids_compact_type : Prop :=
  ∀ (c : ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ) (t : ℕ → ℕ) (K : Set ℂ),
    IsCompact K → Disjoint K (singularSet c U r t) →
    ∀ᶠ n in freeFilter U, ∀ j : ℕ, 1 ≤ j → j ≤ t n →
      rescaledOrbit c r (fun _ => j) n ∉ K

end Specs.YeChenExp.MRepresentatives
