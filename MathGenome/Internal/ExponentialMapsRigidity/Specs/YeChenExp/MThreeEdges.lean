import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MThreeData
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Geometry

open Filter Set
open scoped Asymptotics Topology

namespace Specs.YeChenExp.MThreeEdges

open Exp MThreeData Geometry

def threeMarked_logGap_type : Prop :=
  ∀ {c : Parameter} {l : Filter ℕ} {s : ℕ → ThreeMarkedOrbitData},
    Admissible c l s → Tendsto (fun k => J (s k)) l atTop

def threeMarked_cover_type : Prop :=
  ∀ (c : Parameter) (s : ThreeMarkedOrbitData), (punctures c s).Finite ∧
    PlaneHolomorphicCover (Y c s) (X c s) (f (c : ℂ))

def threeMarked_freeRegions_type : Prop :=
  ∀ {c : Parameter} {l : Filter ℕ} {s : ℕ → ThreeMarkedOrbitData},
    Admissible c l s →
    ∀ᶠ k in l,
      {z : ℂ | |z.re - h c (s k)| < J (s k)} ⊆ X c (s k) ∧
      {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < ‖(s k).z 2‖} ⊆ X c (s k)

def threeMarked_region_type : Prop :=
  ∀ {c : Parameter} {l : Filter ℕ} {s : ℕ → ThreeMarkedOrbitData} {A : ℕ → ℝ},
    Admissible c l s → Tendsto A l atTop → A =o[l] (fun k => J (s k)) →
    ∀ᶠ k in l,
      (∀ z ∈ Y c (s k), d (s k) ≤ ‖z‖ → h c (s k) - 2 * A k ≤ z.re →
        z ∈ X c (s k)) ∧
      (∀ z, z ∉ X c (s k) → z ∉ Y c (s k) →
        ‖z‖ ≠ d (s k) ∧ z.re ≠ h c (s k) - 2 * A k)

def threeMarked_circleBounds_type : Prop :=
  ∀ {c : Parameter} {l : Filter ℕ} {s : ℕ → ThreeMarkedOrbitData},
    Admissible c l s →
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ k in l, ∀ z ∈ Y c (s k), ‖z‖ = d (s k) →
      hyperbolicDensity (X c (s k)) z ≤ 1 / (d (s k) * Real.log (‖(s k).z 2‖ / d (s k))) ∧
      m / d (s k) ≤ hyperbolicDensity (Y c (s k)) z

def threeMarked_lineBounds_type : Prop :=
  ∃ m M : ℝ, 0 < m ∧ 0 < M ∧
    ∀ {c : Parameter} {l : Filter ℕ} {s : ℕ → ThreeMarkedOrbitData} {A : ℕ → ℝ},
      Admissible c l s → Tendsto A l atTop → A =o[l] (fun k => J (s k)) →
      ∀ᶠ k in l, ∀ z ∈ Y c (s k), z.re = h c (s k) - 2 * A k →
        hyperbolicDensity (X c (s k)) z ≤ M / J (s k) ∧
        m / (1 + 2 * A k) ≤ hyperbolicDensity (Y c (s k)) z

end Specs.YeChenExp.MThreeEdges
