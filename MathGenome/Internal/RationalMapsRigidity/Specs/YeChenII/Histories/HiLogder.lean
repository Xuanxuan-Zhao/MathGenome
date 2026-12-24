import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Ram
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Mobius
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section

namespace YeChenII.HiLogderSpec

open DiskSpec RatdefsSpec DegreeDefsSpec
open D12Complex (finiteCoordinate)
open D12Complex.Mobius

/-- The plane representative of a strict physical prefix in the critical-point
coordinate, divided by its positive physical unit. -/
abbrev scaledCriticalPrefix_type :=
  {d : ℕ} → Rat d → (ℂ → S) → ℕ → (S → S) → ℝ → ℂ → ℂ

def scaledCriticalPrefix : scaledCriticalPrefix_type := fun f chart l M s z =>
  finiteCoordinate (M (ratIterate f l (chart z))) / (s : ℂ)

def exists_critical_mobius_type : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ (f : Rat d) (c : S), c ∈ criticalSet Set.univ f.val →
    ∃ p : S, p ∈ criticalSet Set.univ f.val ∧ p ≠ c ∧
      ∃ M : S → S, IsMobiusTransformation M ∧ M c = sphereFinite 0 ∧ M p = sphereInfty

def strictPrefix_univalent_omits_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (chart : ℂ → S) (a : ℂ) (R : ℝ) (L : ℕ),
    PlaneSphereUnivalentOn (disk a R) chart →
    PlaneSphereUnivalentOn (disk a R) (ratIterate f L ∘ chart) →
    ∀ l < L, PlaneSphereUnivalentOn (disk a R) (ratIterate f l ∘ chart) ∧
      ∀ z ∈ disk a R, ratIterate f l (chart z) ∉ criticalSet Set.univ f.val

/-- At an interior point of the disk the distance to its boundary is `R - ‖z - a‖`. -/
def criticalPrefix_logDeriv_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (chart : ℂ → S) (a : ℂ) (R : ℝ) (L : ℕ),
    PlaneSphereUnivalentOn (disk a R) chart →
    PlaneSphereUnivalentOn (disk a R) (ratIterate f L ∘ chart) →
    ∀ l < L, ∀ (c p : S), c ∈ criticalSet Set.univ f.val → p ∈ criticalSet Set.univ f.val →
    ∀ (M : S → S), IsMobiusTransformation M → M c = sphereFinite 0 → M p = sphereInfty →
    ∀ s : ℝ, 0 < s →
    let b := scaledCriticalPrefix f chart l M s
    UnivalentOn (disk a R) b ∧ ∀ z ∈ disk a R,
      b z ≠ 0 ∧ ‖deriv b z / b z‖ ≤ 4 / (R - ‖z - a‖)

def criticalCoordinate_truncated_comparison_type : Prop :=
  ∀ (M : S → S), IsMobiusTransformation M →
    ∀ c : S, M c = sphereFinite 0 →
    ∀ B : ℝ, 0 < B → ∃ K : ℝ, 1 ≤ K ∧
      ∀ (s : ℝ), 0 < s → s ≤ B → ∀ z : S, M z ≠ sphereInfty →
        let q := min 1 (sphericalDist z c / s)
        let b := min 1 (‖finiteCoordinate (M z)‖ / s)
        q / K ≤ b ∧ b ≤ K * q

/-- Fix the coordinate at every critical label before choosing an upper bound
for the scales. A single comparison constant works for all these labels. -/
def criticalMobius_uniform_coordinates_type : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ f : Rat d,
    ∃ (pole : S → S) (M : S → S → S),
      (∀ c ∈ criticalSet Set.univ f.val,
        pole c ∈ criticalSet Set.univ f.val ∧ pole c ≠ c ∧
        IsMobiusTransformation (M c) ∧ M c c = sphereFinite 0 ∧ M c (pole c) = sphereInfty) ∧
      ∀ B : ℝ, 0 < B → ∃ K : ℝ, 1 ≤ K ∧
        ∀ c ∈ criticalSet Set.univ f.val, ∀ (s : ℝ), 0 < s → s ≤ B →
        ∀ z : S, M c z ≠ sphereInfty →
          let q := min 1 (sphericalDist z c / s)
          let b := min 1 (‖finiteCoordinate (M c z)‖ / s)
          q / K ≤ b ∧ b ≤ K * q

/-- Radial integration, including the inner-half bound. This applies to each
scaled critical prefix with constants independent of its length and scale. -/
def logNorm_radial_distortion_type : Prop :=
  ∀ (b : ℂ → ℂ) (a : ℂ) (R : ℝ), 0 < R → HolomorphicOn (disk a R) b →
    (∀ z ∈ disk a R, b z ≠ 0 ∧ ‖deriv b z / b z‖ ≤ 4 / (R - ‖z - a‖)) →
    ∀ z ∈ disk a R,
      |Real.log ‖b z‖ - Real.log ‖b a‖| ≤ 4 * Real.log (R / (R - ‖z - a‖)) ∧
      (‖z - a‖ ≤ R / 2 →
        |Real.log ‖b z‖ - Real.log ‖b a‖| ≤ 4 * Real.log 2 ∧
        min 1 ‖b a‖ / 16 ≤ min 1 ‖b z‖)

end YeChenII.HiLogderSpec
