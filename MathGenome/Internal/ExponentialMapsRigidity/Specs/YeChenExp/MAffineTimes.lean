import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MCompactSetup
import Mathlib.Algebra.Group.Subgroup.Defs

open Filter Set Function MeasureTheory
open scoped Topology

namespace Specs.YeChenExp.MAffineTimes

open MCompactSetup
open Limits (FreeUltrafilter freeFilter Time)
open Field (LocallyL1ConvergesOn pullback)


/-- There is a well-defined signed segment in reverse, with the same intermediate values. -/
def reverse_orbit_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter} (d : CompactData c μ) (s : Rescaling ultra) (n : ℕ) (j : ℤ) (z : ℂ),
    z ∈ orbitDomain d s n j →
    let w := normalizedReturn d s n j z
    w ∈ orbitDomain d s n (-j) ∧
      ∀ k ∈ intermediateTimes (-j), phi d s n k w = phi d s n (j + k) z

/-- Composing segments is possible after cancelling opposite steps on the common domain. -/
def compose_orbit_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter} (d : CompactData c μ) (s : Rescaling ultra) (n : ℕ) (j k : ℤ) (z : ℂ),
    z ∈ orbitDomain d s n j →
    normalizedReturn d s n j z ∈ orbitDomain d s n k →
    z ∈ orbitDomain d s n (j + k) ∧
      normalizedReturn d s n (j + k) z =
        normalizedReturn d s n k (normalizedReturn d s n j z)

/-- The zero time has the identity limit. -/
def affine_zero_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter} (d : CompactData c μ) (s : Rescaling ultra), HasAffineLimit d s (fun _ => 0) 1 0

/-- The branch obtained by reversing the signed times converges to the inverse
on every compact set of the limiting plane. -/
def affine_neg_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter} (d : CompactData c μ) (s : Rescaling ultra) (j : ℕ → ℤ) (a b : ℂ),
    HasAffineLimit d s j a b →
    HasAffineLimit d s (fun n => -j n) a⁻¹ (-(a⁻¹ * b))

/-- The limit of adding two signed times is the affine composition. -/
def affine_add_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter} (d : CompactData c μ) (s : Rescaling ultra) (j k : ℕ → ℤ) (a b A B : ℂ),
    HasAffineLimit d s j a b → HasAffineLimit d s k A B →
    HasAffineLimit d s (fun n => j n + k n) (A * a) (A * b + B)

/-- The time group and its limit homomorphism, with affine maps represented
by their underlying permutations of the plane. -/
def affine_time_group_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter} (d : CompactData c μ) (s : Rescaling ultra),
    ∃ G : AddSubgroup (Time (freeFilter ultra) ℤ), (G : Set _) = affineTimes d s ∧
      ∃ L : Multiplicative G →* Equiv.Perm ℂ,
        ∀ (j : ℕ → ℤ) (a b : ℂ) (h : HasAffineLimit d s j a b)
          (hj : Germ.ofFun j ∈ G) (z : ℂ),
            L (Multiplicative.ofAdd (⟨Germ.ofFun j, hj⟩ : G)) z = a * z + b

/-- The pullbacks by the rescalings converge in local L¹ to the phase-corrected
unit coefficient at the Lebesgue point. -/
def rescaled_field_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter} (d : CompactData c μ) (s : Rescaling ultra),
    ∃ q : ℂ, ‖q‖ = 1 ∧
      Tendsto (fun n => starRingEnd ℂ (s.eta n) / s.eta n) (freeFilter ultra) (𝓝 q) ∧
      LocallyL1ConvergesOn (freeFilter ultra) (fun _ => univ) univ
        (fun n => pullback (tau d.x s n) μ) (fun _ => μ d.x * q)

/-- Invariance of the rescaled coefficients forces the limiting slope to be real. -/
def affine_slope_real_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter} (d : CompactData c μ) (s : Rescaling ultra) (j : ℕ → ℤ) (a b : ℂ),
    HasAffineLimit d s j a b → a.im = 0

/-- A locally uniform limit with slope of modulus less than one is impossible
for an eventually nonzero time. This includes the constant limit. -/
def no_contracting_limit_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter} (d : CompactData c μ) (s : Rescaling ultra) (j : ℕ → ℤ) (a b : ℂ),
    (∀ᶠ n in freeFilter ultra, j n ≠ 0) →
    NormalizedConverges d s j (fun z => a * z + b) → 1 ≤ ‖a‖

/-- All affine slopes are signs. -/
def affine_slope_sign_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter} (d : CompactData c μ) (s : Rescaling ultra) (j : ℕ → ℤ) (a b : ℂ),
    HasAffineLimit d s j a b → a = 1 ∨ a = -1

/-- Once there is a nonzero translation, every limit is a translation. -/
def affine_translation_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter} (d : CompactData c μ) (s : Rescaling ultra) (j : ℕ → ℤ) (b : ℂ),
    HasAffineLimit d s j 1 b → b ≠ 0 →
    ∀ (k : ℕ → ℤ) (A B : ℂ), HasAffineLimit d s k A B → A = 1

end Specs.YeChenExp.MAffineTimes
