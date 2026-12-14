import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZRecursion

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace LocalUniformity.Eisenstein.ZTranslatesSpec

open Hyperbolic ZSeriesSpec ZQuotientSpec ZEnergySpec ZHeightTestSpec
open CuspSpec (coordinatesAt elementNorm representative)
open KubSpec (Group level reduce Primitive)

noncomputable section

local instance (H : Subgroup Group) : MeasurableSpace (OrbitSpace H) := borel _

/-- The factor on the ramified residue, extended by zero if the local
coprimality condition precludes a primitive lift. -/
def localWeight (ν : Character) (g : Group) (u : Integerˣ) (k : ℕ)
    (c d : KubSpec.Residue) : ℂ := by
  classical
  let P := fun v : Integer × Integer =>
    IsPrimary v.1 ∧ reduce v.1 = c ∧ reduce v.2 = c * d ∧
      Primitive (ZCuspScaleSpec.row u k v.1 v.2)
  exact if h : ∃ v, P v then
    ZCuspScaleSpec.cuspFactor g (CuspSpec.cuspCharacter ν)
      (ZCuspScaleSpec.row u k (Classical.choose h).1 (Classical.choose h).2)
    else 0

/-- Sum over the ramified component of D modulo CR, normalized by q_R. -/
def ramifiedSum (ν : Character) (g : Group) (u : Integerˣ) (k : ℕ)
    (c : KubSpec.Residue) (h : Integer) : ℂ :=
  let m := ramifiedInteger ^ (k + 4)
  (∑' d : Integer ⧸ principal m,
    let D := representative m d
    localWeight ν g u k c (reduce D) *
      phase (embedding (h * D) / embedding ((u : Integer) * m))) /
    (elementNorm level : ℂ)

def ramifiedStatement : Prop :=
  ∀ (ν : Character) (g : Group) (u : Integerˣ) (k : ℕ) (c h : Integer),
    IsPrimary c →
    (¬ ramifiedInteger ^ k ∣ h → ramifiedSum ν g u k (reduce c) h = 0) ∧
    ‖ramifiedSum ν g u k (reduce c) h‖ ≤ (3 : ℝ) ^ k

def frequency (h : Integer) : ℂ := embedding h / embedding level

def mode (h : Integer) (p : Coordinates) : ℂ :=
  (p 2 : ℂ) * BesselSpec.K (1 / 3) (4 * Real.pi * ‖frequency h / lambda‖ * p 2) *
    phase (frequency h * horizontal p)

abbrev NonzeroIndex := {h : Integer // h ≠ 0}

def DerivativesSummable (a : Integer → ℂ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ n : ℕ, ∃ M : NonzeroIndex → ℝ, Summable M ∧
    ∀ (h : NonzeroIndex) (p : Coordinates), ε ≤ p 2 →
      ‖iteratedFDeriv ℝ n (fun q => a h.val * mode h.val q) p‖ ≤ M h

def CoefficientBound (C : ℝ) (a : Integer → ℂ) : Prop :=
  (∀ h : Integer, h ≠ 0 → ¬ ZRecursionSpec.IsSupportedIndex h → a h = 0) ∧
    ∀ (u : Integerˣ) (m : ℕ) (n b : Integer),
      IsPrimary n → Squarefree n → IsPrimary b →
      ‖a ((u : Integer) * ramifiedInteger ^ m * n * b ^ 3)‖ ≤
        C * (3 : ℝ) ^ (m / 6 : ℝ) * ‖embedding b‖

/-- Compatibility with the weak residue on every compact localization,
using the same quotient measure and the scalar component of the energy space. -/
def RepresentsResidue {H : Subgroup Group} (d : VolumeFrame H)
    (ν : Character) (π : PrimaryPrime) (r : Coordinates → ℂ) : Prop :=
  ∀ χ : OrbitSpace H → ℂ, SmoothTest χ →
    (∃ F : ℂ → EnergySpace d, WeakSpec.IsLocalContinuation ν π ![1, 0, 0] χ F) ∧
    ∀ F : ℂ → EnergySpace d, WeakSpec.IsLocalContinuation ν π ![1, 0, 0] χ F →
      ∃ R : EnergySpace d, WeakSpec.HasResidue F R ∧
        ∃ rχ : OrbitSpace H → ℂ,
          ZContinuationSpec.Represents R rχ ∧
          ∀ p : Upper, rχ (project H p) = χ (project H p) * r p.val

/-- The level-R expansion of the smooth weak residue, in every translated
coordinate system. The constant is the value at s* of the regularized cusp
mean at height one. -/
def expansionStatement : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (ν : Character) (π : PrimaryPrime) (H : Subgroup Group),
    Geometry H (level * π.val) → ZContinuationSpec.CommonInvariance ν π H →
    ∀ d : VolumeFrame H,
      ∃ r : Coordinates → ℂ, RepresentsResidue d ν π r ∧
        ContDiffOn ℝ ∞ r upper ∧
        (∀ γ ∈ H, ∀ p ∈ upper, r (integralAction γ p) = r p) ∧
        ∀ g : Group, ∃ (N : ℂ → ℂ) (a : Integer → ℂ),
          CuspSpec.IsMeanNumerator (CuspSpec.average ν .base g 1) N ∧
          CoefficientBound C a ∧ DerivativesSummable a ∧
          (∀ p ∈ upper, ∀ t : Integer,
            r (integralAction g (translate (level * t) p)) = r (integralAction g p)) ∧
          ∀ p ∈ upper, r (integralAction g p) =
            N criticalParameter * (p 2 : ℂ) ^ (2 - criticalParameter) +
              ∑' h : NonzeroIndex, a h.val * mode h.val p

end

end LocalUniformity.Eisenstein.ZTranslatesSpec
