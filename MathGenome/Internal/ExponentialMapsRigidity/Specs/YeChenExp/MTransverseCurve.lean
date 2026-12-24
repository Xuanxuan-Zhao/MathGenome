import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MTimeRank
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.JordanSides
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open Filter Set Metric
open scoped Topology ContDiff
noncomputable section

namespace Specs.YeChenExp.MTransverseCurve

open MCompactSetup Limits JordanSides

/-- A nonzero translation can be realized at positive signed times, after
reversing both the time and the displacement if necessary. -/
def positive_translation_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter}
    (d : CompactData c μ) (s : Rescaling ultra) (j : ℕ → ℤ) (a : ℂ),
    HasAffineLimit d s j 1 a → a ≠ 0 →
    ∃ p : ℕ → ℤ, ∃ b : ℂ,
      (∀ᶠ n in freeFilter ultra, 0 < p n) ∧ HasAffineLimit d s p 1 b ∧
      ((p = j ∧ b = a) ∨ (p = fun n => -j n) ∧ b = -a)

def time_ratio (j P : ℕ → ℤ) (n : ℕ) : ℝ :=
  (j n : ℝ) / (P n : ℝ)

def chart_height (L : ℂ →ₗ[ℝ] ℝ) (P : ℕ → ℤ) (n : ℕ) (j : ℤ) (z : ℂ) : ℝ :=
  L z + (j : ℝ) / (P n : ℝ)

/-- The real linear functional recovers the normalized time of every bounded return. -/
def RecoversTime {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter}
    (d : CompactData c μ) (s : Rescaling ultra) (P : ℕ → ℤ) (L : ℂ →ₗ[ℝ] ℝ) : Prop :=
  ∀ (j : ℕ → ℤ) (b : ℂ), HasAffineLimit d s j 1 b →
    EventuallyBoundedBy (freeFilter ultra) (fun n => |(j n : ℝ)|) (fun n => (P n : ℝ)) →
    Tendsto (time_ratio j P) (freeFilter ultra) (𝓝 (L b))

/-- The height values agree asymptotically, uniformly at all bounded overlaps. -/
def HeightAgrees {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter}
    (d : CompactData c μ) (s : Rescaling ultra) (P : ℕ → ℤ) (L : ℂ →ₗ[ℝ] ℝ) : Prop :=
  ∀ C R ε : ℝ, 0 < ε →
    ∀ᶠ n in freeFilter ultra, ∀ (t u : ℤ) (z w : ℂ),
      |(t : ℝ)| ≤ C * (P n : ℝ) → |(u : ℝ)| ≤ C * (P n : ℝ) →
      z ∈ closedBall 0 R → w ∈ closedBall 0 R →
      phi d s n t z = phi d s n u w →
      |chart_height L P n t z - chart_height L P n u w| < ε

def transverse_direction (p q : ℕ → ℤ) (a b : ℂ) (n : ℕ) : ℂ :=
  ((q n : ℝ) / ((p n : ℝ) + (q n : ℝ))) • a -
    ((p n : ℝ) / ((p n : ℝ) + (q n : ℝ))) • b

def return_functional_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter}
    (d : CompactData c μ) (s : Rescaling ultra) (p q : ℕ → ℤ) (a b : ℂ),
    (∀ᶠ n in freeFilter ultra, 0 < p n ∧ 0 < q n) →
    HasAffineLimit d s p 1 a → HasAffineLimit d s q 1 b →
    LinearIndependent ℝ ![a, b] →
    let P := fun n => max (p n) (q n)
    ∃ L : ℂ →ₗ[ℝ] ℝ, ∃ v : ℂ, L ≠ 0 ∧ v ≠ 0 ∧ L v = 0 ∧
      RecoversTime d s P L ∧ HeightAgrees d s P L ∧
      Tendsto (transverse_direction p q a b) (freeFilter ultra) (𝓝 v)

/-- The one-sided smooth branches of the oriented loop in an overlapping chart.
The estimates concern unit directions, so they survive increasing affine
changes of the curve parameter. -/
def HasChartTangents {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter}
    (d : CompactData c μ) (s : Rescaling ultra) (n : ℕ) (γ : RegularJordanLoop)
    (u : ℤ) (z : ℂ) (r : ℝ) (v : ℂ) (ε : ℝ) : Prop :=
  ∃ δ > (0 : ℝ), ∃ l h : ℝ → ℂ,
    ContDiffOn ℝ ∞ l (Ioo (r - δ) (r + δ)) ∧
    ContDiffOn ℝ ∞ h (Ioo (r - δ) (r + δ)) ∧
    l r = z ∧ h r = z ∧
    EqOn (phi d s n u ∘ l) (lift γ.curve) (Icc (r - δ) r) ∧
    EqOn (phi d s n u ∘ h) (lift γ.curve) (Icc r (r + δ)) ∧
    deriv l r ≠ 0 ∧ deriv h r ≠ 0 ∧
    ‖NormedSpace.normalize (deriv l r) - NormedSpace.normalize v‖ < ε ∧
    ‖NormedSpace.normalize (deriv h r) - NormedSpace.normalize v‖ < ε

def transverse_curve_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter}
    (d : CompactData c μ) (s : Rescaling ultra) (p q : ℕ → ℤ) (a b : ℂ),
    (∀ᶠ n in freeFilter ultra, 0 < p n ∧ 0 < q n) →
    HasAffineLimit d s p 1 a → HasAffineLimit d s q 1 b →
    LinearIndependent ℝ ![a, b] →
    let P := fun n => max (p n) (q n)
    ∀ (L : ℂ →ₗ[ℝ] ℝ) (v : ℂ), v ≠ 0 → L v = 0 →
    RecoversTime d s P L → HeightAgrees d s P L →
    Tendsto (transverse_direction p q a b) (freeFilter ultra) (𝓝 v) →
    ∃ R₀ > (0 : ℝ), ∀ C R ε : ℝ, 0 < ε →
      ∀ᶠ n in freeFilter ultra, ∃ γ : RegularJordanLoop,
        (∀ x ∈ γ.trace, ∃ t : ℤ, ∃ z ∈ closedBall 0 R₀,
          0 ≤ t ∧ t < p n + q n ∧ z ∈ orbitDomain d s n t ∧
          phi d s n t z = x ∧ |chart_height L P n t z| < ε) ∧
        ∀ (r : ℝ) (u : ℤ) (z : ℂ),
          |(u : ℝ)| ≤ C * (P n : ℝ) → z ∈ closedBall 0 R →
          phi d s n u z = lift γ.curve r →
          |chart_height L P n u z| < ε ∧ HasChartTangents d s n γ u z r v ε

end Specs.YeChenExp.MTransverseCurve
