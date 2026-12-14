import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Weak
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZHeightTest
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZBessel

open MeasureTheory Set
open scoped Topology

namespace LocalUniformity.Eisenstein.ZFourierSpec

open Hyperbolic ZSeriesSpec ZContinuationSpec ZHeightTestSpec ZEnergySpec ZQuotientSpec
open CuspSpec (coordinatesAt representative elementNorm)
open KubSpec (Group)

noncomputable section

local instance (H : Subgroup Group) : MeasurableSpace (OrbitSpace H) :=
  borel (OrbitSpace H)

abbrev PrimaryModulus := {c : Integer // IsPrimary c ∧ c ≠ 0}

def modulusIdeal (c : PrimaryModulus) : NonzeroIdeal :=
  ⟨principal c.val, fun hc => c.property.2 (Ideal.span_singleton_eq_bot.mp hc)⟩

def gaussSumType := Integer → PrimaryModulus → ℂ

def gaussSum (h : Integer) (c : PrimaryModulus) : ℂ :=
  ∑' x : Integer ⧸ principal c.val,
    cubicSymbol (modulusIdeal c) (representative c.val x) *
      phase (embedding (h * representative c.val x) / embedding c.val)

def dirichletTerm (ν : Character) (h : Integer) (s : ℂ) (c : PrimaryModulus) : ℂ :=
  characterValue ν c.val * gaussSum h c * (elementNorm c.val : ℂ) ^ (-s)

def dirichletSeriesType := Character → Integer → ℂ → ℂ

def dirichletSeries (ν : Character) (h : Integer) (s : ℂ) : ℂ :=
  ∑' c, dirichletTerm ν h s c

abbrev DeletedModulus (π : PrimaryPrime) := {c : PrimaryModulus // ¬ π.val ∣ c.val}

def deletedSeriesType := Character → PrimaryPrime → Integer → ℂ → ℂ

def deletedSeries (ν : Character) (π : PrimaryPrime) (h : Integer) (s : ℂ) : ℂ :=
  ∑' c : DeletedModulus π, dirichletTerm ν h s c.val

/-- The period cell with edges 1 and ω and origin 0. -/
def infinityCell : PeriodCell where
  origin := 0
  edge₁ := 1
  edge₂ := omega
  independent := by
    rw [Complex.one_re, Complex.one_im, one_mul, mul_zero, sub_zero]
    have h : omega.im = Real.sqrt 3 / 2 := by
      unfold omega additivePhase
      rw [Complex.exp_ofReal_mul_I_im, show 2 * Real.pi * (1 / 3) =
        Real.pi / 3 + Real.pi / 3 by ring, Real.sin_add, Real.cos_pi_div_three,
        Real.sin_pi_div_three]
      ring
    rw [h]
    positivity

def characterAt (h : Integer) (z : ℂ) : ℂ := phase (embedding h * z)

/-- Normalized horizontal integration over the period cell at infinity. -/
def coefficient (f : Series) (h : Integer) (y : ℝ) (s : ℂ) : ℂ :=
  ∫ z in infinityCell.region,
    f (coordinatesAt z y) s * star (characterAt h z) ∂haar

def transform (h : Integer) (y : ℝ) (s : ℂ) : ℂ :=
  BesselSpec.B s * (elementNorm h : ℂ) ^ ((s - 1) / 2) * (y : ℂ) *
    BesselSpec.K (s - 1) (4 * Real.pi * ‖embedding h / lambda‖ * y)

def heightIntegral (a b : ℝ) (φ : ℝ → ℂ) (h : Integer) (s : ℂ) : ℂ :=
  ∫ y in Icc a b, transform h y s * φ y

def baseFourierStatement : Prop :=
  ∀ (ν : Character) (h : Integer), h ≠ 0 → ∀ s : ℂ, 2 < s.re →
    Summable (dirichletTerm ν h s) ∧
    ∀ y : ℝ, 0 < y → coefficient (E ν) h y s =
      transform h y s * dirichletSeries ν h s

def deletedFourierStatement : Prop :=
  ∀ (ν : Character) (π : PrimaryPrime) (h : Integer), h ≠ 0 → ∀ s : ℂ, 2 < s.re →
    Summable (fun c : DeletedModulus π => dirichletTerm ν h s c.val) ∧
    ∀ y : ℝ, 0 < y → coefficient (U ν π) (π.val * h) y s =
      transform (π.val * h) y s * deletedSeries ν π h s

def heightIntegralStatement : Prop :=
  ∀ (h : Integer), h ≠ 0 → ∀ (a b : ℝ), 0 < a → a < b →
    (∀ φ : ℝ → ℂ, HeightTest a b φ →
      AnalyticOnNhd ℂ (heightIntegral a b φ h) continuationDomain) ∧
    ∃ φ : ℝ → ℂ, HeightTest a b φ ∧ φ ≠ 0 ∧
      (∀ y, 0 ≤ (φ y).re ∧ (φ y).im = 0) ∧
      0 < (heightIntegral a b φ h criticalParameter).re ∧
      (heightIntegral a b φ h criticalParameter).im = 0

def ContinuesDirichlet (D₀ D : ℂ → ℂ) (A : ℂ) : Prop :=
  MeromorphicOn D continuationDomain ∧
    EqOn D D₀ convergenceDomain ∧
    -(1 : WithTop ℤ) ≤ meromorphicOrderAt D criticalParameter ∧
    WeakSpec.HasResidue D A

/-- Take the coefficient of a prism L² function by integration in its horizontal
variable. The result is used only almost everywhere in height. -/
def prismCoefficient (a b : ℝ) (h : Integer)
    (r : L2 (prismVolume infinityCell a b)) (y : ℝ) : ℂ :=
  ∫ z in infinityCell.region, r (coordinatesAt z y) * star (characterAt h z) ∂haar

/-- Localization of the indicated residue to any compact positive height interval,
followed by the identity of the resulting coefficient in local L² in height. -/
def LocalResidueCoefficient {H : Subgroup Group} (d : VolumeFrame H)
    (ν : Character) (π : PrimaryPrime) (weights : Fin 3 → ℂ) (h : Integer) (A : ℂ) : Prop :=
  ∀ (a b : ℝ), 0 < a → a < b →
    ∃ (χ : OrbitSpace H → ℂ) (Fχ : ℂ → EnergySpace d)
      (P : ScalarL2 d →L[ℂ] L2 (prismVolume infinityCell a b))
      (r : L2 (prismVolume infinityCell a b)),
      SmoothTest χ ∧
      EqOn χ (fun _ => 1) (projection H '' prism infinityCell a b) ∧
      WeakSpec.IsLocalContinuation ν π weights χ Fχ ∧
      (∀ f, P f =ᵐ[prismVolume infinityCell a b] fun p => f (projection H p)) ∧
      WeakSpec.HasResidue (fun s => P (scalarMap d (Fχ s))) r ∧
      (fun y => prismCoefficient a b h r y) =ᵐ[volume.restrict (Icc a b)]
        fun y => transform h y criticalParameter * A

def continuationStatement : Prop :=
  ∀ (ν : Character) (π : PrimaryPrime) (h : Integer), h ≠ 0 →
    ∃ (D Ddeleted : ℂ → ℂ) (A Adeleted : ℂ),
      ContinuesDirichlet (dirichletSeries ν h) D A ∧
      ContinuesDirichlet (deletedSeries ν π h) Ddeleted Adeleted ∧
      ∀ (H : Subgroup Group), Geometry H (KubSpec.level * π.val) →
        CommonInvariance ν π H → ∀ d : VolumeFrame H,
        LocalResidueCoefficient d ν π ![1, 0, 0] h A ∧
        LocalResidueCoefficient d ν π ![0, 1, 0] (π.val * h) Adeleted

end
end LocalUniformity.Eisenstein.ZFourierSpec
