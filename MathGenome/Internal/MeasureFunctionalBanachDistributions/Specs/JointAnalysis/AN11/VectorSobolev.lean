import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C04_01
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! Common conventions for AN11-D03-08 and AN11-D03-11. -/
noncomputable section
open TopologicalSpace MeasureTheory P102.U4
open scoped ENNReal
namespace JointAnalysis.AN11.Expected

/-- One scalar weak graph per output coordinate. Use vectorSobolevNorm for the graph norm. -/
abbrev VectorSobolevType :=
  {d : ℕ} → (k : ℕ) → (Ω : Opens (Space d)) → (m : ℕ) → (p : ℝ≥0∞) → [Fact (1 ≤ p)] → Type

abbrev VectorSobolevValue : VectorSobolevType :=
  fun {_} k Ω m p [_] => Fin k → Sobolev ℝ Ω m p

/-- Representative assembled from scalar derivatives of the same multi-index. -/
abbrev vectorDerivativeType :=
  {d k : ℕ} → {Ω : Opens (Space d)} → {m : ℕ} → {p : ℝ≥0∞} → [Fact (1 ≤ p)] →
    VectorSobolevValue k Ω m p → SobolevIndex d m → Space d → Space k

abbrev vectorDerivativeValue : vectorDerivativeType :=
  fun {_ _ _ _ _} [_] u α x => WithLp.toLp 2 fun i => sobolevDerivative (u i) α x

/-- Zeroth derivative representative. -/
abbrev vectorUnderlyingType :=
  {d k : ℕ} → {Ω : Opens (Space d)} → {m : ℕ} → {p : ℝ≥0∞} → [Fact (1 ≤ p)] →
    VectorSobolevValue k Ω m p → Space d → Space k

abbrev vectorUnderlyingValue : vectorUnderlyingType :=
  fun {d _ _ m _} [_] u => vectorDerivativeValue u (zeroSobolevIndex d m)

/-- Sum of Euclidean-valued Lᵖ norms including order zero. -/
abbrev vectorSobolevNormType :=
  {d k : ℕ} → {Ω : Opens (Space d)} → {m : ℕ} → {p : ℝ≥0∞} → [Fact (1 ≤ p)] →
    VectorSobolevValue k Ω m p → ℝ

abbrev vectorSobolevNormValue : vectorSobolevNormType :=
  fun {_ _ Ω _ p} [_] u =>
    ∑ α, (eLpNorm (vectorDerivativeValue u α) p (volume.restrict (Ω : Set _))).toReal

/-- Membership of an ambient representative modulo equality almost everywhere on Ω. -/
abbrev MemVectorSobolevType :=
  {d k : ℕ} → (Ω : Opens (Space d)) → (m : ℕ) → (p : ℝ≥0∞) → [Fact (1 ≤ p)] →
    (Space d → Space k) → Prop

abbrev MemVectorSobolevValue : MemVectorSobolevType :=
  fun {_ k} Ω m p [_] f => ∃ u : VectorSobolevValue k Ω m p,
    f =ᵐ[volume.restrict (Ω : Set _)] vectorUnderlyingValue u

/-- Membership on every open set compactly contained in Ω. -/
abbrev MemVectorSobolevLocType :=
  {d k : ℕ} → (Ω : Opens (Space d)) → (m : ℕ) → (p : ℝ≥0∞) → [Fact (1 ≤ p)] →
    (Space d → Space k) → Prop

abbrev MemVectorSobolevLocValue : MemVectorSobolevLocType :=
  fun {d _} Ω m p [_] f => ∀ V : Opens (Space d),
    IsCompact (closure (V : Set (Space d))) → closure (V : Set (Space d)) ⊆ (Ω : Set (Space d)) →
    MemVectorSobolevValue V m p f

/-- Essential supremum of Euclidean length, retaining infinity. -/
abbrev vectorEssSupType :=
  {d k : ℕ} → Opens (Space d) → (Space d → Space k) → ℝ≥0∞

abbrev vectorEssSupValue : vectorEssSupType :=
  fun {_ _} Ω f => eLpNormEssSup f (volume.restrict (Ω : Set _))

/-- Global operator norm bound for a C¹ outer map. -/
abbrev derivativeSupType :=
  {k l : ℕ} → (Space k → Space l) → ℝ≥0∞

abbrev derivativeSupValue : derivativeSupType :=
  fun {_ _} F => ⨆ z, ‖fderiv ℝ F z‖ₑ

/-- Supremum of the multilinear operator norm for a Cʳ outer map on the closed ball. -/
abbrev derivativeBallSupType :=
  {k l : ℕ} → (Space k → Space l) → ℕ → ℝ → ℝ≥0∞

abbrev derivativeBallSupValue : derivativeBallSupType :=
  fun {_ _} F r R => ⨆ z ∈ Metric.closedBall 0 R, ‖iteratedFDeriv ℝ r F z‖ₑ

end JointAnalysis.AN11.Expected
