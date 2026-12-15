import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCD
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MUniformSets
import Mathlib.Topology.Order.Compact

open MeasureTheory Set unitInterval
open scoped ENNReal

namespace Specs.Geo05.MBrunn

universe u

/-- The minimum and maximum distances between nonempty compact endpoint sets
are attained. -/
def pairDistance_extrema : Prop :=
  ∀ {X : Type u} [MetricSpace X] {A₀ A₁ : Set X},
    IsCompact A₀ → IsCompact A₁ → A₀.Nonempty → A₁.Nonempty →
    let R := (fun z : X × X => dist z.1 z.2) '' (A₀ ×ˢ A₁)
    IsLeast R (sInf R) ∧ IsGreatest R (sSup R)

/-- Synthetic Brunn–Minkowski, with the two infima taken in the extended
nonnegative reals over the closed interval of endpoint distances. -/
def brunnMinkowski : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (K N : ℝ) (m : ProbabilityMeasure X), _root_.Geo05.Specs.MCD.cdValue K N m →
    ∀ {A₀ A₁ : Set X}, IsCompact A₀ → IsCompact A₁ →
    0 < m.toMeasure A₀ → 0 < m.toMeasure A₁ →
    ∀ (N' : ℝ), N ≤ N' → ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 →
    let R := (fun z : X × X => dist z.1 z.2) '' (A₀ ×ˢ A₁)
    let a := sInf R
    let b := sSup R
    ENNReal.ofReal ((m.toMeasure.real
      (_root_.Geo05.Specs.MUniformSets.intermediateSetValue A₀ A₁ t)) ^ (1 / N')) ≥
      (⨅ r : Icc a b, MDistortion.tauValue K N' (1 - (t : ℝ)) r) *
        ENNReal.ofReal (m.toMeasure.real A₀ ^ (1 / N')) +
      (⨅ r : Icc a b, MDistortion.tauValue K N' (t : ℝ) r) *
        ENNReal.ofReal (m.toMeasure.real A₁ ^ (1 / N'))

/-- An infinite infimum would make the Brunn–Minkowski lower bound infinite,
since each endpoint has positive mass. Both infima are therefore finite. -/
def brunnMinkowski_infima_lt_top : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (K N : ℝ) (m : ProbabilityMeasure X), _root_.Geo05.Specs.MCD.cdValue K N m →
    ∀ {A₀ A₁ : Set X}, IsCompact A₀ → IsCompact A₁ →
    0 < m.toMeasure A₀ → 0 < m.toMeasure A₁ →
    ∀ (N' : ℝ), N ≤ N' → ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 →
    let R := (fun z : X × X => dist z.1 z.2) '' (A₀ ×ˢ A₁)
    (⨅ r : Icc (sInf R) (sSup R), MDistortion.tauValue K N' (1 - (t : ℝ)) r) < ⊤ ∧
    (⨅ r : Icc (sInf R) (sSup R), MDistortion.tauValue K N' (t : ℝ) r) < ⊤

end Specs.Geo05.MBrunn
