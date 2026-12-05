import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.Haar
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.UnitaryRepresentationData
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace Specs.AN06.Groups.CompactRepresentationAveraging

open _root_.AN06.Groups (UnitaryRepresentation)
open MeasureTheory
open scoped InnerProductSpace BigOperators

universe u v

/-- The field of rank-one operators from the orbit of a vector. -/
def orbitRankOne_type :=
  ∀ {G : Type u} {V : Type v} [Monoid G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V], UnitaryRepresentation G V → V → G → (V →L[ℂ] V)

noncomputable def orbitRankOne_expected : orbitRankOne_type.{u, v} :=
  fun ρ w x => InnerProductSpace.rankOne ℂ (ρ x w) (ρ x w)

/-- The operator-valued Bochner integral for normalized Haar probability. -/
def haarAverage_type :=
  ∀ {G : Type u} {V : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
    UnitaryRepresentation G V → V → (V →L[ℂ] V)

noncomputable def haarAverage_expected : haarAverage_type.{u, v} :=
  by
    intro G V _ _ _ _ _ _ _ _ _ _ ρ w
    exact ∫ x, orbitRankOne_expected ρ w x ∂(Haar.compactHaar_expected G)

def orbitRankOne_continuous : Prop :=
  ∀ {G : Type u} {V : Type v} [Monoid G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : UnitaryRepresentation G V) (w : V),
    Continuous (orbitRankOne_expected ρ w)

def orbitRankOne_isCompact_range : Prop :=
  ∀ {G : Type u} {V : Type v} [Monoid G] [TopologicalSpace G] [CompactSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : UnitaryRepresentation G V) (w : V),
    IsCompact (Set.range (orbitRankOne_expected ρ w))

def orbitRankOne_integrable : Prop :=
  ∀ {G : Type u} {V : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : UnitaryRepresentation G V) (w : V),
    Integrable (orbitRankOne_expected ρ w) (Haar.compactHaar_expected G)

def haarAverage_approx : Prop :=
  ∀ {G : Type u} {V : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : UnitaryRepresentation G V) (w : V),
    ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (points : Fin n → G) (weights : Fin n → ℝ),
        (∀ i, 0 ≤ weights i) ∧ (∑ i, weights i) = 1 ∧
          ‖haarAverage_expected ρ w -
            ∑ i, weights i • orbitRankOne_expected ρ w (points i)‖ < ε

def haarAverage_isCompactOperator : Prop :=
  ∀ {G : Type u} {V : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : UnitaryRepresentation G V) (w : V),
    IsCompactOperator (haarAverage_expected ρ w : V → V)

def haarAverage_isPositive : Prop :=
  ∀ {G : Type u} {V : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : UnitaryRepresentation G V) (w : V),
    (haarAverage_expected ρ w).IsPositive

def haarAverage_isSelfAdjoint : Prop :=
  ∀ {G : Type u} {V : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : UnitaryRepresentation G V) (w : V),
    IsSelfAdjoint (haarAverage_expected ρ w)

def haarAverage_commutes : Prop :=
  ∀ {G : Type u} {V : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : UnitaryRepresentation G V) (w : V),
    ∀ (a : G) (z : V),
      haarAverage_expected ρ w (ρ a z) = ρ a (haarAverage_expected ρ w z)

def haarAverage_inner_self : Prop :=
  ∀ {G : Type u} {V : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : UnitaryRepresentation G V) (w : V),
    ∀ z : V, ⟪z, haarAverage_expected ρ w z⟫_ℂ =
      Complex.ofReal (∫ x, ‖⟪ρ x w, z⟫_ℂ‖ ^ 2 ∂(Haar.compactHaar_expected G))

def haarAverage_inner_self_pos : Prop :=
  ∀ {G : Type u} {V : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : UnitaryRepresentation G V) (w : V),
    w ≠ 0 → 0 < (⟪w, haarAverage_expected ρ w w⟫_ℂ).re

def haarAverage_ne_zero : Prop :=
  ∀ {G : Type u} {V : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : UnitaryRepresentation G V) (w : V),
    w ≠ 0 → haarAverage_expected ρ w ≠ 0

end Specs.AN06.Groups.CompactRepresentationAveraging
