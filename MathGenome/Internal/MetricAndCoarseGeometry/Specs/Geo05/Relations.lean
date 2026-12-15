import Mathlib.Topology.MetricSpace.Defs

open scoped ENNReal

namespace Specs.Geo05.Relations

universe u v

/-- A relation is a correspondence when it covers both factors. -/
def IsCorrespondenceType := ∀ {X : Type u} {Y : Type v}, Set (X × Y) → Prop

def isCorrespondenceValue : IsCorrespondenceType.{u, v} :=
  fun {X} {Y} R =>
    (∀ x : X, ∃ y : Y, (x, y) ∈ R) ∧ (∀ y : Y, ∃ x : X, (x, y) ∈ R)

/-- Distortion is defined on every relation, including partial relations. -/
def RelationDistortionType :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y], Set (X × Y) → ℝ≥0∞

noncomputable def relationDistortionValue : RelationDistortionType.{u, v} :=
  fun {_} {_} [_] [_] R =>
    ⨆ p : R, ⨆ q : R, ENNReal.ofReal |dist p.val.1 q.val.1 - dist p.val.2 q.val.2|

def RelationDistortionRealType :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y], Set (X × Y) → ℝ

/-- The real value is used when the extended distortion is finite. -/
noncomputable def relationDistortionRealValue : RelationDistortionRealType.{u, v} :=
  fun {_} {_} [_] [_] R => (relationDistortionValue R).toReal

def relationDistortionLe : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {R : Set (X × Y)} {D : ℝ≥0∞},
    relationDistortionValue R ≤ D ↔
      ∀ p ∈ R, ∀ q ∈ R, ENNReal.ofReal |dist p.1 q.1 - dist p.2 q.2| ≤ D

def relationDistortionLeOfReal : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {R : Set (X × Y)} {D : ℝ}, 0 ≤ D →
    (relationDistortionValue R ≤ ENNReal.ofReal D ↔
      ∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ D)

def relationDistortionLtTopOfBounded : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] {R : Set (X × Y)},
    Bornology.IsBounded (Prod.fst '' R) → Bornology.IsBounded (Prod.snd '' R) →
      relationDistortionValue R < ⊤

def ofRealRelationDistortionReal : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] {R : Set (X × Y)},
    relationDistortionValue R ≠ ⊤ →
      ENNReal.ofReal (relationDistortionRealValue R) = relationDistortionValue R

def relationDistortionRealLe : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {R : Set (X × Y)} {D : ℝ}, relationDistortionValue R ≠ ⊤ → 0 ≤ D →
    (relationDistortionRealValue R ≤ D ↔
      ∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ D)

end Specs.Geo05.Relations
