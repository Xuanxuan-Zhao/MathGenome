import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Segments
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HRayClasses

/-! Ray classes for the pointed boundary in GEO-05, D01.04. -/

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X] {o : X}

open Metric

/-- Two rays from the same point are asymptotic when their ranges have finite
extended Hausdorff distance. -/
def RayAsymptotic (a b : GeodesicRay o) : Prop :=
  hausdorffEDist (Set.range a.val) (Set.range b.val) < ⊤

theorem rayAsymptotic_equivalence (o : X) : Equivalence (@RayAsymptotic X _ o) := by
  unfold RayAsymptotic
  constructor
  · intro a
    rw [hausdorffEDist_self]
    exact ENNReal.zero_lt_top
  · intro a b hab
    rwa [hausdorffEDist_comm]
  · intro a b c hab hbc
    exact hausdorffEDist_triangle.trans_lt (ENNReal.add_lt_top.2 ⟨hab, hbc⟩)

theorem rayAsymptotic_iff_bounded (a b : GeodesicRay o) :
    RayAsymptotic a b ↔
      ∃ R : ℝ, 0 ≤ R ∧
        (∀ s, ∃ t, dist (a.val s) (b.val t) ≤ R) ∧
        (∀ t, ∃ s, dist (b.val t) (a.val s) ≤ R) := by
  unfold RayAsymptotic
  constructor
  · intro h
    let D := hausdorffEDist (Set.range a.val) (Set.range b.val)
    let R := D.toReal + 1
    have hD : D < ENNReal.ofReal R := by
      change D < ENNReal.ofReal (D.toReal + 1)
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one,
        ENNReal.ofReal_toReal h.ne, ENNReal.ofReal_one]
      exact ENNReal.lt_add_right h.ne one_ne_zero
    refine ⟨R, add_nonneg ENNReal.toReal_nonneg zero_le_one, ?_, ?_⟩
    · intro s
      obtain ⟨_, ⟨t, rfl⟩, ht⟩ := exists_edist_lt_of_hausdorffEDist_lt
        (Set.mem_range_self s) hD
      exact ⟨t, (edist_lt_ofReal.mp ht).le⟩
    · intro t
      have hD' : hausdorffEDist (Set.range b.val) (Set.range a.val) < ENNReal.ofReal R := by
        rw [hausdorffEDist_comm]
        exact hD
      obtain ⟨_, ⟨s, rfl⟩, hs⟩ := exists_edist_lt_of_hausdorffEDist_lt
        (Set.mem_range_self t) hD'
      exact ⟨s, (edist_lt_ofReal.mp hs).le⟩
  · rintro ⟨R, hR, hab, hba⟩
    refine (hausdorffEDist_le_of_mem_edist (r := ENNReal.ofReal R) ?_ ?_).trans_lt
      ENNReal.ofReal_lt_top
    · rintro _ ⟨s, rfl⟩
      obtain ⟨t, ht⟩ := hab s
      exact ⟨b.val t, Set.mem_range_self t, (edist_le_ofReal hR).2 ht⟩
    · rintro _ ⟨t, rfl⟩
      obtain ⟨s, hs⟩ := hba t
      exact ⟨a.val s, Set.mem_range_self s, (edist_le_ofReal hR).2 hs⟩

/-- The setoid of asymptotic rays issuing from the basepoint. -/
def raySetoid (o : X) : Setoid (GeodesicRay o) :=
  ⟨RayAsymptotic, rayAsymptotic_equivalence o⟩

/-- The pointed boundary is the quotient of rays based at `o`. -/
def RayBoundary (o : X) : Type u :=
  Quotient (raySetoid o)

/-- The boundary point represented by the given ray. -/
def RayBoundary.ofRay (a : GeodesicRay o) : RayBoundary o :=
  Quotient.mk (raySetoid o) a

@[simp]
theorem RayBoundary.ofRay_eq_iff (a b : GeodesicRay o) :
    ofRay a = ofRay b ↔ RayAsymptotic a b :=
  ⟨Quotient.exact (s := raySetoid o), Quotient.sound (s := raySetoid o)⟩

end Geo05
