import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Relations

open scoped ENNReal

namespace Geo05

variable {X : Type*} {Y : Type*}

/-- Both projections of the relation are surjective. -/
def IsCorrespondence (R : Set (X × Y)) : Prop :=
  Specs.Geo05.Relations.isCorrespondenceValue R

variable [MetricSpace X] [MetricSpace Y]

/-- The supremum of the absolute distance discrepancies over two pairs in the relation. -/
noncomputable def relationDistortion (R : Set (X × Y)) : ℝ≥0∞ :=
  Specs.Geo05.Relations.relationDistortionValue R

/-- The real value of the distortion, for use when the distortion is finite. -/
noncomputable def relationDistortionReal (R : Set (X × Y)) : ℝ :=
  Specs.Geo05.Relations.relationDistortionRealValue R

theorem relationDistortion_le_iff {R : Set (X × Y)} {D : ℝ≥0∞} :
    relationDistortion R ≤ D ↔
      ∀ p ∈ R, ∀ q ∈ R, ENNReal.ofReal |dist p.1 q.1 - dist p.2 q.2| ≤ D := by
  simp only [relationDistortion, Specs.Geo05.Relations.relationDistortionValue,
    iSup_le_iff, Subtype.forall]

theorem relationDistortion_le_ofReal_iff {R : Set (X × Y)} {D : ℝ} (hD : 0 ≤ D) :
    relationDistortion R ≤ ENNReal.ofReal D ↔
      ∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ D := by
  simp only [relationDistortion_le_iff, ENNReal.ofReal_le_ofReal_iff hD]

theorem relationDistortion_lt_top_of_bounded {R : Set (X × Y)}
    (hX : Bornology.IsBounded (Prod.fst '' R)) (hY : Bornology.IsBounded (Prod.snd '' R)) :
    relationDistortion R < ⊤ := by
  obtain ⟨A, hA⟩ := Metric.isBounded_iff.mp hX
  obtain ⟨B, hB⟩ := Metric.isBounded_iff.mp hY
  refine lt_of_le_of_lt (relationDistortion_le_iff.mpr ?_) (ENNReal.ofReal_lt_top (r := max A B))
  intro p hp q hq
  refine ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr ⟨?_, ?_⟩)
  · exact (sub_le_self _ dist_nonneg).trans
      ((hA ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩).trans (le_max_left A B))
  · exact (sub_le_self _ dist_nonneg).trans
      ((hB ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩).trans (le_max_right A B))

theorem ofReal_relationDistortionReal {R : Set (X × Y)} (h : relationDistortion R ≠ ⊤) :
    ENNReal.ofReal (relationDistortionReal R) = relationDistortion R :=
  ENNReal.ofReal_toReal h

theorem relationDistortionReal_le_iff {R : Set (X × Y)} {D : ℝ}
    (h : relationDistortion R ≠ ⊤) (hD : 0 ≤ D) :
    relationDistortionReal R ≤ D ↔
      ∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ D := by
  rw [← relationDistortion_le_ofReal_iff hD, ← ofReal_relationDistortionReal h,
    ENNReal.ofReal_le_ofReal_iff hD]

end Geo05
