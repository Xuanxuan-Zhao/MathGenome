import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Segments
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KModels
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KGerms

/-! Geodesic germs and representative independence of the joint angle. -/

open Filter Set
open scoped Topology ENNReal

noncomputable section

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X] {p : X}

abbrev GermRepresentative (p : X) := GermSpec.GermRepresentative p
abbrev GermRepresentative.length (a : GermRepresentative p) := GermSpec.GermRepresentative.length a
abbrev GermRepresentative.point (a : GermRepresentative p) := GermSpec.GermRepresentative.point a
abbrev SameGerm (a b : GermRepresentative p) := GermSpec.SameGerm a b
abbrev GeodesicGerm (p : X) := GermSpec.GeodesicGerm p
abbrev GermRepresentative.toGerm (a : GermRepresentative p) := GermSpec.GermRepresentative.toGerm a
abbrev positiveArclengthPairs := GermSpec.positiveArclengthPairs

abbrev hingeComparisonAngle (k : ℝ) (a b : GermRepresentative p) :=
  GermSpec.hingeComparisonAngle k a b

abbrev HasHingeAngle (k : ℝ) (a b : GermRepresentative p) :=
  GermSpec.HasHingeAngle k a b

abbrev HasGermAngle (k : ℝ) (g h : GeodesicGerm p) :=
  GermSpec.HasGermAngle k g h

abbrev germAngle (k : ℝ) (g h : GeodesicGerm p) := GermSpec.germAngle k g h

theorem GermRepresentative.toGerm_eq_iff (a b : GermRepresentative p) :
    a.toGerm = b.toGerm ↔ SameGerm a b :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := GermSpec.germSetoid p) h⟩

theorem GermRepresentative.dist_point_base (a : GermRepresentative p) {s : ℝ}
    (hs : s ∈ Icc 0 a.length) : dist (a.point s) p = s := by
  change dist (if h : s ∈ Icc 0 a.length then a.segment.val ⟨s, h⟩ else p) p = s
  rw [dite_eq_left hs]
  calc
    dist (a.segment.val ⟨s, hs⟩) p =
        dist (a.segment.val ⟨s, hs⟩) (a.segment.val (SegmentSpec.arcStart p a.endpoint)) :=
      congrArg (dist (a.segment.val ⟨s, hs⟩)) a.segment.property.2.1.symm
    _ = s := by
      rw [a.segment.property.1.dist_eq]
      change dist s (0 : ℝ) = s
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]

/-- On a sufficiently small positive rectangle, both segments and the
strict model-perimeter condition are available. -/
theorem eventually_admissible_hingeComparisonAngle (k : ℝ) (a b : GermRepresentative p) :
    ∀ᶠ st in positiveArclengthPairs,
      st.1 ∈ Ioc 0 a.length ∧ st.2 ∈ Ioc 0 b.length ∧
        KModels.AngleDefined k st.1 st.2 (dist (a.point st.1) (b.point st.2)) := by
  let r := if 0 < k then Real.pi / Real.sqrt k / 3 else 1
  have hr : 0 < r := by
    by_cases hk : 0 < k
    · simpa only [r, ite_eq_left hk] using
        div_pos (div_pos Real.pi_pos (Real.sqrt_pos.2 hk)) (show (0 : ℝ) < 3 by norm_num)
    · simpa only [r, ite_eq_right hk] using (zero_lt_one : (0 : ℝ) < 1)
  have hrect : Ioc 0 (min a.length r) ×ˢ Ioc 0 (min b.length r) ∈ positiveArclengthPairs :=
    prod_mem_prod (Ioc_mem_nhdsGT (lt_min a.length_pos hr))
      (Ioc_mem_nhdsGT (lt_min b.length_pos hr))
  filter_upwards [hrect] with st hst
  have hs : st.1 ∈ Ioc 0 a.length := ⟨hst.1.1, (le_min_iff.mp hst.1.2).1⟩
  have ht : st.2 ∈ Ioc 0 b.length := ⟨hst.2.1, (le_min_iff.mp hst.2.2).1⟩
  have hsp := a.dist_point_base (s := st.1) ⟨hs.1.le, hs.2⟩
  have htp := b.dist_point_base (s := st.2) ⟨ht.1.le, ht.2⟩
  refine ⟨hs, ht, ?_, hs.1, ht.1⟩
  apply (KModels.admissibleLengths_iff _ _ _ _).2
  have hc := dist_triangle_right (a.point st.1) (b.point st.2) p
  rw [hsp, htp] at hc
  refine ⟨hs.1.le, ht.1.le, dist_nonneg, ?_, ?_, hc, ?_⟩
  · have h := dist_triangle_right (a.point st.1) p (b.point st.2)
    rwa [dist_comm p (b.point st.2), hsp, htp, add_comm] at h
  · have h := dist_triangle_right (b.point st.2) p (a.point st.1)
    rwa [dist_comm p (a.point st.1), dist_comm (b.point st.2) (a.point st.1), hsp, htp, add_comm] at h
  by_cases hk : 0 < k
  · have hR : 0 < Real.pi / Real.sqrt k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk)
    have hD : KModels.D k = ENNReal.ofReal (Real.pi / Real.sqrt k) := ite_eq_left hk
    rw [hD, two_mul, ← ENNReal.ofReal_add hR.le hR.le]
    apply (ENNReal.ofReal_lt_ofReal_iff (add_pos hR hR)).2
    have hs' := (le_min_iff.mp hst.1.2).2
    have ht' := (le_min_iff.mp hst.2.2).2
    dsimp [r] at hs' ht'
    rw [ite_eq_left hk] at hs' ht'
    linarith
  · have hD : KModels.D k = ⊤ := ite_eq_right hk
    simp [hD]

theorem eventuallyEq_hingeComparisonAngle (k : ℝ) {a a' b b' : GermRepresentative p}
    (ha : SameGerm a a') (hb : SameGerm b b') :
    hingeComparisonAngle k a b =ᶠ[positiveArclengthPairs] hingeComparisonAngle k a' b' := by
  obtain ⟨r, hr, _, _, hra⟩ := ha
  obtain ⟨s, hs, _, _, hsb⟩ := hb
  have hrect : Ioc 0 r ×ˢ Ioc 0 s ∈ positiveArclengthPairs :=
    prod_mem_prod (Ioc_mem_nhdsGT hr) (Ioc_mem_nhdsGT hs)
  filter_upwards [hrect] with st hst
  simp only [hingeComparisonAngle, GermSpec.hingeComparisonAngle,
    hra st.1 ⟨hst.1.1.le, hst.1.2⟩, hsb st.2 ⟨hst.2.1.le, hst.2.2⟩]

theorem hasGermAngle_toGerm_iff (k : ℝ) (a b : GermRepresentative p) (θ : ℝ) :
    HasGermAngle k a.toGerm b.toGerm θ ↔ HasHingeAngle k a b θ := by
  have ha : SameGerm (Quotient.out (s := GermSpec.germSetoid p) a.toGerm) a :=
    Quotient.exact (Quotient.out_eq a.toGerm)
  have hb : SameGerm (Quotient.out (s := GermSpec.germSetoid p) b.toGerm) b :=
    Quotient.exact (Quotient.out_eq b.toGerm)
  exact tendsto_congr' (eventuallyEq_hingeComparisonAngle k ha hb)

theorem germAngle_eq {k : ℝ} {g h : GeodesicGerm p} {θ : ℝ}
    (hθ : HasGermAngle k g h θ) : germAngle k g h = θ := by
  have hex : ∃ v, HasGermAngle k g h v := ⟨θ, hθ⟩
  have : NeBot positiveArclengthPairs := by
    unfold positiveArclengthPairs GermSpec.positiveArclengthPairs
    infer_instance
  rw [germAngle, GermSpec.germAngle, dite_eq_left hex]
  exact tendsto_nhds_unique (Classical.choose_spec hex) hθ

end Geo05
