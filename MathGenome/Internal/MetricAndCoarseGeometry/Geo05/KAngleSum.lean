import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KLowerAngles
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KAngleSum
import Batteries.Tactic.OpenPrivate

open Filter Set
open scoped Topology

namespace Geo05.AngleSum

open private exists_staysThrough_of_mem_nhds from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KLowerAngles
open private dist_point_point from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KHingeMono
open private comparisonAngle_straight from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KLowerSide

universe u

variable {X : Type u} [MetricSpace X] {p : X} {k : ℝ} {U : Set X}

theorem angleSum (hU : U ∈ 𝓝 p) (hcomp : CBBOn k U) (g h j : GeodesicGerm p) :
    germAngle k g h + germAngle k h j + germAngle k j g ≤ 2 * Real.pi := by
  refine Quotient.inductionOn₃ g h j ?_
  intro a b c
  change germAngle k a.toGerm b.toGerm + germAngle k b.toGerm c.toGerm +
    germAngle k c.toGerm a.toGerm ≤ 2 * Real.pi
  have hstay (d : GermRepresentative p) := exists_staysThrough_of_mem_nhds hU d
  have hlim (d e : GermRepresentative p) :=
    (LowerAngles.jointLimitWithin hcomp d e (hstay d) (hstay e)).1
  have hdiag : Tendsto (fun t : ℝ => (t, t)) (𝓝[>] 0) positiveArclengthPairs :=
    tendsto_id.prodMk tendsto_id
  have hevent (d e : GermRepresentative p) :=
    hdiag.eventually (eventually_admissible_hingeComparisonAngle k d e)
  have hmem (d : GermRepresentative p) : ∀ᶠ t in 𝓝[>] (0 : ℝ), d.point t ∈ U := by
    obtain ⟨r, hr⟩ := hstay d
    filter_upwards [Ioc_mem_nhdsGT hr.1.1] with t ht
    exact hr.2 t ⟨ht.1.le, ht.2⟩
  apply le_of_tendsto ((((hlim a b).comp hdiag).add ((hlim b c).comp hdiag)).add
    ((hlim c a).comp hdiag))
  filter_upwards [hevent a b, hevent b c, hevent c a, hmem a, hmem b, hmem c]
    with t hab hbc hca ha hb hc
  have hda : dist p (a.point t) = t :=
    (dist_comm _ _).trans (GermRepresentative.dist_point_base a ⟨hab.1.1.le, hab.1.2⟩)
  have hdb : dist p (b.point t) = t :=
    (dist_comm _ _).trans (GermRepresentative.dist_point_base b ⟨hbc.1.1.le, hbc.1.2⟩)
  have hdc : dist p (c.point t) = t :=
    (dist_comm _ _).trans (GermRepresentative.dist_point_base c ⟨hca.1.1.le, hca.1.2⟩)
  have hfour := hcomp p (a.point t) (b.point t) (c.point t) (mem_of_mem_nhds hU) ha hb hc
  rw [hda, hdb, hdc] at hfour
  exact hfour hab.2.2 hbc.2.2 hca.2.2

theorem angleEqPiOfDistAdd (a b : GermRepresentative p) {r s : ℝ}
    (hr : r ∈ Ioc 0 a.length) (hs : s ∈ Ioc 0 b.length)
    (hadd : dist (a.point r) (b.point s) = r + s) :
    germAngle k a.toGerm b.toGerm = Real.pi := by
  apply germAngle_eq ((hasGermAngle_toGerm_iff k a b Real.pi).2 ?_)
  have hrect : Ioc 0 r ×ˢ Ioc 0 s ∈ positiveArclengthPairs :=
    prod_mem_prod (Ioc_mem_nhdsGT hr.1) (Ioc_mem_nhdsGT hs.1)
  have hstraight : hingeComparisonAngle k a b =ᶠ[positiveArclengthPairs] fun _ => Real.pi := by
    filter_upwards [hrect, eventually_admissible_hingeComparisonAngle k a b] with st hst hadm
    have ha : st.1 ∈ Icc 0 a.length := ⟨hadm.1.1.le, hadm.1.2⟩
    have hb : st.2 ∈ Icc 0 b.length := ⟨hadm.2.1.1.le, hadm.2.1.2⟩
    have hleft := dist_point_point a ⟨hr.1.le, hr.2⟩ ha
    have hright := dist_point_point b hb ⟨hs.1.le, hs.2⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hst.1.2)] at hleft
    rw [abs_of_nonpos (sub_nonpos.mpr hst.2.2), neg_sub] at hright
    have hupper := dist_triangle_right (a.point st.1) (b.point st.2) p
    rw [GermRepresentative.dist_point_base a ha, GermRepresentative.dist_point_base b hb] at hupper
    have hlower : r + s ≤ (r - st.1) + (dist (a.point st.1) (b.point st.2) + (s - st.2)) := by
      calc
        r + s = dist (a.point r) (b.point s) := hadd.symm
        _ ≤ dist (a.point r) (a.point st.1) + dist (a.point st.1) (b.point s) :=
          dist_triangle _ _ _
        _ ≤ _ := by
          rw [hleft, ← hright]
          exact add_le_add_right (dist_triangle _ (b.point st.2) _) _
    have hd : dist (a.point st.1) (b.point st.2) = st.1 + st.2 := by linarith
    have hang := hadm.2.2
    rw [hd] at hang
    change KModels.comparisonAngle k st.1 st.2 (dist (a.point st.1) (b.point st.2)) = Real.pi
    rw [hd]
    exact comparisonAngle_straight hang.2.1 hang.2.2 hang.1
  exact (tendsto_congr' hstraight).2 tendsto_const_nhds

theorem angleEqPiOfOpposite (a b : GermRepresentative p) {r s : ℝ}
    (hr : r ∈ Ioc 0 a.length) (hs : s ∈ Ioc 0 b.length)
    (σ : Icc (-r) s → X) (hσ : Isometry σ)
    (ha : ∀ t (ht : t ∈ Icc 0 r),
      a.point t = σ ⟨-t, neg_le_neg ht.2, (neg_nonpos.mpr ht.1).trans hs.1.le⟩)
    (hb : ∀ t (ht : t ∈ Icc 0 s),
      b.point t = σ ⟨t, (neg_nonpos.mpr hr.1.le).trans ht.1, ht.2⟩) :
    germAngle k a.toGerm b.toGerm = Real.pi := by
  apply angleEqPiOfDistAdd a b hr hs
  rw [ha r ⟨hr.1.le, le_rfl⟩, hb s ⟨hs.1.le, le_rfl⟩, hσ.dist_eq]
  change dist (-r) s = r + s
  rw [Real.dist_eq, abs_of_nonpos (by linarith [hr.1, hs.1])]
  ring

end Geo05.AngleSum
