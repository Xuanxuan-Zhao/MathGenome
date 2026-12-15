import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KFirstVariation
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KSupplement
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KVariationEquality
import Batteries.Tactic.OpenPrivate

open Filter Set
open scoped Topology

namespace Geo05.KVariationEquality

open HingeMono (staysThrough)
open private point_length from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KFirstVariation

universe u

variable {X : Type u} [MetricSpace X] {p : X} {U : Set X}

/-- The four-point bound passes to these three germs using only their initial
portions in the comparison domain. -/
private theorem angleSumOn (hU : CBBOn 0 U) (a b c : GermRepresentative p)
    {r s t : ℝ} (ha : staysThrough U a r) (hb : staysThrough U b s)
    (hc : staysThrough U c t) :
    germAngle 0 a.toGerm b.toGerm + germAngle 0 b.toGerm c.toGerm +
      germAngle 0 c.toGerm a.toGerm ≤ 2 * Real.pi := by
  have hdiag : Tendsto (fun x : ℝ => (x, x)) (𝓝[>] 0) positiveArclengthPairs :=
    tendsto_id.prodMk tendsto_id
  have hab := (LowerAngles.jointLimitWithin hU a b ⟨r, ha⟩ ⟨s, hb⟩).1.comp hdiag
  have hbc := (LowerAngles.jointLimitWithin hU b c ⟨s, hb⟩ ⟨t, hc⟩).1.comp hdiag
  have hca := (LowerAngles.jointLimitWithin hU c a ⟨t, hc⟩ ⟨r, ha⟩).1.comp hdiag
  apply le_of_tendsto ((hab.add hbc).add hca)
  have hzero : a.point 0 = p := dist_eq_zero.mp
    (a.dist_point_base ⟨le_rfl, a.length_pos.le⟩)
  have hp : p ∈ U := hzero ▸ ha.2 0 ⟨le_rfl, ha.1.1.le⟩
  filter_upwards [Ioc_mem_nhdsGT ha.1.1, Ioc_mem_nhdsGT hb.1.1, Ioc_mem_nhdsGT hc.1.1,
    hdiag.eventually (eventually_admissible_hingeComparisonAngle 0 a b),
    hdiag.eventually (eventually_admissible_hingeComparisonAngle 0 b c),
    hdiag.eventually (eventually_admissible_hingeComparisonAngle 0 c a)]
    with x xar xbs xct xab xbc xca
  have hfour := hU p (a.point x) (b.point x) (c.point x) hp
    (ha.2 x ⟨xar.1.le, xar.2⟩) (hb.2 x ⟨xbs.1.le, xbs.2⟩) (hc.2 x ⟨xct.1.le, xct.2⟩)
  have hd (d : GermRepresentative p) (hx : x ∈ Ioc 0 d.length) :
      dist p (d.point x) = x :=
    (dist_comm _ _).trans (d.dist_point_base ⟨hx.1.le, hx.2⟩)
  rw [hd a xab.1, hd b xbc.1, hd c xca.1] at hfour
  exact hfour xab.2.2 xbc.2.2 xca.2.2

/-- First variation is exact when the two fixed endpoints lie on opposite
sides of the basepoint in one minimizing segment. -/
theorem firstVariationEqOn (hU : CBBOn 0 U) (a b c : GermRepresentative p)
    {r : ℝ} (ha : staysThrough U a r) (hb : staysThrough U b b.length)
    (hc : staysThrough U c c.length)
    (hadd : dist b.endpoint c.endpoint = b.length + c.length) :
    Tendsto (fun s => (dist b.endpoint (a.point s) - dist b.endpoint p) / s)
      (𝓝[>] (0 : ℝ)) (𝓝 (-Real.cos (germAngle 0 a.toGerm b.toGerm))) := by
  have hstraight : germAngle 0 b.toGerm c.toGerm = Real.pi := by
    apply AngleSum.angleEqPiOfDistAdd b c hb.1 hc.1
    rwa [point_length b, point_length c]
  have hsum := angleSumOn hU a b c ha hb hc
  have hab := (LowerAngles.jointLimitWithin hU a b ⟨r, ha⟩ ⟨b.length, hb⟩).2.1
  have hac := (LowerAngles.jointLimitWithin hU a c ⟨r, ha⟩ ⟨c.length, hc⟩).2.1
  have hbc := (LowerAngles.jointLimitWithin hU b c ⟨b.length, hb⟩ ⟨c.length, hc⟩).2.1
  have hsymm := germAngle_eq (KAngleTriangle.hasGermAngle_comm.mp hac)
  have htri := KAngleTriangle.angle_triangle (KAngleTriangle.hasGermAngle_comm.mp hab) hac hbc
  rw [hstraight, hsymm] at hsum
  rw [hstraight] at htri
  have hsupp : germAngle 0 a.toGerm c.toGerm = Real.pi - germAngle 0 a.toGerm b.toGerm :=
    by linarith

  obtain ⟨ηb, _, hlimb, hub⟩ := FirstVariation.firstVariationOn hU a b ha hb
  obtain ⟨ηc, _, hlimc, huc⟩ := FirstVariation.firstVariationOn hU a c ha hc
  have hn : 0 ≤ -Real.cos ηb + -Real.cos ηc := by
    apply ge_of_tendsto (hlimb.add hlimc)
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with s hs
    have htriangle := dist_triangle b.endpoint (a.point s) c.endpoint
    rw [hadd, dist_comm (a.point s) c.endpoint] at htriangle
    have hbaseb : dist b.endpoint p = b.length := dist_comm _ _
    have hbasec : dist c.endpoint p = c.length := dist_comm _ _
    rw [← add_div, hbaseb, hbasec]
    exact div_nonneg (by linarith) (le_of_lt hs)
  change -Real.cos ηc ≤ -Real.cos (germAngle 0 a.toGerm c.toGerm) at huc
  change -Real.cos ηb ≤ -Real.cos (germAngle 0 a.toGerm b.toGerm) at hub
  rw [hsupp, Real.cos_pi_sub, neg_neg] at huc
  have hvalue : -Real.cos ηb = -Real.cos (germAngle 0 a.toGerm b.toGerm) := by
    linarith
  rwa [hvalue] at hlimb

/-- A minimizing extension supplies the distance additivity used by first variation. -/
theorem firstVariationEqOfExtensionOn (hU : CBBOn 0 U) (a b c : GermRepresentative p)
    {r : ℝ} (ha : staysThrough U a r) (hb : staysThrough U b b.length)
    (hc : staysThrough U c c.length) (σ : Icc (-c.length) b.length → X) (hσ : Isometry σ)
    (hleft : ∀ t (ht : t ∈ Icc 0 c.length),
      c.point t = σ ⟨-t, neg_le_neg ht.2, (neg_nonpos.mpr ht.1).trans b.length_pos.le⟩)
    (hright : ∀ t (ht : t ∈ Icc 0 b.length),
      b.point t = σ ⟨t, (neg_nonpos.mpr c.length_pos.le).trans ht.1, ht.2⟩) :
    Tendsto (fun s => (dist b.endpoint (a.point s) - dist b.endpoint p) / s)
      (𝓝[>] (0 : ℝ)) (𝓝 (-Real.cos (germAngle 0 a.toGerm b.toGerm))) := by
  apply firstVariationEqOn hU a b c ha hb hc
  rw [← point_length b, ← point_length c, hright b.length ⟨b.length_pos.le, le_rfl⟩,
    hleft c.length ⟨c.length_pos.le, le_rfl⟩, hσ.dist_eq]
  change dist b.length (-c.length) = b.length + c.length
  rw [Real.dist_eq, sub_neg_eq_add]
  exact abs_of_nonneg (add_nonneg b.length_pos.le c.length_pos.le)

end Geo05.KVariationEquality
