import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KLowerSide
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KHingeMono
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KLowerAngles

open Filter Set
open scoped Topology

namespace Geo05.LowerAngles

open HingeMono (staysThrough)
open KModels (AngleDefined)

universe u

variable {X : Type u} [MetricSpace X] {p : X} {k : ℝ} {U : Set X}

theorem shortenOn (hU : CBBOn k U) (a b : GermRepresentative p) {s t s' t' : ℝ}
    (ha : staysThrough U a s) (hb : staysThrough U b t)
    (hangle : AngleDefined k s t (dist (a.point s) (b.point t)))
    (hs' : 0 < s') (hss' : s' ≤ s) (ht' : 0 < t') (htt' : t' ≤ t) :
    AngleDefined k s' t' (dist (a.point s') (b.point t')) ∧
      hingeComparisonAngle k a b (s, t) ≤ hingeComparisonAngle k a b (s', t') :=
  HingeMono.shorten (lowerSideComparisonOn_of_cbbOn hU) a b ha hb hangle hs' hss' ht' htt'

theorem jointLimitOn (hU : CBBOn k U) (a b : GermRepresentative p) {s t : ℝ}
    (ha : staysThrough U a s) (hb : staysThrough U b t)
    (hangle : AngleDefined k s t (dist (a.point s) (b.point t))) :
    let θ := germAngle k a.toGerm b.toGerm
    HasHingeAngle k a b θ ∧ θ ∈ Icc 0 Real.pi ∧
      θ = sSup (hingeComparisonAngle k a b '' (Ioc 0 s ×ˢ Ioc 0 t)) ∧
      hingeComparisonAngle k a b (s, t) ≤ θ :=
  HingeMono.jointLimitOn (lowerSideComparisonOn_of_cbbOn hU) a b ha hb hangle

theorem jointLimitWithin (hU : CBBOn k U) (a b : GermRepresentative p)
    (ha : ∃ s, staysThrough U a s) (hb : ∃ t, staysThrough U b t) :
    let θ := germAngle k a.toGerm b.toGerm
    HasHingeAngle k a b θ ∧ HasGermAngle k a.toGerm b.toGerm θ ∧ θ ∈ Icc 0 Real.pi := by
  obtain ⟨hlim, hgerm⟩ := HingeMono.jointLimit (lowerSideComparisonOn_of_cbbOn hU) a b ha hb
  let : NeBot positiveArclengthPairs := by
    unfold positiveArclengthPairs GermSpec.positiveArclengthPairs
    infer_instance
  refine ⟨hlim, hgerm, isClosed_Icc.mem_of_tendsto hlim ?_⟩
  filter_upwards [eventually_admissible_hingeComparisonAngle k a b] with st hst
  exact KAngles.comparisonAngleMem hst.2.2

theorem jointLimitOfCBB (hX : CBB k X) (a b : GermRepresentative p) :
    let θ := germAngle k a.toGerm b.toGerm
    HasHingeAngle k a b θ ∧ θ ∈ Icc 0 Real.pi ∧
      ∀ {s t : ℝ}, s ∈ Ioc 0 a.length → t ∈ Ioc 0 b.length →
        AngleDefined k s t (dist (a.point s) (b.point t)) →
        hingeComparisonAngle k a b (s, t) ≤ θ := by
  have staysUniv (c : GermRepresentative p) {r : ℝ} (hr : r ∈ Ioc 0 c.length) :
      staysThrough (univ : Set X) c r :=
    ⟨hr, fun _ _ => mem_univ _⟩
  obtain ⟨hlim, _, hmem⟩ := jointLimitWithin hX a b
    ⟨a.length, staysUniv a ⟨a.length_pos, le_rfl⟩⟩
    ⟨b.length, staysUniv b ⟨b.length_pos, le_rfl⟩⟩
  refine ⟨hlim, hmem, ?_⟩
  intro s t hs ht hangle
  exact (jointLimitOn hX a b (staysUniv a hs) (staysUniv b ht) hangle).2.2.2

private theorem exists_staysThrough_of_mem_nhds (hU : U ∈ 𝓝 p) (a : GermRepresentative p) :
    ∃ s, staysThrough U a s := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let s := min a.length (ε / 2)
  have hs : 0 < s := lt_min a.length_pos (half_pos hε)
  have hsl : s ≤ a.length := min_le_left _ _
  refine ⟨s, ⟨hs, hsl⟩, fun r hr => hball ?_⟩
  rw [Metric.mem_ball, a.dist_point_base ⟨hr.1, hr.2.trans hsl⟩]
  exact hr.2.trans_lt ((min_le_right a.length (ε / 2)).trans_lt (half_lt_self hε))

theorem jointLimitOfCBBOnNhds (hU : U ∈ 𝓝 p) (hcomp : CBBOn k U)
    (g h : GeodesicGerm p) :
    let θ := germAngle k g h
    HasGermAngle k g h θ ∧ θ ∈ Icc 0 Real.pi := by
  refine Quotient.inductionOn₂ g h ?_
  intro a b
  exact (jointLimitWithin hcomp a b
    (exists_staysThrough_of_mem_nhds hU a) (exists_staysThrough_of_mem_nhds hU b)).2

theorem jointLimitOfLocallyCBB (hX : LocallyCBB k X)
    (p : X) (g h : GeodesicGerm p) :
    let θ := germAngle k g h
    HasGermAngle k g h θ ∧ θ ∈ Icc 0 Real.pi := by
  obtain ⟨U, hU, hcomp⟩ := hX p
  exact jointLimitOfCBBOnNhds hU hcomp g h

end Geo05.LowerAngles
