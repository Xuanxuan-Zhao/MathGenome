import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KEndpointHomeo
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KChartLengths
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.PathOps
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.LengthLaws
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KGlobalJoins
import Batteries.Tactic.OpenPrivate

/-! Global minimizing segments in the simply connected case of Cartan–Hadamard. -/

open Set unitInterval
open scoped ENNReal

namespace Geo05.KGlobalJoins

open LocalGeodesic (endpoint)
open KChartLengths (length existsChartWithLengthEstimate)
open private interval_induction from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KLocalJoins

universe u

variable {X : Type u} [MetricSpace X] {o y : X}

private def asPath (c : LocalGeodesic o) : Path o (endpoint c) :=
  ⟨c.val, c.property.1, rfl⟩

private theorem length_eq_speed (c : LocalGeodesic o) {v : ℝ}
    (hv : IsLocalGeodesicWithSpeed c.val v) : length c = v := by
  change (pathLength (asPath c)).toReal = v
  rw [KLocalJoins.length (asPath c) hv, ENNReal.toReal_ofReal hv.1]

private theorem length_constant (o : X) : length (LocalGeodesic.constant o) = 0 := by
  exact length_eq_speed _ ⟨le_rfl, fun _ => ⟨1, zero_lt_one, by intros; simp [LocalSegmentSpec.LocalGeodesic.constant]⟩⟩

/-- Along the lift of a competitor, the change in the length of the local
geodesic is bounded by the length of the corresponding competitor subarc. -/
private theorem length_change_le [CompleteSpace X] (hX : Specs.Geo05.Intrinsic.lengthSpaceValue X)
    (hcat : LocalUpperSpec.locallyCATZero X) (p : Path o y)
    (l : C(I, LocalGeodesic o)) (hl : ∀ t, endpoint (l t) = p t) :
    ∀ s t : I, s ≤ t →
      edist (length (l s)) (length (l t)) ≤ curveLength p.extend (s : ℝ) (t : ℝ) := by
  choose r hr hchart hlength using fun a : I => existsChartWithLengthEstimate hX hcat (l a)
  let U (a : I) := l ⁻¹' Metric.ball (l a) (r a)
  obtain ⟨δ, hδ, hcover⟩ := lebesgue_number_lemma_of_metric (c := U) isCompact_univ
    (fun _ => Metric.isOpen_ball.preimage l.continuous)
    (fun a _ => mem_iUnion.mpr ⟨a, Metric.mem_ball_self (hr a)⟩)
  apply interval_induction (fun s t =>
    edist (length (l s)) (length (l t)) ≤ curveLength p.extend (s : ℝ) (t : ℝ)) hδ
  · intro s t hst hshort
    obtain ⟨a, ha⟩ := hcover s (mem_univ s)
    have hs : l s ∈ Metric.closedBall (l a) (r a) :=
      Metric.ball_subset_closedBall (ha (Metric.mem_ball_self hδ))
    have ht : l t ∈ Metric.closedBall (l a) (r a) :=
      Metric.ball_subset_closedBall (ha (by simpa only [Metric.mem_ball, dist_comm] using hshort))
    calc
      edist (length (l s)) (length (l t)) ≤ edist (p s) (p t) := by
        rw [← hl s, ← hl t, edist_dist, edist_dist, Real.dist_eq]
        exact ENNReal.ofReal_le_ofReal (hlength a (l s) hs (l t) ht)
      _ ≤ curveLength p.extend (s : ℝ) (t : ℝ) := by
        simpa only [p.extend_extends' s, p.extend_extends' t] using
          edist_le_curveLength p.extend (show (s : ℝ) ≤ (t : ℝ) from hst)
  · intro s m t hsm hmt h₁ h₂
    rw [curveLength_add p.extend (show (s : ℝ) ≤ (m : ℝ) from hsm)
      (show (m : ℝ) ≤ (t : ℝ) from hmt)]
    exact (edist_triangle ..).trans (add_le_add h₁ h₂)

private theorem length_le_pathLength [CompleteSpace X] (hX : Specs.Geo05.Intrinsic.lengthSpaceValue X)
    (hcat : LocalUpperSpec.locallyCATZero X) (e : LocalGeodesic o ≃ₜ X)
    (he : ∀ c, e c = endpoint c) (c : LocalGeodesic o) (p : Path o (endpoint c)) :
    ENNReal.ofReal (length c) ≤ pathLength p := by
  let l : C(I, LocalGeodesic o) := ⟨e.symm ∘ p, e.symm.continuous.comp p.continuous⟩
  have hl (t : I) : endpoint (l t) = p t := by
    rw [← he]
    exact e.apply_symm_apply (p t)
  have h₀ : l 0 = LocalGeodesic.constant o := by
    apply e.injective
    rw [he, he, hl, p.source]
    rfl
  have h₁ : l 1 = c := by
    apply e.injective
    rw [he, he, hl, p.target]
  have h := length_change_le hX hcat p l hl 0 1 (by simp)
  obtain ⟨v, hv⟩ := c.property.2
  have hc : 0 ≤ length c := (length_eq_speed c hv).symm ▸ hv.1
  change edist (length (l 0)) (length (l 1)) ≤ pathLength p at h
  simpa only [h₀, h₁, length_constant, edist_dist, Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg hc] using h

/-- The endpoint distance is the full length of every based local geodesic. -/
theorem length_eq_dist : GlobalJoinsSpec.length_eq_dist.{u} := by
  intro X _ _ _ hX hcat o c
  obtain ⟨e, he⟩ := KEndpointHomeo.endpointHomeomorph hX hcat o
  have hupper : ENNReal.ofReal (length c) ≤ edist o (endpoint c) := by
    rw [← hX o (endpoint c)]
    apply le_sInf
    rintro _ ⟨a, b, γ, hγ, hx, hy, rfl⟩
    let q := normalizePath γ hγ.1 hγ.2
    have hp := length_le_pathLength hX hcat e he c (q.cast hx.symm hy.symm)
    rwa [pathLength, Path.extend_cast, ← pathLength, pathLength_normalizePath] at hp
  obtain ⟨v, hv⟩ := c.property.2
  have hlower : edist o (endpoint c) ≤ ENNReal.ofReal v := by
    have h := edist_le_curveLength (asPath c).extend (show (0 : ℝ) ≤ 1 from zero_le_one)
    rwa [Path.extend_zero, Path.extend_one, ← pathLength, KLocalJoins.length (asPath c) hv] at h
  rw [length_eq_speed c hv, edist_dist] at hupper
  rw [edist_dist] at hlower
  exact (length_eq_speed c hv).trans <|
    (ENNReal.ofReal_eq_ofReal_iff hv.1 dist_nonneg).mp (le_antisymm hupper hlower)

/-- A constant-speed based local geodesic is globally minimizing. -/
theorem isGeodesicSegment : GlobalJoinsSpec.isGeodesicSegment.{u} := by
  intro X _ _ _ hX hcat o c
  obtain ⟨v, hv⟩ := c.property.2
  have hdist : v = dist o (endpoint c) :=
    (length_eq_speed c hv).symm.trans (length_eq_dist hX hcat c)
  exact SegmentLaws.isGeodesicSegment_of_lipschitz (asPath c)
    (L := ⟨v, hv.1⟩) (KLocalJoins.lipschitz hv) hdist

private def asLocalGeodesic (p : GeodesicSegment o y) : LocalGeodesic o :=
  ⟨p.val.toContinuousMap, p.val.source, ⟨dist o y, dist_nonneg,
    fun _ => ⟨1, zero_lt_one, fun s t _ _ => by
      exact (p.property s t).trans (mul_comm ..)⟩⟩⟩

/-- The unique normalized segment from the origin varies continuously in the uniform metric. -/
theorem existsContinuousSegments : GlobalJoinsSpec.existsContinuousSegments.{u} := by
  intro X _ _ _ hX hcat o
  obtain ⟨e, he⟩ := KEndpointHomeo.endpointHomeomorph hX hcat o
  refine ⟨⟨Subtype.val ∘ e.symm, continuous_subtype_val.comp e.symm.continuous⟩, fun y => ?_⟩
  have hy : endpoint (e.symm y) = y := (he _).symm.trans (e.apply_symm_apply y)
  refine ⟨⟨⟨(asPath (e.symm y)).cast rfl hy.symm, ?_⟩, rfl⟩, fun p => ?_⟩
  · intro s t
    change dist ((e.symm y).val s) ((e.symm y).val t) = _
    simpa only [hy, Subtype.dist_eq, Real.dist_eq] using
      isGeodesicSegment hX hcat (e.symm y) s t
  · have hp : asLocalGeodesic p = e.symm y := by
      apply e.injective
      rw [he, e.apply_symm_apply]
      exact p.val.target
    exact congrArg Subtype.val hp

end Geo05.KGlobalJoins
