import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D01_07
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.CompactAverage

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure ExpandedFA.Semigroups.Stone
open ExpandedFA.SpectralMeasure.BorelNormSpectrum MeasureTheory Filter
open scoped InnerProductSpace
namespace FourVolumeAnalysis.AN09
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : UnitaryGroup H)

private def orbitSet (x : H) := (fun t : ℝ => U.operators (-t) x) '' Set.Ici 0

private def boundedOrbits : Submodule ℂ H where
  carrier := {x | TotallyBounded (orbitSet U x)}
  zero_mem' := by
    apply (isCompact_singleton (x := (0 : H))).totallyBounded.subset
    rintro _ ⟨t, _, rfl⟩
    simp
  add_mem' := by
    intro x y hx hy
    change TotallyBounded (orbitSet U x) at hx
    change TotallyBounded (orbitSet U y) at hy
    have h := (hx.closure.isCompact_of_isClosed isClosed_closure).prod
      (hy.closure.isCompact_of_isClosed isClosed_closure)
    apply (h.image (continuous_fst.add continuous_snd)).totallyBounded.subset
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨(_, _), ⟨subset_closure ⟨t, ht, rfl⟩, subset_closure ⟨t, ht, rfl⟩⟩,
      (map_add (U.operators (-t)) x y).symm⟩
  smul_mem' := by
    intro c x hx
    change TotallyBounded (orbitSet U x) at hx
    have h := hx.closure.isCompact_of_isClosed isClosed_closure
    apply (h.image (continuous_const.smul continuous_id : Continuous (fun z : H => c • z))).totallyBounded.subset
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨_, subset_closure ⟨t, ht, rfl⟩, (map_smul (U.operators (-t)) c x).symm⟩

private theorem boundedOrbits_closed :
    (boundedOrbits U).topologicalClosure ≤ boundedOrbits U := by
  intro x hx
  change x ∈ closure (boundedOrbits U : Set H) at hx
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp hx _ (half_pos hε)
  obtain ⟨s, hs, hcov⟩ := Metric.totallyBounded_iff.mp
    (show TotallyBounded (orbitSet U y) from hy) _ (half_pos hε)
  refine ⟨s, hs, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨z, hz, hb⟩ := Set.mem_iUnion₂.mp (hcov ⟨t, ht, rfl⟩)
  refine Set.mem_iUnion₂.mpr ⟨z, hz, Metric.mem_ball.mpr ?_⟩
  apply lt_of_le_of_lt (dist_triangle _ (U.operators (-t) y) _)
  rw [(U.operators (-t)).isometry.dist_eq]
  exact (add_lt_add hd (Metric.mem_ball.mp hb)).trans_eq (add_halves ε)

private theorem pure_orbit (A : Operator ℂ H H) (hu : StoneSpec.formula A U) :
    purePointSubspace A ≤ boundedOrbits U := by
  obtain ⟨E, he, hU⟩ := hu
  have hs (r : ℝ) (x : H) : E {r} x ∈ boundedOrbits U := by
    have hr := measurableSet_singleton r
    let b := ({r} : Set ℝ).indicator (fun _ => (1 : ℂ))
    have hb : BM b := bounded_indicator _ hr (bounded_const _)
    have hc := (isCompact_closedBall (0 : ℂ) 1).image
      (continuous_id.smul (continuous_const (y := E {r} x)))
    apply hc.totallyBounded.subset
    rintro _ ⟨t, _, rfl⟩
    refine ⟨exponentialSymbol (-t) r, by simp [Metric.mem_closedBall, norm_exponentialSymbol], ?_⟩
    have hmul : exponentialSymbol (-t) * b = exponentialSymbol (-t) r • b := by
      funext s
      by_cases h : s = r
      · subst s
        simp [b]
      · simp [b, h]
    have eq : (U.operators (-t)).toLinearIsometry.toContinuousLinearMap * E {r} =
        exponentialSymbol (-t) r • E {r} := by
      have ht : (U.operators (-t)).toLinearIsometry.toContinuousLinearMap =
          E.spectralIntegral (exponentialSymbol (-t)) := hU _
      rw [ht, ← integral_indicator_one E _ hr, ← E.spectralIntegral_mul _ _
        (bounded_exponentialSymbol _) hb, hmul, E.spectralIntegral_smul _ _ hb]
    exact congrArg (fun T : H →L[ℂ] H => T x) eq.symm
  have ho : (boundedOrbits U)ᗮ ≤ continuousSubspace A := by
    intro y hy
    apply (mem_continuousSubspace A E he y).mpr
    intro r
    apply ext_inner_left ℂ
    intro x
    rw [inner_zero_right, ← E.inner_left _ (measurableSet_singleton r)]
    exact hy _ (hs r x)
  rw [← continuousSubspace_orthogonal]
  apply le_trans _ (boundedOrbits_closed U)
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  exact Submodule.orthogonal_le ho

private theorem continuous_orbit_zero (A : Operator ℂ H H) (ha : SymmetricSpec.selfAdjoint A)
    (hu : StoneSpec.formula A U) (x : H) (hc : x ∈ continuousSubspace A)
    (hx : x ∈ boundedOrbits U) : x = 0 := by
  classical
  by_contra hn
  have hp := half_pos (norm_pos_iff.mpr hn)
  obtain ⟨s, hs, hcov⟩ := Metric.totallyBounded_iff.mp
    (show TotallyBounded (orbitSet U x) from hx) _ hp
  let V := Submodule.span ℂ s
  let : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ hs
  let P := V.starProjection
  have hk : IsCompactOperator P :=
    (isCompactOperator_of_locallyCompactSpace_dom V.orthogonalProjectionOnto).clm_comp V.subtypeL
  have hav := (compactAverage A ha U hu x).mp hc P hk
  let c := (‖x‖ / 2) ^ 2
  have hpos : 0 < c := pow_pos hp _
  obtain ⟨T, ht, hT⟩ := ((hav.eventually (gt_mem_nhds hpos)).and
    (eventually_gt_atTop (0 : ℝ))).exists
  let f := fun t : ℝ => ‖P (U.operators (-t) x)‖ ^ 2
  have hf : Continuous f := (P.continuous.comp ((U.continuous_orbit x).comp continuous_neg)).norm.pow _
  have hl : (∫ _t in Set.Ioc 0 T, c) ≤ ∫ t in Set.Ioc 0 T, f t := by
    apply setIntegral_mono_on continuous_const.integrableOn_Ioc hf.integrableOn_Ioc measurableSet_Ioc
    intro t h
    let z := U.operators (-t) x
    obtain ⟨y, hy, hd⟩ := Set.mem_iUnion₂.mp (hcov (show z ∈ orbitSet U x from ⟨t, h.1.le, rfl⟩))
    have hd' : dist z (P z) < ‖x‖ / 2 := by
      rw [show P = V.starProjection from rfl, V.dist_starProjection_eq_infDist]
      exact lt_of_le_of_lt (Metric.infDist_le_dist_of_mem (show y ∈ V from Submodule.subset_span hy))
        (Metric.mem_ball.mp hd)
    rw [dist_eq_norm] at hd'
    have hz : ‖z‖ = ‖x‖ := (U.operators (-t)).norm_map _
    change (‖x‖ / 2) ^ 2 ≤ ‖P z‖ ^ 2
    exact pow_le_pow_left₀ hp.le (by linarith [norm_le_norm_sub_add z (P z)]) _
  rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hT.le, smul_eq_mul] at hl
  change (∫ t in Set.Ioc 0 T, f t) / T < c at ht
  rw [div_lt_iff₀ hT, mul_comm c T] at ht
  exact ht.not_ge hl

theorem rage : rageSpec.{u} := by
  intro H _ _ _ A ha U hu x
  refine ⟨compactAverage A ha U hu x, ?_, ?_⟩
  · intro hx
    have ht : TotallyBounded (orbitSet U x) := pure_orbit U A hu hx
    exact ht.closure.isCompact_of_isClosed isClosed_closure
  · intro hx
    have ht : x ∈ boundedOrbits U := hx.totallyBounded.subset subset_closure
    let C := continuousSubspace A
    let : CompleteSpace C := (purePointSubspace A).isClosed_orthogonal.completeSpace_coe
    have hm : x - C.starProjection x ∈ purePointSubspace A := by
      rw [← continuousSubspace_orthogonal]
      exact C.sub_starProjection_mem_orthogonal x
    have hb : C.starProjection x ∈ boundedOrbits U := by
      simpa using (boundedOrbits U).sub_mem ht (pure_orbit U A hu hm)
    have hz := continuous_orbit_zero U A ha hu _ (C.starProjection_apply_mem x) hb
    rwa [hz, sub_zero] at hm

end FourVolumeAnalysis.AN09
