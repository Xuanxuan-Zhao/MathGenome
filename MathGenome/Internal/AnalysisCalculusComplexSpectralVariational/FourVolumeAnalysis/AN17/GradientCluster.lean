import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.GradientCluster
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
open Filter Topology Metric MeasureTheory Set
open scoped RealInnerProductSpace
noncomputable section
namespace FourVolumeAnalysis.AN17
abbrev GradientCluster.gradientLimits : gradientLimitsType := AN17.gradientLimits
variable {n : ℕ}
local notation "V" n:arg => EuclideanSpace ℝ (Fin n)

variable {U : Set (V n)} {f : (V n) → ℝ} {x : (V n)}

private theorem closed_limits : IsClosed (gradientLimits U f x) := by
  let S : Set ((V n) × (V n)) := {z | z.1 ∈ U ∧ DifferentiableAt ℝ f z.1 ∧ gradient f z.1 = z.2}
  have eq : gradientLimits U f x = (fun p => (x,p)) ⁻¹' closure S := by
    ext p
    change _ ↔ (x,p) ∈ closure S
    rw [mem_closure_iff_seq_limit]
    constructor
    · rintro ⟨y, hy, ht, hg⟩
      exact ⟨_, fun j => ⟨(hy j).1, (hy j).2, rfl⟩, ht.prodMk_nhds hg⟩
    · rintro ⟨z, hz, ht⟩
      exact ⟨fun j => (z j).1, fun j => ⟨(hz j).1, (hz j).2.1⟩, (continuous_fst.tendsto (x,p)).comp ht,
        ((continuous_snd.tendsto (x,p)).comp ht).congr (fun j => (hz j).2.2.symm)⟩
  rw [eq]
  exact isClosed_closure.preimage (continuous_const.prodMk continuous_id)

private theorem extract_limit {K : ℝ} {S : Set (V n)} (hs : IsClosed S)
    (h : ∀ r : ℝ, 0 < r → ∃ y ∈ U, DifferentiableAt ℝ f y ∧ y ∈ ball x r ∧
      ‖gradient f y‖ ≤ K ∧ gradient f y ∈ S) :
    ∃ p ∈ gradientLimits U f x, p ∈ S := by
  have hc : x ∈ closure {y | y ∈ U ∧ DifferentiableAt ℝ f y ∧
      ‖gradient f y‖ ≤ K ∧ gradient f y ∈ S} := by
    apply Metric.mem_closure_iff.mpr
    intro r hr
    obtain ⟨y, hy, hd, hb, hk, hm⟩ := h r hr
    exact ⟨y, ⟨hy, hd, hk, hm⟩, (dist_comm x y).trans_lt hb⟩
  obtain ⟨y, hy, ht⟩ := mem_closure_iff_seq_limit.mp hc
  obtain ⟨p, _, φ, hφ, hp⟩ := (isCompact_closedBall (0 : (V n)) K).tendsto_subseq
    (x := fun i => gradient f (y i)) (fun i => by
      rw [mem_closedBall, dist_zero_right]
      exact (hy i).2.2.1)
  exact ⟨p, ⟨y ∘ φ, fun j => ⟨(hy (φ j)).1, (hy (φ j)).2.1⟩, ht.comp hφ.tendsto_atTop, hp⟩,
    hs.mem_of_tendsto hp (Eventually.of_forall fun j => (hy (φ j)).2.2.2)⟩

private theorem clarke_bound (hU : IsOpen U) (hf : LocallyLipschitzOn U f) (hx : x ∈ U)
    {p : V n} (hp : p ∈ gradientLimits U f x) (d : V n) :
    ⟪p,d⟫ ≤ clarkeDerivative U hU f hf x hx d := by
  obtain ⟨K, s, hs, hl⟩ := hf hx
  rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hx)] at hs
  let A : Set (V n × ℝ) := {z | 0 < z.2 ∧ z.1 ∈ U ∧ z.1 + z.2 • d ∈ U}
  let q := fun z : V n × ℝ => (f (z.1 + z.2 • d) - f z.1) / z.2
  have he : Tendsto (fun z : V n × ℝ => z.1 + z.2 • d) (𝓝 (x, (0 : ℝ))) (𝓝 x) := by
    have hc : Continuous (fun z : V n × ℝ => z.1 + z.2 • d) := by fun_prop
    simpa using hc.tendsto (x, (0 : ℝ))
  have hb : IsBoundedUnder (· ≤ ·) (𝓝[A] (x, (0 : ℝ))) q := by
    refine ⟨(K : ℝ) * ‖d‖, ?_⟩
    change ∀ᶠ z in 𝓝[A] (x, (0 : ℝ)), q z ≤ _
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [he.eventually hs, (continuous_fst.tendsto (x, (0 : ℝ))).eventually hs]
      with z hz hy ha
    have h := hl.dist_le_mul _ hz _ hy
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ha.1] at h
    apply (div_le_iff₀ ha.1).mpr
    exact (le_abs_self _).trans (h.trans_eq (by ring))
  change _ ≤ limsup q (𝓝[A] (x, (0 : ℝ)))
  by_contra! h
  obtain ⟨b, hb₁, hb₂⟩ := exists_between h
  obtain ⟨s', hs', hq⟩ := _root_.mem_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (eventually_lt_of_limsup_lt hb₁ hb))
  rcases hp with ⟨y, hy, ht, hg⟩
  obtain ⟨j, hj, hj'⟩ := ((ht.prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ)))).eventually
    (hq.1.mem_nhds hq.2) |>.and ((hg.inner tendsto_const_nhds).eventually
      (lt_mem_nhds hb₂))).exists
  have hl' := ((hy j).2.hasFDerivAt.hasLineDerivAt d).tendsto_slope_zero.mono_left
    (nhdsGT_le_nhdsNE _)
  rw [← inner_gradient_left] at hl'
  have ht' : Tendsto (fun t : ℝ => (y j,t)) (𝓝[>] 0) (𝓝 (y j, (0 : ℝ))) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  have hu : Tendsto (fun t : ℝ => y j + t • d) (𝓝[>] 0) (𝓝 (y j)) := by
    have hc : Continuous (fun t : ℝ => y j + t • d) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  obtain ⟨t, hts, htu, htq, htpos⟩ := ((ht'.eventually (hq.1.mem_nhds hj)).and
    ((hu.eventually (hU.mem_nhds (hy j).1)).and
      ((hl'.eventually (lt_mem_nhds hj')).and self_mem_nhdsWithin))).exists
  have hlt : q (y j,t) < b := hs' hts ⟨htpos, (hy j).1, htu⟩
  exact hlt.not_ge (by simpa [q, div_eq_inv_mul, smul_eq_mul] using htq.le)

theorem gradientCluster : gradientClusterStatement := by
  intro n U hU f hf x hx
  obtain ⟨K, s, hs, hl⟩ := hf hx
  rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hx)] at hs
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hs (hU.mem_nhds hx))
  have lip := hl.mono (show ball x R ⊆ s from fun y hy => (hsub hy).1)
  have bound : ∀ y ∈ ball x R, ‖gradient f y‖ ≤ (K : ℝ) := by
    intro y hy
    simpa [gradient] using norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hy) lip
  have ne : (gradientLimits U f x).Nonempty := by
    suffices ∃ p ∈ gradientLimits U f x, p ∈ (univ : Set (V n)) from
      ⟨this.choose, this.choose_spec.1⟩
    apply extract_limit (K := K) isClosed_univ
    intro r hr
    have hpos := (isOpen_ball.inter isOpen_ball).measure_pos volume
      (show (ball x R ∩ ball x r).Nonempty from ⟨x, mem_ball_self hR, mem_ball_self hr⟩)
    obtain ⟨y, ⟨hy, hyr⟩, hd⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
      (ae_restrict_of_ae (lip.ae_differentiableWithinAt_of_mem (μ := volume)))
    exact ⟨y, (hsub hy).2, (hd hy).differentiableAt (isOpen_ball.mem_nhds hy), hyr,
      bound y hy, mem_univ _⟩
  have comp : IsCompact (gradientLimits U f x) := by
    apply (isCompact_closedBall (0 : V n) (K : ℝ)).of_isClosed_subset closed_limits
    rintro p ⟨y, _, ht, hg⟩
    rw [mem_closedBall, dist_zero_right]
    exact le_of_tendsto hg.norm ((ht.eventually (ball_mem_nhds x hR)).mono
      fun i hi => bound _ hi)
  refine ⟨ne, comp, ?_⟩
  intro d
  have cp : Continuous (fun p : V n => ⟪p,d⟫) := continuous_id.inner continuous_const
  obtain ⟨p, hp, hm⟩ := comp.exists_isMaxOn ne cp.continuousOn
  refine ⟨⟪p,d⟫, ⟨⟨p, hp, rfl⟩, ?_⟩, ?_, clarke_bound hU hf hx hp d⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact isMaxOn_iff.mp hm q hq
  obtain ⟨y, hy, ht, hg⟩ := hp
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds hR)] with r hr hrR
    obtain ⟨i, hi, hi'⟩ := ((ht.eventually (ball_mem_nhds x (show 0 < r from hr))).and
      ((cp.continuousAt.tendsto.comp hg).eventually (lt_mem_nhds ha))).exists
    refine lt_csSup_of_lt ?_ ⟨y i, ⟨(hy i).1, (hy i).2, hi⟩, rfl⟩ hi'
    refine ⟨(K : ℝ) * ‖d‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (bound z (ball_subset_ball (le_of_lt hrR) hz.2.2))
        (norm_nonneg _)))
  · intro b hb
    obtain ⟨a, ha, hab⟩ := exists_between hb
    have hu : ∃ r : ℝ, 0 < r ∧ ∀ z ∈ U, DifferentiableAt ℝ f z → z ∈ ball x r →
        ⟪gradient f z,d⟫ ≤ a := by
      by_contra! h
      obtain ⟨q, hq, hqa⟩ : ∃ q ∈ gradientLimits U f x, a ≤ ⟪q,d⟫ := by
        apply extract_limit (K := K) (S := {q | a ≤ ⟪q,d⟫}) (isClosed_le continuous_const cp)
        intro r hr
        obtain ⟨z, hz, hd, hzR, hza⟩ := h (min r R) (lt_min hr hR)
        exact ⟨z, hz, hd, ball_subset_ball (min_le_left _ _) hzR,
          bound z (ball_subset_ball (min_le_right _ _) hzR), hza.le⟩
      exact ha.not_ge (hqa.trans (isMaxOn_iff.mp hm q hq))
    obtain ⟨δ, hδ, hδ'⟩ := hu
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds hδ)] with r hr hrδ
    apply lt_of_le_of_lt _ hab
    apply csSup_le
    · obtain ⟨i, hi⟩ := (ht.eventually (ball_mem_nhds x (show 0 < r from hr))).exists
      exact ⟨_, y i, ⟨(hy i).1, (hy i).2, hi⟩, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact hδ' z hz.1 hz.2.1 (ball_subset_ball (le_of_lt hrδ) hz.2.2)

end FourVolumeAnalysis.AN17
