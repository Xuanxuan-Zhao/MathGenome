import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HStoppedPaths
import Mathlib.Topology.Metrizable.Real
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Ascoli

/-! Compactness of the space of stopped arclength paths. -/

namespace Geo05.StoppedPath

open Filter Set TopologicalSpace Topology
open StoppedPathSpec (Time zeroTime clip clip_top clip_finite clip_zero clip_nonneg)
open scoped ENNReal Topology

variable {X : Type*} [MetricSpace X] {o : X}

private theorem continuous_clip (t : Time) : Continuous (fun L => clip L t) :=
  ENNReal.continuous_truncateToReal ENNReal.ofReal_ne_top

private theorem clip_lipschitz (L : ℝ≥0∞) : LipschitzWith 1 (clip L) := by
  have hval : LipschitzWith 1 (Subtype.val : Time → ℝ) :=
    isometry_subtype_coe.lipschitzWith
  by_cases h : L = ⊤
  · rw [show clip L = Subtype.val by funext t; rw [h, clip_top]]
    exact hval
  · rw [show clip L = (fun t : Time => min t.val L.toReal) by funext t; exact clip_finite h t]
    exact hval.min_const L.toReal

private theorem lipschitz_of_distance_eq {L : ℝ≥0∞} {f : Time → X}
    (h : ∀ s t, dist (f s) (f t) = |clip L s - clip L t|) : LipschitzWith 1 f := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [h s t, ← Real.dist_eq]
  exact (clip_lipschitz L).dist_le_mul s t

private theorem tendsto_curve_of_pointwise {ι : Type*} {l : Filter ι}
    {F : ι → C(Time, X)} {f : C(Time, X)}
    (hlip : ∀ i, LipschitzWith 1 (F i))
    (h : ∀ t, Tendsto (fun i => F i t) l (𝓝 (f t))) : Tendsto F l (𝓝 f) := by
  have he : UniformEquicontinuous (fun i => (F i : Time → X)) := by
    rw [Metric.uniformity_basis_dist.uniformEquicontinuous_iff
      Metric.uniformity_basis_dist]
    intro ε hε
    refine ⟨ε, hε, ?_⟩
    intro x y hxy i
    exact (by simpa using (hlip i).dist_le_mul x y : dist (F i x) (F i y) ≤ dist x y)
      |>.trans_lt hxy
  apply ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isInducing.tendsto_nhds_iff.mpr
  have hc : ⋃₀ {K : Set Time | IsCompact K} = univ :=
    eq_univ_of_forall fun t => mem_sUnion_of_mem (mem_singleton t) isCompact_singleton
  exact (EquicontinuousOn.tendsto_uniformOnFun_iff_pi (fun _ hK => hK) hc
    (fun K _ => he.equicontinuous.equicontinuousOn K) l f).mpr (tendsto_pi_nhds.mpr h)

/-- The stopped-path equations in the product with pointwise convergence. -/
private def pointwisePaths (o : X) : Set (ℝ≥0∞ × (Time → X)) :=
  {p | p.2 zeroTime = o ∧
    ∀ s t, dist (p.2 s) (p.2 t) = |clip p.1 s - clip p.1 t|}

private theorem isClosed_pointwisePaths : IsClosed (pointwisePaths o) := by
  have heval (t : Time) : Continuous (fun p : ℝ≥0∞ × (Time → X) => p.2 t) :=
    (continuous_apply t).comp continuous_snd
  have heq : pointwisePaths o = {p : ℝ≥0∞ × (Time → X) | p.2 zeroTime = o} ∩
      ⋂ s : Time, ⋂ t : Time, {p | dist (p.2 s) (p.2 t) = |clip p.1 s - clip p.1 t|} := by
    ext p
    simp [pointwisePaths]
  rw [heq]
  refine (isClosed_eq (heval _) continuous_const).inter (isClosed_iInter fun s =>
    isClosed_iInter fun t => isClosed_eq ((heval s).dist (heval t)) ?_)
  exact (((continuous_clip s).comp continuous_fst).sub
    ((continuous_clip t).comp continuous_fst)).abs

private def fromPointwise (p : pointwisePaths o) : StoppedPath o :=
  ⟨(p.val.1, ⟨p.val.2, (lipschitz_of_distance_eq p.property.2).continuous⟩), p.property⟩

private theorem continuous_fromPointwise : Continuous (fromPointwise (o := o)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_subtype_rng.mpr
  refine (continuous_fst.comp continuous_subtype_val).continuousAt.prodMk_nhds ?_
  exact tendsto_curve_of_pointwise (F := fun q => (fromPointwise q).curve)
    (f := (fromPointwise p).curve) (fun q => lipschitz_of_distance_eq q.property.2)
    (fun t => ((continuous_apply t).comp
      (continuous_snd.comp continuous_subtype_val)).continuousAt)

/-- Properness makes the family compact in the length and compact-open topology. -/
theorem compactSpace [ProperSpace X] (o : X) : CompactSpace (StoppedPath o) := by
  have hk : IsCompact (pointwisePaths o) := by
    refine (isCompact_univ.prod (isCompact_univ_pi fun t : Time =>
      isCompact_closedBall o t.val)).of_isClosed_subset isClosed_pointwisePaths ?_
    intro p hp
    refine ⟨trivial, fun t _ => Metric.mem_closedBall.mpr ?_⟩
    have h := hp.2 t zeroTime
    rw [hp.1, clip_zero, sub_zero, abs_of_nonneg (clip_nonneg _ _)] at h
    rw [h]
    exact (ENNReal.truncateToReal_le ENNReal.ofReal_ne_top).trans_eq
      (ENNReal.toReal_ofReal t.property)
  have : CompactSpace (pointwisePaths o) := isCompact_iff_compactSpace.mp hk
  exact Function.Surjective.compactSpace continuous_fromPointwise fun p =>
    ⟨⟨(p.length, p.curve), p.property⟩, by ext <;> rfl⟩

/-- The compact exhaustion of the time domain gives a metrizable compact-open topology. -/
theorem metrizableSpace (o : X) : MetrizableSpace (StoppedPath o) := by
  have : ProperSpace Time := ProperSpace.of_isClosed isClosed_Ici
  have : MetrizableSpace C(Time, X) := UniformSpace.metrizableSpace
  exact IsEmbedding.subtypeVal.metrizableSpace

/-- All finite truncations together determine the topology of the extended length. -/
private theorem clip_embedding :
    IsEmbedding (fun L : ℝ≥0∞ => fun t : Time => clip L t) := by
  refine ((continuous_pi continuous_clip).isClosedEmbedding ?_).isEmbedding
  suffices h : StrictMono (fun L : ℝ≥0∞ => fun t : Time => clip L t) from h.injective
  intro a b hab
  have ha : a ≠ ⊤ := ne_of_lt (hab.trans_le le_top)
  let T : Time := ⟨a.toReal + 1, show (0 : ℝ) ≤ a.toReal + 1 from add_nonneg ENNReal.toReal_nonneg zero_le_one⟩
  have hT : a.toReal < T.val := lt_add_one _
  apply lt_of_le_not_ge
  · exact fun t => ENNReal.monotone_truncateToReal ENNReal.ofReal_ne_top hab.le
  · intro h
    have ht := h T
    change clip b T ≤ clip a T at ht
    rw [clip_finite ha, min_eq_right hT.le] at ht
    by_cases hb : b = ⊤
    · rw [hb, clip_top] at ht
      exact (not_le_of_gt hT) ht
    · rw [clip_finite hb] at ht
      exact (not_le_of_gt (lt_min hT ((ENNReal.toReal_lt_toReal ha hb).mpr hab))) ht

private theorem isCompact_time_Iic (T : Time) : IsCompact (Iic T) := by
  have he : IsClosedEmbedding (Subtype.val : Time → ℝ) :=
    isClosed_Ici.isClosedEmbedding_subtypeVal
  have h : (Subtype.val : Time → ℝ) ⁻¹' Icc 0 T.val = Iic T := by
    ext t
    exact ⟨fun ht => ht.2, fun ht => ⟨t.property, ht⟩⟩
  rw [← h]
  exact he.isCompact_preimage isCompact_Icc

/-- The curve alone detects convergence, uniformly on each bounded time interval. -/
theorem tendsto_iff_uniformOn_bounded {ι : Type*} {l : Filter ι}
    {p : ι → StoppedPath o} {q : StoppedPath o} :
    Tendsto p l (𝓝 q) ↔
      ∀ T : Time, TendstoUniformlyOn (fun i t => (p i).curve t) (fun t => q.curve t) l (Iic T) := by
  rw [tendsto_subtype_rng, Prod.tendsto_iff,
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  constructor
  · intro h T
    exact h.2 _ (isCompact_time_Iic T)
  · intro h
    refine ⟨?_, fun K hK => ?_⟩
    · apply clip_embedding.isInducing.tendsto_nhds_iff.mpr
      apply tendsto_pi_nhds.mpr
      intro t
      have hd : Continuous (fun y : X => dist o y) := continuous_const.dist continuous_id
      change Tendsto (fun i => clip (p i).length t) l (𝓝 (clip q.length t))
      simpa only [Function.comp_def, dist_origin] using
        (hd.tendsto (q.curve t)).comp ((h t).tendsto_at (mem_Iic.mpr le_rfl))
    · obtain ⟨a, ha⟩ := hK.bddAbove_image continuous_subtype_val.continuousOn
      let T : Time := ⟨max 0 a, show (0 : ℝ) ≤ max 0 a from le_max_left _ _⟩
      exact (h T).mono (fun t ht => (ha (mem_image_of_mem Subtype.val ht)).trans
        (le_max_right 0 a))

/-- Paths whose lengths diverge admit a subsequence converging to a based ray. -/
theorem subsequence_of_length_tendsto_top [ProperSpace X] {o : X} (p : ℕ → StoppedPath o)
    (h : Tendsto (fun n => (p n).length) atTop (𝓝 ⊤)) :
    ∃ (r : GeodesicRay o) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (p ∘ φ) atTop (𝓝 (ofRay r).val) ∧
      ∀ T : Time, TendstoUniformlyOn (fun n t => (p (φ n)).curve t) r.val atTop (Iic T) := by
  have := compactSpace o
  have := metrizableSpace o
  obtain ⟨q, φ, hφ, hq⟩ := CompactSpace.tendsto_subseq p
  have htop : q.length = ⊤ := tendsto_nhds_unique
    ((continuous_fst.comp continuous_subtype_val).continuousAt.tendsto.comp hq)
    (h.comp hφ.tendsto_atTop)
  let r := toRay (⟨q, htop⟩ : Infinite o)
  have hr : (ofRay r).val = q :=
    congrArg Subtype.val ((rayEquiv o).right_inv ⟨q, htop⟩)
  refine ⟨r, φ, hφ, by rw [hr]; exact hq, ?_⟩
  exact tendsto_iff_uniformOn_bounded.mp hq

/-- Arclength segments with diverging lengths converge along a subsequence after stopping. -/
theorem segments_subsequence_tendsto_ray [ProperSpace X] {o : X} (x : ℕ → X)
    (p : ∀ n, UnitSegment o (x n)) (h : Tendsto (fun n => dist o (x n)) atTop atTop) :
    ∃ (r : GeodesicRay o) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ T : Time,
        TendstoUniformlyOn (fun n t => curve (ofSegment (p (φ n))).val t) r.val atTop (Iic T) := by
  obtain ⟨r, φ, hφ, _, hu⟩ :=
    subsequence_of_length_tendsto_top (fun n => (ofSegment (p n)).val)
      (ENNReal.tendsto_ofReal_atTop.comp h)
  exact ⟨r, φ, hφ, hu⟩

end Geo05.StoppedPath
