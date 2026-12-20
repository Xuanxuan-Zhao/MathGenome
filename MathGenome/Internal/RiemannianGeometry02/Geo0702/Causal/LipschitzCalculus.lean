import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.LipschitzCalculus
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PiecewiseCurves
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option autoImplicit false

namespace Geo0702.Causal

open SmoothManifolds.AtlasData SmoothManifolds.ModelData
  SmoothManifolds.PartitionData SmoothManifolds.TangentData SmoothManifolds.TangentBundleData
open P202.CurveData P202.MetricData
open P202.Geometry.PiecewiseCurves (velocity_eq hasVelocityAt_coordinates)
open Geo0701.PseudoMetricData.Specs Specs.Geo0702.Causal.Conventions
  Specs.Geo0702.Causal.LipschitzCalculus
open Set Filter MeasureTheory
open scoped Topology

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
  {c : ℝ → M} {a b : ℝ}

/-- A finite relatively open cover can be enlarged to closed subintervals
while retaining each chart and its Lipschitz bound. -/
private theorem exists_chart_subintervals
    (hc : LocallyLipschitzInChartsOn S c (Icc a b)) :
    ∃ (T : Finset (Icc a b)) (l r : Icc a b → ℝ),
      Icc a b = ⋃ i ∈ T, Icc (l i) (r i) ∧
      ∀ i, l i ≤ r i ∧ Icc (l i) (r i) ⊆ Icc a b ∧
        ∃ (e : ModelChart n .euclidean M), e ∈ S.smoothStructure.val ∧
          MapsTo c (Icc (l i) (r i)) e.source ∧
          ∃ K, LipschitzOnWith K (fun t => (e (c t)).val) (Icc (l i) (r i)) := by
  classical
  have hlocal (i : Icc a b) : ∃ δ > 0,
      ∃ (e : ModelChart n .euclidean M), e ∈ S.smoothStructure.val ∧
        MapsTo c (Metric.closedBall i.val δ ∩ Icc a b) e.source ∧
        ∃ K, LipschitzOnWith K (fun t => (e (c t)).val)
          (Metric.closedBall i.val δ ∩ Icc a b) := by
    obtain ⟨e, he, _, U, hU, hmaps, K, hK⟩ := hc.2 i i.property
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hU
    have hclosed : Metric.closedBall i.val (δ / 2) ∩ Icc a b ⊆ U :=
      (inter_subset_inter_left _ (Metric.closedBall_subset_ball (by linarith))).trans hsub
    exact ⟨δ / 2, by positivity, e, he, hmaps.mono_left hclosed, K, hK.mono hclosed⟩
  choose δ hδ e he hm K hK using hlocal
  obtain ⟨T, hT⟩ := isCompact_Icc.elim_finite_subcover
    (fun i : Icc a b => Metric.ball i.val (δ i)) (fun _ => Metric.isOpen_ball)
    (fun t ht => mem_iUnion.2 ⟨⟨t, ht⟩, Metric.mem_ball_self (hδ ⟨t, ht⟩)⟩)
  let l (i : Icc a b) := max (i.val - δ i) a
  let r (i : Icc a b) := min (i.val + δ i) b
  have hset (i : Icc a b) : Metric.closedBall i.val (δ i) ∩ Icc a b = Icc (l i) (r i) := by
    rw [Real.closedBall_eq_Icc, Icc_inter_Icc]
  refine ⟨T, l, r, Subset.antisymm ?_ ?_, ?_⟩
  · intro t ht
    obtain ⟨i, hi, hti⟩ := mem_iUnion₂.mp (hT ht)
    exact mem_iUnion₂.mpr ⟨i, hi, hset i ▸ ⟨Metric.ball_subset_closedBall hti, ht⟩⟩
  · intro t ht
    obtain ⟨i, _, hti⟩ := mem_iUnion₂.mp ht
    exact (show t ∈ Metric.closedBall i.val (δ i) ∩ Icc a b from hset i ▸ hti).2
  · intro i
    have hi : i.val ∈ Icc (l i) (r i) :=
      hset i ▸ ⟨Metric.mem_closedBall_self (hδ i).le, i.property⟩
    refine ⟨hi.1.trans hi.2, ?_, e i, he i, ?_, K i, ?_⟩
    · rw [← hset]
      exact inter_subset_right
    · rw [← hset]
      exact hm i
    · rw [← hset]
      exact hK i

private theorem hasVelocityAt_of_chart
    {t : ℝ} (hc : ContinuousAt c t) (e : ModelChart n .euclidean M)
    (he : e ∈ S.smoothStructure.val) (hp : c t ∈ e.source)
    (hd : DifferentiableAt ℝ (fun s => (e (c s)).val) t) :
    HasVelocityAt S c t (velocity S c t) := by
  let E := (tangentStructure S).fiberCoordinates.equiv e he (c t) hp
  have hv : HasVelocityAt S c t (E.symm (deriv (fun s => (e (c s)).val) t)) := by
    refine ⟨hc, e, he, hp, ?_⟩
    change HasDerivAt _ (E (E.symm _)) t
    rw [E.apply_symm_apply]
    exact hd.hasDerivAt
  rwa [velocity_eq hv]

theorem velocity_ae : VelocityAE.{u} := by
  intro n M _ S c a b hc
  obtain ⟨T, l, r, hcover, hcharts⟩ := exists_chart_subintervals hc
  have hvel : ∀ᵐ t ∂volume.restrict (Icc a b),
      HasVelocityAt S c t (velocity S c t) := by
    rw [hcover, ae_restrict_biUnion_finset_iff]
    intro i _
    obtain ⟨hlr, hsub, e, he, hm, K, hK⟩ := hcharts i
    have hK' : LipschitzOnWith K (fun t => (e (c t)).val) (uIcc (l i) (r i)) := by
      rwa [uIcc_of_le hlr]
    have hdiff := hK'.absolutelyContinuousOnInterval.boundedVariationOn
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (hdiff.ae_differentiableAt_of_mem_uIcc)] with t ht hd
    have ht' := Ioo_subset_Icc_self ht
    exact hasVelocityAt_of_chart
      ((hc.1 t (hsub ht')).continuousAt (mem_of_superset (Icc_mem_nhds ht.1 ht.2) hsub))
      e he (hm ht') (hd (by simpa [uIcc_of_le hlr] using ht'))
  rw [restrict_Ioo_eq_restrict_Icc]
  filter_upwards [hvel] with t ht
  refine ⟨ht, fun e he hp => ?_⟩
  simpa only [chartVelocity, dite_eq_left hp] using hasVelocityAt_coordinates ht e he hp

theorem chartVelocity_aestronglyMeasurable : ChartVelocityMeasurable.{u} := by
  classical
  intro n M _ S c a b hc e he
  let W := Ioo a b ∩ c ⁻¹' e.source
  let x : ℝ → Euclidean n := fun t => (e (c t)).val
  have hW : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have hct := (hc.1 t (Ioo_subset_Icc_self ht.1)).continuousAt
      (Icc_mem_nhds ht.1.1 ht.1.2)
    exact inter_mem (Ioo_mem_nhds ht.1.1 ht.1.2) (hct (e.open_source.mem_nhds ht.2))
  have hx : ContinuousOn x W := by
    intro t ht
    exact (continuous_subtype_val.continuousAt.comp (e.continuousAt ht.2)).comp_continuousWithinAt
      ((hc.1 t (Ioo_subset_Icc_self ht.1)).mono (fun s hs => Ioo_subset_Icc_self hs.1))
  -- On W the extension agrees with the coordinate path on a neighborhood.
  let X := W.indicator x
  have hD : Measurable (W.indicator (deriv X)) :=
    (measurable_deriv X).indicator hW.measurableSet
  rw [← restrict_Ioo_eq_restrict_Icc]
  apply hD.aestronglyMeasurable.congr
  filter_upwards [velocity_ae hc, ae_restrict_mem measurableSet_Ioo] with t hv ht
  by_cases hp : c t ∈ e.source
  · have htw : t ∈ W := ⟨ht, hp⟩
    have heq : X =ᶠ[𝓝 t] x :=
      (show ∀ᶠ s in 𝓝 t, s ∈ W from hW.mem_nhds htw).mono
        fun s hs => Set.indicator_of_mem hs x
    rw [Set.indicator_of_mem htw, heq.deriv_eq]
    exact (hv.2 e he hp).deriv
  · exact (Set.indicator_of_notMem (fun h : t ∈ W => hp h.2) _).trans
      (by simp [chartVelocity, hp])

private theorem lipschitz_comp_of_chart_extensions
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : M → E}
    (hc : LocallyLipschitzInChartsOn S c (Icc a b))
    (hf : ∀ t ∈ Icc a b, ∀ (e : ModelChart n .euclidean M),
      e ∈ S.smoothStructure.val → c t ∈ e.source →
      ∃ F : Euclidean n → E, ContDiffAt ℝ 1 F (e (c t)).val ∧
        (fun p => F (e p).val) =ᶠ[𝓝 (c t)] f) :
    ∃ K, LipschitzOnWith K (f ∘ c) (Icc a b) := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc
  intro t ht
  obtain ⟨e, he, hp, U, hU, _, K, hK⟩ := hc.2 t ht
  obtain ⟨F, hF, hFeq⟩ := hf t ht e he hp
  obtain ⟨L, V, hV, hL⟩ := hF.exists_lipschitzOnWith
  let x : ℝ → Euclidean n := fun s => (e (c s)).val
  have hx : ContinuousWithinAt x (Icc a b) t :=
    (continuous_subtype_val.continuousAt.comp (e.continuousAt hp)).comp_continuousWithinAt
      (hc.1 t ht)
  let A := U ∩ x ⁻¹' V ∩ {s | F (x s) = f (c s)}
  have hA : A ∈ 𝓝[Icc a b] t := inter_mem (inter_mem hU (hx hV))
    (hFeq.comp_tendsto (hc.1 t ht))
  refine ⟨L * K, A, hA, ?_⟩
  have hcomp : LipschitzOnWith (L * K) (F ∘ x) A :=
    hL.comp (hK.mono (fun _ hs => hs.1.1)) (fun _ hs => hs.1.2)
  intro s hs r hr
  have h := hcomp hs hr
  change edist (F (x s)) (F (x r)) ≤ _ at h
  rw [hs.2, hr.2] at h
  exact h

private theorem scalar_chain_rule {t : ℝ} {f : M → ℝ}
    (hf : ScalarContDiffAt ⊤ S.smoothStructure.val f (c t))
    (hv : HasVelocityAt S c t (velocity S c t)) :
    HasDerivAt (f ∘ c)
      ((velocity S c t).val ⟨Germ.ofFun f, Algebra.subset_adjoin ⟨f, hf, rfl⟩⟩) t := by
  classical
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 (c t)
  obtain ⟨U, hU, hpU, F, hF, hrep⟩ :=
    (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp hf |>.2 e he hp
  let v := velocity S c t
  let E := (tangentStructure S).fiberCoordinates.equiv e he (c t) hp
  let g : SmoothGerm S (c t) := ⟨Germ.ofFun f, Algebra.subset_adjoin ⟨f, hf, rfl⟩⟩
  have hFg : GermChartExtension S (c t) e g F :=
    ⟨⟨U, hU, hpU, hF⟩, Germ.coe_eq.mpr hrep⟩
  obtain ⟨xs, hxs, hE⟩ := (tangentStructure S).fiberCoordinates.isCoordinates e he (c t) hp
  obtain ⟨ys, _, _, hys, _, _, hformula⟩ :=
    SmoothManifolds.coordinate_tangent_model S (c t) e he hp
  have hxy (i : Fin n) : ys i = xs i := Subtype.ext ((hys i).trans (hxs i).symm)
  have hsum : E v = ∑ i, (v.val (ys i)) • Pi.single i (1 : ℝ) := by
    ext j
    simp [E, hE, hxy, Pi.single_apply]
  have hvalue : v.val g = fderiv ℝ F (e (c t)).val (E v) := by
    rw [hformula v g F hFg, hsum, map_sum]
    simp only [map_smul, smul_eq_mul]
  rw [show (velocity S c t).val ⟨Germ.ofFun f, _⟩ = v.val g from rfl, hvalue]
  exact ((hF.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt t (hasVelocityAt_coordinates hv e he hp)
    |>.congr_of_eventuallyEq (hrep.comp_tendsto hv.1).symm

private theorem ae_on_uIoc {p : ℝ → Prop} (hab : a ≤ b)
    (h : ∀ᵐ t ∂volume.restrict (Ioo a b), p t) :
    ∀ᵐ t ∂volume.restrict (uIoc a b), p t := by
  rwa [uIoc_of_le hab, ← restrict_Ioo_eq_restrict_Ioc]

theorem scalar_calculus : ScalarCalculus.{u} := by
  intro n M _ S c a b hab hc f hf
  obtain ⟨K, hK⟩ := lipschitz_comp_of_chart_extensions hc (f := f) (fun t ht e he hp => by
    obtain ⟨U, hU, hpU, F, hF, hrep⟩ :=
      (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp (hf t ht) |>.2 e he hp
    exact ⟨F, (hF.contDiffAt (hU.mem_nhds hpU)).of_le (by simp), hrep⟩)
  have hKu : LipschitzOnWith K (f ∘ c) (uIcc a b) := by rwa [uIcc_of_le hab]
  have hAC := hKu.absolutelyContinuousOnInterval
  have hchain : ∀ᵐ t ∂volume.restrict (Ioo a b),
      HasDerivAt (f ∘ c) (scalarVelocity c a b f hf t) t := by
    filter_upwards [velocity_ae hc, ae_restrict_mem measurableSet_Ioo] with t hv ht
    have ht' := Ioo_subset_Icc_self ht
    simpa only [scalarVelocity, dite_eq_left ht'] using scalar_chain_rule (hf t ht') hv.1
  have heq : deriv (f ∘ c) =ᵐ[volume.restrict (uIoc a b)] scalarVelocity c a b f hf :=
    ae_on_uIoc hab (hchain.mono fun _ h => h.deriv)
  exact ⟨hAC, hchain, hAC.intervalIntegrable_deriv.congr_ae heq,
    (intervalIntegral.integral_congr_ae_restrict heq.symm).trans hAC.integral_deriv_eq_sub⟩

theorem chart_calculus : ChartCalculus.{u} := by
  intro n M _ S c a b hab hc e he hm
  let x : ℝ → Euclidean n := fun t => (e (c t)).val
  obtain ⟨K, hK⟩ := lipschitz_comp_of_chart_extensions hc (f := fun p => (e p).val)
    (fun t ht d hd hp => by
      obtain ⟨U, hU, hpU, F, hF, hrep⟩ := SmoothManifolds.chartContDiffAt_of_compatible
        (S.smoothStructure.property.1.2 d hd e he) hp (hm ht)
      exact ⟨F, (hF.contDiffAt (hU.mem_nhds hpU)).of_le (by simp), hrep⟩)
  change LipschitzOnWith K x (Icc a b) at hK
  have hKu : LipschitzOnWith K x (uIcc a b) := by rwa [uIcc_of_le hab]
  have hAC := hKu.absolutelyContinuousOnInterval
  have hchain : ∀ᵐ t ∂volume.restrict (Ioo a b),
      HasDerivAt x (chartVelocity e he c t) t := by
    filter_upwards [velocity_ae hc, ae_restrict_mem measurableSet_Ioo] with t hv ht
    exact hv.2 e he (hm (Ioo_subset_Icc_self ht))
  have hint : IntervalIntegrable (chartVelocity e he c) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    have hmeas := chartVelocity_aestronglyMeasurable hc e he
    rw [← restrict_Ioo_eq_restrict_Icc] at hmeas
    refine IntegrableOn.of_bound (by simp) hmeas (K : ℝ) ?_
    filter_upwards [hchain, ae_restrict_mem measurableSet_Ioo] with t hv ht
    rw [← hv.deriv]
    exact norm_deriv_le_of_lipschitzOn (Icc_mem_nhds ht.1 ht.2) hK
  refine ⟨hAC, hint, ?_⟩
  ext j
  let L : Euclidean n →L[ℝ] ℝ := ContinuousLinearMap.proj j
  change L (∫ t in a..b, chartVelocity e he c t) = L (x b - x a)
  rw [← L.intervalIntegral_comp_comm hint, map_sub]
  have hAC' := (L.lipschitzWith.comp_lipschitzOnWith
    hKu).absolutelyContinuousOnInterval
  have heq : (fun t => L (chartVelocity e he c t)) =ᵐ[volume.restrict (uIoc a b)]
      deriv (L ∘ x) :=
    ae_on_uIoc hab (hchain.mono fun t hv =>
      (L.hasFDerivAt.comp_hasDerivAt t hv).deriv.symm)
  exact (intervalIntegral.integral_congr_ae_restrict heq).trans hAC'.integral_deriv_eq_sub

/-- The coordinate expression for the pairing is bounded on the product of the
compact subinterval and the closed ball containing its coordinate velocities. -/
private theorem speed_integrable_of_pairing
    (g : PseudoMetric S) (φ : ℝ → ℝ) (hφ : Continuous φ)
    (hab : a ≤ b) (hc : LocallyLipschitzInChartsOn S c (Icc a b)) :
    IntervalIntegrable (fun t => φ (g.form (c t) (velocity S c t) (velocity S c t)))
      volume a b := by
  classical
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  obtain ⟨T, l, r, hcover, hcharts⟩ := exists_chart_subintervals hc
  rw [hcover, integrableOn_finset_iUnion]
  intro index _
  obtain ⟨hlr, hsub, e, he, hm, K, hK⟩ := hcharts index
  let J := Icc (l index) (r index)
  let B := (tangentRealization S).space.bundle
  let i : SmoothManifolds.BundleOperationsData.TangentIndex S := ⟨e, he⟩
  let gram (j k : Fin n) (t : ℝ) :=
    g.form (c t) ((B.trivialization i).symm (c t) (Pi.single j 1))
      ((B.trivialization i).symm (c t) (Pi.single k 1))
  have hbase {t : ℝ} (ht : t ∈ J) : c t ∈ B.baseSet i := by
    change c t ∈ (tangentRealization S).space.bundle.baseSet i
    rw [(tangentRealization S).baseSet]
    exact hm ht
  have hgram (j k : Fin n) : ContinuousOn (gram j k) J := fun t ht =>
    (g.smooth i j k (c t) (hbase ht)).1.comp_continuousWithinAt ((hc.1.mono hsub) t ht)
  let D := chartVelocity e he c
  have hD : AEStronglyMeasurable D (volume.restrict J) :=
    (chartVelocity_aestronglyMeasurable hc e he).mono_measure (Measure.restrict_mono hsub le_rfl)
  let Q (z : ℝ × Euclidean n) := ∑ j : Fin n, ∑ k : Fin n,
    z.2 j * (z.2 k * gram j k z.1)
  have hQ : ContinuousOn (φ ∘ Q) (J ×ˢ Metric.closedBall 0 (K : ℝ)) := by
    apply hφ.comp_continuousOn
    apply continuousOn_finsetSum
    intro j _
    apply continuousOn_finsetSum
    intro k _
    exact ((continuous_apply j).comp continuous_snd).continuousOn.mul
      (((continuous_apply k).comp continuous_snd).continuousOn.mul
        ((hgram j k).comp continuousOn_fst (fun _ hz => hz.1)))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall 0 _)).exists_bound_of_continuousOn hQ
  have hmeas : AEStronglyMeasurable (fun t => φ (Q (t, D t))) (volume.restrict J) := by
    apply hφ.comp_aestronglyMeasurable
    apply Finset.aestronglyMeasurable_fun_sum
    intro j _
    apply Finset.aestronglyMeasurable_fun_sum
    intro k _
    exact ((continuous_apply j).comp_aestronglyMeasurable hD).mul
      (((continuous_apply k).comp_aestronglyMeasurable hD).mul
        ((hgram j k).aestronglyMeasurable measurableSet_Icc))
  have hEq : ∀ t ∈ J, φ (Q (t, D t)) =
      φ (g.form (c t) (velocity S c t) (velocity S c t)) := by
    intro t ht
    apply congrArg φ
    have hcoord : B.fiberCoordinates i (c t) (hbase ht) (velocity S c t) = D t := by
      rw [SmoothManifolds.BundleData.SmoothVectorBundle.fiberCoordinates_apply]
      rw [(tangentRealization S).coordinates i (c t) (hm ht)]
      simp only [D, chartVelocity, dite_eq_left (hm ht)]
      rfl
    have hbil := P202.Geometry.SmoothMetrics.bilinear_coordinates
      (B.fiberCoordinates i (c t) (hbase ht)) (g.form (c t)) (velocity S c t) (velocity S c t)
    simpa only [SmoothManifolds.BundleData.SmoothVectorBundle.fiberCoordinates_symm_apply,
      hcoord, Q, gram] using hbil.symm
  have hbound : ∀ᵐ t ∂volume.restrict J, ‖φ (Q (t, D t))‖ ≤ C := by
    rw [show J = Icc (l index) (r index) from rfl, ← restrict_Ioo_eq_restrict_Icc]
    have hsub' : Ioo (l index) (r index) ⊆ Ioo a b := by
      intro t ht
      have hl := (hsub (left_mem_Icc.mpr hlr)).1
      have hr := (hsub (right_mem_Icc.mpr hlr)).2
      exact ⟨hl.trans_lt ht.1, ht.2.trans_le hr⟩
    have hvel := ae_mono (Measure.restrict_mono hsub' le_rfl) (velocity_ae hc)
    filter_upwards [hvel, ae_restrict_mem measurableSet_Ioo] with t hv ht
    have htJ := Ioo_subset_Icc_self ht
    have hd := (hv.2 e he (hm htJ)).deriv
    have hnorm : ‖D t‖ ≤ (K : ℝ) := by
      change ‖chartVelocity e he c t‖ ≤ _
      rw [← hd]
      exact norm_deriv_le_of_lipschitzOn (Icc_mem_nhds ht.1 ht.2) hK
    exact hC (t, D t) ⟨htJ, by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm⟩
  exact (IntegrableOn.of_bound (by simp [J, Real.volume_Icc]) hmeas C hbound).congr_fun
    hEq measurableSet_Icc

theorem speeds_intervalIntegrable : SpeedsIntegrable.{u} := by
  intro n M _ S c a b hab hc
  constructor
  · intro h
    exact speed_integrable_of_pairing (ofRiemannian h) Real.sqrt
      Real.continuous_sqrt hab hc
  · intro g
    exact speed_integrable_of_pairing g.toPseudoMetric (fun x => Real.sqrt (-x))
      (Real.continuous_sqrt.comp continuous_neg) hab hc

end Geo0702.Causal
