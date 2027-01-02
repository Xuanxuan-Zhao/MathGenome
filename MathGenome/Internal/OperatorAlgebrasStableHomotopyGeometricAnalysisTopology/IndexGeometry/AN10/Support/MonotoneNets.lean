import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.MonotoneNets
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.BoundedTopologies
import MathGenome.FunctionalAnalysis.Topics.ExpandedFA.Hilbert

noncomputable section
namespace IndexGeometry.AN10.MonotoneNets
open IndexGeometry.AN10.Star.Spec IndexGeometry.AN10.C05.Spec Filter Topology
open ExpandedFA.Hilbert ExpandedFA.Hilbert.MonotoneOperatorLimits
open scoped InnerProductSpace
universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type v} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]

private lemma vectorCauchy (A : ι → Operator H) (hm : Monotone A)
    (C : ℝ) (hb : ∀ i, ‖A i‖ ≤ C) (x : H) :
    CauchySeq (fun i => A i x) := by
  let q := fun i => RCLike.re ⟪x, A i x⟫_ℂ
  have hq : Monotone q := fun _ _ h => quadratic_mono (hm h) x
  have hC := (norm_nonneg _).trans (hb (Classical.arbitrary ι))
  have b : BddAbove (Set.range q) := by
    refine ⟨‖x‖ * (C * ‖x‖), ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (RCLike.re_le_norm _).trans ((norm_inner_le_norm x (A i x)).trans
      (mul_le_mul_of_nonneg_left ((A i).le_opNorm x |>.trans
        (mul_le_mul_of_nonneg_right (hb i) (norm_nonneg _))) (norm_nonneg _)))
  have ht : Tendsto (fun i => 2 * C * ((⨆ j, q j) - q i)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := ⨆ j, q j)).sub
      (tendsto_atTop_ciSup hq b)).const_mul (2 * C)
  refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
  intro ε he
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds (show 0 < (ε / 2)^2 by positivity))).exists
  refine ⟨Metric.ball (A k x) (ε / 2), ?_, fun y hy z hz =>
    (dist_triangle_right y z (A k x)).trans_lt
      ((add_lt_add (Metric.mem_ball.mp hy) (Metric.mem_ball.mp hz)).trans_eq (add_halves ε))⟩
  change ∀ᶠ i in atTop, A i x ∈ Metric.ball (A k x) (ε / 2)
  filter_upwards [eventually_ge_atTop k] with i hi
  have hp : (A i - A k).IsPositive := hm hi
  have hd : ‖A i - A k‖ ≤ 2 * C := (norm_sub_le _ _).trans (by linarith [hb i, hb k])
  have hs : ‖A i x - A k x‖ ^ 2 < (ε / 2)^2 := by
    calc
      _ ≤ ‖A i - A k‖ * (q i - q k) := by
        simpa only [q, sub_apply, inner_sub_right, map_sub] using
          PositiveQuadraticEstimates.positive_norm_quadratic_estimate ℂ H
            (A i - A k) hp.isSelfAdjoint hp.re_inner_nonneg_right x
      _ ≤ 2 * C * ((⨆ j, q j) - q k) := mul_le_mul hd
        (sub_le_sub_right (le_ciSup b i) _) (sub_nonneg.mpr (hq hi)) (by positivity)
      _ < _ := hk
  rw [Metric.mem_ball, dist_eq_norm]
  nlinarith

omit [Nonempty ι] [IsDirectedOrder ι] in
private lemma pointwise {A : ι → Operator H} {L : Operator H} :
    Tendsto A atTop (@nhds _ (sot H) L) ↔
      ∀ x : H, Tendsto (fun i => A i x) atTop (𝓝 (L x)) := by
  unfold sot
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  rfl

theorem strongSupremum : Spec.strongSupremum.{u,v} := by
  intro H _ _ _ ι _ _ _ A hp hm hb
  obtain ⟨C, hC⟩ := hb
  choose f hf using fun x => cauchySeq_tendsto_of_complete (vectorCauchy A hm C hC x)
  have bd : Bornology.IsBounded (Set.range A) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨C, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hC i
  let L : Operator H := ContinuousLinearMap.ofTendstoOfBoundedRange f A
    (tendsto_pi_nhds.mpr hf) bd
  have hL (x : H) : Tendsto (fun i => A i x) atTop (𝓝 (L x)) := hf x
  have sa (i : ι) := (ContinuousLinearMap.nonneg_iff_isPositive.mp (hp i)).isSelfAdjoint
  have sl : IsSelfAdjoint L := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro x y
    have e : (fun i => ⟪A i x, y⟫_ℂ) = (fun i => ⟪x, A i y⟫_ℂ) :=
      funext fun i => (sa i).isSymmetric x y
    exact tendsto_nhds_unique ((hL x).inner tendsto_const_nhds)
      (by rw [e]; exact tendsto_const_nhds.inner (hL y))
  have hq (x : H) : Tendsto (fun i => RCLike.re ⟪x, A i x⟫_ℂ) atTop
      (𝓝 (RCLike.re ⟪x, L x⟫_ℂ)) :=
    RCLike.continuous_re.continuousAt.tendsto.comp (tendsto_const_nhds.inner (hL x))
  have upper (i : ι) : A i ≤ L := by
    apply le_of_quadratic (sa i) sl
    intro x
    exact ge_of_tendsto (hq x) ((eventually_ge_atTop i).mono fun j h => quadratic_mono (hm h) x)
  let k := Classical.arbitrary ι
  refine ⟨L, (hp k).trans (upper k), ⟨?_, ?_⟩, pointwise.mpr hL⟩
  · rintro _ ⟨i, rfl⟩
    exact upper i
  · intro U hU
    have pos : 0 ≤ U := (hp k).trans (hU (Set.mem_range_self k))
    apply le_of_quadratic sl (ContinuousLinearMap.nonneg_iff_isPositive.mp pos).isSelfAdjoint
    intro x
    exact le_of_tendsto (hq x) (Eventually.of_forall fun i =>
      quadratic_mono (hU (Set.mem_range_self i)) x)

theorem vonNeumannSupremum : Spec.vonNeumannSupremum.{u,v} := by
  intro H _ _ _ M hM ι _ _ _ A ha hp hm hb
  obtain ⟨L, pos, lub, lim⟩ := strongSupremum H ι A hp hm hb
  have hw : Tendsto A atTop (@nhds _ (wot H) L) := by
    unfold wot
    rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
    intro p
    exact tendsto_const_nhds.inner (pointwise.mp lim p.1)
  refine ⟨L, ?_, pos, lub, lim⟩
  exact @IsClosed.mem_of_tendsto _ (wot H) _ L (M : Set (Operator H)) A atTop _
    hM hw (Eventually.of_forall ha)

theorem orthogonalSum : Spec.orthogonalSum.{u,v} := by
  classical
  intro H _ _ _ M hM ι P hmem hP ho
  let A := fun s : Finset ι => ∑ i ∈ s, P i
  have proj (s : Finset ι) : IsStarProjection (A s) := by
    unfold A
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact IsStarProjection.zero _
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      apply (hP i).add ih
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j hj => ho (by rintro rfl; exact hi hj)
  have bd (s) : ‖A s‖ ≤ 1 := (proj s).norm_le _
  have pos {T : Operator H} (ht : IsStarProjection T) : 0 ≤ T :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (.of_isStarProjection ht)
  have mono : Monotone A := fun _ _ h =>
    Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ => pos (hP i)
  obtain ⟨Q, hQ, hpos, _, lim⟩ := vonNeumannSupremum H M hM (Finset ι) A
    (fun s => M.sum_mem fun i _ => hmem i) (fun s => pos (proj s)) mono ⟨1, bd⟩
  refine ⟨Q, hQ, ⟨?_, (ContinuousLinearMap.nonneg_iff_isPositive.mp hpos).isSelfAdjoint⟩, lim⟩
  have ev : ∀ᶠ s in atTop, ‖A s‖ ≤ 1 := Eventually.of_forall bd
  have hs := ((C05.boundedConvergence H (Finset ι) atTop A Q 1 ev).2.2.2 A Q 1 ev).1 lim lim
  have eq : (fun s => A s * A s) = A := funext fun s => (proj s).isIdempotentElem.eq
  rw [eq] at hs
  change Q * Q = Q
  exact ContinuousLinearMap.ext fun x =>
    tendsto_nhds_unique (pointwise.mp hs x) (pointwise.mp lim x)

end IndexGeometry.AN10.MonotoneNets
