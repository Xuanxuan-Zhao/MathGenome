import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.OrthogonalSum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Projections
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.Monotone
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.OrthogonalSum
open IndexGeometry.AN10.Star.Spec IndexGeometry.AN10.C05.Spec
open IndexGeometry.AN10.Projections.Spec Filter Topology
open scoped InnerProductSpace
open private pointwise from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.MonotoneNets
open private both from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.BoundedTopologies
universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : StarSubalgebra ℂ (Operator H)} {ι : Type v}

private abbrev sums (V : ι → Operator H) (s : Finset ι) := ∑ i ∈ s, V i

private lemma support {A : Operator H} (h : IsStarProjection (star A * A)) :
    A * (star A * A) = A := by
  have e : star A * (A * (star A * A) - A) = 0 := by
    rw [mul_sub, ← mul_assoc, h.isIdempotentElem.eq, sub_self]
  apply sub_eq_zero.mp
  apply star_mul_self_eq_zero.mp
  rw [star_sub, star_mul, sub_mul, mul_assoc, e, mul_zero, sub_zero]

private lemma restrict_sum {V P : ι → Operator H}
    (hv : ∀ i, V i * P i = V i) (ho : Pairwise fun i j => P i * P j = 0)
    {s t : Finset ι} (h : s ⊆ t) : sums V t * sums P s = sums V s := by
  unfold sums
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i (h hi), hv]
  intro j _ hji
  rw [← hv j, mul_assoc, ho hji, mul_zero]

private lemma diagonal {V : ι → Operator H}
    (hq : ∀ i, IsStarProjection (V i * star (V i)))
    (ho : Pairwise fun i j => (V i * star (V i)) * (V j * star (V j)) = 0)
    (s : Finset ι) :
    star (sums V s) * sums V s = sums (fun i => star (V i) * V i) s := by
  have e (i) : star (V i) * (V i * star (V i)) = star (V i) :=
    by simpa only [star_star] using support (A := star (V i)) (by rw [star_star]; exact hq i)
  have d (i) : (V i * star (V i)) * V i = V i := by
    simpa only [star_mul, star_star] using congrArg star (e i)
  unfold sums
  rw [star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i hi]
  intro j _ hji
  rw [← e i, ← d j, mul_assoc, ← mul_assoc (V i * _), ho hji.symm, zero_mul, mul_zero]

private lemma contraction {V : ι → Operator H}
    (hp : ∀ i, IsStarProjection (star (V i) * V i))
    (hq : ∀ i, IsStarProjection (V i * star (V i)))
    (op : Pairwise fun i j => (star (V i) * V i) * (star (V j) * V j) = 0)
    (oq : Pairwise fun i j => (V i * star (V i)) * (V j * star (V j)) = 0)
    (s : Finset ι) : ‖sums V s‖ ≤ 1 := by
  have h : IsStarProjection (star (sums V s) * sums V s) := by
    refine ⟨?_, by unfold IsSelfAdjoint; rw [star_mul, star_star]⟩
    rw [diagonal hq oq s]
    exact restrict_sum (fun i => (hp i).isIdempotentElem.eq) op (Finset.Subset.refl s)
  have b := h.norm_le _
  rw [CStarRing.norm_star_mul_self] at b
  nlinarith

private lemma strongLimit (hM : isVonNeumann H M) {V : ι → Operator H}
    (hv : ∀ i, V i ∈ M)
    (hp : ∀ i, IsStarProjection (star (V i) * V i))
    (hq : ∀ i, IsStarProjection (V i * star (V i)))
    (op : Pairwise fun i j => (star (V i) * V i) * (star (V j) * V j) = 0)
    (oq : Pairwise fun i j => (V i * star (V i)) * (V j * star (V j)) = 0) :
    ∃ T ∈ M, Tendsto (sums V) atTop (@nhds _ (sot H) T) := by
  classical
  let P := fun i => star (V i) * V i
  obtain ⟨L, _, _, lim⟩ := MonotoneNets.orthogonalSum H M hM ι P
    (fun i => mul_mem (star_mem (hv i)) (hv i)) hp op
  have bd := contraction hp hq op oq
  have hc (x : H) : CauchySeq (fun s => sums V s x) := by
    have c : CauchySeq (fun s => sums P s x) := (pointwise.mp lim x).cauchySeq
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp c ε he
    refine ⟨N, fun s hs t ht => ?_⟩
    let u := s ∪ t
    have e {a : Finset ι} (ha : a ⊆ u) : sums V u (sums P a x) = sums V a x := by
      rw [← mul_apply_eq_comp, restrict_sum (fun i => support (hp i)) op ha]
    refine lt_of_le_of_lt ?_ (hN s hs t ht)
    change dist (sums V s x) (sums V t x) ≤ dist (sums P s x) (sums P t x)
    rw [← e (Finset.subset_union_left (s₂ := t)), ← e (Finset.subset_union_right (s₁ := s)),
      dist_eq_norm, dist_eq_norm, ← map_sub]
    exact ((sums V u).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (bd u))
  choose f hf using fun x => cauchySeq_tendsto_of_complete (hc x)
  have b : Bornology.IsBounded (Set.range (sums V)) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨1, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact bd s
  let T : Operator H := ContinuousLinearMap.ofTendstoOfBoundedRange f (sums V)
    (tendsto_pi_nhds.mpr hf) b
  refine ⟨T, ?_, pointwise.mpr hf⟩
  have hw : Tendsto (sums V) atTop (@nhds _ (wot H) T) := by
    unfold wot
    rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
    intro p
    exact tendsto_const_nhds.inner (hf p.1)
  exact @IsClosed.mem_of_tendsto _ (wot H) _ T (M : Set (Operator H)) (sums V) atTop _
    hM hw (Eventually.of_forall fun _ => M.sum_mem fun i _ => hv i)

private def Joined (M : StarSubalgebra ℂ (Operator H)) (P : ι → Operator H) (Q : Operator H) :=
  isProjection H M Q ∧ Tendsto (sums P) atTop (@nhds _ (sot H) Q) ∧
  (∀ i, subprojection H M (P i) Q) ∧
  ∀ R, isProjection H M R → (∀ i, subprojection H M (P i) R) → subprojection H M Q R

private lemma joinLimit (hM : isVonNeumann H M) {P : ι → Operator H}
    (hm : ∀ i, P i ∈ M) (hp : ∀ i, IsStarProjection (P i))
    (ho : Pairwise fun i j => P i * P j = 0) {Q : Operator H}
    (lim : Tendsto (sums P) atTop (@nhds _ (sot H) Q)) : Joined M P Q := by
  classical
  obtain ⟨L, hL, pl, hl⟩ := MonotoneNets.orthogonalSum H M hM ι P hm hp ho
  have eq : Q = L := ContinuousLinearMap.ext fun x =>
    tendsto_nhds_unique (pointwise.mp lim x) (pointwise.mp hl x)
  subst L
  have pq : isProjection H M Q := ⟨hL, pl.isSelfAdjoint.star_eq, pl.isIdempotentElem.eq⟩
  refine ⟨pq, lim, fun i => ⟨⟨hm i, (hp i).isSelfAdjoint.star_eq,
    (hp i).isIdempotentElem.eq⟩, pq, ?_⟩, fun R hr hu => ⟨pq, hr, ?_⟩⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨P i x, tendsto_nhds_unique (pointwise.mp lim (P i x)) ?_⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with s hs
    have e := restrict_sum (fun j => (hp j).isIdempotentElem.eq) ho hs
    simp only [sums, Finset.sum_singleton] at e
    change P i x = sums P s (P i x)
    rw [← mul_apply_eq_comp, e]
  · have fixed (i) : R * P i = P i := by
      apply ContinuousLinearMap.ext
      intro x
      obtain ⟨y, hy⟩ := (hu i).2.2 (Set.mem_range_self x)
      change R y = P i x at hy
      rw [mul_apply_eq_comp, ← hy, ← mul_apply_eq_comp, hr.2.2]
    rintro _ ⟨x, rfl⟩
    refine ⟨Q x, tendsto_nhds_unique (R.continuous.continuousAt.tendsto.comp
      (pointwise.mp lim x)) ?_⟩
    apply (pointwise.mp lim x).congr'
    refine Eventually.of_forall fun s => ?_
    change sums P s x = R (sums P s x)
    rw [← mul_apply_eq_comp]
    simp only [sums, Finset.mul_sum, fixed]

private lemma initialJoin (hM : isVonNeumann H M) {V : ι → Operator H}
    (hv : ∀ i, V i ∈ M)
    (hp : ∀ i, IsStarProjection (star (V i) * V i))
    (hq : ∀ i, IsStarProjection (V i * star (V i)))
    (op : Pairwise fun i j => (star (V i) * V i) * (star (V j) * V j) = 0)
    (oq : Pairwise fun i j => (V i * star (V i)) * (V j * star (V j)) = 0)
    {T : Operator H} (lim : Tendsto (sums V) atTop (@nhds _ (sot H) T))
    (adj : Tendsto (fun s => star (sums V s)) atTop (@nhds _ (sot H) (star T))) :
    Joined M (fun i => star (V i) * V i) (star T * T) := by
  apply joinLimit hM (fun i => mul_mem (star_mem (hv i)) (hv i)) hp op
  have b := contraction hp hq op oq
  have ba (s) : ‖star (sums V s)‖ ≤ 1 := by rw [norm_star]; exact b s
  have h := ((C05.boundedConvergence H (Finset ι) atTop _ _ 1
    (Eventually.of_forall ba)).2.2.2 _ _ 1 (Eventually.of_forall b)).1 adj lim
  exact h.congr' (Eventually.of_forall (diagonal hq oq))

theorem partialIsometrySum : Spec.partialIsometrySum.{u,v} := by
  intro H _ _ _ M hM ι V hv hp hq op oq
  obtain ⟨T, ht, lim⟩ := strongLimit hM hv hp hq op oq
  let W := fun i => star (V i)
  have hw (i) : W i ∈ M := star_mem (hv i)
  have wp (i) : IsStarProjection (star (W i) * W i) := by
    simpa only [W, star_star] using hq i
  have wq (i) : IsStarProjection (W i * star (W i)) := by
    simpa only [W, star_star] using hp i
  have wo : Pairwise fun i j => (star (W i) * W i) * (star (W j) * W j) = 0 := by
    simpa only [W, star_star] using oq
  have wz : Pairwise fun i j => (W i * star (W i)) * (W j * star (W j)) = 0 := by
    simpa only [W, star_star] using op
  obtain ⟨U, _, lu⟩ := strongLimit hM hw wp wq wo wz
  have es (s) : star (sums V s) = sums W s := star_sum s V
  have adj : Tendsto (fun s => star (sums V s)) atTop (@nhds _ (sot H) U) :=
    lu.congr' (Eventually.of_forall fun s => (es s).symm)
  have eu : U = star T := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    have e (A : Operator H) : ⟪star A x, y⟫_ℂ = ⟪x, A y⟫_ℂ :=
      ContinuousLinearMap.adjoint_inner_left A y x
    rw [e]
    refine tendsto_nhds_unique ((pointwise.mp adj x).inner tendsto_const_nhds) ?_
    exact (tendsto_const_nhds.inner (pointwise.mp lim y)).congr'
      (Eventually.of_forall fun s => (e (sums V s)).symm)
  subst U
  refine ⟨T, ht, ?_, initialJoin hM hv hp hq op oq lim adj, ?_⟩
  · exact (both (f := sums V) (l := atTop) (T := T) (sot H)).mpr ⟨lim, adj⟩
  · have back : Tendsto (fun s => star (sums W s)) atTop
        (@nhds _ (sot H) (star (star T))) := by
      simp only [← es, star_star]
      exact lim
    have hj := initialJoin hM hw wp wq wo wz lu back
    simp only [W, star_star] at hj
    exact hj

end IndexGeometry.AN10.OrthogonalSum
