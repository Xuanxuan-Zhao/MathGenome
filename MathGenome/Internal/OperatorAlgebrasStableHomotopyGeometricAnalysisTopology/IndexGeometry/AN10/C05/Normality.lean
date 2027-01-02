import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C05.Normality
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.LocalCoefficient
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.PositiveLift
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.Predual
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.BoundedTopologies
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.Monotone
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C03.PositiveExtension

noncomputable section
namespace IndexGeometry.AN10.C05
open IndexGeometry.AN10.Star TraceClass ExpandedFA.TraceIdeals.TraceClassDefinitions Filter Topology
open scoped ComplexOrder InnerProductSpace
universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : StarSubalgebra ℂ (Operator H)} {φ : M →L[ℂ] ℂ}
set_option maxHeartbeats 1200000

private lemma normClosed (hM : isVonNeumann H M) : IsClosed (M : Set (Operator H)) := by
  rw [(isVonNeumann_iff_bicommutant H M).mp hM]
  exact Set.isClosed_centralizer _

private lemma increasing (hM : isVonNeumann H M)
    (hp : ∀ x : M, 0 ≤ φ (star x * x)) {x y : M} (h : x.val ≤ y.val) :
    φ x ≤ φ y := by
  let hc := normClosed hM
  let : CStarAlgebra M := {}
  obtain ⟨z,hz⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (sub_nonneg.mpr (show x ≤ y from h))
  rw [← sub_nonneg, ← map_sub, hz]
  exact hp z

private lemma normal_sup (hM : isVonNeumann H M)
    (hp : ∀ x : M, 0 ≤ φ (star x * x)) (hn : isNormalFunctional H M φ.toLinearMap) :
    Spec.preservesSuprema.{u,v} φ := by
  intro ι _ _ _ A ha hm hb a hl
  let B := fun i => (A i).val
  obtain ⟨L, -, -, lub, lim⟩ := MonotoneNets.vonNeumannSupremum H M hM ι B
    (fun i => (A i).property) ha hm hb
  rw [lub.unique hl] at lim
  have hw : Tendsto B atTop (@nhds _ (wot H) a.val) := by
    unfold Spec.sot at lim
    unfold wot Spec.wot
    rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds] at lim ⊢
    intro p
    exact tendsto_const_nhds.inner (lim p.1)
  obtain ⟨C,hC⟩ := hb
  have hu := (boundedConvergence H ι atTop B a.val C (Eventually.of_forall hC)).1.mp hw
  have ht : Tendsto A atTop (@nhds M (.induced Subtype.val (ultraweak H)) a) := by
    letI : TopologicalSpace (Operator H) := ultraweak H
    rw [nhds_induced, tendsto_comap_iff]
    exact hu
  apply isLUB_of_tendsto_atTop
  · intro i j hij
    exact (Complex.le_def.mp (increasing hM hp (hm hij))).1
  · letI : TopologicalSpace M := .induced Subtype.val (ultraweak H)
    exact (Complex.continuous_re.tendsto _).comp ((hn.tendsto a).comp ht)

private lemma partialProj {ι : Type v} {P : ι → M}
    (hp : ∀ i, IsStarProjection (P i)) (ho : Pairwise fun i j => P i * P j = 0)
    (F : Finset ι) : IsStarProjection (∑ i ∈ F, P i) := by
  classical
  induction F using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact IsStarProjection.zero _
  | @insert i F hi ih =>
    rw [Finset.sum_insert hi]
    apply (hp i).add ih
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun j hj => ho (by rintro rfl; exact hi hj)

private lemma partialMono (hM : isVonNeumann H M) {ι : Type v} {P : ι → M}
    (hp : ∀ i, IsStarProjection (P i)) :
    Monotone (fun F : Finset ι => (∑ i ∈ F, P i).val) := by
  let hc := normClosed hM
  let : CStarAlgebra M := {}
  intro F G h
  exact show (∑ i ∈ F, P i) ≤ ∑ i ∈ G, P i from
    Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ => (hp i).nonneg

private lemma sup_add (hM : isVonNeumann H M)
    (hp : ∀ x : M, 0 ≤ φ (star x * x)) (hs : Spec.preservesSuprema.{u,v} φ) :
    Spec.completelyAdditive.{u,v} φ := by
  intro ι P hP ho a hl
  let A := fun F : Finset ι => ∑ i ∈ F, P i
  have hF (F) : IsStarProjection (A F).val := (partialProj hP ho F).map M.subtype
  have hm := partialMono hM hP
  have lub := hs _ A (fun F => (hF F).nonneg) hm ⟨1, fun F => (hF F).norm_le _⟩ a hl
  have hr := tendsto_atTop_isLUB (fun i j hij =>
    (Complex.le_def.mp (increasing hM hp (hm hij))).1) lub
  have realval (x : M) (hx : 0 ≤ x.val) : φ x = ((φ x).re : ℂ) := by
    apply Complex.eq_re_of_ofReal_le (r := 0)
    simpa using increasing hM hp (x := 0) (y := x) hx
  rw [realval a ((hF ∅).nonneg.trans (hl.1 ⟨∅,rfl⟩))]
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).congr'
  filter_upwards with F
  exact (realval (A F) (hF F).nonneg).symm.trans (map_sum φ P F)

private lemma sumLUB (hM : isVonNeumann H M) {ι : Type v} (P : ι → M)
    (hp : ∀ i, IsStarProjection (P i)) (ho : Pairwise fun i j => P i * P j = 0) :
    ∃ a : M, IsStarProjection a ∧
      IsLUB (Set.range fun F : Finset ι => (∑ i ∈ F, P i).val) a.val := by
  let A := fun F : Finset ι => (∑ i ∈ F, P i).val
  have hF (F) : IsStarProjection (A F) := (partialProj hp ho F).map M.subtype
  obtain ⟨L, hL, -, lub, lim⟩ := MonotoneNets.vonNeumannSupremum H M hM _ A
    (fun F => (∑ i ∈ F, P i).property) (fun F => (hF F).nonneg)
    (partialMono hM hp) ⟨1, fun F => (hF F).norm_le _⟩
  obtain ⟨Q, -, hQ, hlim⟩ := MonotoneNets.orthogonalSum H M hM ι (fun i => (P i).val)
    (fun i => (P i).property) (fun i => (hp i).map M.subtype)
    (fun _ _ h => congrArg Subtype.val (ho h))
  have eq : L = Q := by
    have he : A = fun F : Finset ι => ∑ i ∈ F, (P i).val := funext fun F => map_sum M.subtype P F
    rw [he] at lim
    unfold Spec.sot at lim hlim
    rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds] at lim hlim
    exact ContinuousLinearMap.ext fun x => tendsto_nhds_unique (lim x) (hlim x)
  subst Q
  exact ⟨⟨L,hL⟩, ⟨Subtype.ext hQ.isIdempotentElem.eq, Subtype.ext hQ.isSelfAdjoint.star_eq⟩, lub⟩

private def Good (φ : M →L[ℂ] ℂ) (q : M) : Prop :=
  IsStarProjection q ∧ q ≠ 0 ∧ ∃ ξ η : H, ∀ x : M, φ (x * q) = ⟪η, x.val ξ⟫_ℂ

private lemma partition (hM : isVonNeumann H M)
    (hp : ∀ x : M, 0 ≤ φ (star x * x)) :
    ∃ (ι : Type u) (P : ι → M), (∀ i, Good φ (P i)) ∧
      Pairwise (fun i j => P i * P j = 0) ∧
      IsLUB (Set.range fun F : Finset ι => (∑ i ∈ F, P i).val) (1 : M).val := by
  let S : Set (Set M) := {s | (∀ q ∈ s, Good φ q) ∧ s.Pairwise (fun x y => x * y = 0)}
  obtain ⟨s,hs,hmax⟩ : ∃ s, Maximal (· ∈ S) s := by
    apply zorn_subset
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨?_, (Set.pairwise_sUnion hchain.directedOn).mpr
      (fun t ht => (hc ht).2)⟩, fun t ht => Set.subset_sUnion_of_mem ht⟩
    intro q hq
    obtain ⟨t,ht,hqt⟩ := Set.mem_sUnion.mp hq
    exact (hc ht).1 q hqt
  let P : s → M := Subtype.val
  have hP (i : s) := (hs.1 i i.property).1
  have ho : Pairwise fun i j => P i * P j = 0 :=
    fun i j hij => hs.2 i.property j.property (fun h => hij (Subtype.ext h))
  refine ⟨s,P,fun i => hs.1 i i.property,ho,?_⟩
  obtain ⟨a,ha,hl⟩ := sumLUB hM P hP ho
  suffices a = 1 by rwa [← this]
  by_contra hne
  obtain ⟨q,hq,hn,hqa,hv⟩ := LocalCoefficient.localCoefficient H M hM φ hp
    (1-a) ha.one_sub (sub_ne_zero.mpr (Ne.symm hne))
  let hc := normClosed hM
  let : CStarAlgebra M := {}
  have orth (b : M) (hb : b ∈ s) : q * b = 0 ∧ b * q = 0 := by
    have ble : b ≤ a := by
      have h := hl.1 (Set.mem_range_self ({⟨b,hb⟩} : Finset s))
      simpa [P] using h
    have pb := (hs.1 b hb).1
    have eq₁ := (hq.le_iff_mul_eq_left ha.one_sub).mp hqa
    have eq₂ := (hq.le_iff_mul_eq_right ha.one_sub).mp hqa
    constructor
    · rw [← eq₁, mul_assoc, sub_mul, one_mul, (pb.le_iff_mul_eq_right ha).mp ble,
        sub_self, mul_zero]
    · rw [← eq₂, ← mul_assoc, mul_sub, mul_one, (pb.le_iff_mul_eq_left ha).mp ble,
        sub_self, zero_mul]
  have hi : insert q s ∈ S := by
    refine ⟨?_, Set.pairwise_insert.mpr ⟨hs.2, fun b hb _ => orth b hb⟩⟩
    rintro b (rfl | hb)
    · exact ⟨hq,hn,hv⟩
    · exact hs.1 b hb
  have hqs := hmax hi (Set.subset_insert _ _) (Set.mem_insert q s)
  exact hn (hq.isIdempotentElem.eq.symm.trans (orth q hqs).1)

private lemma errorBound (hM : isVonNeumann H M)
    (hp : ∀ x : M, 0 ≤ φ (star x * x)) (a : M) (ha : IsStarProjection a)
    (ψ : M →L[ℂ] ℂ) (he : ∀ x, ψ x = φ (x * a)) :
    dist ψ φ ≤ Real.sqrt (‖φ‖ * ‖φ 1 - φ a‖) := by
  let hc := normClosed hM
  let : CStarAlgebra M := {}
  rw [dist_comm, dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  have hs := (C03.PositiveExtension.schwarz M φ hp).2 (star x) (1-a)
  rw [star_star, ha.one_sub.isSelfAdjoint.star_eq, ha.one_sub.isIdempotentElem.eq,
    mul_sub, mul_one, map_sub, map_sub] at hs
  rw [ContinuousLinearMap.sub_apply, he]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hn := (Complex.nonneg_iff.mp (hp (1-a))).1
  rw [ha.one_sub.isSelfAdjoint.star_eq, ha.one_sub.isIdempotentElem.eq, map_sub] at hn
  refine hs.trans ?_
  have hx : (φ (x * star x)).re ≤ ‖φ‖ * ‖x‖ ^ 2 := by
    refine (Complex.re_le_norm _).trans ((φ.le_opNorm _).trans ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (by rw [norm_star])) (norm_nonneg _)
  rw [mul_right_comm ‖φ‖]
  exact mul_le_mul hx (Complex.re_le_norm _) hn (by positivity)

private lemma add_normal (hM : isVonNeumann H M)
    (hp : ∀ x : M, 0 ≤ φ (star x * x)) (ha : Spec.completelyAdditive.{u,u} φ) :
    isNormalFunctional H M φ.toLinearMap := by
  obtain ⟨ι,P,hP,ho,hl⟩ := partition hM hp
  have proj (i) := (hP i).1
  have ht := ha ι P proj ho 1 hl
  choose ξ η hv using fun i => (hP i).2.2
  obtain ⟨N, -, -, -, -, ⟨D,J,hD,hJ,hclosed,-⟩,hr⟩ := concretePredual H M hM
  let A := fun F : Finset ι => ∑ i ∈ F, P i
  let q := fun F : Finset ι => ∑ i ∈ F, N.mkQ (theta (ξ i) (η i))
  have he (F : Finset ι) (x : M) : J (q F) x = φ (x * A F) := by
    rw [hJ]
    unfold q A
    rw [map_sum, Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hD, hv, (rankFormula H (ξ i) (η i) x.val).2]
  have ht' : Tendsto (fun F => φ (A F)) atTop (𝓝 (φ 1)) := by
    simpa only [A, map_sum] using
      (show Tendsto (fun F : Finset ι => ∑ i ∈ F, φ (P i)) atTop (𝓝 (φ 1)) from ht)
  have ht'' : Tendsto (fun F => Real.sqrt (‖φ‖ * ‖φ 1 - φ (A F)‖)) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := φ 1)).sub ht').norm.const_mul ‖φ‖).sqrt
  have hj : Tendsto (fun F => J (q F)) atTop (𝓝 φ) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun F => errorBound hM hp (A F) (partialProj proj ho F) _ (he F)) ht''
  obtain ⟨z,hz⟩ := hclosed.mem_of_tendsto hj (Eventually.of_forall fun F => ⟨q F,rfl⟩)
  obtain ⟨s,rfl⟩ := N.mkQ_surjective z
  apply (hr φ.toLinearMap).mpr
  refine ⟨s,fun x => ?_⟩
  change φ x = _
  rw [← hz,hJ,hD]

theorem normality : Spec.normality.{u,v} := by
  intro H _ _ _ M hM φ hp
  have forward (hn : isNormalFunctional H M φ.toLinearMap) :
      Spec.preservesSuprema.{u,u} φ ∧ Spec.preservesSuprema.{u,v} φ :=
    ⟨normal_sup hM hp hn, normal_sup hM hp hn⟩
  refine ⟨⟨positiveLift H M hM φ hp, ?_⟩, ⟨forward, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨s,-,hs⟩
    obtain ⟨_,_,_,_,_,_,hr⟩ := concretePredual H M hM
    exact (hr φ.toLinearMap).mpr ⟨s,hs⟩
  · exact fun h => add_normal hM hp (sup_add hM hp h.1)
  · exact fun hn => ⟨sup_add hM hp (forward hn).1, sup_add hM hp (forward hn).2⟩
  · exact fun h => add_normal hM hp h.1

end IndexGeometry.AN10.C05
