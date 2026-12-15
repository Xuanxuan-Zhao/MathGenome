import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.PiecePrediction
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LocalAdjust
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimitiveForms
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PositiveCutoff
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ProductCycle
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Batteries.Tactic.OpenPrivate

open Filter
open scoped BigOperators Topology

namespace OrdinaryV89

open private ratio_primitivePart from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimitiveForms

universe u

noncomputable section

private abbrev Rows (Y : Type*) [TopologicalSpace Y] := ℕ → C(Y, ℂ)

private def intervalSum {Y : Type*} [TopologicalSpace Y]
    (T : Y → Y) (hT : Continuous T) (a : ArithmeticSequence)
    (G : Rows Y) (I : IntegerInterval) : C(Y, ℂ) :=
  ∑ n ∈ I.indices, a n • (G n).comp ⟨T^[n - I.lower], hT.iterate _⟩

private theorem intervalSum_apply {Y : Type*} [TopologicalSpace Y]
    (T : Y → Y) (hT : Continuous T) (a : ArithmeticSequence)
    (G : Rows Y) (I : IntegerInterval) (y : Y) :
    intervalSum T hT a G I y =
      ∑ n ∈ I.indices, a n * G n ((T^[n - I.lower]) y) := by
  simp [intervalSum, ContinuousMap.sum_apply, smul_eq_mul]

private theorem piecewise_eq_sum_norm {Y : Type*}
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (T : Y → Y) (hT : Continuous T) (a : ArithmeticSequence)
    (G : Rows Y) {N : ℕ} (P : IntervalPartition N) :
    piecewiseAverage T a (fun n y => G n y) P =
      (∑ I ∈ P.intervals, ‖intervalSum T hT a G I‖) / N := by
  unfold piecewiseAverage
  congr 1
  apply Finset.sum_congr rfl
  intro I _
  simp only [← intervalSum_apply T hT a]
  exact (ContinuousMap.norm_eq_iSup_norm _).symm

private def partitionSeminorm {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (T : Y → Y) (hT : Continuous T) (a : ArithmeticSequence)
    {N : ℕ} (P : IntervalPartition N) (G : Rows Y) : ℝ :=
  (∑ I ∈ P.intervals, ‖intervalSum T hT a G I‖) / N

section Bounds

variable {Y : Type*} [MetricSpace Y] [CompactSpace Y]
  (T : Y → Y) (hT : Continuous T) (a : ArithmeticSequence)

private theorem partitionSeminorm_nonneg {N : ℕ} (P : IntervalPartition N) (G : Rows Y) :
    0 ≤ partitionSeminorm T hT a P G := by
  unfold partitionSeminorm
  positivity

private theorem partitionSeminorm_add {N : ℕ} (P : IntervalPartition N) (G H : Rows Y) :
    partitionSeminorm T hT a P (G + H) ≤
      partitionSeminorm T hT a P G + partitionSeminorm T hT a P H := by
  unfold partitionSeminorm
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  apply Finset.sum_le_sum
  intro I _
  have h : intervalSum T hT a (G + H) I =
      intervalSum T hT a G I + intervalSum T hT a H I := by
    ext y
    simp [intervalSum_apply, ContinuousMap.add_apply, mul_add, Finset.sum_add_distrib]
  rw [h]
  exact norm_add_le _ _

private theorem partitionSeminorm_smul {N : ℕ} (P : IntervalPartition N) (c : ℂ) (G : Rows Y) :
    partitionSeminorm T hT a P (c • G) = ‖c‖ * partitionSeminorm T hT a P G := by
  unfold partitionSeminorm
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro I _
  have h : intervalSum T hT a (c • G) I = c • intervalSum T hT a G I := by
    ext y
    simp only [intervalSum_apply, Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [h, norm_smul]

private theorem partitionSeminorm_le {N : ℕ} (P : IntervalPartition N) (G : Rows Y) :
    partitionSeminorm T hT a P G ≤
      (∑ n ∈ LocalUniformity.initialSegment N, ‖a n‖ * ‖G n‖) / N := by
  unfold partitionSeminorm
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  rw [← P.cover, Finset.sum_biUnion P.disjoint]
  apply Finset.sum_le_sum
  intro I _
  unfold intervalSum
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun y => (G n).norm_coe_le_norm _

private def nullRows (partitions : (N : ℕ) → IntervalPartition N) :
    Submodule ℂ (Rows Y) where
  carrier := {G | Tendsto (fun N => partitionSeminorm T hT a (partitions N) G) atTop (𝓝 0)}
  zero_mem' := by
    change Tendsto (fun N => partitionSeminorm T hT a (partitions N) 0) atTop (𝓝 0)
    simp [partitionSeminorm, intervalSum]
  add_mem' := by
    intro G H hG hH
    change Tendsto _ atTop (𝓝 (0 : ℝ)) at hG hH ⊢
    exact squeeze_zero (fun N => partitionSeminorm_nonneg T hT a _ _)
      (fun N => partitionSeminorm_add T hT a _ G H) (by simpa using hG.add hH)
  smul_mem' := by
    intro c G hG
    change Tendsto _ atTop (𝓝 (0 : ℝ)) at hG ⊢
    simp only [partitionSeminorm_smul]
    simpa using hG.const_mul ‖c‖

private theorem mem_nullRows_of_eventually_zero
    (partitions : (N : ℕ) → IntervalPartition N) (G : Rows Y)
    (hG : ∀ᶠ n in atTop, G n = 0) :
    G ∈ nullRows T hT a partitions := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 hG
  let C := ∑ n ∈ Finset.range m, ‖a n‖ * ‖G n‖
  have hbound (N : ℕ) :
      partitionSeminorm T hT a (partitions N) G ≤ C / N := by
    refine (partitionSeminorm_le T hT a _ _).trans
      (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N))
    calc
      _ = ∑ n ∈ (LocalUniformity.initialSegment N).filter (· < m), ‖a n‖ * ‖G n‖ := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro n hn hn'
        have hmn : m ≤ n := by
          by_contra! h
          exact hn' (Finset.mem_filter.mpr ⟨hn, h⟩)
        simp [hm n hmn]
      _ ≤ C := Finset.sum_le_sum_of_subset_of_nonneg
        (fun n hn => Finset.mem_range.mpr (Finset.mem_filter.mp hn).2)
        (fun _ _ _ => by positivity)
  exact squeeze_zero (fun N => partitionSeminorm_nonneg T hT a _ _) hbound
    (tendsto_const_div_atTop_nhds_zero_nat C)

end Bounds

private theorem eventually_pos_eval (L : AffineForm) :
    ∀ᶠ n : ℕ in atTop, 0 < L.eval (n : ℤ) := by
  filter_upwards [eventually_ge_atTop (affineCutoff (fun _ : Fin 1 => L))] with n hn
  exact affine_eval_pos_of_cutoff (fun _ : Fin 1 => L) (n : ℤ) (by exact_mod_cast hn) 0

private theorem bounded_multiplicative_one :
    OneBounded (fun _ => (1 : ℂ)) ∧ Multiplicative (fun _ => (1 : ℂ)) := by
  exact ⟨by intro n hn; simp, rfl, by intro m n hm hn h; simp⟩

private theorem bounded_multiplicative_mul {f g : ArithmeticSequence}
    (hf : OneBounded f ∧ Multiplicative f) (hg : OneBounded g ∧ Multiplicative g) :
    OneBounded (f * g) ∧ Multiplicative (f * g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    change ‖f n * g n‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hf.1 n hn) (norm_nonneg _)).trans
      (by simpa using hg.1 n hn)
  · change f 1 * g 1 = 1
    simp [hf.2.1, hg.2.1]
  · intro m n hm hn h
    change f (m * n) * g (m * n) = (f m * g m) * (f n * g n)
    rw [hf.2.2 m n hm hn h, hg.2.2 m n hm hn h]
    ring

private theorem bounded_multiplicative_star {f : ArithmeticSequence}
    (hf : OneBounded f ∧ Multiplicative f) :
    OneBounded (star f) ∧ Multiplicative (star f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    simpa using hf.1 n hn
  · simp [hf.2.1]
  · intro m n hm hn h
    simp [hf.2.2 m n hm hn h, star_mul, mul_comm]

/-- Rows that eventually equal one grouped affine product times a continuous observable. -/
private def groupedRows {Y : Type*} [TopologicalSpace Y] (S : Finset AffineForm) :
    Set (Rows Y) :=
  {G | ∃ (g : S → ArithmeticSequence) (H : C(Y, ℂ)),
    (∀ P, OneBounded (g P) ∧ Multiplicative (g P)) ∧
    ∀ᶠ n : ℕ in atTop, ∀ y,
      G n y = (∏ P : S, g P ((P.val.eval (n : ℤ)).toNat)) * H y}

private theorem constRows_mem {Y : Type*} [TopologicalSpace Y] (S : Finset AffineForm)
    (H : C(Y, ℂ)) : (fun _ => H) ∈ groupedRows S := by
  exact ⟨fun _ _ => 1, H, fun _ => bounded_multiplicative_one,
    Eventually.of_forall fun n y => by simp⟩

private def groupedAlgebra {Y : Type*} [TopologicalSpace Y] (S : Finset AffineForm) :
    StarSubalgebra ℂ (Rows Y) where
  carrier := (Submodule.span ℂ (groupedRows (Y := Y) S) : Set (Rows Y))
  add_mem' := (Submodule.span ℂ (groupedRows S)).add_mem
  zero_mem' := (Submodule.span ℂ (groupedRows S)).zero_mem
  algebraMap_mem' c := Submodule.subset_span (constRows_mem S (ContinuousMap.const Y c))
  one_mem' := Submodule.subset_span (constRows_mem S 1)
  mul_mem' := by
    intro G H hG hH
    change G ∈ Submodule.span ℂ (groupedRows S) at hG
    change H ∈ Submodule.span ℂ (groupedRows S) at hH
    change G * H ∈ Submodule.span ℂ (groupedRows S)
    apply LinearMap.BilinMap.apply_apply_mem_of_mem_span _ _ _ (LinearMap.mul ℂ (Rows Y))
      _ _ _ hG hH
    rintro G ⟨g, U, hg, hG⟩ H ⟨h, V, hh, hH⟩
    apply Submodule.subset_span
    refine ⟨fun P => g P * h P, U * V,
      fun P => bounded_multiplicative_mul (hg P) (hh P), ?_⟩
    filter_upwards [hG, hH] with n hnG hnH
    intro y
    change (G * H) n y = _
    simp only [Pi.mul_apply, ContinuousMap.mul_apply, hnG y, hnH y, Finset.prod_mul_distrib]
    ring
  star_mem' := by
    intro G hG
    change G ∈ Submodule.span ℂ (groupedRows S) at hG
    change star G ∈ Submodule.span ℂ (groupedRows S)
    induction hG using Submodule.span_induction with
    | mem G hG =>
      obtain ⟨g, H, hg, hG⟩ := hG
      apply Submodule.subset_span
      refine ⟨fun P => star (g P), star H, fun P => bounded_multiplicative_star (hg P), ?_⟩
      filter_upwards [hG] with n hn
      intro y
      simp [ContinuousMap.star_apply, hn y, map_prod, ← starRingEnd_apply, mul_comm]
    | zero => simp
    | add x y hx hy ihx ihy => simpa only [star_add] using Submodule.add_mem _ ihx ihy
    | smul c x hx ih => simpa only [star_smul] using Submodule.smul_mem _ (star c) ih

private def observationRows {k : ℕ} (F : ExternalObservations k)
    {Y : Type*} [TopologicalSpace Y] : C((Fin k → ↥K) × Y, ℂ) →⋆ₐ[ℂ] Rows Y where
  toFun Φ n := Φ.comp ⟨fun y => (F.point (n : ℤ), y), continuous_const.prodMk continuous_id⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

private def observationCoord {k : ℕ} {Y : Type*} [TopologicalSpace Y]
    (j : Fin k) : C((Fin k → ↥K) × Y, ℂ) :=
  ⟨fun p => (p.1 j : ℂ), continuous_subtype_val.comp ((continuous_apply j).comp continuous_fst)⟩

private theorem observationCoord_mem {k : ℕ} (F : ExternalObservations k)
    {Y : Type*} [TopologicalSpace Y] (j : Fin k) :
    observationRows F (observationCoord (Y := Y) j) ∈ groupedAlgebra (primitiveGroups F.forms) := by
  classical
  let L := F.forms j
  let S := primitiveGroups F.forms
  let P : S := ⟨L.primitivePart, (primitiveGroups_properties F.forms).1 j⟩
  obtain ⟨hd, hL⟩ := (AffineForm.primitive_decomposition L).2
  obtain ⟨r, c, g, hg, hsum⟩ := LocalAdjust.dilation
    (F.factors j) L.content (F.oneBounded j) (F.multiplicative j) hd
  let W : Fin r → Rows Y := fun i n => ContinuousMap.const Y
    (g i ((P.val.eval (n : ℤ)).toNat))
  let U : Rows Y := observationRows F (observationCoord (Y := Y) j)
  let D : Rows Y := U - ∑ i, c i • W i
  have hW (i : Fin r) : W i ∈ groupedRows S := by
    refine ⟨Function.update (fun _ _ => 1) P (g i), 1, ?_, ?_⟩
    · intro Q
      by_cases h : Q = P
      · subst Q
        simpa using hg i
      · simpa [Function.update_of_ne h] using bounded_multiplicative_one
    · apply Eventually.of_forall
      intro n y
      simp only [W, ContinuousMap.const_apply, ContinuousMap.one_apply, mul_one]
      rw [Finset.prod_eq_single P]
      · simp
      · intro Q _ hQ
        simp [Function.update_of_ne hQ]
      · simp
  have hD : D ∈ groupedRows S := by
    refine ⟨fun _ _ => 1, 0, fun _ => bounded_multiplicative_one, ?_⟩
    filter_upwards [eventually_pos_eval P.val] with n hn
    have heval : L.eval (n : ℤ) = (L.content : ℤ) * P.val.eval n := by
      calc
        L.eval (n : ℤ) = (L.primitivePart.scale L.content hd).eval n :=
          congrArg (fun M : AffineForm => M.eval (n : ℤ)) hL.symm
        _ = _ := AffineForm.scale_eval _ _ _ _
    have hpos : 0 < L.eval (n : ℤ) := by
      rw [heval]
      exact mul_pos (by exact_mod_cast hd) hn
    intro y
    change (zeroExtend (F.factors j) (L.eval n)) -
        (∑ i, c i • W i) n y = _
    rw [zeroExtend_positive _ _ hpos, heval, Int.toNat_mul (Int.natCast_nonneg _) hn.le, Int.toNat_natCast,
      hsum _ (show 0 < (P.val.eval (n : ℤ)).toNat by omega)]
    simp [W, ContinuousMap.sum_apply, Finset.sum_apply, smul_eq_mul]
  change U ∈ Submodule.span ℂ (groupedRows S)
  have hsumMem : (∑ i, c i • W i) ∈ Submodule.span ℂ (groupedRows S) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (hW i))
  simpa [D] using Submodule.add_mem _ (Submodule.subset_span hD) hsumMem

private theorem observationAlgebra_separates {k : ℕ} (F : ExternalObservations k)
    {Y : Type*} [MetricSpace Y] :
    ((groupedAlgebra (Y := Y) (primitiveGroups F.forms)).comap
      (observationRows F)).SeparatesPoints := by
  classical
  intro p q hpq
  by_cases hy : p.2 = q.2
  · have hx : p.1 ≠ q.1 := fun h => hpq (Prod.ext h hy)
    have ⟨j, hj⟩ : ∃ j, p.1 j ≠ q.1 j := by
      by_contra! h
      exact hx (funext h)
    exact ⟨observationCoord j, ⟨observationCoord j, observationCoord_mem F j, rfl⟩,
      fun h => hj (Subtype.ext h)⟩
  · let H : C(Y, ℂ) := ⟨fun y => (dist y p.2 : ℂ), Complex.continuous_ofReal.comp
        (continuous_id.dist continuous_const)⟩
    refine ⟨H.comp ⟨Prod.snd, continuous_snd⟩, ⟨H.comp ⟨Prod.snd, continuous_snd⟩, ?_, rfl⟩, ?_⟩
    · exact Submodule.subset_span (constRows_mem _ H)
    · change (dist p.2 p.2 : ℂ) ≠ (dist q.2 p.2 : ℂ)
      simpa [eq_comm] using hy

private def targetRows {Y : Type*} [TopologicalSpace Y] (b : ArithmeticSequence)
    (L : AffineForm) : Rows Y →ₗ[ℂ] Rows Y where
  toFun G n := zeroExtend b (L.eval (n : ℤ)) • G n
  map_add' G H := by
    ext n y
    simp only [Pi.add_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, mul_add]
  map_smul' c G := by
    funext n
    simp only [Pi.smul_apply, RingHom.id_apply]
    exact smul_comm (zeroExtend b (L.eval (n : ℤ))) c (G n)

private theorem groupedRows_null {b : ArithmeticSequence} (hb : OneBounded b)
    (hm : Multiplicative b) {k : ℕ} (F : ExternalObservations k)
    (L : AffineForm) (hL : ∀ j, L.ratio ≠ (F.forms j).ratio)
    {Y : Type u} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (T : Y → Y) (hT : Continuous T) (hzero : LocalUniformity.HasZeroOrbitBallEntropy T)
    (a : ArithmeticSequence) (ha : BoundedPeriodic a)
    (partitions : (N : ℕ) → IntervalPartition N) (hP : SublinearPartitionCount partitions)
    (hJ : J.{u} b) :
    Submodule.span ℂ (groupedRows (Y := Y) (primitiveGroups F.forms)) ≤
      (nullRows T hT a partitions).comap (targetRows b L) := by
  classical
  apply Submodule.span_le.mpr
  rintro G ⟨g, H, hg, hG⟩
  let S := primitiveGroups F.forms
  let r := Fintype.card S
  let e : Fin r ≃ S := (Fintype.equivFin S).symm
  have hfront (P : S) : L.ratio ≠ P.val.ratio := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp P.property
    rw [← hj, ratio_primitivePart]
    exact hL j
  let B : MixedAffineFamily b (r + 1) :=
    { arity_pos := Nat.succ_pos _
      forms := Fin.cons L (fun i => (e i).val)
      factors := Fin.cons b (fun i => g (e i))
      first_factor := rfl
      oneBounded := Fin.cases hb (fun i => (hg (e i)).1)
      multiplicative := Fin.cases hm (fun i => (hg (e i)).2)
      distinct_ratios := by
        intro i j
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
        · intro _
          rfl
        · exact fun h => (hfront (e j) h).elim
        · exact fun h => (hfront (e i) h.symm).elim
        · intro h
          congr 1
          exact e.injective (Subtype.ext
            ((primitiveGroups_properties F.forms).2.2 (e i).property (e j).property h)) }
  let V : Rows Y := fun n => affineProduct B.forms B.factors (n : ℤ) • H
  have hV : V ∈ nullRows T hT a partitions := by
    have h := hJ (r + 1) B Y T hT hzero H a ha partitions hP
    change Tendsto (fun N => partitionSeminorm T hT a (partitions N) V) atTop (𝓝 0)
    simpa only [← piecewise_eq_sum_norm T hT a V, V, ContinuousMap.smul_apply,
      smul_eq_mul, partitionSeminorm] using h
  have hpos : ∀ᶠ n : ℕ in atTop, ∀ P : S, 0 < P.val.eval (n : ℤ) :=
    eventually_all.mpr fun P => eventually_pos_eval P.val
  have hdiff : ∀ᶠ n : ℕ in atTop, (targetRows b L G - V) n = 0 := by
    filter_upwards [hG, hpos] with n hn hnpos
    ext y
    simp only [Pi.sub_apply, ContinuousMap.sub_apply, ContinuousMap.zero_apply]
    change (zeroExtend b (L.eval (n : ℤ)) • G n) y -
      (affineProduct B.forms B.factors (n : ℤ) • H) y = 0
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    rw [hn y, affineProduct, Fin.prod_univ_succ]
    change _ - (zeroExtend b (L.eval (n : ℤ)) *
      (∏ i : Fin r, zeroExtend (g (e i)) ((e i).val.eval (n : ℤ)))) * H y = 0
    simp_rw [zeroExtend_positive _ _ (hnpos (e _))]
    rw [e.prod_comp (fun P : S => g P ((P.val.eval (n : ℤ)).toNat))]
    ring
  have hz := mem_nullRows_of_eventually_zero T hT a partitions _ hdiff
  change targetRows b L G ∈ nullRows T hT a partitions
  simpa using Submodule.add_mem _ hz hV

private theorem targetRows_approx_bound {b : ArithmeticSequence} (hb : OneBounded b)
    {k : ℕ} (F : ExternalObservations k) (L : AffineForm)
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [CompactSpace ↥K]
    (T : Y → Y) (hT : Continuous T) (a : ArithmeticSequence) {C : ℝ}
    (hC : 0 ≤ C) (ha : ∀ n : ℕ, 0 < n → ‖a n‖ ≤ C)
    {N : ℕ} (P : IntervalPartition N) (Φ : C((Fin k → ↥K) × Y, ℂ)) :
    partitionSeminorm T hT a P (targetRows b L (observationRows F Φ)) ≤ C * ‖Φ‖ := by
  refine (partitionSeminorm_le T hT a _ _).trans ?_
  have hnorm (n : ℕ) : ‖targetRows b L (observationRows F Φ) n‖ ≤ ‖Φ‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
    intro y
    change ‖(zeroExtend b (L.eval (n : ℤ)) • (observationRows F Φ) n) y‖ ≤ ‖Φ‖
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    change ‖zeroExtend b (L.eval (n : ℤ)) * Φ (F.point (n : ℤ), y)‖ ≤ ‖Φ‖
    rw [norm_mul]
    have hz : ‖zeroExtend b (L.eval (n : ℤ))‖ ≤ 1 := zeroExtend_mem_K b hb _
    exact (mul_le_mul hz (Φ.norm_coe_le_norm _) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hs : (∑ n ∈ LocalUniformity.initialSegment N,
      ‖a n‖ * ‖targetRows b L (observationRows F Φ) n‖) ≤ (N : ℝ) * (C * ‖Φ‖) := by
    calc
      _ ≤ ∑ _n ∈ LocalUniformity.initialSegment N, C * ‖Φ‖ := by
        apply Finset.sum_le_sum
        intro n hn
        have hn' : 0 < n := (Finset.mem_Icc.mp hn).1
        exact mul_le_mul (ha n hn') (hnorm n) (norm_nonneg _) hC
      _ = _ := by simp [LocalUniformity.initialSegment, Nat.card_Icc]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
    positivity
  · exact (div_le_iff₀ (by exact_mod_cast hN)).mpr (by simpa [mul_comm] using hs)

theorem e_to_piecewisePrediction : PiecePredictionSpec.eToPiecewisePredictionStatement.{u} := by
  classical
  intro b hb hm hE k F L hL Y _ _ _ T hT hzero Φ a ha partitions hP
  let : CompactSpace ↥K := by
    have hK : K = Metric.closedBall (0 : ℂ) 1 := by
      ext z
      simp [K, dist_eq_norm]
    exact isCompact_iff_compactSpace.mp (hK ▸ isCompact_closedBall (0 : ℂ) 1)
  obtain ⟨C, hC, haC⟩ := ha.1
  let A := (groupedAlgebra (Y := Y) (primitiveGroups F.forms)).comap (observationRows F)
  have hdense : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A
      (observationAlgebra_separates F)
  have hΦ : Φ ∈ closure (A : Set C((Fin k → ↥K) × Y, ℂ)) := by
    change Φ ∈ A.topologicalClosure
    rw [hdense]
    trivial
  let W := targetRows (Y := Y) b L ∘ observationRows F
  have hW (n : ℕ) (y : Y) : W Φ n y =
      zeroExtend b (L.eval (n : ℤ)) * Φ (F.point (n : ℤ), y) := by
    change (zeroExtend b (L.eval (n : ℤ)) • (observationRows F Φ) n) y = _
    rw [ContinuousMap.smul_apply, smul_eq_mul]
    rfl
  simp_rw [← hW]
  simp only [piecewise_eq_sum_norm T hT a (W Φ)]
  change Tendsto (fun N => partitionSeminorm T hT a (partitions N) (W Φ)) atTop (𝓝 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hCp : 0 < C + 1 := by linarith
  have hδ : 0 < ε / 2 / (C + 1) := by positivity
  obtain ⟨Ψ, hΨ, hnear⟩ := Metric.mem_closure_iff.mp hΦ _ hδ
  have hnull : W Ψ ∈ nullRows T hT a partitions :=
    groupedRows_null hb hm F L hL T hT hzero a ha partitions hP (e_to_j b hE) hΨ
  have hsmall : ∀ᶠ N : ℕ in atTop, partitionSeminorm T hT a (partitions N) (W Ψ) < ε / 2 := by
    have ht : Tendsto (fun N => partitionSeminorm T hT a (partitions N) (W Ψ))
        atTop (𝓝 0) := hnull
    exact ht.eventually (gt_mem_nhds (by positivity))
  have herror : C * ‖Φ - Ψ‖ ≤ ε / 2 := calc
    _ ≤ (C + 1) * ‖Φ - Ψ‖ := by gcongr; linarith
    _ ≤ (C + 1) * (ε / 2 / (C + 1)) := by
      gcongr
      exact (by simpa [dist_eq_norm] using hnear : ‖Φ - Ψ‖ < ε / 2 / (C + 1)).le
    _ = _ := by field_simp
  have hsplit : W Φ = W Ψ + W (Φ - Ψ) := by
    change targetRows b L (observationRows F Φ) = targetRows b L (observationRows F Ψ) +
      targetRows b L (observationRows F (Φ - Ψ))
    rw [← map_add, ← map_add, add_sub_cancel]
  filter_upwards [hsmall] with N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (partitionSeminorm_nonneg T hT a _ _)]
  calc
    _ ≤ partitionSeminorm T hT a (partitions N) (W Ψ) +
        partitionSeminorm T hT a (partitions N) (W (Φ - Ψ)) := by
      rw [hsplit]
      exact partitionSeminorm_add T hT a _ _ _
    _ < ε := by
      have h := (targetRows_approx_bound hb F L T hT a hC haC (partitions N) (Φ - Ψ)).trans herror
      change partitionSeminorm T hT a (partitions N) (W (Φ - Ψ)) ≤ ε / 2 at h
      linarith

end

end OrdinaryV89
