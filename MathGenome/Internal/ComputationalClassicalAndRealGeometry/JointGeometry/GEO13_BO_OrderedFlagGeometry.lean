import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_BO_OrderedFlagGeometry
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_BO_BundleGeometry
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalClassifying_Core
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Flags
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BO_BundleGeometry
noncomputable section

namespace JointGeometry.BO.OrderedFlagGeometry

open Bundle Function Set Topology Matrix
open JointGeometry.BO.Specs
open JointGeometry.UniversalBundle JointGeometry.UniversalClassifying
open JointGeometry.Flags.Specs (FlagSpace flagLine whitneyValue)
open JointGeometry.WhitneySum.Specs (LineDecomposition)
open SmoothManifolds.ModelData (Euclidean)

open private evalFrame evalFrame_action projection_evalFrame linear_evalFrame
  universalVector_eval_injective isQuotientMap_evalFrame frameFlag
  continuous_frameFlag frameFlag_surjective isClosedMap_frameFlag continuous_span
  frameChart isOpen_frameChart frameSection span_frameSection continuousOn_frameSection
  continuous_chartVector chartVector evalFrame_chartVector
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalClassifying_Core

open private continuousOfStage from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalBundle
open private finiteSpan_surjective mem_frameChart_finiteSpan
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalClassifying_Core

private theorem total_eq_of_transport {X V : Type} {E : X → Type}
    (z : TotalSpace V E) {x : X} (h : z.proj = x) :
    (⟨x, cast (congrArg E h) z.snd⟩ : TotalSpace V E) = z := by
  subst x
  cases z
  rfl

private def modelEval {X : Type} [TopologicalSpace X] {m : ℕ}
    {f : C(X, BO (m + 1))} (B : TautologicalModel f)
    (x : X) (t : UniversalTotal (m + 1)) (h : universalProjection _ t = f x) :
    B.Fiber x := by
  let z := B.total.symm ⟨(x, t), h⟩
  have hz : z.proj = x := (B.over z).symm.trans
    (congrArg (fun p : UniversalPullback f => p.val.1) (B.total.apply_symm_apply _))
  exact cast (congrArg B.Fiber hz) z.snd

private theorem modelEval_total {X : Type} [TopologicalSpace X] {m : ℕ}
    {f : C(X, BO (m + 1))} (B : TautologicalModel f)
    (x : X) (t : UniversalTotal (m + 1)) (h : universalProjection _ t = f x) :
    (⟨x, modelEval B x t h⟩ : TotalSpace (Euclidean (m + 1)) B.Fiber) =
      B.total.symm ⟨(x, t), h⟩ :=
  by
    let z := B.total.symm (⟨(x,t), h⟩ : UniversalPullback f)
    have hz : z.proj = x := (B.over z).symm.trans
      (congrArg (fun p : UniversalPullback f => p.val.1) (B.total.apply_symm_apply _))
    exact total_eq_of_transport z hz

private theorem modelEval_vector {X : Type} [TopologicalSpace X] {m : ℕ}
    {f : C(X, BO (m + 1))} (B : TautologicalModel f)
    (x : X) (t : UniversalTotal (m + 1)) (h : universalProjection _ t = f x) :
    B.vector x (modelEval B x t h) = universalVector _ t := by
  unfold TautologicalModel.vector
  rw [modelEval_total, B.total.apply_symm_apply]

private theorem modelProjection {X : Type} [TopologicalSpace X] {m : ℕ}
    {f : C(X, BO (m + 1))} (B : TautologicalModel f)
    (z : TotalSpace (Euclidean (m + 1)) B.Fiber) :
    universalProjection _ (B.total z).val.2 = f z.proj :=
  (B.total z).property.trans (congrArg f (B.over z))

private theorem modelVector_injective
    (unique : BundleGeometry.Specs.universalVectorEqOfSamePlaneType)
    {X : Type} [TopologicalSpace X] {m : ℕ} {f : C(X, BO (m + 1))}
    (B : TautologicalModel f) (x : X) : Injective (B.vector x) := by
  intro a b h
  have ht := unique ((modelProjection B ⟨x, a⟩).trans (modelProjection B ⟨x, b⟩).symm) h
  have hz := B.total.injective (Subtype.ext (Prod.ext
    ((B.over ⟨x, a⟩).trans (B.over ⟨x, b⟩).symm) ht))
  cases hz
  rfl

private theorem evalFrame_inner {n : ℕ} (A : Frames n) (v w : Fin n → ℝ) :
    (∑' j : ℕ, universalVector n (evalFrame (A, v)) j *
      universalVector n (evalFrame (A, w)) j) = v ⬝ᵥ w := by
  induction A using Quot.inductionOn with
  | _ p =>
    rcases p with ⟨N, A⟩
    change (∑' j : ℕ, (if hj : j < N then (A.val *ᵥ v) ⟨j, hj⟩ else 0) *
      (if hj : j < N then (A.val *ᵥ w) ⟨j, hj⟩ else 0)) = _
    rw [tsum_eq_sum (s := Finset.univ.map Fin.valEmbedding) (fun j hj => by
      have hn : ¬ j < N := fun h => hj (Finset.mem_map.mpr ⟨⟨j, h⟩, Finset.mem_univ _, rfl⟩)
      simp [hn]), Finset.sum_map]
    simp only [Fin.valEmbedding_apply, Fin.is_lt, dite_true]
    change (A.val *ᵥ v) ⬝ᵥ (A.val *ᵥ w) = v ⬝ᵥ w
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
      A.property, Matrix.vecMul_one]

private def frameVector {X : Type} [TopologicalSpace X] {m : ℕ}
    {f : C(X, BO (m + 1))} (B : TautologicalModel f)
    (x : X) (A : Frames (m + 1)) (h : span _ A = f x) (v : Fin (m + 1) → ℝ) :
    B.Fiber x :=
  modelEval B x (evalFrame (A, v)) ((projection_evalFrame _).trans h)

private theorem frameVector_vector {X : Type} [TopologicalSpace X] {m : ℕ}
    {f : C(X, BO (m + 1))} (B : TautologicalModel f)
    (x : X) (A : Frames (m + 1)) (h : span _ A = f x) (v : Fin (m + 1) → ℝ) :
    B.vector x (frameVector B x A h v) = universalVector _ (evalFrame (A, v)) :=
  modelEval_vector ..

private theorem frameVector_inner {X : Type} [TopologicalSpace X] {m : ℕ}
    {f : C(X, BO (m + 1))} (B : TautologicalModel f)
    (x : X) (A : Frames (m + 1)) (h : span _ A = f x) (v w : Fin (m + 1) → ℝ) :
    B.bundle.metric x (frameVector B x A h v) (frameVector B x A h w) = v ⬝ᵥ w := by
  rw [B.metric]
  change (∑' j : ℕ, B.vector x (frameVector B x A h v) j *
    B.vector x (frameVector B x A h w) j) = _
  rw [frameVector_vector, frameVector_vector, evalFrame_inner]

private theorem frameVector_injective {X : Type} [TopologicalSpace X] {m : ℕ}
    {f : C(X, BO (m + 1))} (B : TautologicalModel f)
    (x : X) (A : Frames (m + 1)) (h : span _ A = f x) :
    Injective (frameVector B x A h) := by
  intro v w hv
  apply universalVector_eval_injective A
  change universalVector _ (evalFrame (A, v)) = universalVector _ (evalFrame (A, w))
  rw [← frameVector_vector B x A h, ← frameVector_vector B x A h, hv]

private theorem frameVector_surjective {X : Type} [TopologicalSpace X] {m : ℕ}
    {f : C(X, BO (m + 1))} (B : TautologicalModel f)
    (x : X) (A : Frames (m + 1)) (h : span _ A = f x) :
    Surjective (frameVector B x A h) := by
  intro v
  let z := B.total ⟨x, v⟩
  obtain ⟨⟨C, w⟩, hw⟩ := (isQuotientMap_evalFrame _).surjective z.val.2
  have hs := (projection_evalFrame (C, w)).symm.trans
    ((congrArg (universalProjection _) hw).trans (modelProjection B ⟨x, v⟩))
  obtain ⟨g, hg, _⟩ := existsUnique_frameAction A C (h.trans hs.symm)
  refine ⟨g.val *ᵥ w, ?_⟩
  have ht : (⟨x, frameVector B x A h (g.val *ᵥ w)⟩ :
      TotalSpace (Euclidean (m + 1)) B.Fiber) = ⟨x, v⟩ := by
    unfold frameVector
    rw [modelEval_total]
    apply B.total.injective
    rw [B.total.apply_symm_apply]
    apply Subtype.ext
    refine Prod.ext (B.over ⟨x, v⟩).symm ?_
    change evalFrame (A, g.val *ᵥ w) = z.val.2
    rw [← evalFrame_action, hg]
    exact hw
  exact TotalSpace.mk_injective x ht


open _root_.Specs.Geo0702.Spin.Projectivization (MetricBundle)
open Geo0702.Spin.Projectivization (localUnitFrames tautological_at_quotient)
open private flagGenerator
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Flags

private theorem unitGenerator_quotient_sign {m : ℕ} (B : UniversalModel m)
    (v : B.bundle.UnitVectors) :
    B.bundle.unitGenerator (B.bundle.quotient v) = v.val.snd ∨
    B.bundle.unitGenerator (B.bundle.quotient v) = -v.val.snd := by
  have h := Quotient.exact (Quotient.out_eq (B.bundle.quotient v))
  change (B.bundle.quotient v).out = v ∨
    (B.bundle.quotient v).out = B.bundle.antipodal v at h
  have transport (a b : B.bundle.UnitVectors) (hab : a = b)
      (hbase : a.val.proj = b.val.proj) :
      cast (congrArg B.Fiber hbase) a.val.snd = b.val.snd := by
    subst b
    rfl
  rcases h with h | h
  · exact Or.inl (transport _ _ h (congrArg (fun z : B.bundle.UnitVectors => z.val.proj) h))
  · exact Or.inr (transport _ _ h (congrArg (fun z : B.bundle.UnitVectors => z.val.proj) h))

private def metricFlagOfUnits {m : ℕ} (B : UniversalModel m) (x : BO (m + 1))
    (v : Fin (m + 1) → B.Fiber x)
    (hu : ∀ i, B.bundle.metric x (v i) (v i) = 1)
    (ho : ∀ i j, i ≠ j → B.bundle.metric x (v i) (v j) = 0) :
    FlagSpace B.bundle := by
  let u (i : Fin (m + 1)) : B.bundle.UnitVectors := ⟨⟨x, v i⟩, hu i⟩
  refine ⟨(x, fun i => B.bundle.quotient (u i)), ⟨fun _ => rfl, ?_⟩⟩
  intro i j hij
  change B.bundle.metric x (B.bundle.unitGenerator (B.bundle.quotient (u i)))
    (B.bundle.unitGenerator (B.bundle.quotient (u j))) = 0
  rcases unitGenerator_quotient_sign B (u i) with hi | hi <;>
    rcases unitGenerator_quotient_sign B (u j) with hj | hj <;>
    rw [hi, hj] <;> simpa using ho i j hij

private theorem metricFlagOfUnits_line {m : ℕ} (B : UniversalModel m) (x : BO (m + 1))
    (v : Fin (m + 1) → B.Fiber x) (hu ho) (i : Fin (m + 1)) :
    flagLine B.bundle i (metricFlagOfUnits B x v hu ho) = ℝ ∙ v i := by
  change B.bundle.tautological (B.bundle.quotient ⟨⟨x, v i⟩, hu i⟩) = _
  exact tautological_at_quotient B.bundle ⟨⟨x, v i⟩, hu i⟩

private theorem dot_single {n : ℕ} (i j : Fin n) :
    (Pi.single i 1 : Fin n → ℝ) ⬝ᵥ Pi.single j 1 = if i = j then 1 else 0 := by
  classical
  simp [dotProduct, Pi.single_apply, eq_comm]

private def frameMetricFlag {m : ℕ} (B : UniversalModel m)
    (A : Frames (m + 1)) : FlagSpace B.bundle :=
  metricFlagOfUnits B (span _ A) (fun i => frameVector B _ A rfl (Pi.single i 1))
    (fun i => (frameVector_inner B _ A rfl _ _).trans ((dot_single i i).trans (ite_eq_left rfl)))
    (fun i j hij => (frameVector_inner B _ A rfl _ _).trans ((dot_single i j).trans (ite_eq_right hij)))

private theorem frameMetricFlag_continuous {m : ℕ} (B : UniversalModel m) :
    Continuous (frameMetricFlag B) := by
  apply Continuous.subtype_mk
  apply (continuous_span _).prodMk
  apply continuous_pi
  intro i
  apply (isQuotientMap_quotient_mk'.continuous).comp
  apply Continuous.subtype_mk
  change Continuous (fun A => (⟨span _ A, modelEval B (span _ A)
    (evalFrame (A, Pi.single i 1)) _⟩ : TotalSpace (Euclidean (m+1)) B.Fiber))
  have hEval : Continuous (fun A : Frames (m + 1) => evalFrame (A, Pi.single i 1)) :=
    (isQuotientMap_evalFrame _).continuous.comp (continuous_id.prodMk continuous_const)
  have hproj (A : Frames (m + 1)) := projection_evalFrame (A, Pi.single i 1)
  have hPull : Continuous (fun A : Frames (m + 1) =>
      (⟨(span _ A, evalFrame (A, Pi.single i 1)), hproj A⟩ :
        UniversalPullback (ContinuousMap.id (BO (m + 1))))) :=
    ((continuous_span _).prodMk hEval).subtype_mk hproj
  exact (B.total.symm.continuous.comp hPull).congr (fun A => (modelEval_total B _ _ _).symm)

private theorem frameMetricFlag_line {m : ℕ} (B : UniversalModel m)
    (A : Frames (m + 1)) (i : Fin (m + 1)) :
    flagLine B.bundle i (frameMetricFlag B A) =
      ℝ ∙ frameVector B (span _ A) A rfl (Pi.single i 1) :=
  metricFlagOfUnits_line ..

private theorem sign_column {n : ℕ} (g : Orthogonal n) (i : Fin n) :
    g.val *ᵥ (Pi.single i 1 : Fin n → ℝ) = fun j => g.val j i := by
  ext j
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private theorem frameMetricFlag_sign
    (unique : BundleGeometry.Specs.universalVectorEqOfSamePlaneType)
    {m : ℕ} (B : UniversalModel m) (A : Frames (m + 1))
    (g : Orthogonal (m + 1)) (hg : IsSignChange g) :
    frameMetricFlag B (act A g) = frameMetricFlag B A := by
  have hs := span_act A g
  have hnorm (i : Fin (m + 1)) : g.val i i * g.val i i = 1 := by
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' _ _).1 g.property) i) i
    change ∑ j, g.val j i * g.val j i = (1 : Matrix _ _ ℝ) i i at h
    rw [Finset.sum_eq_single i, Matrix.one_apply_eq] at h
    · exact h
    · intro j _ hji
      rw [hg j i hji, zero_mul]
    · simp
  have hcol (i : Fin (m + 1)) :
      g.val *ᵥ (Pi.single i 1 : Fin (m + 1) → ℝ) = g.val i i • Pi.single i 1 := by
    rw [sign_column]
    ext j
    by_cases h : j = i
    · subst j
      simp
    · simp [hg j i h, h]
  apply Subtype.ext
  apply Prod.ext hs
  funext i
  apply Quotient.sound
  let u := frameVector B (span _ (act A g)) (act A g) rfl (Pi.single i 1)
  let v := frameVector B (span _ A) A rfl (Pi.single i 1)
  have he : cast (congrArg B.Fiber hs) u = g.val i i • v := by
    apply modelVector_injective unique B (span _ A)
    have ht : B.vector (span _ A) (cast (congrArg B.Fiber hs) u) =
        B.vector (span _ (act A g)) u := by
      generalize span (m + 1) A = x at hs ⊢
      subst x
      rfl
    have hsmul := (show IsLinearMap ℝ (B.vector (span _ A)) from B.linear _).map_smul (g.val i i) v
    rw [ht, hsmul]
    calc
      B.vector _ u = universalVector _ (evalFrame (act A g, Pi.single i 1)) :=
        frameVector_vector B _ _ _ _
      _ = g.val i i • universalVector _ (evalFrame (A, Pi.single i 1)) := by
        rw [evalFrame_action, hcol]
        exact (linear_evalFrame A).map_smul _ _
      _ = g.val i i • B.vector _ v := congrArg _ (frameVector_vector B _ _ _ _).symm
  have hz : g.val i i = 1 ∨ g.val i i = -1 := by
    rcases (mul_eq_zero.mp (show (g.val i i - 1) * (g.val i i + 1) = 0 by
      nlinarith [hnorm i])) with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  change (⟨⟨_, u⟩, _⟩ : B.bundle.UnitVectors) = ⟨⟨_, v⟩, _⟩ ∨
    (⟨⟨_, u⟩, _⟩ : B.bundle.UnitVectors) = B.bundle.antipodal ⟨⟨_, v⟩, _⟩
  rcases hz with h | h
  · left
    apply Subtype.ext
    rw [h, one_smul] at he
    change (⟨_, u⟩ : TotalSpace (Euclidean (m + 1)) B.Fiber) = ⟨_, v⟩
    exact (total_eq_of_transport ⟨_, u⟩ hs).symm.trans (congrArg (TotalSpace.mk _) he)
  · right
    apply Subtype.ext
    rw [h, neg_one_smul] at he
    change (⟨_, u⟩ : TotalSpace (Euclidean (m + 1)) B.Fiber) = ⟨_, -v⟩
    exact (total_eq_of_transport ⟨_, u⟩ hs).symm.trans (congrArg (TotalSpace.mk _) he)


private def frameUnit {m : ℕ} (B : UniversalModel m) (A : Frames (m + 1))
    (i : Fin (m + 1)) : B.bundle.UnitVectors :=
  ⟨⟨span _ A, frameVector B _ A rfl (Pi.single i 1)⟩,
    (frameVector_inner B _ A rfl _ _).trans ((dot_single i i).trans (ite_eq_left rfl))⟩

private theorem frameMetricFlag_eq_imp {m : ℕ} (B : UniversalModel m)
    {A C : Frames (m + 1)} (h : frameMetricFlag B A = frameMetricFlag B C) :
    frameFlag A = frameFlag C := by
  have hs := congrArg (fun q : FlagSpace B.bundle => q.val.1) h
  obtain ⟨g, hg, _⟩ := existsUnique_frameAction A C hs
  subst C
  apply (frameFlag_eq_iff _ _).2
  refine ⟨g, ?_, rfl⟩
  intro i j hij
  have hu : B.bundle.quotient (frameUnit B (act A g) j) =
      B.bundle.quotient (frameUnit B A j) :=
    congrArg (fun q : FlagSpace B.bundle => q.val.2 j) h.symm
  let ambient (u : B.bundle.UnitVectors) := B.vector u.val.proj u.val.snd
  have he (A' : Frames (m + 1)) :
      ambient (frameUnit B A' j) = universalVector _ (evalFrame (A', Pi.single j 1)) :=
    frameVector_vector B (span _ A') A' rfl _
  have hneg (u : B.bundle.UnitVectors) : ambient (B.bundle.antipodal u) = -ambient u := by
    exact ((show IsLinearMap ℝ (B.vector u.val.proj) from B.linear _).mk' _).map_neg _
  have hnegEval :
      universalVector (m + 1) (evalFrame (A, -(Pi.single j 1))) =
        -universalVector (m + 1) (evalFrame (A, Pi.single j 1)) := by
    exact ((linear_evalFrame A).mk' _).map_neg _
  have hz : g.val *ᵥ (Pi.single j 1 : Fin (m + 1) → ℝ) = Pi.single j 1 ∨
      g.val *ᵥ (Pi.single j 1 : Fin (m + 1) → ℝ) = -(Pi.single j 1) := by
    rcases Quotient.exact hu with hu | hu
    · left
      apply universalVector_eval_injective A
      have hv := congrArg ambient hu
      rw [he, he, evalFrame_action] at hv
      exact hv
    · right
      apply universalVector_eval_injective A
      have hv := congrArg ambient hu
      rw [hneg, he, he, evalFrame_action, ← hnegEval] at hv
      exact hv
  rcases hz with hz | hz
  · simpa [sign_column, Pi.single_apply, hij] using congrFun hz i
  · simpa [sign_column, Pi.single_apply, hij] using congrFun hz i

private def orderedToMetric
    {m : ℕ} (B : UniversalModel m) : OrderedFlags (m + 1) → FlagSpace B.bundle :=
  fun q => frameMetricFlag B ((frameFlag_surjective (m + 1) q).choose)

private theorem orderedToMetric_frameFlag
    (unique : BundleGeometry.Specs.universalVectorEqOfSamePlaneType)
    {m : ℕ} (B : UniversalModel m) (A : Frames (m + 1)) :
    orderedToMetric B (frameFlag A) = frameMetricFlag B A := by
  let C := (frameFlag_surjective (m + 1) (frameFlag A)).choose
  have hc : frameFlag C = frameFlag A :=
    (frameFlag_surjective (m + 1) (frameFlag A)).choose_spec
  obtain ⟨g, hg, h⟩ := (frameFlag_eq_iff C A).1 hc
  change frameMetricFlag B C = frameMetricFlag B A
  rw [← h, frameMetricFlag_sign unique B C g hg]

private theorem orderedToMetric_injective
    (unique : BundleGeometry.Specs.universalVectorEqOfSamePlaneType)
    {m : ℕ} (B : UniversalModel m) : Injective (orderedToMetric B) := by
  intro q r h
  obtain ⟨A, rfl⟩ := frameFlag_surjective (m + 1) q
  obtain ⟨C, rfl⟩ := frameFlag_surjective (m + 1) r
  rw [orderedToMetric_frameFlag unique, orderedToMetric_frameFlag unique] at h
  exact frameMetricFlag_eq_imp B h

private theorem orderedToMetric_continuous
    (unique : BundleGeometry.Specs.universalVectorEqOfSamePlaneType)
    {m : ℕ} (B : UniversalModel m) : Continuous (orderedToMetric B) := by
  have hq := (isClosedMap_frameFlag (m + 1)).isQuotientMap
    (continuous_frameFlag _) (frameFlag_surjective _)
  exact hq.continuous_iff.2 ((frameMetricFlag_continuous B).congr
    (fun A => (orderedToMetric_frameFlag unique B A).symm))

private theorem orthonormal_of_representatives {m : ℕ} (B : UniversalModel m)
    (q : FlagSpace B.bundle)
    (a : Fin (m + 1) → B.bundle.UnitVectors)
    (ha : ∀ i, B.bundle.quotient (a i) = q.val.2 i) :
    ∃ (v : Fin (m + 1) → B.Fiber q.val.1)
      (_ : ∀ i, B.bundle.metric q.val.1 (v i) (v i) = 1)
      (_ : ∀ i j, i ≠ j → B.bundle.metric q.val.1 (v i) (v j) = 0),
      ∀ i, (a i).val = ⟨q.val.1, v i⟩ := by
  have hb (i : Fin (m + 1)) : (a i).val.proj = q.val.1 :=
    (congrArg B.bundle.projection (ha i)).trans (q.property.choose i)
  let v (i : Fin (m + 1)) := cast (congrArg B.Fiber (hb i)) (a i).val.snd
  have hv (i : Fin (m + 1)) :
      (⟨q.val.1, v i⟩ : TotalSpace (Euclidean (m + 1)) B.Fiber) = (a i).val :=
    total_eq_of_transport _ (hb i)
  have hu (i : Fin (m + 1)) : B.bundle.metric q.val.1 (v i) (v i) = 1 := by
    exact (congrArg (fun z : TotalSpace (Euclidean (m + 1)) B.Fiber =>
      B.bundle.metric z.proj z.snd z.snd) (hv i)).trans (a i).property
  have hs (i : Fin (m + 1)) :
      flagGenerator B.bundle q i = v i ∨ flagGenerator B.bundle q i = -v i := by
    have transport (l : B.bundle.Space) (h : B.bundle.quotient (a i) = l)
        (hy : B.bundle.projection l = q.val.1) :
        let d := cast (congrArg B.Fiber hy) (B.bundle.unitGenerator l)
        d = v i ∨ d = -v i := by
      subst l
      obtain hk | hk := unitGenerator_quotient_sign B (a i)
      · left
        exact congrArg (cast (congrArg B.Fiber hy)) hk
      · right
        rw [hk]
        have cast_neg {x y : BO (m + 1)} (hxy : x = y) (w : B.Fiber x) :
            cast (congrArg B.Fiber hxy) (-w) = -cast (congrArg B.Fiber hxy) w := by
          subst y
          rfl
        exact cast_neg hy _
    exact transport _ (ha i) (q.property.choose i)
  have ho (i j : Fin (m + 1)) (hij : i ≠ j) :
      B.bundle.metric q.val.1 (v i) (v j) = 0 := by
    have hz : B.bundle.metric q.val.1 (flagGenerator B.bundle q i)
      (flagGenerator B.bundle q j) = 0 := q.property.choose_spec i j hij
    rcases hs i with hi | hi <;> rcases hs j with hj | hj <;>
      simpa [hi, hj] using hz
  exact ⟨v, hu, ho, fun i => (hv i).symm⟩

private theorem exists_frameChart {n : ℕ} (x : BO n) :
    ∃ (N : ℕ) (Q : FiniteFrames n N), x ∈ frameChart Q := by
  induction x using Quot.inductionOn with
  | _ s =>
    rcases s with ⟨N, P⟩
    obtain ⟨Q, rfl⟩ := finiteSpan_surjective n N P
    exact ⟨N, Q, mem_frameChart_finiteSpan Q⟩

/-- Choose unit representatives for all the metric lines on a common open set
and express them in a core orthonormal chart. -/
private theorem frameMetricFlag_localLift {m : ℕ} (B : UniversalModel m)
    (q : FlagSpace B.bundle) :
    ∃ (U : Set (FlagSpace B.bundle)) (_ : IsOpen U) (_ : q ∈ U)
      (l : U → Frames (m + 1)), Continuous l ∧ ∀ r, frameMetricFlag B (l r) = r.val := by
  classical
  obtain ⟨N, Q, hQ⟩ := exists_frameChart q.val.1
  have hcoord (i : Fin (m + 1)) : Continuous (fun r : FlagSpace B.bundle => r.val.2 i) :=
    (continuous_apply i).comp continuous_subtype_val.snd
  choose V hV hq s hs he using (fun i : Fin (m + 1) => localUnitFrames B.bundle (q.val.2 i))
  let U : Set (FlagSpace B.bundle) :=
    ((fun r : FlagSpace B.bundle => r.val.1) ⁻¹' frameChart Q) ∩
      ⋂ i, (fun r : FlagSpace B.bundle => r.val.2 i) ⁻¹' V i
  have hU : IsOpen U :=
    ((isOpen_frameChart Q).preimage continuous_subtype_val.fst).inter
      (isOpen_iInter_of_finite fun i => (hV i).preimage (hcoord i))
  have hqU : q ∈ U := ⟨hQ, Set.mem_iInter.2 hq⟩
  let a (i : Fin (m + 1)) (r : U) : B.bundle.UnitVectors :=
    s i ⟨r.val.val.2 i, Set.mem_iInter.1 r.property.2 i⟩
  have ha (i : Fin (m + 1)) : Continuous (a i) :=
    (hs i).comp (((hcoord i).comp continuous_subtype_val).subtype_mk _)
  have haq (r : U) (i : Fin (m + 1)) : B.bundle.quotient (a i r) = r.val.val.2 i := he i _
  choose v hvunit hvorth hvtotal using
    (fun r : U => orthonormal_of_representatives B r.val (fun i => a i r) (haq r))
  let b (r : U) := r.val.val.1
  let t (i : Fin (m + 1)) (r : U) := (B.total (a i r).val).val.2
  have ht (i : Fin (m + 1)) : Continuous (t i) :=
    continuous_snd.comp (continuous_subtype_val.comp
      (B.total.continuous.comp (continuous_subtype_val.comp (ha i))))
  have hp (i : Fin (m + 1)) (r : U) : universalProjection _ (t i r) = b r := by
    exact (modelProjection B _).trans (congrArg TotalSpace.proj (hvtotal r i))
  let c (r : U) (i : Fin (m + 1)) : Fin (m + 1) → ℝ :=
    chartVector Q ⟨t i r, (hp i r).symm ▸ r.property.1⟩
  have hc (i : Fin (m + 1)) : Continuous (fun r => c r i) :=
    (continuous_chartVector Q).comp ((ht i).subtype_mk _)
  have hEval (r : U) (i : Fin (m + 1)) :
      evalFrame (frameSection Q (b r), c r i) = t i r := by
    have h := evalFrame_chartVector Q ⟨t i r, (hp i r).symm ▸ r.property.1⟩
    change evalFrame (frameSection Q (universalProjection _ (t i r)), c r i) = t i r at h
    rw [hp] at h
    exact h
  have hcoordVector (r : U) (i : Fin (m + 1)) :
      frameVector B (b r) (frameSection Q (b r))
        (span_frameSection Q (b r) r.property.1) (c r i) = v r i := by
    apply TotalSpace.mk_injective (b r) (F := Euclidean (m + 1))
    unfold frameVector
    rw [modelEval_total]
    apply B.total.injective
    rw [B.total.apply_symm_apply]
    apply Subtype.ext
    refine Prod.ext (B.over ⟨b r, v r i⟩).symm ?_
    change evalFrame (frameSection Q (b r), c r i) = (B.total ⟨b r, v r i⟩).val.2
    rw [hEval]
    exact congrArg (fun z => (B.total z).val.2) (hvtotal r i)
  let G (r : U) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of (fun j i => c r i j)
  have hG (r : U) : G r ∈ Orthogonal (m + 1) := by
    apply (Matrix.mem_orthogonalGroup_iff' _ _).2
    ext i j
    change c r i ⬝ᵥ c r j = _
    have hk := frameVector_inner B (b r) (frameSection Q (b r))
      (span_frameSection Q (b r) r.property.1) (c r i) (c r j)
    rw [hcoordVector, hcoordVector] at hk
    by_cases hij : i = j
    · subst j
      rw [← hk, hvunit, Matrix.one_apply_eq]
    · rw [← hk, hvorth r i j hij, Matrix.one_apply_ne hij]
  let g (r : U) : Orthogonal (m + 1) := ⟨G r, hG r⟩
  let l (r : U) := act (frameSection Q (b r)) (g r)
  have hsection : Continuous (fun r : U => frameSection Q (b r)) :=
    (continuousOn_iff_continuous_domRestrict.1 (continuousOn_frameSection Q)).comp
      ((continuous_subtype_val.fst.comp continuous_subtype_val).subtype_mk (fun r : U => r.property.1))
  have hg : Continuous g := (continuous_matrix fun j i => (continuous_apply j).comp (hc i)).subtype_mk _
  refine ⟨U, hU, hqU, l, (continuous_frameAction _).comp (hsection.prodMk hg), ?_⟩
  intro r
  have hspan : span _ (l r) = b r := (span_act _ _).trans (span_frameSection Q _ r.property.1)
  have hcol (i : Fin (m + 1)) : (g r).val *ᵥ Pi.single i 1 = c r i := sign_column _ _
  have htot (i : Fin (m + 1)) : (frameUnit B (l r) i).val = (a i r).val := by
    change (⟨span _ (l r), frameVector B _ (l r) rfl (Pi.single i 1)⟩ :
      TotalSpace (Euclidean (m + 1)) B.Fiber) = _
    unfold frameVector
    rw [modelEval_total]
    apply B.total.injective
    rw [B.total.apply_symm_apply]
    apply Subtype.ext
    refine Prod.ext (hspan.trans ?_) ?_
    · exact ((congrArg TotalSpace.proj (hvtotal r i)).symm.trans (B.over _).symm)
    · change evalFrame (l r, Pi.single i 1) = t i r
      rw [show l r = act (frameSection Q (b r)) (g r) from rfl, evalFrame_action, hcol, hEval]
  apply Subtype.ext
  refine Prod.ext hspan ?_
  funext i
  exact (congrArg B.bundle.quotient (Subtype.ext (htot i))).trans (haq r i)

private def metricFlagHomeomorph
    (unique : BundleGeometry.Specs.universalVectorEqOfSamePlaneType)
    {m : ℕ} (B : UniversalModel m) : OrderedFlags (m + 1) ≃ₜ FlagSpace B.bundle := by
  have hsurj : Surjective (orderedToMetric B) := by
    intro q
    obtain ⟨U, _, hq, l, _, hl⟩ := frameMetricFlag_localLift B q
    exact ⟨frameFlag (l ⟨q, hq⟩),
      (orderedToMetric_frameFlag unique B _).trans (hl ⟨q, hq⟩)⟩
  let E := Equiv.ofBijective (orderedToMetric B) ⟨orderedToMetric_injective unique B, hsurj⟩
  refine ⟨E, orderedToMetric_continuous unique B, ?_⟩
  rw [continuous_iff_continuousAt]
  intro q
  obtain ⟨U, hU, hq, l, hl, he⟩ := frameMetricFlag_localLift B q
  apply ContinuousOn.continuousAt _ (hU.mem_nhds hq)
  apply continuousOn_iff_continuous_domRestrict.2
  exact ((continuous_frameFlag _).comp hl).congr (fun r => E.injective
    ((orderedToMetric_frameFlag unique B _).trans ((he r).trans (E.apply_symm_apply _).symm)))


open private columnFrame_step from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalClassifying_Core
open private continuousLimit_iff from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalBundle

private def frameColumn {n : ℕ} (A : Frames n) (i : Fin n) : Frames 1 :=
  colimitDesc (fun N D => ofStage (includeFrame 1) N (columnFrame D i))
    (fun N D => by
      rw [columnFrame_step]
      exact (Quot.sound (Next.step _ _)).symm) A

private theorem frameColumn_continuous {n : ℕ} (i : Fin n) :
    Continuous (fun A : Frames n => frameColumn A i) := by
  apply (continuousLimit_iff _).2
  intro N
  change Continuous (fun D : FiniteFrames n N => ofStage (includeFrame 1) N (columnFrame D i))
  have h : Continuous (fun D : FiniteFrames n N => (columnFrame D i).val) :=
    continuous_subtype_val.matrix_submatrix id (fun _ : Fin 1 => i)
  exact (continuousOfStage N).comp (IsInducing.subtypeVal.continuous_iff.2 h)

private theorem frameColumn_span {n : ℕ} (A : Frames n) (i : Fin n) :
    span 1 (frameColumn A i) = (frameFlag A).val i := by
  induction A using Quot.inductionOn
  rfl

private theorem frameColumn_vector {n : ℕ} (A : Frames n) (i : Fin n) (r : ℝ) :
    universalVector 1 (evalFrame (frameColumn A i, fun _ => r)) =
      universalVector n (evalFrame (A, Pi.single i r)) := by
  induction A using Quot.inductionOn with
  | _ s =>
    rcases s with ⟨N, P⟩
    funext j
    change (if hj : j < N then ((columnFrame P i).val *ᵥ (fun _ => r)) ⟨j, hj⟩ else 0) =
      (if hj : j < N then (P.val *ᵥ Pi.single i r) ⟨j, hj⟩ else 0)
    split
    · simp [columnFrame, Matrix.mulVec, dotProduct, Pi.single_apply]
    · rfl

private theorem flagProjection_frameFlag {n : ℕ} {p : C(OrderedFlags n, BO n)}
    (hp : IsFlagProjection p) (R : Frames n) :
    p (frameFlag R) = span n R := by
  induction R using Quot.inductionOn with
  | _ s => exact hp s.1 s.2

private def frameVectorEquiv
    (unique : BundleGeometry.Specs.universalVectorEqOfSamePlaneType)
    {X : Type} [TopologicalSpace X] {m : ℕ} {f : C(X, BO (m + 1))}
    (A : TautologicalModel f) (x : X) (R : Frames (m + 1)) (h : span _ R = f x) :
    (Fin (m + 1) → ℝ) ≃ₗ[ℝ] A.Fiber x := by
  have hA : IsLinearMap ℝ (A.vector x) := A.linear x
  have hv : IsLinearMap ℝ (frameVector A x R h) := by
    constructor
    · intro a b
      apply modelVector_injective unique A x
      rw [hA.map_add, frameVector_vector, frameVector_vector, frameVector_vector]
      exact (linear_evalFrame R).map_add _ _
    · intro r a
      apply modelVector_injective unique A x
      rw [hA.map_smul, frameVector_vector, frameVector_vector]
      exact (linear_evalFrame R).map_smul _ _
  exact LinearEquiv.ofBijective (hv.mk' _)
    ⟨frameVector_injective A x R h, frameVector_surjective A x R h⟩

private theorem frameFlag_range {m : ℕ} (B : UniversalModel m)
    (D : ∀ i : Fin (m + 1), TautologicalModel (lineCoordinate (m + 1) i))
    (R : Frames (m + 1)) (i : Fin (m + 1)) :
    Set.range (fun v : flagLine B.bundle i (frameMetricFlag B R) =>
      B.vector (span _ R) v.val) =
    Set.range (fun v : (D i).Fiber (frameFlag R) => (D i).vector (frameFlag R) v) := by
  have hs : span 1 (frameColumn R i) = lineCoordinate _ i (frameFlag R) := frameColumn_span R i
  have he (r : ℝ) :
      (D i).vector (frameFlag R) (frameVector (D i) (frameFlag R) (frameColumn R i) hs (fun _ => r)) =
      B.vector (span _ R) (r • frameVector B (span _ R) R rfl (Pi.single i 1)) := by
    calc
      _ = universalVector 1 (evalFrame (frameColumn R i, fun _ => r)) :=
        frameVector_vector (D i) _ _ _ _
      _ = universalVector _ (evalFrame (R, Pi.single i r)) := frameColumn_vector _ _ _
      _ = r • universalVector _ (evalFrame (R, Pi.single i 1)) := by
        have h : (Pi.single i r : Fin (m + 1) → ℝ) = r • Pi.single i 1 := by
          ext j
          by_cases hj : j = i <;> simp [hj]
        rw [h, (linear_evalFrame R).map_smul]
      _ = r • B.vector (span _ R) (frameVector B _ R rfl (Pi.single i 1)) :=
        congrArg _ (frameVector_vector B (span _ R) R rfl _).symm
      _ = _ := ((show IsLinearMap ℝ (B.vector (span _ R)) from B.linear _).map_smul _ _).symm
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    let a : B.Fiber (span _ R) := v.val
    have hv : a ∈ (ℝ ∙ frameVector B (span _ R) R rfl (Pi.single i 1)) :=
      Eq.mp (congrArg (fun M : Submodule ℝ (B.Fiber (span _ R)) => a ∈ M)
        (frameMetricFlag_line B R i)) v.property
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hv
    exact ⟨_, (he r).trans (congrArg _ hr)⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨c, rfl⟩ := frameVector_surjective (D i) _ _ hs v
    have hc : c = fun _ => c 0 := by
      funext j
      fin_cases j
      rfl
    refine ⟨⟨c 0 • frameVector B _ R rfl (Pi.single i 1), ?_⟩, ?_⟩
    · rw [frameMetricFlag_line]
      change c 0 • frameVector B (span _ R) R rfl (Pi.single i 1) ∈
        ℝ ∙ frameVector B (span _ R) R rfl (Pi.single i 1)
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · exact ((he (c 0)).symm.trans (congrArg (fun z =>
        (D i).vector (frameFlag R) (frameVector (D i) (frameFlag R) (frameColumn R i) hs z)) hc.symm))

private theorem orderedFlag_range
    (unique : BundleGeometry.Specs.universalVectorEqOfSamePlaneType)
    {m : ℕ} (B : UniversalModel m)
    (D : ∀ i : Fin (m + 1), TautologicalModel (lineCoordinate (m + 1) i))
    (q : FlagSpace B.bundle) (i : Fin (m + 1)) :
    Set.range (fun v : flagLine B.bundle i q => B.vector q.val.1 v.val) =
    Set.range (fun v : (D i).Fiber ((metricFlagHomeomorph unique B).symm q) =>
      (D i).vector ((metricFlagHomeomorph unique B).symm q) v) := by
  let E := metricFlagHomeomorph unique B
  obtain ⟨R, hR⟩ := frameFlag_surjective _ (E.symm q)
  have hq : q = frameMetricFlag B R := calc
    q = E (E.symm q) := (E.apply_symm_apply q).symm
    _ = E (frameFlag R) := congrArg E hR.symm
    _ = frameMetricFlag B R := orderedToMetric_frameFlag unique B R
  let test (r : FlagSpace B.bundle) (z : OrderedFlags (m + 1)) :=
    Set.range (fun v : flagLine B.bundle i r => B.vector r.val.1 v.val) =
      Set.range (fun v : (D i).Fiber z => (D i).vector z v)
  have h : test (frameMetricFlag B R) (frameFlag R) := frameFlag_range B D R i
  exact Eq.mp (congrArg₂ test hq.symm hR) h

private def frameDecomposition
    (unique : BundleGeometry.Specs.universalVectorEqOfSamePlaneType)
    {m : ℕ} {p : C(OrderedFlags (m + 1), BO (m + 1))} (hp : IsFlagProjection p)
    (A : TautologicalModel p)
    (D : ∀ i : Fin (m + 1), TautologicalModel (lineCoordinate (m + 1) i))
    (q : OrderedFlags (m + 1)) (R : Frames (m + 1)) (hR : frameFlag R = q) :
    A.Fiber q ≃ₗ[ℝ] (∀ i, (D i).Fiber q) :=
  ((frameVectorEquiv unique A q R ((flagProjection_frameFlag hp R).symm.trans
    (congrArg p hR))).symm).trans
    (LinearEquiv.piCongrRight fun i => (LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
      (frameVectorEquiv unique (D i) q (frameColumn R i)
        ((frameColumn_span R i).trans (congrArg (fun z => z.val i) hR))))

private theorem frameDecomposition_vector
    (unique : BundleGeometry.Specs.universalVectorEqOfSamePlaneType)
    {m : ℕ} {p : C(OrderedFlags (m + 1), BO (m + 1))} (hp : IsFlagProjection p)
    (A : TautologicalModel p)
    (D : ∀ i : Fin (m + 1), TautologicalModel (lineCoordinate (m + 1) i))
    (q : OrderedFlags (m + 1)) (R : Frames (m + 1)) (hR : frameFlag R = q)
    (v : A.Fiber q) :
    A.vector q v = ∑ i, (D i).vector q (frameDecomposition unique hp A D q R hR v i) := by
  have hs := (flagProjection_frameFlag hp R).symm.trans (congrArg p hR)
  let E := frameVectorEquiv unique A q R hs
  let c := E.symm v
  have hv : v = frameVector A q R hs c := (E.apply_symm_apply v).symm
  have hd (i : Fin (m + 1)) :
      (D i).vector q (frameDecomposition unique hp A D q R hR v i) =
        universalVector _ (evalFrame (R, Pi.single i (c i))) := by
    have hi : span 1 (frameColumn R i) = lineCoordinate _ i q :=
      (frameColumn_span R i).trans (congrArg (fun z => z.val i) hR)
    change (D i).vector q (frameVector (D i) q (frameColumn R i) hi (fun _ => c i)) = _
    exact (frameVector_vector (D i) _ _ _ _).trans (frameColumn_vector _ _ _)
  simp only [hd]
  calc
    A.vector q v = universalVector _ (evalFrame (R, c)) :=
      (congrArg (A.vector q) hv).trans (frameVector_vector A _ _ _ _)
    _ = ∑ i, universalVector _ (evalFrame (R, Pi.single i (c i))) := by
      let M := (linear_evalFrame R).mk' _
      change M c = ∑ i, M (Pi.single i (c i))
      rw [← map_sum]
      congr 1
      ext j
      simp [Finset.sum_apply, Pi.single_apply]


private theorem continuous_ambient_pairing {Y : Type} [TopologicalSpace Y] {n : ℕ}
    {t u : Y → UniversalTotal n} (ht : Continuous t) (hu : Continuous u)
    (hplane : ∀ y, universalProjection n (t y) = universalProjection n (u y)) :
    Continuous (fun y => ∑' j, universalVector n (t y) j * universalVector n (u y) j) := by
  rw [continuous_iff_continuousAt]
  intro y
  obtain ⟨N, Q, hQ⟩ := exists_frameChart (universalProjection n (t y))
  let U := (universalProjection n ∘ t) ⁻¹' frameChart Q
  have hU : IsOpen U := (isOpen_frameChart Q).preimage ((continuousUniversalProjection n).comp ht)
  apply ContinuousOn.continuousAt _ (hU.mem_nhds hQ)
  apply continuousOn_iff_continuous_domRestrict.2
  let c (z : U) := chartVector Q ⟨t z, z.property⟩
  let d (z : U) := chartVector Q ⟨u z, hplane z ▸ z.property⟩
  have hc : Continuous c := (continuous_chartVector Q).comp
    ((ht.comp continuous_subtype_val).subtype_mk _)
  have hd : Continuous d := (continuous_chartVector Q).comp
    ((hu.comp continuous_subtype_val).subtype_mk _)
  have hdot : Continuous (fun z => c z ⬝ᵥ d z) :=
    continuous_finsetSum _ (fun i _ =>
      ((continuous_apply i).comp hc).mul ((continuous_apply i).comp hd))
  apply hdot.congr
  intro z
  have ht' : evalFrame (frameSection Q (universalProjection n (t z)), c z) = t z :=
    evalFrame_chartVector Q _
  have hu' : evalFrame (frameSection Q (universalProjection n (t z)), d z) = u z := by
    have he := evalFrame_chartVector Q ⟨u z, hplane z ▸ z.property⟩
    change evalFrame (frameSection Q (universalProjection n (u z)), d z) = u z at he
    rw [hplane]
    exact he
  change c z ⬝ᵥ d z = ∑' j, universalVector n (t z) j * universalVector n (u z) j
  exact (evalFrame_inner (frameSection Q (universalProjection n (t z))) (c z) (d z)).symm.trans
    (congrArg₂ (fun a b => ∑' j, universalVector n a j * universalVector n b j) ht' hu')

private theorem continuous_frameDecomposition
    (unique : BundleGeometry.Specs.universalVectorEqOfSamePlaneType)
    {m : ℕ} {p : C(OrderedFlags (m + 1), BO (m + 1))} (hp : IsFlagProjection p)
    (A : TautologicalModel p)
    (D : ∀ i : Fin (m + 1), TautologicalModel (lineCoordinate (m + 1) i))
    {Y : Type} [TopologicalSpace Y]
    (z : Y → TotalSpace (Euclidean (m + 1)) A.Fiber) (hz : Continuous z)
    (R : Y → Frames (m + 1)) (hR : Continuous R)
    (hRq : ∀ y, frameFlag (R y) = (z y).proj) (i : Fin (m + 1)) :
    Continuous (fun y => (⟨(z y).proj,
      frameDecomposition unique hp A D _ (R y) (hRq y) (z y).snd i⟩ :
        TotalSpace (Euclidean 1) (D i).Fiber)) := by
  let q (y : Y) := (z y).proj
  have hq : Continuous q := (continuous_fst.comp
    (continuous_subtype_val.comp (A.total.continuous.comp hz))).congr (fun y => A.over _)
  let t (y : Y) := (A.total (z y)).val.2
  have ht : Continuous t :=
    continuous_snd.comp (continuous_subtype_val.comp (A.total.continuous.comp hz))
  let u (y : Y) := evalFrame (R y, Pi.single i 1)
  have hu : Continuous u := (isQuotientMap_evalFrame _).continuous.comp
    (hR.prodMk continuous_const)
  have hs (y : Y) : span _ (R y) = p (q y) :=
    (flagProjection_frameFlag hp (R y)).symm.trans (congrArg p (hRq y))
  have hplane (y : Y) : universalProjection _ (t y) = universalProjection _ (u y) :=
    (modelProjection A _).trans ((projection_evalFrame _).trans (hs y)).symm
  let c (y : Y) := frameVectorEquiv unique A (q y) (R y) (hs y) |>.symm (z y).snd
  have htEval (y : Y) : t y = evalFrame (R y, c y) := by
    have hv : (z y).snd = frameVector A (q y) (R y) (hs y) (c y) :=
      ((frameVectorEquiv unique A (q y) (R y) (hs y)).apply_symm_apply _).symm
    have h := modelEval_total A (q y) (evalFrame (R y, c y))
      ((projection_evalFrame _).trans (hs y))
    change (⟨q y, frameVector A (q y) (R y) (hs y) (c y)⟩ :
      TotalSpace (Euclidean (m + 1)) A.Fiber) = _ at h
    have e : z y = ⟨q y, (z y).snd⟩ := (TotalSpace.eta _).symm
    exact (congrArg (fun a => (A.total a).val.2) (e.trans
      ((congrArg (TotalSpace.mk (q y)) hv).trans h))).trans
        (congrArg (fun a : UniversalPullback p => a.val.2) (A.total.apply_symm_apply _))
  have hc : Continuous (fun y => c y i) := by
    apply (continuous_ambient_pairing ht hu hplane).congr
    intro y
    rw [htEval]
    change (∑' j, universalVector _ (evalFrame (R y, c y)) j *
      universalVector _ (evalFrame (R y, Pi.single i 1)) j) = _
    rw [evalFrame_inner]
    simp [dotProduct, Pi.single_apply]
  let w (y : Y) := evalFrame (frameColumn (R y) i, fun _ => c y i)
  have hw : Continuous w := (isQuotientMap_evalFrame 1).continuous.comp
    (((frameColumn_continuous i).comp hR).prodMk (continuous_pi fun _ => hc))
  have hwp (y : Y) : universalProjection 1 (w y) = lineCoordinate _ i (q y) :=
    (projection_evalFrame _).trans ((frameColumn_span (R y) i).trans
      (congrArg (fun a => a.val i) (hRq y)))
  let pull (y : Y) : UniversalPullback (lineCoordinate _ i) := ⟨(q y, w y), hwp y⟩
  have hpull : Continuous pull := (hq.prodMk hw).subtype_mk hwp
  exact ((D i).total.symm.continuous.comp hpull).congr
    (fun y => (modelEval_total (D i) (q y) (w y) (hwp y)).symm)


private def sumFiberEquiv
    (unique : BundleGeometry.Specs.universalVectorEqOfSamePlaneType)
    {m : ℕ} {p : C(OrderedFlags (m + 1), BO (m + 1))} (hp : IsFlagProjection p)
    (A : TautologicalModel p)
    (D : ∀ i : Fin (m + 1), TautologicalModel (lineCoordinate (m + 1) i))
    (q : OrderedFlags (m + 1)) : A.Fiber q ≃ₗ[ℝ] (∀ i, (D i).Fiber q) :=
  frameDecomposition unique hp A D q (frameFlag_surjective _ q).choose
    (frameFlag_surjective _ q).choose_spec

private theorem sumFiberEquiv_vector
    (unique : BundleGeometry.Specs.universalVectorEqOfSamePlaneType)
    {m : ℕ} {p : C(OrderedFlags (m + 1), BO (m + 1))} (hp : IsFlagProjection p)
    (A : TautologicalModel p)
    (D : ∀ i : Fin (m + 1), TautologicalModel (lineCoordinate (m + 1) i))
    (q : OrderedFlags (m + 1)) (v : A.Fiber q) :
    A.vector q v = ∑ i, (D i).vector q (sumFiberEquiv unique hp A D q v i) :=
  frameDecomposition_vector unique hp A D q _ _ v

private theorem sumFiberEquiv_eq_frameDecomposition
    (unique : BundleGeometry.Specs.universalVectorEqOfSamePlaneType)
    {m : ℕ} {p : C(OrderedFlags (m + 1), BO (m + 1))} (hp : IsFlagProjection p)
    (A : TautologicalModel p)
    (D : ∀ i : Fin (m + 1), TautologicalModel (lineCoordinate (m + 1) i))
    (q : OrderedFlags (m + 1)) (R : Frames (m + 1)) (hR : frameFlag R = q) (v : A.Fiber q) :
    sumFiberEquiv unique hp A D q v = frameDecomposition unique hp A D q R hR v := by
  let S := sumFiberEquiv unique hp A D q
  obtain ⟨a, ha⟩ := S.surjective (frameDecomposition unique hp A D q R hR v)
  have hv : a = v := by
    apply modelVector_injective unique A q
    rw [sumFiberEquiv_vector unique hp A D q a, frameDecomposition_vector unique hp A D q R hR v]
    change ∑ i, (D i).vector q (S a i) = _
    rw [ha]
  exact hv ▸ ha

private theorem continuous_sumFiberEquiv
    (unique : BundleGeometry.Specs.universalVectorEqOfSamePlaneType)
    {m : ℕ} {p : C(OrderedFlags (m + 1), BO (m + 1))} (hp : IsFlagProjection p)
    (B : UniversalModel m) (A : TautologicalModel p)
    (D : ∀ i : Fin (m + 1), TautologicalModel (lineCoordinate (m + 1) i))
    (i : Fin (m + 1)) :
    Continuous (fun z : TotalSpace (Euclidean (m + 1)) A.Fiber =>
      (⟨z.proj, sumFiberEquiv unique hp A D z.proj z.snd i⟩ :
        TotalSpace (Euclidean 1) (D i).Fiber)) := by
  let E := metricFlagHomeomorph unique B
  have hproj : Continuous (fun z : TotalSpace (Euclidean (m + 1)) A.Fiber => z.proj) :=
    (continuous_fst.comp (continuous_subtype_val.comp A.total.continuous)).congr A.over
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨U, hU, hz, R, hR, hflag⟩ := frameMetricFlag_localLift B (E z.proj)
  let V := (fun z : TotalSpace (Euclidean (m + 1)) A.Fiber => E z.proj) ⁻¹' U
  have hV : IsOpen V := hU.preimage (E.continuous.comp hproj)
  apply ContinuousOn.continuousAt _ (hV.mem_nhds hz)
  apply continuousOn_iff_continuous_domRestrict.2
  let R' (w : V) := R ⟨E w.val.proj, w.property⟩
  have hR' : Continuous R' := hR.comp
    ((E.continuous.comp (hproj.comp continuous_subtype_val)).subtype_mk (fun w : V => w.property))
  have hRq (w : V) : frameFlag (R' w) = w.val.proj :=
    E.injective ((orderedToMetric_frameFlag unique B _).trans (hflag ⟨E w.val.proj, w.property⟩))
  exact (continuous_frameDecomposition unique hp A D Subtype.val continuous_subtype_val
    R' hR' hRq i).congr (fun w =>
      congrArg (fun a => TotalSpace.mk (F := Euclidean 1) w.val.proj (a i))
        (sumFiberEquiv_eq_frameDecomposition unique hp A D _ _ _ _).symm)

/-- The inverse on tuples over a common base is continuous by the ambient
coordinate criterion and the fiber sum formula. -/
private theorem sumFiberEquiv_inducing
    (unique : BundleGeometry.Specs.universalVectorEqOfSamePlaneType)
    (coords : BundleGeometry.Specs.continuousUniversalTotalOfCoordinatesType)
    (ambient : BundleGeometry.Specs.continuousUniversalVectorType)
    {m : ℕ} {p : C(OrderedFlags (m + 1), BO (m + 1))} (hp : IsFlagProjection p)
    (B : UniversalModel m) (A : TautologicalModel p)
    (D : ∀ i : Fin (m + 1), TautologicalModel (lineCoordinate (m + 1) i)) :
    IsInducing (fun z : TotalSpace (Euclidean (m + 1)) A.Fiber =>
      fun i => (⟨z.proj, sumFiberEquiv unique hp A D z.proj z.snd i⟩ :
        TotalSpace (Euclidean 1) (D i).Fiber)) := by
  let W := {w : ∀ i, TotalSpace (Euclidean 1) (D i).Fiber //
    ∀ i, (w i).proj = (w 0).proj}
  let S := sumFiberEquiv unique hp A D
  let split (z : TotalSpace (Euclidean (m + 1)) A.Fiber) : W :=
    ⟨fun i => ⟨z.proj, S z.proj z.snd i⟩, fun _ => rfl⟩
  have hsplit : Continuous split :=
    (continuous_pi (continuous_sumFiberEquiv unique hp B A D)).subtype_mk _
  let q (w : W) := (w.val 0).proj
  let v (w : W) (i : Fin (m + 1)) : (D i).Fiber (q w) :=
    cast (congrArg (D i).Fiber (w.property i)) (w.val i).snd
  have hv (w : W) (i : Fin (m + 1)) :
      (⟨q w, v w i⟩ : TotalSpace (Euclidean 1) (D i).Fiber) = w.val i :=
    total_eq_of_transport _ (w.property i)
  let combine (w : W) : TotalSpace (Euclidean (m + 1)) A.Fiber :=
    ⟨q w, (S (q w)).symm (v w)⟩
  have hleft : LeftInverse combine split := by
    intro z
    change (⟨z.proj, (S z.proj).symm (S z.proj z.snd)⟩ :
      TotalSpace (Euclidean (m + 1)) A.Fiber) = z
    rw [LinearEquiv.symm_apply_apply, TotalSpace.eta]
  have ht (i : Fin (m + 1)) : Continuous (fun w : W => ((D i).total (w.val i)).val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp
      ((D i).total.continuous.comp ((continuous_apply i).comp continuous_subtype_val)))
  have hq : Continuous q :=
    (continuous_fst.comp (continuous_subtype_val.comp
      ((D 0).total.continuous.comp ((continuous_apply 0).comp continuous_subtype_val)))).congr
        (fun w => (D 0).over _)
  have htotal : Continuous (fun w => (A.total (combine w)).val.2) := by
    apply coords
    · exact (p.continuous.comp hq).congr (fun w => (modelProjection A (combine w)).symm)
    · have hvector (w : W) :
          A.vector (q w) ((S (q w)).symm (v w)) =
            ∑ i, (D i).vector (q w) (v w i) := by
        have h := sumFiberEquiv_vector unique hp A D (q w) ((S (q w)).symm (v w))
        change _ = ∑ i, (D i).vector (q w) (S (q w) ((S (q w)).symm (v w)) i) at h
        rw [LinearEquiv.apply_symm_apply] at h
        exact h
      apply (continuous_finsetSum _ (fun i _ => (ambient 1).comp (ht i))).congr
      intro w
      change (∑ i, universalVector 1 ((D i).total (w.val i)).val.2) =
        A.vector (q w) ((S (q w)).symm (v w))
      rw [hvector]
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun z => universalVector 1 ((D i).total z).val.2) (hv w i).symm
  have hcombine : Continuous combine := A.total.symm.continuous.comp
    (((hq.congr (fun w => (A.over (combine w)).symm)).prodMk htotal).subtype_mk
      (fun w => (A.total (combine w)).property)) |>.congr
        (fun w => A.total.symm_apply_apply (combine w))
  exact IsInducing.subtypeVal.comp (hleft.isEmbedding hcombine hsplit).isInducing

/-- The ordered flag comparison and its actual tautological line splitting,
conditional on the specified universal pullback and coordinate results. -/
theorem orderedSplitting_conditional
    (models : BundleGeometry.Specs.tautologicalModelExistsType)
    (maps : BundleGeometry.Specs.tautologicalModelMapType)
    (unique : BundleGeometry.Specs.universalVectorEqOfSamePlaneType)
    (coords : BundleGeometry.Specs.continuousUniversalTotalOfCoordinatesType)
    (ambient : BundleGeometry.Specs.continuousUniversalVectorType) :
    Specs.orderedSplittingType := by
  intro m B L p hp
  let A := (models p).some
  let D (i : Fin (m + 1)) := (models (lineCoordinate (m + 1) i)).some
  let E := metricFlagHomeomorph unique B
  let S : LineDecomposition (E := A.Fiber) (L := fun i => (D i).Fiber) :=
    ⟨sumFiberEquiv unique hp A D, sumFiberEquiv_inducing unique coords ambient hp B A D⟩
  have hD (i : Fin (m + 1)) := maps (D i) L
  refine ⟨E.symm, A, D, S, maps A B, hD, ?_, orderedFlag_range unique B D,
    sumFiberEquiv_vector unique hp A D, ?_⟩
  · intro q
    obtain ⟨R, hR⟩ := frameFlag_surjective _ (E.symm q)
    have hq : q = frameMetricFlag B R := calc
      q = E (E.symm q) := (E.apply_symm_apply q).symm
      _ = E (frameFlag R) := congrArg E hR.symm
      _ = frameMetricFlag B R := orderedToMetric_frameFlag unique B R
    exact (congrArg p hR.symm).trans ((flagProjection_frameFlag hp R).trans
      (congrArg (fun q : FlagSpace B.bundle => q.val.1) hq.symm))
  · intro i
    obtain ⟨g, _⟩ := hD i
    exact JointGeometry.Flags.whitneyNatural (D i).bundle L.bundle (lineCoordinate _ i) g 1

end JointGeometry.BO.OrderedFlagGeometry

theorem _root_.«JointGeometry».«BO».«OrderedFlagGeometry».«orderedSplitting» : _root_.«JointGeometry».«BO».«OrderedFlagGeometry».«Specs».«orderedSplittingType» :=
  @_root_.«JointGeometry».«BO».«OrderedFlagGeometry».«orderedSplitting_conditional» (@_root_.«JointGeometry».«BO».«BundleGeometry».«tautologicalModel_exists») (@_root_.«JointGeometry».«BO».«BundleGeometry».«tautologicalModel_map») (@_root_.«JointGeometry».«BO».«BundleGeometry».«universalVector_eq_of_same_plane») (@_root_.«JointGeometry».«BO».«BundleGeometry».«continuous_universalTotal_of_coordinates») (@_root_.«JointGeometry».«BO».«BundleGeometry».«continuous_universalVector»)
