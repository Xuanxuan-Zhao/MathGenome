import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_BO_Stabilization
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_BO_BundleGeometry
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalClassifying_Core
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_WhitneySum
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.VectorBundle.Constructions

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BO_BundleGeometry
noncomputable section

namespace JointGeometry.BO.Stabilization

section StabilizedTotal

open UniversalBundle UniversalClassifying
open scoped Matrix
open private finiteEval evalFrame projection_evalFrame evalFrame_action evalFrame_injective_fiber
  isQuotientMap_evalFrame finiteSpan_surjective from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalClassifying_Core

variable (vectorUnique : JointGeometry.BO.BundleGeometry.Specs.universalVectorEqOfSamePlaneType)
  (coordinatesContinuous :
    JointGeometry.BO.BundleGeometry.Specs.continuousUniversalTotalOfCoordinatesType)
  (vectorContinuous : JointGeometry.BO.BundleGeometry.Specs.continuousUniversalVectorType)

private def stabilizeFiniteTotal {n N : ℕ} (a : ℝ) (p : Tautological n (Fin N)) :
    Tautological (n + 1) (Fin (1 + N)) :=
  changeTotalRank (Nat.add_comm 1 n)
    (reindexTotal finSumFinEquiv (blockTotal
      (⟨(line, fun _ => a), by
        change (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (fun _ => a) = _
        rw [Matrix.one_mulVec]⟩ : Tautological 1 (Fin 1)) p))

def prependCoordinate (a : ℝ) (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => a
  | j + 1 => v j

private theorem stabilizeFiniteTotal_coordinates {n N : ℕ} (a : ℝ)
    (p : Tautological n (Fin N)) :
    universalVector (n + 1) (ofStage (includeTotal (n + 1)) (1 + N)
      (stabilizeFiniteTotal a p)) =
    prependCoordinate a (universalVector n (ofStage (includeTotal n) N p)) := by
  funext j
  cases j with
  | zero =>
    change (if h : 0 < 1+N then
      Sum.elim (fun _ : Fin 1 => a) p.val.2 (finSumFinEquiv.symm ⟨0, h⟩) else 0) = a
    rw [dite_eq_left (by omega : 0 < 1 + N)]
    have h : finSumFinEquiv.symm (⟨0, by omega⟩ : Fin (1+N)) = Sum.inl (0 : Fin 1) := by
      apply finSumFinEquiv.injective
      rfl
    rw [h]
    rfl
  | succ j =>
    change (if h : j+1 < 1+N then
      Sum.elim (fun _ : Fin 1 => a) p.val.2 (finSumFinEquiv.symm ⟨j+1, h⟩) else 0) =
        if h : j < N then p.val.2 ⟨j, h⟩ else 0
    by_cases h : j < N
    · rw [dite_eq_left h, dite_eq_left (by omega : j+1 < 1+N)]
      have h' : finSumFinEquiv.symm (⟨j+1, by omega⟩ : Fin (1+N)) = Sum.inr (⟨j, h⟩ : Fin N) := by
        apply finSumFinEquiv.injective
        rw [Equiv.apply_symm_apply]
        apply Fin.ext
        change j+1 = 1+j
        omega
      rw [h']
      rfl
    · rw [dite_eq_right h, dite_eq_right (by omega : ¬ j+1 < 1+N)]

/-- The total-space block insertion above the canonical stabilization map. -/
def stabilizeTotal (n : ℕ) (a : ℝ) (p : UniversalTotal n) : UniversalTotal (n + 1) :=
  colimitDesc (fun N q =>
    ofStage (includeTotal (n + 1)) (1 + N) (stabilizeFiniteTotal a q)) (by
      intro N q
      apply vectorUnique
      · change stabilizeBO n (ofStage (coordinateInclusion n) (N + 1)
          (coordinateInclusion n N q.val.1)) = stabilizeBO n (ofStage (coordinateInclusion n) N q.val.1)
        exact congrArg (stabilizeBO n) (Quot.sound (Next.step (f := coordinateInclusion n) N q.val.1)).symm
      · rw [stabilizeFiniteTotal_coordinates, stabilizeFiniteTotal_coordinates]
        exact congrArg (prependCoordinate a ∘ universalVector n) (Quot.sound (Next.step (f := includeTotal n) N q)).symm) p

theorem stabilizeTotal_base (n : ℕ) (a : ℝ) (p : UniversalTotal n) :
    universalProjection (n+1) (stabilizeTotal vectorUnique n a p) =
      stabilizeBO n (universalProjection n p) := by
  induction p using Quot.inductionOn
  rfl

theorem stabilizeTotal_coordinates (n : ℕ) (a : ℝ) (p : UniversalTotal n) :
    universalVector (n+1) (stabilizeTotal vectorUnique n a p) = prependCoordinate a (universalVector n p) := by
  induction p using Quot.inductionOn with
  | _ p => exact stabilizeFiniteTotal_coordinates a p.2

include coordinatesContinuous vectorContinuous in
theorem continuous_stabilizeTotal (n : ℕ) :
    Continuous (fun p : ℝ × UniversalTotal n => stabilizeTotal vectorUnique n p.1 p.2) := by
  apply coordinatesContinuous
  · exact ((continuousStabilizeBO n).comp ((continuousUniversalProjection n).comp continuous_snd)).congr
      (fun p => (stabilizeTotal_base vectorUnique n p.1 p.2).symm)
  · apply continuous_pi
    intro j
    cases j with
    | zero => exact continuous_fst.congr (fun p => congrFun (stabilizeTotal_coordinates vectorUnique n p.1 p.2).symm 0)
    | succ j =>
      exact ((continuous_apply j).comp ((vectorContinuous n).comp continuous_snd)).congr
        (fun p => congrFun (stabilizeTotal_coordinates vectorUnique n p.1 p.2).symm (j+1))

private def blockFrame {n N : ℕ} (A : FiniteFrames n N) :
    FiniteFrames (n+1) (1+N) := by
  let r : Fin 1 ⊕ Fin N ≃ Fin (1+N) := finSumFinEquiv
  let c : Fin 1 ⊕ Fin n ≃ Fin (n+1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
  let F : Matrix (Fin 1 ⊕ Fin N) (Fin 1 ⊕ Fin n) ℝ :=
    Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 A.val
  refine ⟨F.submatrix r.symm c.symm, ?_⟩
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv _ _ _ r.symm]
  have h : Fᵀ * F = 1 := by
    simp [F, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, A.property, Matrix.fromBlocks_one]
  rw [h]
  ext i j
  simp [Matrix.one_apply]

private theorem blockFrame_span {n N : ℕ} (A : FiniteFrames n N) :
    finiteSpan (blockFrame A) = stabilize n N (finiteSpan A) := by
  apply Subtype.ext
  let r : Fin 1 ⊕ Fin N ≃ Fin (1+N) := finSumFinEquiv
  let c : Fin 1 ⊕ Fin n ≃ Fin (n+1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
  let F : Matrix (Fin 1 ⊕ Fin N) (Fin 1 ⊕ Fin n) ℝ :=
    Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 A.val
  change F.submatrix r.symm c.symm * (F.submatrix r.symm c.symm)ᵀ =
    (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (A.val * A.valᵀ)).submatrix r.symm r.symm
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv _ _ _ c.symm]
  simp [F, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]

private theorem blockFrame_eval {n N : ℕ} (A : FiniteFrames n N) (a : ℝ)
    (v : Fin n → ℝ) :
    finiteEval (blockFrame A)
      (Sum.elim (fun _ : Fin 1 => a) v ∘
        (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))).symm) =
      stabilizeFiniteTotal a (finiteEval A v) := by
  apply Subtype.ext
  apply Prod.ext
  · exact blockFrame_span A
  · let r : Fin 1 ⊕ Fin N ≃ Fin (1+N) := finSumFinEquiv
    let c : Fin 1 ⊕ Fin n ≃ Fin (n+1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
    let F : Matrix (Fin 1 ⊕ Fin N) (Fin 1 ⊕ Fin n) ℝ :=
      Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 A.val
    change F.submatrix r.symm c.symm *ᵥ (Sum.elim (fun _ => a) v ∘ c.symm) =
      Sum.elim (fun _ => a) (A.val *ᵥ v) ∘ r.symm
    rw [Matrix.submatrix_mulVec_equiv]
    simp [Function.comp_assoc, F, Matrix.fromBlocks_mulVec]

/-- Every vector over a stabilized plane is uniquely determined by the
coordinate on the fixed line and a vector in the original plane. -/
theorem stabilizeTotal_existsUnique (n : ℕ) (P : BO n) (q : UniversalTotal (n+1))
    (hq : universalProjection (n+1) q = stabilizeBO n P) :
    ∃! r : ℝ × UniversalTotal n,
      universalProjection n r.2 = P ∧ stabilizeTotal vectorUnique n r.1 r.2 = q := by
  suffices h : ∃ r : ℝ × UniversalTotal n,
      universalProjection n r.2 = P ∧ stabilizeTotal vectorUnique n r.1 r.2 = q by
    obtain ⟨⟨a, p⟩, hp, hq'⟩ := h
    refine ⟨(a, p), ⟨hp, hq'⟩, ?_⟩
    rintro ⟨b, r⟩ ⟨hr, he⟩
    have hv : prependCoordinate b (universalVector n r) =
        prependCoordinate a (universalVector n p) := by
      rw [← stabilizeTotal_coordinates vectorUnique, ← stabilizeTotal_coordinates vectorUnique, he, hq']
    exact Prod.ext (congrFun hv 0) (vectorUnique (hr.trans hp.symm)
      (funext fun j => congrFun hv (j+1)))
  induction P using Quot.inductionOn with
  | _ P =>
    rcases P with ⟨N, P⟩
    obtain ⟨A, rfl⟩ := finiteSpan_surjective n N P
    let F := ofStage (includeFrame (n+1)) (1+N) (blockFrame A)
    have hF : span (n+1) F = stabilizeBO n (ofStage (coordinateInclusion n) N (finiteSpan A)) := by
      change ofStage (coordinateInclusion (n+1)) (1+N) (finiteSpan (blockFrame A)) = _
      rw [blockFrame_span]
      rfl
    obtain ⟨⟨G, w⟩, hw⟩ := (isQuotientMap_evalFrame (n+1)).surjective q
    have hFG : span (n+1) F = span (n+1) G := by
      exact hF.trans (hq.symm.trans ((congrArg (universalProjection (n+1)) hw).symm.trans (projection_evalFrame _)))
    obtain ⟨g, hg, _⟩ := existsUnique_frameAction F G hFG
    let w' := g.val *ᵥ w
    let c : Fin 1 ⊕ Fin n ≃ Fin (n+1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
    let a := w' (c (Sum.inl 0))
    let v := fun i => w' (c (Sum.inr i))
    have he : Sum.elim (fun _ : Fin 1 => a) v ∘ c.symm = w' := by
      funext i
      obtain ⟨j, rfl⟩ := c.surjective i
      rw [Function.comp_apply, c.symm_apply_apply]
      cases j with
      | inl j => rw [Subsingleton.elim j (0 : Fin 1)]; rfl
      | inr j => rfl
    refine ⟨(a, ofStage (includeTotal n) N (finiteEval A v)), rfl, ?_⟩
    change ofStage (includeTotal (n+1)) (1+N) (stabilizeFiniteTotal a (finiteEval A v)) = q
    rw [← blockFrame_eval, ← show evalFrame (F, _) = ofStage (includeTotal (n+1)) (1+N)
      (finiteEval (blockFrame A) _) from rfl, he, ← evalFrame_action, hg, hw]


abbrev stabilizationMap (n : ℕ) : C(BO n, BO (n+1)) :=
  ⟨stabilizeBO n, continuousStabilizeBO n⟩

private def stabilizePullback (n : ℕ) :
    C(ℝ × UniversalTotal n, UniversalPullback (stabilizationMap n)) :=
  ⟨fun r => ⟨(universalProjection n r.2, stabilizeTotal vectorUnique n r.1 r.2),
      stabilizeTotal_base vectorUnique n r.1 r.2⟩,
    (((continuousUniversalProjection n).comp continuous_snd).prodMk
      (continuous_stabilizeTotal vectorUnique coordinatesContinuous vectorContinuous n)).subtype_mk _⟩

/-- The pullback along the stabilization is the original total space with a
free real coordinate. The inverse reads the first coordinate and the tail. -/
def stabilizePullbackHomeomorph (n : ℕ) :
    (ℝ × UniversalTotal n) ≃ₜ UniversalPullback (stabilizationMap n) := by
  let f := stabilizePullback vectorUnique coordinatesContinuous vectorContinuous n
  let E := Equiv.ofBijective f (by
    refine ⟨?_, ?_⟩
    · intro p q h
      have hp := congrArg (fun v : UniversalPullback (stabilizationMap n) => v.val.1) h
      have hv := congrArg (fun v : UniversalPullback (stabilizationMap n) =>
        universalVector (n+1) v.val.2) h
      change universalVector (n+1) (stabilizeTotal vectorUnique n p.1 p.2) =
        universalVector (n+1) (stabilizeTotal vectorUnique n q.1 q.2) at hv
      rw [stabilizeTotal_coordinates vectorUnique, stabilizeTotal_coordinates vectorUnique] at hv
      exact Prod.ext (congrFun hv 0) (vectorUnique hp
        (funext fun j => congrFun hv (j+1)))
    · intro q
      obtain ⟨r, ⟨hb, he⟩, _⟩ := stabilizeTotal_existsUnique vectorUnique n q.val.1 q.val.2 q.property
      exact ⟨r, Subtype.ext (Prod.ext hb he)⟩)
  refine ⟨E, f.continuous, ?_⟩
  have hb (q) : universalProjection n (E.symm q).2 = q.val.1 :=
    congrArg (fun z : UniversalPullback (stabilizationMap n) => z.val.1) (E.apply_symm_apply q)
  have hv (q) : prependCoordinate (E.symm q).1 (universalVector n (E.symm q).2) =
      universalVector (n+1) q.val.2 := by
    rw [← stabilizeTotal_coordinates vectorUnique]
    exact congrArg (fun z : UniversalPullback (stabilizationMap n) =>
      universalVector (n+1) z.val.2) (E.apply_symm_apply q)
  apply Continuous.prodMk
  · exact ((continuous_apply 0).comp ((vectorContinuous (n+1)).comp
      (continuous_snd.comp continuous_subtype_val))).congr
      (fun q => (congrFun (hv q) 0).symm)
  · apply coordinatesContinuous
    · exact (continuous_fst.comp continuous_subtype_val).congr (fun q => (hb q).symm)
    · apply continuous_pi
      intro j
      exact ((continuous_apply (j+1)).comp ((vectorContinuous (n+1)).comp
        (continuous_snd.comp continuous_subtype_val))).congr (fun q => (congrFun (hv q) (j+1)).symm)

theorem stabilizePullbackHomeomorph_base (n : ℕ) (p : ℝ × UniversalTotal n) :
    (stabilizePullbackHomeomorph vectorUnique coordinatesContinuous vectorContinuous n p).val.1 =
      universalProjection n p.2 :=
  rfl

theorem stabilizePullbackHomeomorph_vector (n : ℕ) (p : ℝ × UniversalTotal n) :
    universalVector (n + 1)
      (stabilizePullbackHomeomorph vectorUnique coordinatesContinuous vectorContinuous n p).val.2 =
        prependCoordinate p.1 (universalVector n p.2) :=
  stabilizeTotal_coordinates vectorUnique n p.1 p.2

end StabilizedTotal

section WhitneyComparison

open Bundle Topology
open SmoothManifolds.ModelData (Euclidean)
open JointGeometry.BO.Specs (TautologicalModel UniversalModel)
open JointGeometry.BO.BundleGeometry.Specs
  (tautologicalModelExistsType tautologicalModelMapType)
open JointGeometry.UniversalBundle (BO UniversalTotal universalProjection stabilizeBO)
open JointGeometry.UniversalClassifying (UniversalPullback universalVector)
open _root_.Specs.Geo0702.Spin.Projectivization (MetricBundle)
open _root_.Specs.Geo0702.Spin.StiefelWhitney (MetricBundleMap)

private def trivialLine (X : Type) [TopologicalSpace X] :
    MetricBundle 0 Unit (Bundle.Trivial X (Euclidean 1)) where
  chart _ := Bundle.Trivial.trivialization X (Euclidean 1)
  covers x := ⟨(), Set.mem_univ x⟩
  linear _ := inferInstance
  metric _ :=
    (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 0)
  symmetric _ a b := mul_comm (a 0) (b 0)
  positive _ a ha := by
    change 0 < a 0 * a 0
    apply mul_self_pos.mpr
    intro h
    apply ha
    funext j
    rw [Subsingleton.elim j (0 : Fin 1)]
    exact h
  continuousMetric i := by
    simp only [Bundle.Trivial.trivialization_symm_apply]
    exact ((continuous_apply 0).comp continuous_snd.fst).mul
      ((continuous_apply 0).comp continuous_snd.snd)

private def identityPullback (n : ℕ) :
    UniversalPullback (ContinuousMap.id (BO n)) ≃ₜ UniversalTotal n where
  toFun p := p.val.2
  invFun q := ⟨(universalProjection n q, q), rfl⟩
  left_inv p := Subtype.ext (Prod.ext p.property rfl)
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun :=
    ((UniversalBundle.continuousUniversalProjection n).prodMk continuous_id).subtype_mk _

private abbrev Line (m : ℕ) := Bundle.Trivial (BO (m + 1)) (Euclidean 1)
private abbrev SumTotal {m : ℕ} (B : UniversalModel m) :=
  TotalSpace (Euclidean (m + 2)) (fun x => B.Fiber x × Line m x)

private instance {m : ℕ} (B : UniversalModel m) : TopologicalSpace (SumTotal B) :=
  .induced (fun p : SumTotal B =>
    ((⟨p.proj, p.2.1⟩ : TotalSpace (Euclidean (m + 1)) B.Fiber),
     (⟨p.proj, p.2.2⟩ : TotalSpace (Euclidean 1) (Line m)))) inferInstance

private theorem sumTopology {m : ℕ} (B : UniversalModel m) :
    WhitneySum.Specs.IsSumTopology (m := m) (n := 0) (E := B.Fiber) (F := Line m) :=
  ⟨rfl⟩

private def sumToProduct {m : ℕ} (B : UniversalModel m) :
    SumTotal B ≃ₜ ℝ × UniversalTotal (m + 1) := by
  let b := B.total.trans (identityPullback (m + 1))
  have hb (q : TotalSpace (Euclidean (m + 1)) B.Fiber) :
      universalProjection (m + 1) (b q) = q.proj := (B.total q).property.trans (B.over q)
  let e : SumTotal B ≃ ℝ × UniversalTotal (m + 1) :=
    { toFun := fun p => (p.2.2 0, b ⟨p.proj, p.2.1⟩)
      invFun := fun q => ⟨(b.symm q.2).proj, ((b.symm q.2).2, fun _ => q.1)⟩
      left_inv := by
        rintro ⟨x, v, a⟩
        change (⟨(b.symm (b ⟨x, v⟩)).proj, ((b.symm (b ⟨x, v⟩)).2, fun _ => a 0)⟩ :
          SumTotal B) = _
        rw [b.symm_apply_apply]
        congr 2
        funext j
        rw [Subsingleton.elim j (0 : Fin 1)]
      right_inv := by
        intro q
        apply Prod.ext
        · rfl
        · change b ⟨(b.symm q.2).proj, (b.symm q.2).2⟩ = q.2
          rw [TotalSpace.eta, b.apply_symm_apply] }
  let hsum := sumTopology B
  let t := Bundle.Trivial.homeomorphProd (BO (m + 1)) (Euclidean 1)
  refine ⟨e, ?_, ?_⟩
  · exact ((continuous_apply 0).comp (t.continuous.comp hsum.continuous.snd).snd).prodMk
      (b.continuous.comp hsum.continuous.fst)
  · apply hsum.continuous_iff.mpr
    have hb' (q : UniversalTotal (m + 1)) :
        (b.symm q).proj = universalProjection (m + 1) q := by
      rw [← hb, b.apply_symm_apply]
    apply (b.continuous_symm.comp continuous_snd).prodMk
    apply t.isInducing.continuous_iff.mpr
    change Continuous (fun q : ℝ × UniversalTotal (m + 1) =>
      ((b.symm q.2).proj, fun _ : Fin 1 => q.1))
    exact (((UniversalBundle.continuousUniversalProjection _).comp continuous_snd).congr
      (fun q => (hb' q.2).symm)).prodMk (continuous_pi fun _ => continuous_fst)

variable (vectorUnique : JointGeometry.BO.BundleGeometry.Specs.universalVectorEqOfSamePlaneType)
  (coordinatesContinuous :
    JointGeometry.BO.BundleGeometry.Specs.continuousUniversalTotalOfCoordinatesType)
  (vectorContinuous : JointGeometry.BO.BundleGeometry.Specs.continuousUniversalVectorType)

private def sumToPullback {m : ℕ} (B : UniversalModel m) :
    SumTotal B ≃ₜ UniversalPullback (stabilizationMap (m + 1)) :=
  (sumToProduct B).trans
    (stabilizePullbackHomeomorph vectorUnique coordinatesContinuous vectorContinuous (m + 1))

private theorem sumToPullback_base {m : ℕ} (B : UniversalModel m) (p : SumTotal B) :
    (sumToPullback vectorUnique coordinatesContinuous vectorContinuous B p).val.1 = p.proj :=
  (stabilizePullbackHomeomorph_base vectorUnique coordinatesContinuous vectorContinuous
    (m + 1) (sumToProduct B p)).trans ((B.total ⟨p.proj, p.2.1⟩).property.trans (B.over _))

private theorem sumToPullback_vector {m : ℕ} (B : UniversalModel m) (p : SumTotal B) :
    universalVector (m + 2)
      (sumToPullback vectorUnique coordinatesContinuous vectorContinuous B p).val.2 =
      prependCoordinate (p.2.2 0) (B.vector p.proj p.2.1) :=
  stabilizePullbackHomeomorph_vector vectorUnique coordinatesContinuous vectorContinuous
    (m + 1) (sumToProduct B p)

/-- A homeomorphism of bundle total spaces over the identity restricts to
equivalences of the individual fibers. -/
private def fiberEquiv {X V : Type} {E F : X → Type}
    [TopologicalSpace (TotalSpace V E)] [TopologicalSpace (TotalSpace V F)]
    (e : TotalSpace V E ≃ₜ TotalSpace V F) (he : ∀ p, (e p).proj = p.proj)
    (x : X) : E x ≃ F x :=
  let fiber (G : X → Type) : G x ≃ {p : TotalSpace V G // p.proj = x} :=
    { toFun := fun v => ⟨⟨x, v⟩, rfl⟩
      invFun := fun p => p.property ▸ p.val.2
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨⟨y, v⟩, h⟩; cases h; rfl }
  (fiber E).trans ((e.toEquiv.subtypeEquiv (fun p => by
    change p.proj = x ↔ (e p).proj = x
    rw [he])).trans (fiber F).symm)

private theorem fiberEquiv_mk {X V : Type} {E F : X → Type}
    [TopologicalSpace (TotalSpace V E)] [TopologicalSpace (TotalSpace V F)]
    (e : TotalSpace V E ≃ₜ TotalSpace V F) (he : ∀ p, (e p).proj = p.proj)
    (x : X) (v : E x) :
    (⟨x, fiberEquiv e he x v⟩ : TotalSpace V F) = e ⟨x, v⟩ := by
  have mk_cast (p : TotalSpace V F) (h : p.proj = x) :
      (⟨x, h ▸ p.2⟩ : TotalSpace V F) = p := by
    rcases p with ⟨y, w⟩
    cases h
    rfl
  exact mk_cast (e ⟨x, v⟩) (he ⟨x, v⟩)

private def transportChart {X V : Type} [TopologicalSpace X] [TopologicalSpace V]
    {E F : X → Type} [TopologicalSpace (TotalSpace V E)] [TopologicalSpace (TotalSpace V F)]
    (e : TotalSpace V E ≃ₜ TotalSpace V F) (he : ∀ p, (e p).proj = p.proj)
    (t : Trivialization V (TotalSpace.proj (F := V) (E := F))) :
    Trivialization V (TotalSpace.proj (F := V) (E := E)) where
  toOpenPartialHomeomorph := e.transOpenPartialHomeomorph t.toOpenPartialHomeomorph
  baseSet := t.baseSet
  open_baseSet := t.open_baseSet
  source_eq := by ext p; simp [t.mem_source, he]
  target_eq := by simp [t.target_eq]
  proj_toFun p hp := (t.proj_toFun (e p) hp).trans (he p)

private def transportMetric {X : Type} [TopologicalSpace X] {m : ℕ} {I : Type}
    {E F : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) F)]
    (A : MetricBundle m I F)
    (e : TotalSpace (Euclidean (m + 1)) E ≃ₜ TotalSpace (Euclidean (m + 1)) F)
    (he : ∀ p, (e p).proj = p.proj)
    (l : ∀ x, E x ≃ₗ[ℝ] F x)
    (hl : ∀ x v, (⟨x, l x v⟩ : TotalSpace (Euclidean (m + 1)) F) = e ⟨x, v⟩) :
    MetricBundle m I E where
  chart i := transportChart e he (A.chart i)
  covers := A.covers
  linear i := by
    constructor
    intro x hx
    let := A.linear i
    have ht : IsLinearMap ℝ (fun v : F x => (A.chart i ⟨x, v⟩).2) :=
      (A.chart i).linear ℝ hx
    have hcomp : (fun v : E x => (transportChart e he (A.chart i) ⟨x, v⟩).2) =
        (fun v : E x => (A.chart i ⟨x, l x v⟩).2) := by
      funext v
      change (A.chart i (e ⟨x, v⟩)).2 = _
      rw [← hl]
    rw [hcomp]
    exact (((ht.mk' _).comp (l x).toLinearMap).isLinear)
  metric x := (A.metric x).compl₁₂ (l x).toLinearMap (l x).toLinearMap
  symmetric x a b := A.symmetric x (l x a) (l x b)
  positive x a ha := A.positive x (l x a) (fun h => ha ((l x).injective (h.trans (map_zero _).symm)))
  continuousMetric i := by
    let t := transportChart e he (A.chart i)
    have hs (x : t.baseSet) (v : Euclidean (m + 1)) :
        l x.val (t.symm x.val v) = (A.chart i).symm x.val v := by
      have hh := congrArg Prod.snd (t.apply_mk_symm x.property v)
      change (A.chart i (e ⟨x.val, t.symm x.val v⟩)).2 = v at hh
      rw [← hl] at hh
      exact ((A.chart i).symm_apply_apply_mk x.property _).symm.trans
        (congrArg ((A.chart i).symm x.val) hh)
    change Continuous (fun p : t.baseSet × Euclidean (m + 1) × Euclidean (m + 1) =>
      A.metric p.1 (l p.1 (t.symm p.1 p.2.1)) (l p.1 (t.symm p.1 p.2.2)))
    simp only [hs]
    exact A.continuousMetric i

include vectorUnique in
private theorem vector_injective {X : Type} [TopologicalSpace X] {m : ℕ}
    {f : C(X, BO (m + 1))} (A : TautologicalModel f) (x : X) :
    Function.Injective (A.vector x) := by
  intro a b hv
  have hb (v : A.Fiber x) :
      universalProjection (m + 1) (A.total ⟨x, v⟩).val.2 = f x :=
    (A.total ⟨x, v⟩).property.trans (congrArg f (A.over ⟨x, v⟩))
  have h := vectorUnique ((hb a).trans (hb b).symm) hv
  have he := A.total.injective (Subtype.ext (Prod.ext
    ((A.over ⟨x, a⟩).trans (A.over ⟨x, b⟩).symm) h))
  cases he
  rfl

open JointGeometry.WhitneySum (totalClass_component)
open JointGeometry.WhitneySum.Specs (totalClass IsTrivial)
open JointGeometry.Flags.Specs (whitneyValue)
open CategoryTheory
open JointGeometry.CohomologyRing.Specs (F₂)
open P202Specs.CupProduct (hPullback)
open P202.Cohomology.RealProjectiveRing (hPullback_identity)

include vectorUnique coordinatesContinuous vectorContinuous in
set_option maxHeartbeats 800000 in
/-- The actual block insertion pulls the universal bundle back to the
Whitney sum of the original universal bundle and a trivial line. -/
theorem stabilizationClasses_conditional
    (modelExists : tautologicalModelExistsType) (modelMap : tautologicalModelMapType) :
    Specs.stabilizationClassesType := by
  intro m B D
  let s := stabilizationMap (m + 1)
  obtain ⟨A⟩ := modelExists s
  let S := sumToPullback vectorUnique coordinatesContinuous vectorContinuous B
  let e := S.trans A.total.symm
  have he (p : SumTotal B) : (e p).proj = p.proj := by
    rw [← A.over (e p)]
    change (A.total (A.total.symm (S p))).val.1 = p.proj
    rw [A.total.apply_symm_apply]
    exact sumToPullback_base vectorUnique coordinatesContinuous vectorContinuous B p
  let k := fiberEquiv e he
  have hk (x : BO (m + 1)) (v : B.Fiber x × Line m x) :
      (⟨x, k x v⟩ : TotalSpace (Euclidean (m + 2)) A.Fiber) = e ⟨x, v⟩ :=
    fiberEquiv_mk e he x v
  have hv (x : BO (m + 1)) (v : B.Fiber x × Line m x) :
      A.vector x (k x v) = prependCoordinate (v.2 0) (B.vector x v.1) := by
    unfold TautologicalModel.vector
    rw [hk]
    change universalVector (m + 2) (A.total (A.total.symm (S ⟨x, v⟩))).val.2 = _
    rw [A.total.apply_symm_apply]
    exact sumToPullback_vector vectorUnique coordinatesContinuous vectorContinuous B ⟨x, v⟩
  have hlin (x : BO (m + 1)) : IsLinearMap ℝ (k x) := by
    have hA : IsLinearMap ℝ (A.vector x) := A.linear x
    have hB : IsLinearMap ℝ (B.vector x) := B.linear x
    constructor
    · intro a b
      apply vector_injective vectorUnique A x
      rw [hA.map_add, hv, hv, hv]
      funext j
      cases j with
      | zero => rfl
      | succ j => exact congrFun (hB.map_add a.1 b.1) j
    · intro c a
      apply vector_injective vectorUnique A x
      rw [hA.map_smul, hv, hv]
      funext j
      cases j with
      | zero => rfl
      | succ j => exact congrFun (hB.map_smul c a.1) j
  let l (x : BO (m + 1)) :
      (B.Fiber x × Line m x) ≃ₗ[ℝ] A.Fiber x :=
    { k x with map_add' := (hlin x).map_add, map_smul' := (hlin x).map_smul }
  let T := transportMetric A.bundle e he l hk
  let g : MetricBundleMap T A.bundle (ContinuousMap.id (BO (m + 1))) :=
    { fiber := l
      isometry := fun _ _ _ => rfl
      continuous := e.continuous.congr (fun p => by
        rcases p with ⟨x, v⟩
        exact (hk x v).symm) }
  let C := trivialLine (BO (m + 1))
  have ht : IsTrivial (E := Line m) 0 :=
    ⟨C.chart (), C.linear (), rfl⟩
  have hsum : totalClass T = totalClass B.bundle :=
    WhitneySum.stabilization B.bundle C T (sumTopology B) ht
  obtain ⟨d, _⟩ := modelMap A D
  have hnat : ∀ i, whitneyValue T i = hPullback F₂ (TopCat.ofHom s) i
      (whitneyValue D.bundle i) := by
    intro i
    have h := Flags.whitneyNatural T A.bundle (ContinuousMap.id (BO (m + 1))) g i
    change whitneyValue T i =
      hPullback F₂ (𝟙 (TopCat.of (BO (m + 1)))) i (whitneyValue A.bundle i) at h
    rw [hPullback_identity] at h
    exact h.trans (Flags.whitneyNatural A.bundle D.bundle s d i)
  have hclass (i : ℕ) :
      hPullback F₂ (TopCat.ofHom s) i (whitneyValue D.bundle i) = whitneyValue B.bundle i := by
    rw [← hnat i, ← totalClass_component T i, hsum, totalClass_component]
  refine ⟨s, fun N P => rfl, fun i _ => hclass i, ?_⟩
  rw [hclass]
  simp [whitneyValue, show ¬ m + 2 ≤ m + 1 by omega]

end WhitneyComparison

end JointGeometry.BO.Stabilization

theorem _root_.«JointGeometry».«BO».«Stabilization».«stabilizationClasses» : _root_.«JointGeometry».«BO».«Stabilization».«Specs».«stabilizationClassesType» :=
  @_root_.«JointGeometry».«BO».«Stabilization».«stabilizationClasses_conditional» (@_root_.«JointGeometry».«BO».«BundleGeometry».«universalVector_eq_of_same_plane») (@_root_.«JointGeometry».«BO».«BundleGeometry».«continuous_universalTotal_of_coordinates») (@_root_.«JointGeometry».«BO».«BundleGeometry».«continuous_universalVector») (@_root_.«JointGeometry».«BO».«BundleGeometry».«tautologicalModel_exists») (@_root_.«JointGeometry».«BO».«BundleGeometry».«tautologicalModel_map»)
