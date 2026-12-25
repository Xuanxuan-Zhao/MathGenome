import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_UniversalClassifying_Core
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Grassmann
import Mathlib.Topology.CompactOpen
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Compactness.Lindelof
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.UniversalClassifying

open Matrix Set Topology Function UniversalBundle Grassmann
open scoped Matrix unitInterval
open Specs.JointGeometry.GEO13_UniversalClassifying_Core

noncomputable section

open private advance ofStage_advance continuousMap_subset_stage ofStage_injective
  closedEmbeddingCoordinateInclusion compactProjectors isClosedEmbedding_ofStage isClosedEmbedding_advance
  range_ofStage_mono finite_subset_stage from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Grassmann
open private continuousOfStage continuousLimit_iff continuousInverseOn gram_isUnit from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalBundle

abbrev coreStiefelSpace : ℕ → Type := Frames
def coreFrameProjection : (n : ℕ) → Frames n → BO n := span

private theorem transpose_mul_fromRows {ι κ η : Type} [Fintype ι] [Fintype κ]
    (A : Matrix ι η ℝ) (B : Matrix κ η ℝ) :
    (Matrix.fromRows A B)ᵀ * Matrix.fromRows A B = Aᵀ * A + Bᵀ * B := by
  rw [Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows]

private theorem continuous_fromRows {X ι κ η : Type} [TopologicalSpace X]
    {A : X → Matrix ι η ℝ} {B : X → Matrix κ η ℝ}
    (hA : Continuous A) (hB : Continuous B) :
    Continuous (fun x => Matrix.fromRows (A x) (B x)) := by
  apply continuous_matrix
  intro i j
  cases i with
  | inl i => exact hA.matrix_elem i j
  | inr i => exact hB.matrix_elem i j

private theorem continuous_includeFrame (n N : ℕ) : Continuous (includeFrame n N) := by
  apply Continuous.subtype_mk
  exact (continuous_fromRows continuous_subtype_val continuous_const).matrix_submatrix _ _

private theorem includeFrame_apply {n N : ℕ} (A : FiniteFrames n N) (i : Fin (N + 1))
    (j : Fin n) :
    (includeFrame n N A).val i j = if h : i.val < N then A.val ⟨i.val, h⟩ j else 0 := by
  obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i
  · simp [includeFrame, finSumFinEquiv_apply_left, i.is_lt]
  · simp [includeFrame, finSumFinEquiv_apply_right, Fin.val_natAdd]

private theorem finiteFrames_compact (n N : ℕ) : CompactSpace (FiniteFrames n N) := by
  apply isCompact_iff_compactSpace.1
  have hclosed : IsClosed {A : Matrix (Fin N) (Fin n) ℝ | Aᵀ * A = 1} :=
    isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const
  refine (isCompact_pi_infinite fun _ : Fin N =>
    isCompact_pi_infinite fun _ : Fin n => isCompact_Icc (α := ℝ) (a := -1) (b := 1)
    ).of_isClosed_subset hclosed ?_
  intro A hA i j
  change Matrix (Fin N) (Fin n) ℝ at A
  have hnorm : ∑ k, (A k j)^2 = 1 := by
    change Aᵀ * A = 1 at hA
    simpa [Matrix.mul_apply, pow_two] using congrFun (congrFun hA j) j
  have hb : (A i j)^2 ≤ 1 := hnorm ▸
    Finset.single_le_sum (fun k _ => sq_nonneg (A k j)) (Finset.mem_univ i)
  exact ⟨by nlinarith, by nlinarith⟩

private theorem closedEmbedding_includeFrame (n N : ℕ) : IsClosedEmbedding (includeFrame n N) := by
  let := finiteFrames_compact n N
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap (continuous_includeFrame n N)
    ?_ (continuous_includeFrame n N).isClosedMap
  intro A B h
  apply Subtype.ext
  ext i j
  have h' := congrArg (fun C : FiniteFrames n (N + 1) => C.val (Fin.castSucc i) j) h
  simpa [includeFrame_apply, i.is_lt] using h'

theorem coreCompactFramesFactor : coreCompactFramesFactorType := by
  intro n X _ _ f
  exact continuousMap_subset_stage (includeFrame n) (closedEmbedding_includeFrame n) f

private theorem advanceFrame_apply {n M N : ℕ} (h : M ≤ N) (A : FiniteFrames n M)
    (i : Fin N) (j : Fin n) :
    (advance (includeFrame n) h A).val i j =
      if hi : i.val < M then A.val ⟨i.val, hi⟩ j else 0 := by
  induction N, h using Nat.le_induction with
  | base => simp [advance, Nat.leRecOn_self, i.is_lt]
  | succ N h ih =>
    rw [show advance (includeFrame n) (Nat.le_succ_of_le h) A =
      includeFrame n N (advance (includeFrame n) h A) from Nat.leRecOn_succ h A]
    rw [includeFrame_apply]
    split
    · rename_i hi
      exact ih ⟨i.val, hi⟩
    · rename_i hi
      rw [dite_eq_right (show ¬ i.val < M by omega)]

/-- Join two orthonormal frames in disjoint coordinates using unit-length coefficients. -/
private def joinFrames {n M N : ℕ} (A : FiniteFrames n M) (B : FiniteFrames n N)
    (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : FiniteFrames n (M + N) :=
  ⟨(Matrix.fromRows (a • A.val) (b • B.val)).submatrix finSumFinEquiv.symm id, by
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv.symm,
      transpose_mul_fromRows]
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, A.property, B.property,
      smul_smul, ← add_smul, ← pow_two, h, one_smul, Matrix.submatrix_id_id]⟩

private def rotateFrame {n M N : ℕ} (A : FiniteFrames n M) (B : FiniteFrames n N)
    (t : I) : FiniteFrames n (M + N) :=
  joinFrames A B (Real.sqrt (1 - t.val)) (Real.sqrt t.val) (by
    rw [Real.sq_sqrt (sub_nonneg.2 t.property.2), Real.sq_sqrt t.property.1]
    ring)

private theorem continuous_rotateFrame {n M N : ℕ} (B : FiniteFrames n N) :
    Continuous (fun p : I × FiniteFrames n M => rotateFrame p.2 B p.1) := by
  apply Continuous.subtype_mk
  have ht : Continuous (fun p : I × FiniteFrames n M => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  exact (continuous_fromRows
    ((Real.continuous_sqrt.comp (continuous_const.sub ht)).smul
      (continuous_subtype_val.comp continuous_snd))
    ((Real.continuous_sqrt.comp ht).smul continuous_const)).matrix_submatrix _ _

private theorem rotateFrame_zero {n M N : ℕ} (A : FiniteFrames n M) (B : FiniteFrames n N) :
    rotateFrame A B 0 = advance (includeFrame n) (Nat.le_add_right M N) A := by
  apply Subtype.ext
  ext i j
  rw [advanceFrame_apply]
  obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i
  · simp [rotateFrame, joinFrames, finSumFinEquiv_apply_left, i.is_lt]
  · simp [rotateFrame, joinFrames, finSumFinEquiv_apply_right, Fin.val_natAdd]

private def finalFrame {n M N : ℕ} (B : FiniteFrames n N) : FiniteFrames n (M + N) :=
  ⟨(Matrix.fromRows (0 : Matrix (Fin M) (Fin n) ℝ) B.val).submatrix finSumFinEquiv.symm id, by
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv.symm,
      transpose_mul_fromRows]
    simp [B.property]⟩

private theorem rotateFrame_one {n M N : ℕ} (A : FiniteFrames n M) (B : FiniteFrames n N) :
    rotateFrame A B 1 = (finalFrame B : FiniteFrames n (M + N)) := by
  apply Subtype.ext
  simp [rotateFrame, joinFrames, finalFrame]

private def standardFrame (n : ℕ) : FiniteFrames n n := ⟨1, by simp⟩

theorem coreWeaklyContractibleFrames : coreWeaklyContractibleFramesType := by
  intro n
  refine ⟨⟨ofStage (includeFrame n) n (standardFrame n)⟩, ?_⟩
  intro X _ _ f
  obtain ⟨M, g, hg⟩ := coreCompactFramesFactor n X f
  let B := standardFrame n
  let p := ofStage (includeFrame n) (M + n) (finalFrame B)
  refine ⟨p, ⟨{ toFun := fun tx => ofStage (includeFrame n) (M + n) (rotateFrame (g tx.2) B tx.1)
                 , continuous_toFun := (continuousOfStage (M + n)).comp
                     ((continuous_rotateFrame B).comp (continuous_fst.prodMk
                       (g.continuous.comp continuous_snd)))
                 , map_zero_left := ?_
                 , map_one_left := ?_ }⟩⟩
  · intro x
    rw [rotateFrame_zero, ofStage_advance]
    exact hg x
  · intro x
    rw [rotateFrame_one]
    rfl

private theorem continuous_finiteSpan {n N : ℕ} : Continuous (@finiteSpan n N) :=
  (continuous_subtype_val.matrix_mul continuous_subtype_val.matrix_transpose).subtype_mk _

private theorem finiteSpan_surjective (n N : ℕ) : Surjective (@finiteSpan n N) := by
  intro P
  obtain ⟨a, ha, _⟩ := existsUnique_schubertCell P
  obtain ⟨A, hA, _⟩ := exists_positive_echelonFrame ha
  exact ⟨⟨A.val, A.property.1⟩, hA⟩

theorem isQuotientMap_span (n : ℕ) : IsQuotientMap (span n) := by
  have hf (N : ℕ) : IsQuotientMap (@finiteSpan n N) := by
    let := finiteFrames_compact n N
    exact continuous_finiteSpan.isClosedMap.isQuotientMap continuous_finiteSpan
      (finiteSpan_surjective n N)
  refine ⟨⟨?_⟩, ?_⟩
  · apply TopologicalSpace.ext
    funext U
    apply propext
    change IsOpen U ↔ IsOpen ((span n) ⁻¹' U)
    rw [← isQuotientMap_quot_mk.isOpen_preimage, isOpen_sigma_iff]
    rw [← isQuotientMap_quot_mk.isOpen_preimage, isOpen_sigma_iff]
    exact forall_congr' fun N => (hf N).isOpen_preimage.symm
  · intro P
    induction P using Quot.inductionOn with
    | _ p =>
      obtain ⟨A, hA⟩ := finiteSpan_surjective n p.1 p.2
      exact ⟨ofStage (includeFrame n) p.1 A, congrArg (ofStage (coordinateInclusion n) p.1) hA⟩

private theorem continuous_from_limit_prod {Y : ℕ → Type} [∀ N, TopologicalSpace (Y N)]
    {f : (N : ℕ) → Y N → Y (N + 1)}
    {K Z : Type} [TopologicalSpace K] [LocallyCompactSpace K] [TopologicalSpace Z]
    (g : CWLimit f × K → Z)
    (hg : ∀ N, Continuous (fun p : Y N × K => g (ofStage f N p.1, p.2))) :
    Continuous g := by
  apply isQuotientMap_quot_mk.continuous_lift_prod_left
  let F (p : Σ N, Y N) : C(K, Z) :=
    ⟨fun k => g (ofStage f p.1 p.2, k),
      (hg p.1).comp (continuous_const.prodMk continuous_id)⟩
  have hF : Continuous F := by
    apply continuous_sigma_iff.2
    intro N
    exact ContinuousMap.continuous_of_continuous_uncurry _ (hg N)
  exact ContinuousMap.continuous_uncurry_of_continuous ⟨F, hF⟩

private theorem orthogonal_compact (n : ℕ) : CompactSpace (Orthogonal n) := by
  let := finiteFrames_compact n n
  let f : FiniteFrames n n → Orthogonal n :=
    fun A => ⟨A.val, (Matrix.mem_orthogonalGroup_iff' _ _).2 A.property⟩
  have h : Surjective f := fun g => ⟨⟨g.val, (Matrix.mem_orthogonalGroup_iff' _ _).1 g.property⟩,
    Subtype.ext rfl⟩
  exact h.compactSpace (continuous_subtype_val.subtype_mk _)

theorem continuous_frameAction (n : ℕ) :
    Continuous (fun p : Frames n × Orthogonal n => act p.1 p.2) := by
  let := orthogonal_compact n
  apply continuous_from_limit_prod
  intro N
  have h : Continuous (fun p : FiniteFrames n N × Orthogonal n => finiteAction p.1 p.2) := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd)
  exact (continuousOfStage N).comp h

theorem act_one {n : ℕ} (A : Frames n) : act A 1 = A := by
  induction A using Quot.inductionOn with
  | _ p =>
    rcases p with ⟨N, A⟩
    change ofStage _ N (finiteAction A 1) = ofStage _ N A
    congr 1
    apply Subtype.ext
    exact Matrix.mul_one A.val

theorem act_mul {n : ℕ} (A : Frames n) (g h : Orthogonal n) :
    act (act A g) h = act A (g * h) := by
  induction A using Quot.inductionOn with
  | _ p =>
    rcases p with ⟨N, A⟩
    change ofStage _ N (finiteAction (finiteAction A g) h) =
      ofStage _ N (finiteAction A (g * h))
    congr 1
    apply Subtype.ext
    exact Matrix.mul_assoc A.val g.val h.val

theorem span_act {n : ℕ} (A : Frames n) (g : Orthogonal n) : span n (act A g) = span n A := by
  induction A using Quot.inductionOn with
  | _ p =>
    rcases p with ⟨N, A⟩
    change ofStage _ N (finiteSpan (finiteAction A g)) = ofStage _ N (finiteSpan A)
    congr 1
    apply Subtype.ext
    change (A.val * g.val) * (A.val * g.val)ᵀ = A.val * A.valᵀ
    rw [Matrix.transpose_mul, Matrix.mul_assoc A.val, ← Matrix.mul_assoc g.val,
      (Matrix.mem_orthogonalGroup_iff _ _).1 g.property, Matrix.one_mul]

private def finiteFrameTransport {n N : ℕ} (A B : FiniteFrames n N)
    (h : finiteSpan A = finiteSpan B) : Orthogonal n :=
  ⟨A.valᵀ * B.val, (Matrix.mem_orthogonalGroup_iff' _ _).2 (by
    have h' : A.val * A.valᵀ = B.val * B.valᵀ := congrArg Subtype.val h
    have hspan : A.val * A.valᵀ * B.val = B.val := by
      rw [h', Matrix.mul_assoc, B.property, Matrix.mul_one]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc B.valᵀ,
      ← Matrix.mul_assoc A.val, hspan, B.property])⟩

private theorem finiteAction_transport {n N : ℕ} (A B : FiniteFrames n N)
    (h : finiteSpan A = finiteSpan B) : finiteAction A (finiteFrameTransport A B h) = B := by
  apply Subtype.ext
  have h' : A.val * A.valᵀ = B.val * B.valᵀ := congrArg Subtype.val h
  change A.val * (A.valᵀ * B.val) = B.val
  rw [← Matrix.mul_assoc, h', Matrix.mul_assoc, B.property, Matrix.mul_one]

theorem existsUnique_frameAction {n : ℕ} (A B : Frames n) (h : span n A = span n B) :
    ∃! g : Orthogonal n, act A g = B := by
  induction A using Quot.inductionOn with
  | _ p =>
    induction B using Quot.inductionOn with
    | _ q =>
      let N := max p.1 q.1
      let A := advance (includeFrame n) (le_max_left p.1 q.1) p.2
      let B := advance (includeFrame n) (le_max_right p.1 q.1) q.2
      change span n (ofStage _ p.1 p.2) = span n (ofStage _ q.1 q.2) at h
      change ∃! g : Orthogonal n, act (ofStage _ p.1 p.2) g = ofStage _ q.1 q.2
      have hA : ofStage (includeFrame n) N A = ofStage _ p.1 p.2 := ofStage_advance _ _ _
      have hB : ofStage (includeFrame n) N B = ofStage _ q.1 q.2 := ofStage_advance _ _ _
      rw [← hA, ← hB] at h ⊢
      change ofStage _ N (finiteSpan A) = ofStage _ N (finiteSpan B) at h
      have he := ofStage_injective (coordinateInclusion n)
        (fun i => (closedEmbeddingCoordinateInclusion n i).injective) N h
      let g := finiteFrameTransport A B he
      have hg := finiteAction_transport A B he
      have hinj := ofStage_injective (includeFrame n)
        (fun i => (closedEmbedding_includeFrame n i).injective) N
      refine ⟨g, congrArg (ofStage (includeFrame n) N) hg, ?_⟩
      intro g' hg'
      have he' := hinj hg'
      have hm : A.val * g'.val = A.val * g.val :=
        congrArg Subtype.val (he'.trans hg.symm)
      apply Subtype.ext
      have ht := congrArg (A.valᵀ * ·) hm
      simpa only [← Matrix.mul_assoc, A.property, Matrix.one_mul] using ht

section Orthonormalization

open scoped MatrixOrder Matrix.Norms.L2Operator

private theorem gram_nonnegative {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ Fᵀ * F := by
  exact (Matrix.posSemidef_conjTranspose_mul_self F).nonneg

private theorem sqrtGram_isUnit_det {m n : ℕ} {F : Matrix (Fin m) (Fin n) ℝ}
    (h : IsUnit (Fᵀ * F).det) : IsUnit (CFC.sqrt (Fᵀ * F)).det := by
  have he := congrArg Matrix.det (CFC.sqrt_mul_sqrt_self _ (gram_nonnegative F))
  rw [Matrix.det_mul] at he
  exact isUnit_of_mul_isUnit_left (he ▸ h)

private def normalizeFrame {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℝ)
    (hF : IsUnit (Fᵀ * F).det) : FiniteFrames n m :=
  ⟨F * (CFC.sqrt (Fᵀ * F))⁻¹, by
    let S := CFC.sqrt (Fᵀ * F)
    have hS : IsUnit S.det := sqrtGram_isUnit_det hF
    have hSsymm : Sᵀ = S := (CFC.sqrt_nonneg (Fᵀ * F)).posSemidef.isHermitian
    have hSS : S * S = Fᵀ * F := CFC.sqrt_mul_sqrt_self _ (gram_nonnegative F)
    change (F * S⁻¹)ᵀ * (F * S⁻¹) = 1
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hSsymm,
      Matrix.mul_assoc S⁻¹, ← Matrix.mul_assoc Fᵀ, ← hSS,
      Matrix.mul_assoc S S S⁻¹, Matrix.mul_nonsing_inv _ hS, Matrix.mul_one,
      Matrix.nonsing_inv_mul _ hS]⟩

private theorem continuous_normalizeFrame {X : Type} [TopologicalSpace X] {m n : ℕ}
    {F : X → Matrix (Fin m) (Fin n) ℝ} (h : Continuous F)
    (hu : ∀ x, IsUnit ((F x)ᵀ * F x).det) :
    Continuous (fun x => normalizeFrame (F x) (hu x)) := by
  have hs : Continuous (fun x => CFC.sqrt ((F x)ᵀ * F x)) :=
    CFC.continuousOn_sqrt.comp_continuous (h.matrix_transpose.matrix_mul h)
      (fun x => gram_nonnegative (F x))
  have hi : Continuous (fun x => (CFC.sqrt ((F x)ᵀ * F x))⁻¹) :=
    continuousInverseOn hs (fun x => (sqrtGram_isUnit_det (hu x)).ne_zero)
  exact (h.matrix_mul hi).subtype_mk _

private def appendZeroRows {n N : ℕ} (F : Matrix (Fin N) (Fin n) ℝ) :
    Matrix (Fin (N + 1)) (Fin n) ℝ :=
  (Matrix.fromRows F 0).submatrix finSumFinEquiv.symm id

private theorem appendZeroRows_mul {n m N : ℕ} (F : Matrix (Fin N) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin m) ℝ) :
    appendZeroRows F * G = appendZeroRows (F * G) := by
  unfold appendZeroRows
  calc
    _ = (Matrix.fromRows F 0 * G).submatrix finSumFinEquiv.symm id :=
      (Matrix.submatrix_mul _ _ _ id _ Function.bijective_id).symm
    _ = _ := by simp

private theorem appendZeroRows_gram {n N : ℕ} (F : Matrix (Fin N) (Fin n) ℝ) :
    (appendZeroRows F)ᵀ * appendZeroRows F = Fᵀ * F := by
  simp [appendZeroRows, Matrix.transpose_submatrix, transpose_mul_fromRows]

private theorem normalizeFrame_appendZeroRows {n N : ℕ} (F : Matrix (Fin N) (Fin n) ℝ)
    (hF : IsUnit (Fᵀ * F).det) :
    normalizeFrame (appendZeroRows F) (by rwa [appendZeroRows_gram]) =
      includeFrame n N (normalizeFrame F hF) := by
  apply Subtype.ext
  change appendZeroRows F * (CFC.sqrt ((appendZeroRows F)ᵀ * appendZeroRows F))⁻¹ =
    appendZeroRows (F * (CFC.sqrt (Fᵀ * F))⁻¹)
  rw [appendZeroRows_gram, appendZeroRows_mul]

end Orthonormalization

private def seedAt {n M : ℕ} (A : FiniteFrames n M) (N : ℕ) : Matrix (Fin N) (Fin n) ℝ :=
  Matrix.of fun i j => if h : i.val < M then A.val ⟨i.val, h⟩ j else 0

private def projectedSeed {n M N : ℕ} (A : FiniteFrames n M) (P : Grassmannian n N) :
    Matrix (Fin N) (Fin n) ℝ :=
  P.val * seedAt A N

private theorem projectedSeed_step {n M N : ℕ} (A : FiniteFrames n M)
    (P : Grassmannian n N) :
    projectedSeed A (coordinateInclusion n N P) = appendZeroRows (projectedSeed A P) := by
  let D := (seedAt A (N + 1)).submatrix (Fin.natAdd N) id
  have hs : seedAt A (N + 1) = (Matrix.fromRows (seedAt A N) D).submatrix finSumFinEquiv.symm id := by
    ext i j
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i
    · simp [seedAt, finSumFinEquiv_apply_left]
    · simp [D, finSumFinEquiv_apply_right]
  unfold projectedSeed appendZeroRows
  rw [hs]
  change ((Matrix.fromBlocks P.val 0 0 (0 : Matrix (Fin 1) (Fin 1) ℝ)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm) *
      (Matrix.fromRows (seedAt A N) D).submatrix finSumFinEquiv.symm id = _
  rw [Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv.symm, Matrix.fromBlocks_mul_fromRows]
  simp

private def projectedGram {n M : ℕ} (A : FiniteFrames n M) (P : BO n) :
    Matrix (Fin n) (Fin n) ℝ :=
  colimitDesc (fun _ Q => (projectedSeed A Q)ᵀ * projectedSeed A Q)
    (fun _ Q => by rw [projectedSeed_step, appendZeroRows_gram]) P

private theorem continuous_projectedSeed {n M N : ℕ} (A : FiniteFrames n M) :
    Continuous (fun P : Grassmannian n N => projectedSeed A P) :=
  continuous_subtype_val.matrix_mul continuous_const

private theorem continuous_projectedGram {n M : ℕ} (A : FiniteFrames n M) :
    Continuous (projectedGram A) := by
  apply (continuousFromBO _).2
  intro N
  exact (continuous_projectedSeed A).matrix_transpose.matrix_mul (continuous_projectedSeed A)

private def frameChart {n M : ℕ} (A : FiniteFrames n M) : Set (BO n) :=
  {P | (projectedGram A P).det ≠ 0}

private theorem isOpen_frameChart {n M : ℕ} (A : FiniteFrames n M) :
    IsOpen (frameChart A) :=
  isOpen_ne_fun (continuous_projectedGram A).matrix_det continuous_const

private theorem span_normalize_projectedSeed {n M N : ℕ} (A : FiniteFrames n M)
    (P : Grassmannian n N) (h : IsUnit ((projectedSeed A P)ᵀ * projectedSeed A P).det) :
    finiteSpan (normalizeFrame (projectedSeed A P) h) = P := by
  let F := normalizeFrame (projectedSeed A P) h
  have hF : P.val * F.val = F.val := by
    change P.val * ((P.val * seedAt A N) * _) = (P.val * seedAt A N) * _
    rw [← Matrix.mul_assoc P.val, ← Matrix.mul_assoc P.val, P.property.2.1]
  apply projector_ext_of_plane
  apply Submodule.eq_of_le_of_finrank_eq
  · intro v hv
    have hv' := (memPlane (finiteSpan F) v).1 hv
    apply (memPlane P v).2
    rw [← hv', Matrix.mulVec_mulVec]
    change (P.val * (F.val * F.valᵀ)) *ᵥ v = (F.val * F.valᵀ) *ᵥ v
    rw [← Matrix.mul_assoc, hF]
  · rw [planeRank, planeRank]

private def frameSection {n M : ℕ} (A : FiniteFrames n M) : BO n → Frames n := by
  classical
  exact colimitDesc (fun N P =>
    if h : IsUnit ((projectedSeed A P)ᵀ * projectedSeed A P).det then
      ofStage (includeFrame n) N (normalizeFrame (projectedSeed A P) h)
    else ofStage (includeFrame n) n (standardFrame n)) (by
      intro N P
      have he := projectedSeed_step A P
      have hg : ((projectedSeed A (coordinateInclusion n N P))ᵀ *
          projectedSeed A (coordinateInclusion n N P)).det =
          ((projectedSeed A P)ᵀ * projectedSeed A P).det := by
        rw [he, appendZeroRows_gram]
      by_cases h : IsUnit ((projectedSeed A P)ᵀ * projectedSeed A P).det
      · rw [dite_eq_left (hg.symm ▸ h), dite_eq_left h]
        have hf : normalizeFrame (projectedSeed A (coordinateInclusion n N P)) (hg.symm ▸ h) =
            includeFrame n N (normalizeFrame (projectedSeed A P) h) := by
          exact Eq.trans (by congr) (normalizeFrame_appendZeroRows _ h)
        rw [hf]
        exact (Quot.sound (Next.step _ _)).symm
      · rw [dite_eq_right (hg.symm ▸ h), dite_eq_right h])

private theorem continuousOn_limit_open {Y : ℕ → Type} [∀ N, TopologicalSpace (Y N)]
    {f : (N : ℕ) → Y N → Y (N + 1)}
    {Z : Type} [TopologicalSpace Z] {U : Set (CWLimit f)} (hU : IsOpen U)
    {g : CWLimit f → Z}
    (h : ∀ N, ContinuousOn (g ∘ ofStage f N) ((ofStage f N) ⁻¹' U)) :
    ContinuousOn g U := by
  rw [continuousOn_open_iff hU]
  intro s hs
  rw [← isQuotientMap_quot_mk.isOpen_preimage, isOpen_sigma_iff]
  intro N
  exact (continuousOn_open_iff (hU.preimage (continuousOfStage N))).1 (h N) s hs

private theorem frameSection_on {n M N : ℕ} (A : FiniteFrames n M) (P : Grassmannian n N)
    (h : ofStage (coordinateInclusion n) N P ∈ frameChart A) :
    frameSection A (ofStage (coordinateInclusion n) N P) =
      ofStage (includeFrame n) N (normalizeFrame (projectedSeed A P) (isUnit_iff_ne_zero.2 h)) := by
  classical
  unfold frameSection
  change (if h' : IsUnit ((projectedSeed A P)ᵀ * projectedSeed A P).det then
    ofStage (includeFrame n) N (normalizeFrame (projectedSeed A P) h') else
    ofStage (includeFrame n) n (standardFrame n)) = _
  have hu : IsUnit ((projectedSeed A P)ᵀ * projectedSeed A P).det := isUnit_iff_ne_zero.2 h
  rw [dite_eq_left hu]

private theorem continuousOn_frameSection {n M : ℕ} (A : FiniteFrames n M) :
    ContinuousOn (frameSection A) (frameChart A) := by
  apply continuousOn_limit_open (isOpen_frameChart A)
  intro N
  rw [continuousOn_iff_continuous_domRestrict]
  have he (P : (ofStage (coordinateInclusion n) N) ⁻¹' frameChart A) :
      (frameSection A ∘ ofStage (coordinateInclusion n) N) P.val =
        ofStage (includeFrame n) N (normalizeFrame (projectedSeed A P.val)
          (isUnit_iff_ne_zero.2 P.property)) := frameSection_on A P.val P.property
  refine ((continuousOfStage N).comp (continuous_normalizeFrame
    ((continuous_projectedSeed A).comp continuous_subtype_val)
    (fun P : (ofStage (coordinateInclusion n) N) ⁻¹' frameChart A =>
      isUnit_iff_ne_zero.2 P.property))).congr ?_
  exact fun P => (he P).symm

private theorem span_frameSection {n M : ℕ} (A : FiniteFrames n M) (P : BO n)
    (h : P ∈ frameChart A) : span n (frameSection A P) = P := by
  induction P using Quot.inductionOn with
  | _ p =>
    rcases p with ⟨N, P⟩
    change ofStage (coordinateInclusion n) N P ∈ frameChart A at h
    change span n (frameSection A (ofStage (coordinateInclusion n) N P)) = _
    rw [frameSection_on A P h]
    exact congrArg (ofStage (coordinateInclusion n) N)
      (span_normalize_projectedSeed A P (isUnit_iff_ne_zero.2 h))

theorem exists_localFrameSection (n : ℕ) (P : BO n) :
    ∃ (U : Set (BO n)) (_ : IsOpen U) (_ : P ∈ U) (s : C(U, Frames n)),
      ∀ Q, span n (s Q) = Q.val := by
  induction P using Quot.inductionOn with
  | _ p =>
    rcases p with ⟨N, P⟩
    obtain ⟨A, rfl⟩ := finiteSpan_surjective n N P
    refine ⟨frameChart A, isOpen_frameChart A, ?_,
      ⟨(frameChart A).domRestrict (frameSection A),
        continuousOn_iff_continuous_domRestrict.1 (continuousOn_frameSection A)⟩,
      fun Q => span_frameSection A Q.val Q.property⟩
    have hs : seedAt A N = A.val := by
      ext i j
      simp [seedAt]
    have hP : projectedSeed A (finiteSpan A) = A.val := by
      change (A.val * A.valᵀ) * seedAt A N = _
      rw [hs, Matrix.mul_assoc, A.property, Matrix.mul_one]
    change ((projectedSeed A (finiteSpan A))ᵀ * projectedSeed A (finiteSpan A)).det ≠ 0
    rw [hP, A.property, Matrix.det_one]
    exact one_ne_zero

private theorem continuous_span (n : ℕ) : Continuous (span n) :=
  (isQuotientMap_span n).continuous

private def frameSectionCoordinate {n M : ℕ} (A : FiniteFrames n M) (B : Frames n) :
    Orthogonal n := by
  classical
  exact if h : span n B ∈ frameChart A then
    (existsUnique_frameAction (frameSection A (span n B)) B
      (span_frameSection A (span n B) h)).exists.choose
  else 1

private theorem act_frameSectionCoordinate {n M : ℕ} (A : FiniteFrames n M) (B : Frames n)
    (h : span n B ∈ frameChart A) :
    act (frameSection A (span n B)) (frameSectionCoordinate A B) = B := by
  classical
  unfold frameSectionCoordinate
  rw [dite_eq_left h]
  exact (existsUnique_frameAction _ _ (span_frameSection A (span n B) h)).exists.choose_spec

private theorem frameSectionCoordinate_on {n M N : ℕ} (A : FiniteFrames n M) (B : FiniteFrames n N)
    (h : span n (ofStage (includeFrame n) N B) ∈ frameChart A) :
    frameSectionCoordinate A (ofStage (includeFrame n) N B) =
      finiteFrameTransport
        (normalizeFrame (projectedSeed A (finiteSpan B)) (isUnit_iff_ne_zero.2 h))
        B (span_normalize_projectedSeed A (finiteSpan B) (isUnit_iff_ne_zero.2 h)) := by
  let b := ofStage (includeFrame n) N B
  let C := normalizeFrame (projectedSeed A (finiteSpan B)) (isUnit_iff_ne_zero.2 h)
  have hC : finiteSpan C = finiteSpan B :=
    span_normalize_projectedSeed A (finiteSpan B) (isUnit_iff_ne_zero.2 h)
  have hh : frameSection A (span n b) = ofStage (includeFrame n) N C :=
    frameSection_on A (finiteSpan B) h
  have hb : act (frameSection A (span n b)) (finiteFrameTransport C B hC) = b := by
    rw [hh]
    exact congrArg (ofStage (includeFrame n) N) (finiteAction_transport C B hC)
  exact (existsUnique_frameAction _ _ (span_frameSection A (span n b) h)).unique
    (act_frameSectionCoordinate A b h) hb

private theorem continuousOn_frameSectionCoordinate {n M : ℕ} (A : FiniteFrames n M) :
    ContinuousOn (frameSectionCoordinate A) (span n ⁻¹' frameChart A) := by
  apply continuousOn_limit_open ((isOpen_frameChart A).preimage (continuous_span n))
  intro N
  rw [continuousOn_iff_continuous_domRestrict]
  let S := (ofStage (includeFrame n) N) ⁻¹' (span n ⁻¹' frameChart A)
  let F (B : S) : FiniteFrames n N :=
    normalizeFrame (projectedSeed A (finiteSpan B.val)) (isUnit_iff_ne_zero.2 B.property)
  have hF : Continuous F := continuous_normalizeFrame
    ((continuous_projectedSeed A).comp (continuous_finiteSpan.comp continuous_subtype_val))
    (fun B : S => isUnit_iff_ne_zero.2 B.property)
  have h : Continuous (fun B : S => finiteFrameTransport (F B) B.val
      (span_normalize_projectedSeed A (finiteSpan B.val) (isUnit_iff_ne_zero.2 B.property))) := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp hF).matrix_transpose.matrix_mul
      (continuous_subtype_val.comp continuous_subtype_val)
  exact h.congr (fun B => (frameSectionCoordinate_on A B.val B.property).symm)

private def frameChartHomeomorph {n M : ℕ} (A : FiniteFrames n M) :
    (frameChart A × Orthogonal n) ≃ₜ {B : Frames n // span n B ∈ frameChart A} where
  toFun p := ⟨act (frameSection A p.1.val) p.2,
    (span_act _ _).trans (span_frameSection A p.1.val p.1.property) |>.symm ▸ p.1.property⟩
  invFun B := (⟨span n B.val, B.property⟩, frameSectionCoordinate A B.val)
  left_inv p := by
    have hp : span n (act (frameSection A p.1.val) p.2) = p.1.val :=
      (span_act _ _).trans (span_frameSection A p.1.val p.1.property)
    apply Prod.ext (Subtype.ext hp)
    change frameSectionCoordinate A (act (frameSection A p.1.val) p.2) = p.2
    let B := act (frameSection A p.1.val) p.2
    have hB : span n B ∈ frameChart A := hp ▸ p.1.property
    refine (existsUnique_frameAction _ B (span_frameSection A (span n B) hB)).unique
      (act_frameSectionCoordinate A B hB) ?_
    rw [hp]
  right_inv B := Subtype.ext (act_frameSectionCoordinate A B.val B.property)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_frameAction n).comp
      (((continuousOn_iff_continuous_domRestrict.1 (continuousOn_frameSection A)).comp
        continuous_fst).prodMk continuous_snd)
  continuous_invFun := by
    apply Continuous.prodMk
    · exact ((continuous_span n).comp continuous_subtype_val).subtype_mk _
    · exact continuousOn_iff_continuous_domRestrict.1 (continuousOn_frameSectionCoordinate A)

theorem frameChart_trivialization {n M : ℕ} (A : FiniteFrames n M) :
    ∃ e : (frameChart A × Orthogonal n) ≃ₜ {B : Frames n // span n B ∈ frameChart A},
      (∀ p, span n (e p).val = p.1.val) ∧
      ∀ u g, (e (u, g)).val = act (e (u, 1)).val g :=
  ⟨frameChartHomeomorph A,
    fun p => (span_act _ _).trans (span_frameSection A p.1.val p.1.property),
    fun u g => by change act (frameSection A u.val) g = act (act _ 1) g; rw [act_one]⟩

/-- A countable cover by nonzero loci admits a subordinate partition of unity.
Repeat the functions with growing scale to obtain bumps that are eventually one locally. -/
private theorem partitionOfUnity_nonzeroLoci {X : Type} [TopologicalSpace X]
    (d : ℕ → C(X, ℝ)) (hd : ∀ x, ∃ i, d i x ≠ 0) :
    ∃ ρ : PartitionOfUnity ℕ X,
      ρ.IsSubordinate (fun i => {x | d (Nat.unpair i).1 x ≠ 0}) := by
  classical
  let z (i : ℕ) (x : X) := ((Nat.unpair i).2 + 1 : ℕ) * |d (Nat.unpair i).1 x|
  have hz (i) : Continuous (z i) := continuous_const.mul (d _).continuous.abs
  let b (i : ℕ) (x : X) := max 0 (min 1 (z i x - 1))
  have hb (i) : Continuous (b i) :=
    continuous_const.max (continuous_const.min ((hz i).sub continuous_const))
  have hb0 (i x) : 0 ≤ b i x := le_max_left _ _
  have hb1 (i x) : b i x ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have local_one (x : X) : ∃ i, 2 < z i x := by
    obtain ⟨j, hj⟩ := hd x
    have hp : 0 < |d j x| := abs_pos.2 hj
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / |d j x|)
    refine ⟨Nat.pair j k, ?_⟩
    have hmul := (div_lt_iff₀ hp).1 hk
    simpa [z, Nat.unpair_pair, Nat.cast_add] using
      lt_of_lt_of_le hmul (mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ k + 1 by linarith) hp.le)
  have one_of_lt {i x} (hx : 2 < z i x) : b i x = 1 := by
    have hmin : 1 ≤ z i x - 1 := by linarith
    simp [b, min_eq_left hmin]
  let w (i : ℕ) : C(X, ℝ) :=
    ⟨fun x => b i x * ∏ j ∈ Finset.range i, (1 - b j x),
      (hb i).mul (continuous_finsetProd _ fun j _ => continuous_const.sub (hb j))⟩
  have w_zero {i j x} (hij : i < j) (h : 2 < z i x) : w j x = 0 := by
    have hz' : ∏ k ∈ Finset.range j, (1 - b k x) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.2 hij) (by rw [one_of_lt h, sub_self])
    change b j x * _ = 0
    rw [hz', mul_zero]
  have hloc : LocallyFinite (fun i => Function.support (w i)) := by
    intro x
    obtain ⟨i, hi⟩ := local_one x
    let V := {y | 2 < z i y}
    have hV : IsOpen V := isOpen_lt continuous_const (hz i)
    refine ⟨V, hV.mem_nhds hi, (Set.finite_le_nat i).subset ?_⟩
    intro j hj
    obtain ⟨y, hy, hyV⟩ := hj
    exact le_of_not_gt (fun hij => hy (w_zero hij hyV))
  have htel (x : X) (k : ℕ) :
      ∑ j ∈ Finset.range k, w j x = 1 - ∏ j ∈ Finset.range k, (1 - b j x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.prod_range_succ, ih]
      change _ + b k x * _ = _
      ring
  have hsum (x : X) : ∑ᶠ i, w i x = 1 := by
    obtain ⟨i, hi⟩ := local_one x
    have hsub : Function.support (fun j => w j x) ⊆ Finset.range (i + 1) := by
      intro j hj
      exact Finset.mem_range.2 (by
        by_contra! h
        exact hj (w_zero (by omega) hi))
    rw [finsum_eq_sum_of_support_subset _ hsub, htel,
      Finset.prod_range_succ, one_of_lt hi, sub_self, mul_zero, sub_zero]
  have hn : 0 ≤ w := by
    intro i x
    exact mul_nonneg (hb0 _ _) (Finset.prod_nonneg fun j _ => sub_nonneg.2 (hb1 _ _))
  let ρ : PartitionOfUnity ℕ X :=
    ⟨w, hloc, hn, fun x _ => hsum x, fun x => (hsum x).le⟩
  refine ⟨ρ, ?_⟩
  intro i
  have hsub : Function.support (w i) ⊆ {x | 1 ≤ z i x} := by
    intro x hx
    change 1 ≤ z i x
    by_contra! h
    have he : b i x = 0 := by
      unfold b
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    exact hx (by change b i x * _ = 0; rw [he, zero_mul])
  refine (closure_minimal hsub (isClosed_le continuous_const (hz i))).trans ?_
  intro x hx
  change d (Nat.unpair i).1 x ≠ 0
  intro h
  change 1 ≤ z i x at hx
  have hcontra : (1 : ℝ) ≤ 0 := by simpa [z, h] using hx
  linarith

private theorem sigmaCompact_BO (n : ℕ) : SigmaCompactSpace (BO n) := by
  apply SigmaCompactSpace_iff_exists_compact_covering.2
  refine ⟨fun N => range (ofStage (coordinateInclusion n) N), fun N => ?_, ?_⟩
  · let := compactProjectors (ι := Fin N) n
    exact isCompact_range (continuousOfStage N)
  · apply eq_univ_of_forall
    intro P
    induction P using Quot.inductionOn with
    | _ q => exact mem_iUnion.2 ⟨q.1, q.2, rfl⟩

private theorem mem_frameChart_finiteSpan {n N : ℕ} (A : FiniteFrames n N) :
    ofStage (coordinateInclusion n) N (finiteSpan A) ∈ frameChart A := by
  have hs : seedAt A N = A.val := by ext i j; simp [seedAt]
  have hP : projectedSeed A (finiteSpan A) = A.val := by
    change (A.val * A.valᵀ) * seedAt A N = _
    rw [hs, Matrix.mul_assoc, A.property, Matrix.mul_one]
  change ((projectedSeed A (finiteSpan A))ᵀ * projectedSeed A (finiteSpan A)).det ≠ 0
  rw [hP, A.property, Matrix.det_one]
  exact one_ne_zero

theorem corePrincipalFrameBundle : corePrincipalFrameBundleType := by
  intro n
  refine ⟨isQuotientMap_span n, continuous_frameAction n, act_one, act_mul, span_act, ?_⟩
  let := sigmaCompact_BO n
  let ι := Σ N, FiniteFrames n N
  let : Nonempty ι := ⟨⟨n, standardFrame n⟩⟩
  let U (i : ι) := frameChart i.2
  have hU : (univ : Set (BO n)) ⊆ ⋃ i, U i := by
    intro P _
    induction P using Quot.inductionOn with
    | _ p =>
      rcases p with ⟨N, P⟩
      obtain ⟨A, rfl⟩ := finiteSpan_surjective n N P
      exact mem_iUnion.2 ⟨⟨N, A⟩, mem_frameChart_finiteSpan A⟩
  obtain ⟨a, ha⟩ := isLindelof_univ.indexed_countable_subcover U
    (fun i => isOpen_frameChart i.2) hU
  let d (i : ℕ) : C(BO n, ℝ) := ⟨fun P => (projectedGram (a i).2 P).det,
    (continuous_projectedGram _).matrix_det⟩
  have hd (P : BO n) : ∃ i, d i P ≠ 0 := mem_iUnion.1 (ha (mem_univ P))
  obtain ⟨ρ, hρ⟩ := partitionOfUnity_nonzeroLoci d hd
  refine ⟨ℕ, fun i => U (a (Nat.unpair i).1), ρ, hρ, ?_, ?_⟩
  · exact fun i => isOpen_frameChart (a (Nat.unpair i).1).2
  · exact fun i => frameChart_trivialization (a (Nat.unpair i).1).2

private theorem isQuotientMap_of_localSections {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : Continuous f)
    (hs : ∀ y : Y, ∃ (U : Set Y) (_ : IsOpen U) (_ : y ∈ U) (s : C(U, X)),
      ∀ u, f (s u) = u.val) : IsQuotientMap f := by
  refine ⟨isCoinducing_iff.2 (fun V => ⟨?_, fun h => h.preimage hf⟩), ?_⟩
  · intro h
    apply isOpen_iff_mem_nhds.2
    intro y hy
    obtain ⟨U, hU, hyU, s, hs⟩ := hs y
    have he : s ⁻¹' (f ⁻¹' V) = Subtype.val ⁻¹' V := by
      ext u
      simp [hs u]
    have hpre : IsOpen (Subtype.val ⁻¹' V : Set U) := he ▸ h.preimage s.continuous
    have him : Subtype.val '' (Subtype.val ⁻¹' V : Set U) = U ∩ V := by
      rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_comm]
    have hopen : IsOpen (U ∩ V) := him ▸ hU.isOpenMap_subtype_val _ hpre
    exact Filter.mem_of_superset (hopen.mem_nhds ⟨hyU, hy⟩) inter_subset_right
  · intro y
    obtain ⟨U, _, hy, s, h⟩ := hs y
    exact ⟨s ⟨y, hy⟩, h ⟨y, hy⟩⟩

private def homeomorphOfQuotient {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsQuotientMap f) (r : X → X → Prop)
    (hr : ∀ x y, r x y ↔ f x = f y) : Quot r ≃ₜ Y := by
  let g : Quot r → Y := Quot.lift f (fun x y h => (hr x y).1 h)
  have hgs : Surjective g := by
    intro y
    obtain ⟨x, hx⟩ := hf.surjective y
    exact ⟨Quot.mk _ x, hx⟩
  have hgi : Injective g := by
    rintro ⟨x⟩ ⟨y⟩ h
    exact Quot.sound ((hr x y).2 h)
  let e := Equiv.ofBijective g ⟨hgi, hgs⟩
  refine ⟨e, isQuotientMap_quot_mk.continuous_iff.2 hf.continuous, ?_⟩
  refine hf.continuous_iff.2 (continuous_quot_mk.congr ?_)
  intro x
  exact (e.symm_apply_apply (Quot.mk _ x)).symm

private def finiteEval {n N : ℕ} (A : FiniteFrames n N) (v : Fin n → ℝ) :
    Tautological n (Fin N) :=
  ⟨(finiteSpan A, A.val *ᵥ v), by
    change (A.val * A.valᵀ) *ᵥ (A.val *ᵥ v) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, A.property, Matrix.mul_one]⟩

private theorem finiteEval_step {n N : ℕ} (A : FiniteFrames n N) (v : Fin n → ℝ) :
    finiteEval (includeFrame n N A) v = includeTotal n N (finiteEval A v) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change (Matrix.fromRows A.val 0).submatrix finSumFinEquiv.symm id *
      ((Matrix.fromRows A.val 0).submatrix finSumFinEquiv.symm id)ᵀ = _
    rw [Matrix.transpose_submatrix, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
    simp [includeTotal, changeTotalRank, reindexTotal, blockTotal,
      zeroVector, changeRank, UniversalBundle.reindex, blockSum, zeroPlane,
      Matrix.reindex_apply, Matrix.transpose_fromRows, ← Matrix.fromRows_fromCols_eq_fromBlocks]
    congr 1
    ext (i | i) (j | j) <;> rfl
  · change ((Matrix.fromRows A.val 0).submatrix finSumFinEquiv.symm id) *ᵥ v =
      Sum.elim (A.val *ᵥ v) (0 : Fin 1 → ℝ) ∘ finSumFinEquiv.symm
    change ((Matrix.fromRows A.val 0).submatrix finSumFinEquiv.symm (Equiv.refl (Fin n))) *ᵥ v = _
    rw [Matrix.submatrix_mulVec_equiv, Matrix.fromRows_mulVec, Matrix.zero_mulVec]
    rfl

private theorem continuous_finiteEval {n N : ℕ} :
    Continuous (fun p : FiniteFrames n N × (Fin n → ℝ) => finiteEval p.1 p.2) :=
  (((continuous_finiteSpan.comp continuous_fst).prodMk
    ((continuous_subtype_val.comp continuous_fst).matrix_mulVec continuous_snd))).subtype_mk _

private theorem isQuotientMap_finiteEval (n N : ℕ) :
    IsQuotientMap (fun p : FiniteFrames n N × (Fin n → ℝ) => finiteEval p.1 p.2) := by
  apply isQuotientMap_of_localSections continuous_finiteEval
  intro p
  obtain ⟨A, hA⟩ := finiteSpan_surjective n N p.val.1
  let U := (fun q : Tautological n (Fin N) => ofStage (coordinateInclusion n) N q.val.1) ⁻¹'
    frameChart A
  have hU : IsOpen U := (isOpen_frameChart A).preimage
    ((continuousOfStage N).comp (continuous_fst.comp continuous_subtype_val))
  have hp : p ∈ U := by
    change ofStage (coordinateInclusion n) N p.val.1 ∈ frameChart A
    rw [← hA]
    exact mem_frameChart_finiteSpan A
  let F (q : U) : FiniteFrames n N := normalizeFrame (projectedSeed A q.val.val.1)
    (isUnit_iff_ne_zero.2 q.property)
  have hF : Continuous F := continuous_normalizeFrame
    ((continuous_projectedSeed A).comp
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)))
    (fun q : U => isUnit_iff_ne_zero.2 q.property)
  let v (q : U) := (F q).valᵀ *ᵥ q.val.val.2
  have hv : Continuous v := (continuous_subtype_val.comp hF).matrix_transpose.matrix_mulVec
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
  refine ⟨U, hU, hp, ⟨fun q => (F q, v q), hF.prodMk hv⟩, ?_⟩
  intro q
  have hspan : finiteSpan (F q) = q.val.val.1 := span_normalize_projectedSeed A q.val.val.1
    (isUnit_iff_ne_zero.2 q.property)
  apply Subtype.ext
  apply Prod.ext
  · exact hspan
  · change (F q).val *ᵥ ((F q).valᵀ *ᵥ q.val.val.2) = _
    rw [Matrix.mulVec_mulVec]
    exact (congrArg (fun P : Grassmannian n N => P.val *ᵥ q.val.val.2) hspan).trans q.val.property

private def evalFrame {n : ℕ} (p : Frames n × (Fin n → ℝ)) : UniversalTotal n :=
  colimitDesc (fun N A => ofStage (includeTotal n) N (finiteEval A p.2))
    (by intro N A; rw [finiteEval_step]; exact (Quot.sound (Next.step _ _)).symm) p.1

private theorem isQuotientMap_evalFrame (n : ℕ) :
    IsQuotientMap (@evalFrame n) := by
  have hc : Continuous (@evalFrame n) := continuous_from_limit_prod _ (fun N =>
    (continuousOfStage N).comp continuous_finiteEval)
  refine ⟨isCoinducing_iff.2 (fun V => ⟨?_, fun h => h.preimage hc⟩), ?_⟩
  · intro h
    rw [← isQuotientMap_quot_mk.isOpen_preimage, isOpen_sigma_iff]
    intro N
    change IsOpen (ofStage (includeTotal n) N ⁻¹' V)
    apply (isQuotientMap_finiteEval n N).isOpen_preimage.1
    exact h.preimage ((continuousOfStage N).prodMap continuous_id)
  · intro p
    induction p using Quot.inductionOn with
    | _ q =>
      obtain ⟨⟨A, v⟩, h⟩ := (isQuotientMap_finiteEval n q.1).surjective q.2
      exact ⟨(ofStage (includeFrame n) q.1 A, v),
        congrArg (ofStage (includeTotal n) q.1) h⟩

private theorem evalFrame_action {n : ℕ} (A : Frames n) (g : Orthogonal n) (v : Fin n → ℝ) :
    evalFrame (act A g, v) = evalFrame (A, g.val *ᵥ v) := by
  induction A using Quot.inductionOn with
  | _ p =>
    rcases p with ⟨N, A⟩
    change ofStage (includeTotal n) N (finiteEval (finiteAction A g) v) =
      ofStage (includeTotal n) N (finiteEval A (g.val *ᵥ v))
    congr 1
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change (A.val * g.val) * (A.val * g.val)ᵀ = A.val * A.valᵀ
      rw [Matrix.transpose_mul, Matrix.mul_assoc A.val, ← Matrix.mul_assoc g.val,
        (Matrix.mem_orthogonalGroup_iff _ _).1 g.property, Matrix.one_mul]
    · exact (Matrix.mulVec_mulVec v A.val g.val).symm

private theorem evalFrame_injective_fiber {n : ℕ} (A : Frames n) :
    Injective (fun v => evalFrame (A, v)) := by
  induction A using Quot.inductionOn with
  | _ p =>
    rcases p with ⟨N, A⟩
    intro v w h
    have he i := congrFun (congrArg (universalVector n) h) (i : Fin N).val
    have hm : A.val *ᵥ v = A.val *ᵥ w := by
      ext i
      have hi := he i
      change (if h : i.val < N then (A.val *ᵥ v) ⟨i.val, h⟩ else 0) =
        (if h : i.val < N then (A.val *ᵥ w) ⟨i.val, h⟩ else 0) at hi
      simpa [i.is_lt] using hi
    have := congrArg (A.valᵀ *ᵥ ·) hm
    simpa only [Matrix.mulVec_mulVec, A.property, Matrix.one_mulVec] using this

private theorem projection_evalFrame {n : ℕ} (p : Frames n × (Fin n → ℝ)) :
    universalProjection n (evalFrame p) = span n p.1 := by
  rcases p with ⟨A, v⟩
  induction A using Quot.inductionOn
  rfl

private theorem evalFrame_eq_iff {n : ℕ} (p q : Frames n × (Fin n → ℝ)) :
    evalFrame p = evalFrame q ↔
      ∃ g : Orthogonal n, p.1 = act q.1 g ∧ q.2 = g.val *ᵥ p.2 := by
  rcases p with ⟨A, v⟩
  rcases q with ⟨B, w⟩
  constructor
  · intro h
    have hs := congrArg (universalProjection n) h
    rw [projection_evalFrame, projection_evalFrame] at hs
    obtain ⟨g, hg, _⟩ := existsUnique_frameAction B A hs.symm
    have he : evalFrame (B, g.val *ᵥ v) = evalFrame (B, w) := by
      rw [← evalFrame_action, hg]
      exact h
    exact ⟨g, hg.symm, (evalFrame_injective_fiber B he).symm⟩
  · rintro ⟨g, hg, hw⟩
    change A = act B g at hg
    change w = g.val *ᵥ v at hw
    subst A w
    exact evalFrame_action _ _ _

theorem coreAssociatedTautological : coreAssociatedTautologicalType := by
  intro n
  refine ⟨homeomorphOfQuotient (isQuotientMap_evalFrame n) _ (fun p q => (evalFrame_eq_iff p q).symm), ?_⟩
  intro N A v
  change ofStage (includeTotal n) N (finiteEval A v) = _
  rfl

private theorem columnFrame_step {n N : ℕ} (A : FiniteFrames n N) (i : Fin n) :
    columnFrame (includeFrame n N A) i = includeFrame 1 N (columnFrame A i) := by
  apply Subtype.ext
  ext j k
  change (includeFrame n N A).val j i = _
  simp [includeFrame_apply, columnFrame]

private def flagLines {n : ℕ} : Frames n → (Fin n → BO 1) :=
  colimitDesc (fun _ A => orderedLines A) (by
    intro N A
    funext i
    unfold orderedLines
    rw [columnFrame_step]
    change span 1 (ofStage (includeFrame 1) (N + 1) (includeFrame 1 N (columnFrame A i))) =
      span 1 (ofStage (includeFrame 1) N (columnFrame A i))
    exact congrArg (span 1) (Quot.sound (Next.step _ _)).symm)

private def frameFlag {n : ℕ} (A : Frames n) : OrderedFlags n :=
  ⟨flagLines A, by
    induction A using Quot.inductionOn with
    | _ p => exact ⟨p.1, p.2, rfl⟩⟩

private theorem continuous_frameFlag (n : ℕ) : Continuous (@frameFlag n) := by
  apply Continuous.subtype_mk
  apply (continuousLimit_iff _).2
  intro N
  apply continuous_pi
  intro i
  change Continuous (fun A : FiniteFrames n N =>
    ofStage (coordinateInclusion 1) N (finiteSpan (columnFrame A i)))
  exact (continuousOfStage N).comp (continuous_finiteSpan.comp
    ((continuous_subtype_val.matrix_submatrix id (fun _ : Fin 1 => i)).subtype_mk _))

private theorem frameFlag_surjective (n : ℕ) : Surjective (@frameFlag n) := by
  rintro ⟨L, N, A, h⟩
  exact ⟨ofStage (includeFrame n) N A, Subtype.ext h⟩

private theorem finiteSpan_eq_of_orderedLines {n N : ℕ} (A B : FiniteFrames n N)
    (h : orderedLines A = orderedLines B) :
    ∀ i, finiteSpan (columnFrame A i) = finiteSpan (columnFrame B i) := by
  intro i
  apply ofStage_injective (coordinateInclusion 1)
    (fun j => (closedEmbeddingCoordinateInclusion 1 j).injective) N
  exact congrFun h i

private theorem columnAction_sign {n N : ℕ} (A : FiniteFrames n N) (g : Orthogonal n)
    (hg : IsSignChange g) (i : Fin n) :
    finiteSpan (columnFrame (finiteAction A g) i) = finiteSpan (columnFrame A i) := by
  have h : g.valᵀ * g.val = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 g.property
  have hnorm : g.val i i * g.val i i = 1 := by
    have he := congrFun (congrFun h i) i
    change ∑ j, g.val j i * g.val j i = (1 : Matrix (Fin n) (Fin n) ℝ) i i at he
    rw [Finset.sum_eq_single i, Matrix.one_apply_eq] at he
    · exact he
    · intro j _ hji
      rw [hg j i hji, zero_mul]
    · simp
  have hcol (j : Fin N) : (A.val * g.val) j i = A.val j i * g.val i i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro k _ hk
      rw [hg k i hk, mul_zero]
    · simp
  apply Subtype.ext
  ext j k
  change (((A.val * g.val).submatrix id (fun _ : Fin 1 => i)) *
    ((A.val * g.val).submatrix id (fun _ : Fin 1 => i))ᵀ) j k =
    ((A.val.submatrix id (fun _ : Fin 1 => i)) * (A.val.submatrix id (fun _ : Fin 1 => i))ᵀ) j k
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, Matrix.submatrix_apply,
    id_eq, hcol]
  linear_combination A.val j i * A.val k i * hnorm

private theorem frameFlag_act_sign {n : ℕ} (A : Frames n) (g : Orthogonal n)
    (h : IsSignChange g) : frameFlag (act A g) = frameFlag A := by
  induction A using Quot.inductionOn with
  | _ p =>
    rcases p with ⟨N, A⟩
    apply Subtype.ext
    funext i
    exact congrArg (ofStage (coordinateInclusion 1) N) (columnAction_sign A g h i)

private theorem finiteFrameSignTransport {n N : ℕ} (A B : FiniteFrames n N)
    (h : orderedLines A = orderedLines B) :
    ∃ g : Orthogonal n, IsSignChange g ∧ finiteAction A g = B := by
  have hcol := finiteSpan_eq_of_orderedLines A B h
  have hspan : finiteSpan A = finiteSpan B := by
    apply Subtype.ext
    ext j k
    change (A.val * A.valᵀ) j k = (B.val * B.valᵀ) j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    apply Finset.sum_congr rfl
    intro i _
    have hi := congrFun (congrFun (congrArg Subtype.val (hcol i)) j) k
    simpa [finiteSpan, columnFrame, Matrix.mul_apply, Fin.sum_univ_one] using hi
  let g := finiteFrameTransport A B hspan
  refine ⟨g, ?_, finiteAction_transport A B hspan⟩
  intro i j hij
  let d := finiteFrameTransport (columnFrame A j) (columnFrame B j) (hcol j)
  have hd := finiteAction_transport (columnFrame A j) (columnFrame B j) (hcol j)
  have hb (k : Fin N) : B.val k j = A.val k j * d.val 0 0 := by
    have hh := congrFun (congrFun (congrArg Subtype.val hd) k) 0
    change ((A.val.submatrix id (fun _ : Fin 1 => j)) * d.val) k 0 =
      (B.val.submatrix id (fun _ : Fin 1 => j)) k 0 at hh
    simpa [Matrix.mul_apply, Fin.sum_univ_one] using hh.symm
  change (A.valᵀ * B.val) i j = 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hb, ← mul_assoc, ← Finset.sum_mul]
  have hf := congrFun (congrFun A.property i) j
  change ∑ k, A.val k i * A.val k j = (1 : Matrix (Fin n) (Fin n) ℝ) i j at hf
  rw [hf, Matrix.one_apply_ne hij, zero_mul]

theorem frameFlag_eq_iff {n : ℕ} (A B : Frames n) :
    frameFlag A = frameFlag B ↔ ∃ g : Orthogonal n, IsSignChange g ∧ act A g = B := by
  constructor
  · induction A using Quot.inductionOn with
    | _ p =>
      induction B using Quot.inductionOn with
      | _ q =>
        let N := max p.1 q.1
        let A := advance (includeFrame n) (le_max_left p.1 q.1) p.2
        let B := advance (includeFrame n) (le_max_right p.1 q.1) q.2
        have hA : ofStage (includeFrame n) N A = (Quot.mk _ p : Frames n) :=
          ofStage_advance _ _ _
        have hB : ofStage (includeFrame n) N B = (Quot.mk _ q : Frames n) :=
          ofStage_advance _ _ _
        rw [← hA, ← hB]
        intro h
        obtain ⟨g, hg, he⟩ := finiteFrameSignTransport A B (congrArg Subtype.val h)
        exact ⟨g, hg, congrArg (ofStage (includeFrame n) N) he⟩
  · rintro ⟨g, hg, rfl⟩
    exact (frameFlag_act_sign A g hg).symm

private theorem finite_box_neighborhood {X : Type} [TopologicalSpace X] {k : ℕ}
    (K : Fin k → Set X) (hK : ∀ i, IsCompact (K i))
    (V : Set (Fin k → X)) (hV : IsOpen V) (hKV : Set.pi univ K ⊆ V) :
    ∃ U : Fin k → Set X, (∀ i, IsOpen (U i)) ∧ (∀ i, K i ⊆ U i) ∧ Set.pi univ U ⊆ V := by
  induction k with
  | zero =>
    exact ⟨K, fun i => Fin.elim0 i, fun _ => Subset.rfl, hKV⟩
  | succ k ih =>
    let G : X × (Fin k → X) → (Fin (k + 1) → X) := fun p => Fin.cons p.1 p.2
    have hG : Continuous G := continuous_pi (fun i => Fin.cases continuous_fst
      (fun j => (continuous_apply j).comp continuous_snd) i)
    have hp : K 0 ×ˢ Set.pi univ (fun i => K i.succ) ⊆ G ⁻¹' V := by
      intro y hy
      apply hKV
      intro i _
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hy.1
      · exact hy.2 j (mem_univ j)
    have hc : IsCompact (Set.pi univ (fun i : Fin k => K i.succ)) :=
      by
        rw [show Set.pi univ (fun i : Fin k => K i.succ) =
          {x | ∀ i : Fin k, x i ∈ K i.succ} from Set.ext (fun _ => by simp)]
        exact isCompact_pi_infinite (fun i : Fin k => hK i.succ)
    obtain ⟨U₀, W, hU₀, hW, hK₀, hKW, hprod⟩ :=
      generalized_tube_lemma (hK 0) hc (hV.preimage hG) hp
    obtain ⟨U, hU, hKU, hUW⟩ := ih _ (fun i => hK i.succ) W hW hKW
    refine ⟨Fin.cons U₀ U, (fun i => Fin.cases hU₀ hU i), (fun i => Fin.cases hK₀ hKU i), ?_⟩
    intro y hy
    have hp' : (y 0, Fin.tail y) ∈ U₀ ×ˢ W := by
      refine ⟨hy 0 (mem_univ 0), hUW ?_⟩
      exact fun i _ => hy i.succ (mem_univ _)
    simpa [G] using hprod hp'

/-- The finite product of sequential limits of compact Hausdorff stages
carries the final topology for the synchronized finite stages. -/
private theorem isOpen_pi_limit {Y : ℕ → Type} [∀ i, TopologicalSpace (Y i)]
    [∀ i, CompactSpace (Y i)] [∀ i, T2Space (Y i)] {f : (i : ℕ) → Y i → Y (i + 1)}
    (hf : ∀ i, IsClosedEmbedding (f i)) {k : ℕ} {V : Set (Fin k → CWLimit f)}
    (hv : ∀ N, IsOpen ((fun x : Fin k → Y N => ofStage f N ∘ x) ⁻¹' V)) :
    IsOpen V := by
  classical
  apply isOpen_iff_mem_nhds.2
  intro x hx
  obtain ⟨M, hM⟩ := finite_subset_stage f (Set.finite_range x)
  let K (N : ℕ) := range (ofStage f N)
  have hK : Monotone K := fun _ _ h => range_ofStage_mono f h
  let Box (l : ℕ) :=
    {C : Fin k → Set (CWLimit f) // (∀ i, IsCompact (C i) ∧ C i ⊆ K (M + l)) ∧
      Set.pi univ C ⊆ V}
  let base : Box 0 := ⟨fun i => {x i}, fun i => ⟨isCompact_singleton,
    singleton_subset_iff.2 (hM (mem_range_self i))⟩, by
      intro y hy
      have h : y = x := funext (fun i => hy i (mem_univ i))
      simpa [h] using hx⟩
  have step (l : ℕ) (C : Box l) :
      ∃ D : Box (l + 1), ∀ i, ∃ O : Set (Y (M + (l + 1))), IsOpen O ∧
        C.val i ⊆ ofStage f (M + (l + 1)) '' O ∧
        ofStage f (M + (l + 1)) '' O ⊆ D.val i := by
    let j := M + (l + 1)
    let a := ofStage f j
    let L (i : Fin k) := a ⁻¹' C.val i
    have hL (i) : IsCompact (L i) :=
      (isClosedEmbedding_ofStage f hf j).isInducing.isCompact_preimage
        (isClosedEmbedding_ofStage f hf j).isClosed_range (C.property.1 i).1
    have hLV : Set.pi univ L ⊆ (fun y : Fin k → Y j => a ∘ y) ⁻¹' V := by
      intro y hy
      exact C.property.2 (fun i hi => hy i hi)
    obtain ⟨W, hW, hLW, hWV⟩ := finite_box_neighborhood L hL _ (hv j) hLV
    choose O hO hLO hOW using fun i =>
      (hL i).exists_isOpen_closure_subset ((hW i).mem_nhdsSet.2 (hLW i))
    refine ⟨⟨fun i => a '' closure (O i), ?_, ?_⟩, ?_⟩
    · intro i
      exact ⟨isClosed_closure.isCompact.image (continuousOfStage j), image_subset_range _ _⟩
    · intro y hy
      choose b hb hyb using fun i => hy i (mem_univ i)
      have he : a ∘ b = y := funext hyb
      rw [← he]
      exact hWV fun i _ => hOW i (hb i)
    · intro i
      refine ⟨O i, hO i, ?_, image_mono subset_closure⟩
      intro p hp
      obtain ⟨y, rfl⟩ := hK (show M + l ≤ j by omega) ((C.property.1 i).2 hp)
      exact ⟨y, hLO i hp, rfl⟩
  let C (l : ℕ) : Box l := Nat.rec base (fun l C => (step l C).choose) l
  have hstep (l i) := (step l (C l)).choose_spec i
  choose O hO hCO hOC using hstep
  have monoC (i : Fin k) : Monotone (fun l => (C l).val i) :=
    monotone_nat_of_le_succ (fun l => (hCO l i).trans (hOC l i))
  let W (i : Fin k) := ⋃ l, (C l).val i
  have hW (i : Fin k) : IsOpen (W i) := by
    rw [← isQuotientMap_quot_mk.isOpen_preimage, isOpen_sigma_iff]
    intro j
    change IsOpen (ofStage f j ⁻¹' W i)
    have he : ofStage f j ⁻¹' W i = ⋃ l : {l : ℕ // j ≤ M + (l + 1)},
        (advance f l.property) ⁻¹' O l.val i := by
      ext a
      constructor
      · intro ha
        obtain ⟨l, hl⟩ := mem_iUnion.1 ha
        let L := max l j
        have hj : j ≤ M + (L + 1) := by dsimp [L]; omega
        obtain ⟨b, hb, he⟩ := hCO L i (monoC i (le_max_left l j) hl)
        have hab : b = advance f hj a :=
          (isClosedEmbedding_ofStage f hf _).injective (he.trans (ofStage_advance f hj a).symm)
        refine mem_iUnion.2 ⟨⟨L, hj⟩, ?_⟩
        change advance f hj a ∈ O L i
        exact hab ▸ hb
      · intro ha
        obtain ⟨l, hl⟩ := mem_iUnion.1 ha
        apply mem_iUnion.2
        refine ⟨l.val + 1, hOC l.val i ?_⟩
        exact ⟨advance f l.property a, hl, ofStage_advance f l.property a⟩
    rw [he]
    apply isOpen_iUnion
    intro l
    exact (hO l.val i).preimage (isClosedEmbedding_advance f hf l.property).continuous
  have hmem : x ∈ Set.pi univ W := by
    intro i _
    refine mem_iUnion.2 ⟨0, ?_⟩
    change x i ∈ ({x i} : Set (CWLimit f))
    exact mem_singleton _
  have hWV : Set.pi univ W ⊆ V := by
    intro y hy
    choose l hl using fun i => mem_iUnion.1 (hy i (mem_univ i))
    let L := Finset.univ.sup l
    exact (C L).property.2 fun i _ => monoC i (Finset.le_sup (Finset.mem_univ i)) (hl i)
  exact Filter.mem_of_superset ((isOpen_set_pi finite_univ (fun i _ => hW i)).mem_nhds hmem) hWV

private theorem columnFrame_advance {n M N : ℕ} (h : M ≤ N) (A : FiniteFrames n M) (i : Fin n) :
    columnFrame (advance (includeFrame n) h A) i =
      advance (includeFrame 1) h (columnFrame A i) := by
  apply Subtype.ext
  ext j k
  change (advance (includeFrame n) h A).val j i = _
  rw [advanceFrame_apply, advanceFrame_apply]
  rfl

private theorem finiteSpan_advance_column {n M N : ℕ} (h : M ≤ N)
    (A : FiniteFrames n M) (i : Fin n) :
    ofStage (coordinateInclusion 1) N (finiteSpan (columnFrame (advance (includeFrame n) h A) i)) =
      ofStage (coordinateInclusion 1) M (finiteSpan (columnFrame A i)) := by
  rw [columnFrame_advance]
  exact congrArg (span 1) (ofStage_advance (includeFrame 1) h (columnFrame A i))

private theorem exists_frame_of_zero_tail {n M N : ℕ} (h : M ≤ N) (A : FiniteFrames n N)
    (hz : ∀ i : Fin N, M ≤ i.val → ∀ j : Fin n, A.val i j = 0) :
    ∃ B : FiniteFrames n M, advance (includeFrame n) h B = A := by
  induction N, h using Nat.le_induction with
  | base => exact ⟨A, by rw [advance, Nat.leRecOn_self]⟩
  | succ N h ih =>
    let B : FiniteFrames n N := ⟨A.val.submatrix Fin.castSucc id, by
      ext i j
      have hh := congrFun (congrFun A.property i) j
      change ∑ k : Fin (N + 1), A.val k i * A.val k j = _ at hh
      rw [Fin.sum_univ_castSucc, hz (Fin.last N) h i, zero_mul, add_zero] at hh
      exact hh⟩
    have hB : includeFrame n N B = A := by
      apply Subtype.ext
      ext i j
      rw [includeFrame_apply]
      split
      · congr
      · rename_i hi
        exact (hz i (le_trans h (by omega)) j).symm
    obtain ⟨D, hD⟩ := ih B (fun i hi j => hz (Fin.castSucc i) hi j)
    refine ⟨D, ?_⟩
    rw [show advance (includeFrame n) (Nat.le_succ_of_le h) D =
      includeFrame n N (advance (includeFrame n) h D) from Nat.leRecOn_succ h D, hD, hB]

private theorem frame_of_lines_stage {n N : ℕ} (A : Frames n) (P : Fin n → Grassmannian 1 N)
    (h : flagLines A = ofStage (coordinateInclusion 1) N ∘ P) :
    ∃ B : FiniteFrames n N, ofStage (includeFrame n) N B = A := by
  classical
  induction A using Quot.inductionOn with
  | _ p =>
    rcases p with ⟨M, A⟩
    let L := max N M
    let C := advance (includeFrame n) (le_max_right N M) A
    have hC : ofStage (includeFrame n) L C = ofStage (includeFrame n) M A :=
      ofStage_advance _ _ _
    choose D hD using fun i => finiteSpan_surjective 1 N (P i)
    have hi (i) :
        finiteSpan (columnFrame C i) =
          finiteSpan (advance (includeFrame 1) (le_max_left N M) (D i)) := by
      apply ofStage_injective (coordinateInclusion 1)
        (fun j => (closedEmbeddingCoordinateInclusion 1 j).injective) L
      change flagLines (ofStage (includeFrame n) L C) i = _
      rw [hC]
      calc
        _ = ofStage (coordinateInclusion 1) N (P i) := congrFun h i
        _ = span 1 (ofStage (includeFrame 1) N (D i)) :=
          (congrArg (ofStage (coordinateInclusion 1) N) (hD i)).symm
        _ = _ := (congrArg (span 1) (ofStage_advance _ _ _)).symm
    have hz (j : Fin L) (hj : N ≤ j.val) (i : Fin n) : C.val j i = 0 := by
      let E := advance (includeFrame 1) (le_max_left N M) (D i)
      let g := finiteFrameTransport E (columnFrame C i) (hi i).symm
      have he := congrFun (congrFun (congrArg Subtype.val
        (finiteAction_transport E (columnFrame C i) (hi i).symm)) j) 0
      change (E.val * g.val) j 0 = C.val j i at he
      rw [Matrix.mul_apply, Fin.sum_univ_one] at he
      have hE : E.val j 0 = 0 := by simp [E, advanceFrame_apply, not_lt.2 hj]
      rw [hE, zero_mul] at he
      exact he.symm
    obtain ⟨B, hB⟩ := exists_frame_of_zero_tail (le_max_left N M) C hz
    exact ⟨B, (ofStage_advance (includeFrame n) (le_max_left N M) B).symm.trans
      (by rw [hB]; exact hC)⟩

private theorem isClosedMap_frameFlag (n : ℕ) : IsClosedMap (@frameFlag n) := by
  intro S hS
  let T := flagLines '' S
  have hT : IsClosed T := by
    let : ∀ N, CompactSpace (Grassmannian 1 N) := fun N => compactProjectors (ι := Fin N) 1
    rw [← isOpen_compl_iff]
    apply isOpen_pi_limit (fun i => closedEmbeddingCoordinateInclusion 1 i)
    intro N
    rw [preimage_compl, isOpen_compl_iff]
    let g (A : FiniteFrames n N) (i : Fin n) := finiteSpan (columnFrame A i)
    have hg : Continuous g := continuous_pi fun i => continuous_finiteSpan.comp
      ((continuous_subtype_val.matrix_submatrix id (fun _ : Fin 1 => i)).subtype_mk _)
    let := finiteFrames_compact n N
    have hclose := hg.isClosedMap _ (hS.preimage (continuousOfStage N))
    convert hclose using 1
    ext P
    constructor
    · rintro ⟨A, hA, he⟩
      obtain ⟨B, hB⟩ := frame_of_lines_stage A P he
      have hBS : B ∈ ofStage (includeFrame n) N ⁻¹' S := by
        change ofStage (includeFrame n) N B ∈ S
        rwa [hB]
      refine ⟨B, hBS, ?_⟩
      funext i
      apply ofStage_injective (coordinateInclusion 1)
        (fun j => (closedEmbeddingCoordinateInclusion 1 j).injective) N
      exact (congrArg (fun x => flagLines x i) hB).trans (congrFun he i)
    · rintro ⟨A, hA, rfl⟩
      exact ⟨ofStage (includeFrame n) N A, hA, rfl⟩
  have he : frameFlag '' S = Subtype.val ⁻¹' T := by
    ext L
    constructor
    · rintro ⟨A, hA, rfl⟩
      exact ⟨A, hA, rfl⟩
    · rintro ⟨A, hA, h⟩
      exact ⟨A, hA, Subtype.ext h⟩
  rw [he]
  exact hT.preimage continuous_subtype_val

theorem coreFrameFlagQuotient : coreFrameFlagQuotientType := by
  intro n
  let hq : IsQuotientMap (@frameFlag n) :=
    (isClosedMap_frameFlag n).isQuotientMap (continuous_frameFlag n) (frameFlag_surjective n)
  refine ⟨homeomorphOfQuotient hq _ (fun A B => (frameFlag_eq_iff A B).symm), ?_⟩
  intro N A
  rfl

/-- The flag projection records the direct sum of the ordered mutually orthogonal lines. -/
theorem exists_flagProjection (n : ℕ) :
    ∃ p : C(OrderedFlags n, BO n), ∀ A : Frames n, p (frameFlag A) = span n A := by
  let p : FrameSignQuotient n → BO n :=
    Quot.lift (span n) fun A B h => by
      obtain ⟨g, _, h⟩ := h
      rw [← h, span_act]
  have hp : Continuous p := isQuotientMap_quot_mk.continuous_iff.2 (continuous_span n)
  obtain ⟨e, he⟩ := coreFrameFlagQuotient n
  have he' (A : Frames n) : e (Quot.mk _ A) = frameFlag A := by
    induction A using Quot.inductionOn with
    | _ q => exact Subtype.ext (he q.1 q.2)
  refine ⟨⟨p ∘ e.symm, hp.comp e.symm.continuous⟩, ?_⟩
  intro A
  change p (e.symm (frameFlag A)) = span n A
  rw [← he', e.symm_apply_apply]

/-- Use one residue class of the ambient coordinates for each column. -/
private def disjointFrame {n N r : ℕ} (slot : Fin n → Fin r) (hs : Injective slot)
    (A : Fin n → FiniteFrames 1 N) : FiniteFrames n (N * r) := by
  let F : Matrix (Fin N × Fin r) (Fin n) ℝ :=
    Matrix.of fun q i => if q.2 = slot i then (A i).val q.1 0 else 0
  refine ⟨F.submatrix finProdFinEquiv.symm id, ?_⟩
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv _ _ _ finProdFinEquiv.symm,
    Matrix.submatrix_id_id]
  ext i j
  change ∑ q : Fin N × Fin r, F q i * F q j = (1 : Matrix (Fin n) (Fin n) ℝ) i j
  rw [Fintype.sum_prod_type]
  by_cases h : i = j
  · subst j
    have hA := congrFun (congrFun (A i).property 0) 0
    change ∑ a, (A i).val a 0 * (A i).val a 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 at hA
    simp only [Matrix.one_apply_eq] at hA ⊢
    rw [← hA]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single (slot i)]
    · simp [F]
    · intro z _ hz
      simp [F, hz]
    · simp
  · rw [Matrix.one_apply_ne h]
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro z _
    by_cases hz : z = slot i
    · have hzj : z ≠ slot j := fun e => h (hs (hz.symm.trans e))
      simp [F, hzj]
    · simp [F, hz]

private theorem disjointFrame_step {n N r : ℕ} (slot : Fin n → Fin r) (hs : Injective slot)
    (A : Fin n → FiniteFrames 1 N) :
    disjointFrame slot hs (fun i => includeFrame 1 N (A i)) =
      advance (includeFrame n) (Nat.mul_le_mul_right r (Nat.le_succ N)) (disjointFrame slot hs A) := by
  apply Subtype.ext
  ext j i
  rw [show (advance (includeFrame n) _ (disjointFrame slot hs A)).val j i = _ from
    advanceFrame_apply _ _ _ _]
  obtain ⟨⟨k, z⟩, rfl⟩ := finProdFinEquiv.surjective j
  have hr : 0 < r := z.is_lt.pos
  have hleft : (disjointFrame slot hs (fun i => includeFrame 1 N (A i))).val
      (finProdFinEquiv (k, z)) i =
      (if z = slot i then (includeFrame 1 N (A i)).val k 0 else 0) := by
    simp [disjointFrame, Equiv.symm_apply_apply]
  rw [hleft]
  rw [includeFrame_apply]
  have he : (finProdFinEquiv (k, z)).val < N * r ↔ k.val < N := by
    rw [← Nat.div_lt_iff_lt_mul hr]
    change (finProdFinEquiv.symm (finProdFinEquiv (k, z))).1.val < N ↔ _
    rw [Equiv.symm_apply_apply]
  by_cases hk : k.val < N
  · have hk' := he.2 hk
    rw [dite_eq_left hk, dite_eq_left hk']
    have hz : (⟨(finProdFinEquiv (k, z)).val, hk'⟩ : Fin (N * r)) =
        finProdFinEquiv (⟨k.val, hk⟩, z) := rfl
    rw [hz]
    change _ = (Matrix.of (fun q : Fin N × Fin r => fun i =>
      if q.2 = slot i then (A i).val q.1 0 else 0))
      (finProdFinEquiv.symm (finProdFinEquiv (⟨k.val, hk⟩, z))) i
    rw [Equiv.symm_apply_apply]
    rfl
  · rw [dite_eq_right hk, dite_eq_right (not_congr he |>.2 hk)]
    simp

private def taggedMatrix {N r : ℕ} (a : Fin r) (P : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin (N * r)) (Fin (N * r)) ℝ :=
  let e : Fin (N * r) ≃ Fin N × Fin r := finProdFinEquiv.symm
  Matrix.of fun i j => if (e i).2 = a ∧ (e j).2 = a then P (e i).1 (e j).1 else 0

private theorem disjointFrame_column_projector {n N r : ℕ}
    (slot : Fin n → Fin r) (hs : Injective slot) (A : Fin n → FiniteFrames 1 N) (i : Fin n) :
    (finiteSpan (columnFrame (disjointFrame slot hs A) i)).val =
      taggedMatrix (slot i) (finiteSpan (A i)).val := by
  ext j k
  change ((columnFrame (disjointFrame slot hs A) i).val *
    (columnFrame (disjointFrame slot hs A) i).valᵀ) j k = _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one]
  change (if (finProdFinEquiv.symm j).2 = slot i then _ else 0) *
    (if (finProdFinEquiv.symm k).2 = slot i then _ else 0) = _
  by_cases hj : j.modNat = slot i <;>
    by_cases hk : k.modNat = slot i <;>
    simp [hj, hk, taggedMatrix, finiteSpan, Matrix.mul_apply]

private def tagLine {N r : ℕ} (a : Fin r) (P : Grassmannian 1 N) :
    Grassmannian 1 (N * r) :=
  ⟨taggedMatrix a P.val, by
    obtain ⟨A, rfl⟩ := finiteSpan_surjective 1 N P
    have h : Injective (fun _ : Fin 1 => a) := fun _ _ _ => Subsingleton.elim _ _
    rw [← disjointFrame_column_projector (fun _ => a) h (fun _ => A) 0]
    exact (finiteSpan (columnFrame (disjointFrame _ h _) 0)).property⟩

private theorem continuous_tagLine {N r : ℕ} (a : Fin r) :
    Continuous (tagLine a : Grassmannian 1 N → Grassmannian 1 (N * r)) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  by_cases h : i.modNat = a ∧ j.modNat = a
  · simpa [taggedMatrix, h] using (continuous_subtype_val :
      Continuous (Subtype.val : Grassmannian 1 N → Matrix (Fin N) (Fin N) ℝ)).matrix_elem
        (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
  · simpa [taggedMatrix, h] using
      (continuous_const : Continuous (fun _ : Grassmannian 1 N => (0 : ℝ)))

private theorem tagLine_stage_step {N r : ℕ} (a : Fin r) (P : Grassmannian 1 N) :
    ofStage (coordinateInclusion 1) ((N + 1) * r) (tagLine a (coordinateInclusion 1 N P)) =
      ofStage (coordinateInclusion 1) (N * r) (tagLine a P) := by
  obtain ⟨A, rfl⟩ := finiteSpan_surjective 1 N P
  let s : Fin 1 → Fin r := fun _ => a
  have hs : Injective s := fun _ _ _ => Subsingleton.elim _ _
  have hspan : finiteSpan (includeFrame 1 N A) = coordinateInclusion 1 N (finiteSpan A) :=
    congrArg (fun P : Tautological 1 (Fin (N + 1)) => P.val.1) (finiteEval_step A 0)
  have htag {M} (B : FiniteFrames 1 M) :
      tagLine a (finiteSpan B) = finiteSpan (columnFrame (disjointFrame s hs (fun _ => B)) 0) :=
    Subtype.ext (disjointFrame_column_projector s hs (fun _ => B) 0).symm
  rw [← hspan, htag, htag, disjointFrame_step]
  exact finiteSpan_advance_column _ _ _

private def tagInfiniteLine {r : ℕ} (a : Fin r) : BO 1 → BO 1 :=
  colimitDesc (fun N P => ofStage (coordinateInclusion 1) (N * r) (tagLine a P))
    (fun _ P => tagLine_stage_step a P)

private theorem continuous_tagInfiniteLine {r : ℕ} (a : Fin r) :
    Continuous (tagInfiniteLine a) :=
  (continuousFromBO _).2 fun N => (continuousOfStage (N * r)).comp (continuous_tagLine a)

/-- Put each projective line in its own infinite coordinate block. -/
def disjointFlagMap (n : ℕ) : C((Fin n → BO 1), OrderedFlags n) := by
  classical
  let L (P : Fin n → BO 1) (i : Fin n) := tagInfiniteLine (Fin.castSucc i) (P i)
  have hL : Continuous L :=
    continuous_pi fun i => (continuous_tagInfiniteLine _).comp (continuous_apply i)
  have hLflags (P : Fin n → BO 1) : ∃ (N : ℕ) (A : FiniteFrames n N), orderedLines A = L P := by
    obtain ⟨N, hN⟩ := finite_subset_stage (coordinateInclusion 1) (Set.finite_range P)
    choose Q hQ using fun i => hN (mem_range_self i)
    choose A hA using fun i => finiteSpan_surjective 1 N (Q i)
    refine ⟨N * (n + 1), disjointFrame Fin.castSucc (Fin.castSucc_injective n) A, ?_⟩
    funext i
    change _ = tagInfiniteLine (Fin.castSucc i) (P i)
    rw [← hQ i]
    change ofStage (coordinateInclusion 1) _ _ =
      ofStage (coordinateInclusion 1) _ (tagLine (Fin.castSucc i) (Q i))
    apply congrArg (ofStage (coordinateInclusion 1) _)
    apply Subtype.ext
    rw [← hA i]
    exact disjointFrame_column_projector _ _ A i
  exact ⟨fun P => ⟨L P, hLflags P⟩, hL.subtype_mk hLflags⟩

/-- Interpolate between the standard inclusion and one residue class of coordinates. -/
private def moveVector {N r : ℕ} (slot : Fin r) (t : I)
    (v : Fin N → ℝ) (j : Fin (N * r)) : ℝ :=
  (1 - t.val) * (if h : j.val < N then v ⟨j.val, h⟩ else 0) +
    t.val * (if j.modNat = slot then v j.divNat else 0)

private theorem moveVector_injective {N r : ℕ} (slot : Fin r) (t : I) :
    Injective (moveVector (N := N) slot t) := by
  classical
  have hr : 0 < r := Nat.zero_lt_of_lt slot.is_lt
  intro v w h
  by_cases ht : t.val = 1
  · ext i
    have hi := congrFun h (finProdFinEquiv (i, slot))
    have hmod : (finProdFinEquiv (i, slot)).modNat = slot :=
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, slot))
    have hdiv : (finProdFinEquiv (i, slot)).divNat = i :=
      congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, slot))
    simpa [moveVector, ht, hmod, hdiv] using hi
  · by_contra hne
    have hsome : ∃ i : Fin N, v i ≠ w i := by
      by_contra! he
      exact hne (funext he)
    obtain ⟨j, hj⟩ := hsome
    let P (l : ℕ) : Prop := ∃ (hl : l < N), v ⟨l, hl⟩ ≠ w ⟨l, hl⟩
    have hP : ∃ l, P l := ⟨j.val, j.is_lt, hj⟩
    obtain ⟨hiN, hi⟩ := Nat.find_spec hP
    let i : Fin N := ⟨Nat.find hP, hiN⟩
    have hiL : i.val < N * r := hiN.trans_le (Nat.le_mul_of_pos_right N hr)
    let J : Fin (N * r) := ⟨i.val, hiL⟩
    have he := congrFun h J
    change (1 - t.val) * (if h : i.val < N then v ⟨i.val, h⟩ else 0) +
      t.val * (if J.modNat = slot then v J.divNat else 0) =
      (1 - t.val) * (if h : i.val < N then w ⟨i.val, h⟩ else 0) +
      t.val * (if J.modNat = slot then w J.divNat else 0) at he
    rw [dite_eq_left hiN, dite_eq_left hiN] at he
    have hle : J.divNat.val ≤ i.val := Nat.div_le_self _ _
    by_cases hz : J.modNat = slot
    · by_cases hsame : J.divNat.val = i.val
      · have hJi : J.divNat = i := Fin.ext hsame
        rw [ite_eq_left hz, ite_eq_left hz, hJi] at he
        exact hi (by linarith only [he])
      · have hlt := lt_of_le_of_ne hle hsame
        have hsmall : v J.divNat = w J.divNat := by
          by_contra hne'
          exact (Nat.not_lt_of_ge (Nat.find_min' hP ⟨J.divNat.is_lt, hne'⟩)) hlt
        rw [ite_eq_left hz, ite_eq_left hz, hsmall] at he
        have ht' : 0 < 1 - t.val := sub_pos.2 (lt_of_le_of_ne t.property.2 ht)
        exact hi (mul_left_cancel₀ ht'.ne' (add_right_cancel he))
    · rw [ite_eq_right hz, ite_eq_right hz, mul_zero, add_zero, add_zero] at he
      have ht' : 0 < 1 - t.val := sub_pos.2 (lt_of_le_of_ne t.property.2 ht)
      exact hi (mul_left_cancel₀ ht'.ne' he)

private def moveMatrix {n N r : ℕ} (slot : Fin r) (t : I)
    (F : Matrix (Fin N) (Fin n) ℝ) : Matrix (Fin (N * r)) (Fin n) ℝ :=
  Matrix.of fun j i => moveVector slot t (F.col i) j

private theorem moveMatrix_mulVec {n N r : ℕ} (slot : Fin r) (t : I)
    (F : Matrix (Fin N) (Fin n) ℝ) (v : Fin n → ℝ) :
    moveMatrix slot t F *ᵥ v = moveVector slot t (F *ᵥ v) := by
  ext j
  simp only [Matrix.mulVec, dotProduct, moveMatrix, moveVector, Matrix.of_apply, Matrix.col_apply]
  simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  congr 2 <;> split <;> simp_all

private theorem moveMatrix_mul {n m N r : ℕ} (slot : Fin r) (t : I)
    (F : Matrix (Fin N) (Fin n) ℝ) (g : Matrix (Fin n) (Fin m) ℝ) :
    moveMatrix slot t (F * g) = moveMatrix slot t F * g := by
  ext j i
  exact congrFun (moveMatrix_mulVec slot t F (g.col i)).symm j

private theorem moveMatrix_gram_unit {n N r : ℕ} (slot : Fin r) (t : I)
    (A : FiniteFrames n N) : IsUnit ((moveMatrix slot t A.val)ᵀ * moveMatrix slot t A.val).det := by
  apply gram_isUnit
  intro v w h
  rw [moveMatrix_mulVec, moveMatrix_mulVec] at h
  have he := moveVector_injective slot t h
  have hl := congrArg (A.valᵀ *ᵥ ·) he
  simpa only [Matrix.mulVec_mulVec, A.property, Matrix.one_mulVec] using hl

private def moveFrame {n N r : ℕ} (slot : Fin r) (A : FiniteFrames n N) (t : I) :
    FiniteFrames n (N * r) :=
  normalizeFrame (moveMatrix slot t A.val) (moveMatrix_gram_unit slot t A)

private theorem continuous_moveFrame {n N r : ℕ} (slot : Fin r) :
    Continuous (fun p : FiniteFrames n N × I => moveFrame slot p.1 p.2) := by
  let F (p : FiniteFrames n N × I) := moveMatrix slot p.2 p.1.val
  have hf : Continuous F := by
    apply continuous_matrix
    intro j i
    let X := FiniteFrames n N × I
    have ht : Continuous (fun p : X => p.2.val) :=
      continuous_subtype_val.comp continuous_snd
    have hA : Continuous (fun p : X => p.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have hl : Continuous (fun p : X => if h : j.val < N then p.1.val ⟨j.val, h⟩ i else 0) := by
      by_cases h : j.val < N
      · simpa only [dite_eq_left h] using hA.matrix_elem ⟨j.val, h⟩ i
      · simpa only [dite_eq_right h] using (continuous_const : Continuous (fun _ : X => (0 : ℝ)))
    have hr : Continuous (fun p : X => if j.modNat = slot then p.1.val j.divNat i else 0) := by
      by_cases h : j.modNat = slot
      · simpa only [ite_eq_left h] using hA.matrix_elem j.divNat i
      · simpa only [ite_eq_right h] using (continuous_const : Continuous (fun _ : X => (0 : ℝ)))
    exact ((continuous_const.sub ht).mul hl).add (ht.mul hr)
  exact continuous_normalizeFrame hf (fun p => moveMatrix_gram_unit slot p.2 p.1)

private def advanceRows {n M N : ℕ} (h : M ≤ N) :
    Matrix (Fin M) (Fin n) ℝ → Matrix (Fin N) (Fin n) ℝ :=
  advance (Y := fun k => Matrix (Fin k) (Fin n) ℝ) (fun _ F => appendZeroRows F) h

private theorem appendZeroRows_apply {n N : ℕ} (F : Matrix (Fin N) (Fin n) ℝ)
    (i : Fin (N + 1)) (j : Fin n) :
    (appendZeroRows F) i j = if h : i.val < N then F ⟨i.val, h⟩ j else 0 := by
  obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i
  · simp [appendZeroRows, finSumFinEquiv_apply_left, i.is_lt]
  · simp [appendZeroRows, finSumFinEquiv_apply_right, Fin.val_natAdd]

private theorem advanceRows_apply {n M N : ℕ} (h : M ≤ N) (F : Matrix (Fin M) (Fin n) ℝ)
    (i : Fin N) (j : Fin n) :
    advanceRows h F i j = if hi : i.val < M then F ⟨i.val, hi⟩ j else 0 := by
  induction N, h using Nat.le_induction with
  | base => simp [advanceRows, advance, Nat.leRecOn_self, i.is_lt]
  | succ N h ih =>
    rw [show advanceRows (Nat.le_succ_of_le h) F = appendZeroRows (advanceRows h F) from
      Nat.leRecOn_succ (C := fun k => Matrix (Fin k) (Fin n) ℝ) h F, appendZeroRows_apply]
    split
    · rename_i hi
      exact ih ⟨i.val, hi⟩
    · rw [dite_eq_right (show ¬ i.val < M by omega)]

private theorem advanceRows_gram {n M N : ℕ} (h : M ≤ N) (F : Matrix (Fin M) (Fin n) ℝ) :
    (advanceRows h F)ᵀ * advanceRows h F = Fᵀ * F := by
  induction N, h using Nat.le_induction with
  | base => simp [advanceRows, advance, Nat.leRecOn_self]
  | succ N h ih =>
    rw [show advanceRows (Nat.le_succ_of_le h) F = appendZeroRows (advanceRows h F) from
      Nat.leRecOn_succ (C := fun k => Matrix (Fin k) (Fin n) ℝ) h F, appendZeroRows_gram, ih]

private theorem normalizeFrame_advanceRows {n M N : ℕ} (h : M ≤ N) (F : Matrix (Fin M) (Fin n) ℝ)
    (hF : IsUnit (Fᵀ * F).det) :
    normalizeFrame (advanceRows h F) (by rwa [advanceRows_gram]) =
      advance (includeFrame n) h (normalizeFrame F hF) := by
  induction N, h using Nat.le_induction with
  | base =>
    have he : advanceRows (le_refl M) F = F := by simp [advanceRows, advance, Nat.leRecOn_self]
    rw [show advance (includeFrame n) le_rfl (normalizeFrame F hF) = normalizeFrame F hF
      from Nat.leRecOn_self _]
    congr
  | succ N h ih =>
    have he : advanceRows (Nat.le_succ_of_le h) F = appendZeroRows (advanceRows h F) :=
      Nat.leRecOn_succ (C := fun k => Matrix (Fin k) (Fin n) ℝ) h F
    let B := normalizeFrame (advanceRows h F) (by rwa [advanceRows_gram])
    have hn : normalizeFrame (advanceRows (Nat.le_succ_of_le h) F) (by rwa [advanceRows_gram]) =
        includeFrame n N B :=
      Eq.trans (by congr) (normalizeFrame_appendZeroRows _ _)
    rw [hn, show advance (includeFrame n) (Nat.le_succ_of_le h) (normalizeFrame F hF) =
      includeFrame n N (advance (includeFrame n) h (normalizeFrame F hF)) from
      Nat.leRecOn_succ h (normalizeFrame F hF)]
    exact congrArg (includeFrame n N) ih

private theorem moveMatrix_step {n N r : ℕ} (slot : Fin r) (t : I) (A : FiniteFrames n N) :
    moveMatrix slot t (includeFrame n N A).val =
      advanceRows (Nat.mul_le_mul_right r (Nat.le_succ N)) (moveMatrix slot t A.val) := by
  ext j i
  have hr : 0 < r := Nat.zero_lt_of_lt slot.is_lt
  have hdiv : j.divNat.val < N ↔ j.val < N * r := Nat.div_lt_iff_lt_mul hr
  have hpad :
      (if h : j.val < N + 1 then (includeFrame n N A).val ⟨j.val, h⟩ i else 0) =
        (if h : j.val < N then A.val ⟨j.val, h⟩ i else 0) := by
    by_cases h : j.val < N + 1
    · rw [dite_eq_left h, includeFrame_apply]
    · rw [dite_eq_right h, dite_eq_right (show ¬ j.val < N by omega)]
  rw [advanceRows_apply]
  change (1 - t.val) * (if h : j.val < N + 1 then (includeFrame n N A).val ⟨j.val, h⟩ i else 0) +
    t.val * (if j.modNat = slot then (includeFrame n N A).val j.divNat i else 0) = _
  rw [hpad, includeFrame_apply]
  by_cases h : j.val < N * r
  · rw [dite_eq_left h, dite_eq_left (hdiv.2 h)]
    rfl
  · rw [dite_eq_right h, dite_eq_right (not_congr hdiv |>.2 h),
      dite_eq_right (show ¬ j.val < N from fun hj =>
        h (hj.trans_le (Nat.le_mul_of_pos_right N hr)))]
    simp

private theorem moveFrame_step {n N r : ℕ} (slot : Fin r) (A : FiniteFrames n N) (t : I) :
    moveFrame slot (includeFrame n N A) t =
      advance (includeFrame n) (Nat.mul_le_mul_right r (Nat.le_succ N)) (moveFrame slot A t) := by
  unfold moveFrame
  exact Eq.trans (by congr; exact moveMatrix_step slot t A) (normalizeFrame_advanceRows _ _ _)

private def moveInfiniteFrame {n r : ℕ} (slot : Fin r) (p : Frames n × I) : Frames n :=
  colimitDesc (fun N A => ofStage (includeFrame n) (N * r) (moveFrame slot A p.2))
    (fun _ A => by rw [moveFrame_step, ofStage_advance]) p.1

private theorem continuous_moveInfiniteFrame {n r : ℕ} (slot : Fin r) :
    Continuous (@moveInfiniteFrame n r slot) :=
  continuous_from_limit_prod _ (fun N => (continuousOfStage (N * r)).comp (continuous_moveFrame slot))

private theorem normalizeFrame_of_orthonormal {n N : ℕ} (A : FiniteFrames n N)
    (h : IsUnit (A.valᵀ * A.val).det) : normalizeFrame A.val h = A := by
  open Matrix.Norms.L2Operator MatrixOrder in
  apply Subtype.ext
  change A.val * (CFC.sqrt (A.valᵀ * A.val))⁻¹ = A.val
  rw [A.property, CFC.sqrt_one, inv_one, Matrix.mul_one]

private theorem normalizeFrame_right {n N : ℕ} (F : Matrix (Fin N) (Fin n) ℝ)
    (g : Orthogonal n) (hF : IsUnit (Fᵀ * F).det)
    (hFg : IsUnit ((F * g.val)ᵀ * (F * g.val)).det) :
    normalizeFrame (F * g.val) hFg = finiteAction (normalizeFrame F hF) g := by
  open Matrix.Norms.L2Operator MatrixOrder in
  let G := Fᵀ * F
  let S := CFC.sqrt G
  have hg : g.val * g.valᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).1 g.property
  have hg' : g.valᵀ * g.val = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 g.property
  have hS : IsUnit S.det := sqrtGram_isUnit_det hF
  have hSS : S * S = G := CFC.sqrt_mul_sqrt_self _ (gram_nonnegative F)
  have hGram : (F * g.val)ᵀ * (F * g.val) = g.valᵀ * G * g.val := by
    simp only [G, Matrix.transpose_mul, Matrix.mul_assoc]
  have hC : CFC.sqrt ((F * g.val)ᵀ * (F * g.val)) = g.valᵀ * S * g.val := by
    apply (CFC.sqrt_eq_iff _ _ (gram_nonnegative (F * g.val)) ?_).2
    · calc
        _ = g.valᵀ * S * (g.val * g.valᵀ) * S * g.val := by noncomm_ring
        _ = _ := by
          rw [hg, Matrix.mul_one, Matrix.mul_assoc g.valᵀ S S, hSS, hGram]
    · exact ((CFC.sqrt_nonneg G).posSemidef.conjTranspose_mul_mul_same g.val).nonneg
  have hinv : (g.valᵀ * S * g.val)⁻¹ = g.valᵀ * S⁻¹ * g.val := by
    apply Matrix.inv_eq_right_inv
    calc
      _ = g.valᵀ * S * (g.val * g.valᵀ) * S⁻¹ * g.val := by noncomm_ring
      _ = 1 := by
        rw [hg, Matrix.mul_one, Matrix.mul_assoc g.valᵀ S S⁻¹,
          Matrix.mul_nonsing_inv _ hS, Matrix.mul_one, hg']
  apply Subtype.ext
  change (F * g.val) * (CFC.sqrt ((F * g.val)ᵀ * (F * g.val)))⁻¹ = (F * S⁻¹) * g.val
  rw [hC, hinv]
  calc
    _ = F * (g.val * g.valᵀ) * S⁻¹ * g.val := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hg, Matrix.mul_one]

private theorem moveFrame_action {n N r : ℕ} (slot : Fin r) (A : FiniteFrames n N)
    (g : Orthogonal n) (t : I) : moveFrame slot (finiteAction A g) t =
      finiteAction (moveFrame slot A t) g := by
  unfold moveFrame
  have he : moveMatrix slot t (finiteAction A g).val = moveMatrix slot t A.val * g.val :=
    moveMatrix_mul slot t A.val g.val
  have hu : IsUnit ((moveMatrix slot t A.val * g.val)ᵀ *
      (moveMatrix slot t A.val * g.val)).det := he ▸ moveMatrix_gram_unit slot t (finiteAction A g)
  exact Eq.trans (by congr) (normalizeFrame_right _ g _ hu)

private theorem moveInfiniteFrame_action {n r : ℕ} (slot : Fin r) (A : Frames n)
    (g : Orthogonal n) (t : I) : moveInfiniteFrame slot (act A g, t) =
      act (moveInfiniteFrame slot (A, t)) g := by
  induction A using Quot.inductionOn with
  | _ p =>
    exact congrArg (ofStage (includeFrame n) (p.1 * r)) (moveFrame_action slot p.2 g t)

private theorem moveInfiniteFrame_zero {n r : ℕ} (slot : Fin r) (A : Frames n) :
    moveInfiniteFrame slot (A, 0) = A := by
  induction A using Quot.inductionOn with
  | _ p =>
    rcases p with ⟨N, A⟩
    have h : N ≤ N * r := Nat.le_mul_of_pos_right N (Nat.zero_lt_of_lt slot.is_lt)
    have hm : moveMatrix slot 0 A.val = advanceRows h A.val := by
      ext i j
      rw [advanceRows_apply]
      simp [moveMatrix, moveVector]
    have hu : IsUnit (A.valᵀ * A.val).det := by rw [A.property, Matrix.det_one]; exact isUnit_one
    have hn : moveFrame slot A 0 = advance (includeFrame n) h A :=
      calc
        _ = normalizeFrame (advanceRows h A.val) (by rwa [advanceRows_gram]) := by
          unfold moveFrame
          congr
        _ = advance (includeFrame n) h (normalizeFrame A.val hu) :=
          normalizeFrame_advanceRows h A.val hu
        _ = _ := congrArg (advance (includeFrame n) h) (normalizeFrame_of_orthonormal A hu)
    change ofStage (includeFrame n) (N * r) (moveFrame slot A 0) = _
    rw [hn, ofStage_advance]
    rfl

private theorem moveInfiniteFrame_one_rankOne {r : ℕ} (slot : Fin r) (A : Frames 1) :
    span 1 (moveInfiniteFrame slot (A, 1)) = tagInfiniteLine slot (span 1 A) := by
  induction A using Quot.inductionOn with
  | _ p =>
    rcases p with ⟨N, A⟩
    let s : Fin 1 → Fin r := fun _ => slot
    have hs : Injective s := fun _ _ _ => Subsingleton.elim _ _
    let D := disjointFrame s hs (fun _ => A)
    have hm : moveMatrix slot 1 A.val = D.val := by
      ext i j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simp [moveMatrix, moveVector, D, disjointFrame, s]
    have hn : moveFrame slot A 1 = D := by
      unfold moveFrame
      exact Eq.trans (by congr) (normalizeFrame_of_orthonormal D (isUnit_iff_ne_zero.2 (by
        rw [D.property, Matrix.det_one]
        exact one_ne_zero)))
    change ofStage (coordinateInclusion 1) (N * r) (finiteSpan (moveFrame slot A 1)) =
      ofStage (coordinateInclusion 1) (N * r) (tagLine slot (finiteSpan A))
    rw [hn]
    apply congrArg (ofStage (coordinateInclusion 1) (N * r))
    have hd : columnFrame D 0 = D := by
      apply Subtype.ext
      ext i j
      change D.val i 0 = D.val i j
      rw [Subsingleton.elim j 0]
    rw [← hd]
    exact Subtype.ext (disjointFrame_column_projector s hs (fun _ => A) 0)

private theorem tagInfiniteLine_homotopic {r : ℕ} (slot : Fin r) :
    (ContinuousMap.id (BO 1)).Homotopic ⟨tagInfiniteLine slot, continuous_tagInfiniteLine slot⟩ := by
  classical
  let F (P : BO 1) := (isQuotientMap_span 1).surjective P |>.choose
  have hF (P : BO 1) : span 1 (F P) = P := ((isQuotientMap_span 1).surjective P).choose_spec
  let H (p : BO 1 × I) := span 1 (moveInfiniteFrame slot (F p.1, p.2))
  have hH (A : Frames 1) (t : I) :
      H (span 1 A, t) = span 1 (moveInfiniteFrame slot (A, t)) := by
    obtain ⟨g, hg, _⟩ := existsUnique_frameAction A (F (span 1 A)) (hF _).symm
    change span 1 (moveInfiniteFrame slot (F (span 1 A), t)) = _
    rw [← hg, moveInfiniteFrame_action, span_act]
  have hc : Continuous H := by
    apply (isQuotientMap_span 1).continuous_lift_prod_left
    exact ((continuous_span 1).comp (continuous_moveInfiniteFrame slot)).congr
      (fun p => (hH p.1 p.2).symm)
  refine ⟨{ toFun := fun p => H (p.2, p.1)
            , continuous_toFun := hc.comp continuous_swap
            , map_zero_left := ?_
            , map_one_left := ?_ }⟩
  · intro P
    change span 1 (moveInfiniteFrame slot (F P, 0)) = P
    rw [moveInfiniteFrame_zero, hF]
  · intro P
    change span 1 (moveInfiniteFrame slot (F P, 1)) = tagInfiniteLine slot P
    rw [moveInfiniteFrame_one_rankOne, hF]

private theorem moveMatrix_one_apply {n N r : ℕ} (slot : Fin r) (A : FiniteFrames n N)
    (j : Fin (N * r)) (i : Fin n) :
    moveMatrix slot 1 A.val j i = if j.modNat = slot then A.val j.divNat i else 0 := by
  simp [moveMatrix, moveVector]

private theorem moveMatrix_one_gram {n N r : ℕ} (slot : Fin r) (A : FiniteFrames n N) :
    (moveMatrix slot 1 A.val)ᵀ * moveMatrix slot 1 A.val = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, moveMatrix_one_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  have he := congrFun (congrFun A.property i) j
  change ∑ a : Fin N, A.val a i * A.val a j = _ at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro a _
  have hmod (b : Fin r) : (finProdFinEquiv (a,b)).modNat = b :=
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (a,b))
  have hdiv (b : Fin r) : (finProdFinEquiv (a,b)).divNat = a :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a,b))
  simp only [hmod, hdiv]
  rw [Finset.sum_eq_single slot]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

private def reservedFrame {n N : ℕ} (A : FiniteFrames n N) : FiniteFrames n (N * (n + 1)) :=
  ⟨moveMatrix (Fin.last n) 1 A.val, moveMatrix_one_gram (Fin.last n) A⟩

private def spreadFrame {n N : ℕ} (A : FiniteFrames n N) : FiniteFrames n (N * (n + 1)) :=
  disjointFrame Fin.castSucc (Fin.castSucc_injective n) (columnFrame A)

private theorem spreadFrame_apply {n N : ℕ} (A : FiniteFrames n N) (j : Fin (N * (n + 1)))
    (i : Fin n) : (spreadFrame A).val j i =
      if j.modNat = i.castSucc then A.val j.divNat i else 0 := rfl

private theorem reserved_mul_spread {n N : ℕ} (A : FiniteFrames n N) :
    (reservedFrame A).valᵀ * (spreadFrame A).val = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, spreadFrame_apply,
    reservedFrame, moveMatrix_one_apply]
  apply Finset.sum_eq_zero
  intro a _
  by_cases h : a.modNat = Fin.last n
  · have hj : a.modNat ≠ j.castSucc := by rw [h]; exact (Fin.castSucc_ne_last j).symm
    simp [hj]
  · simp [h]

private def spreadRotation {n N : ℕ} (A : FiniteFrames n N) (t : I) :
    FiniteFrames n (N * (n + 1)) :=
  ⟨Real.sqrt (1 - t.val) • (reservedFrame A).val + Real.sqrt t.val • (spreadFrame A).val,
    by
      have h := reserved_mul_spread A
      have h' : (spreadFrame A).valᵀ * (reservedFrame A).val = 0 := by
        simpa [Matrix.transpose_mul] using congrArg Matrix.transpose h
      simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.smul_mul, Matrix.mul_smul, h, h', (reservedFrame A).property, (spreadFrame A).property,
        smul_zero, add_zero, zero_add, smul_smul, ← pow_two,
        Real.sq_sqrt (sub_nonneg.2 t.property.2), Real.sq_sqrt t.property.1, ← add_smul,
        sub_add_cancel, one_smul]⟩

private theorem continuous_spreadRotation {n N : ℕ} :
    Continuous (fun p : FiniteFrames n N × I => spreadRotation p.1 p.2) := by
  have ht : Continuous (fun p : FiniteFrames n N × I => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hR : Continuous (fun A : FiniteFrames n N => (reservedFrame A).val) := by
    apply continuous_matrix
    intro j i
    simp only [reservedFrame, moveMatrix_one_apply]
    split
    · exact continuous_subtype_val.matrix_elem _ _
    · exact continuous_const
  have hD : Continuous (fun A : FiniteFrames n N => (spreadFrame A).val) := by
    apply continuous_matrix
    intro j i
    simp only [spreadFrame_apply]
    split
    · exact continuous_subtype_val.matrix_elem _ _
    · exact continuous_const
  exact (((Real.continuous_sqrt.comp (continuous_const.sub ht)).smul
    (hR.comp continuous_fst)).add ((Real.continuous_sqrt.comp ht).smul
    (hD.comp continuous_fst))).subtype_mk _

private theorem spreadFrame_step {n N : ℕ} (A : FiniteFrames n N) :
    spreadFrame (includeFrame n N A) =
      advance (includeFrame n) (Nat.mul_le_mul_right (n + 1) (Nat.le_succ N)) (spreadFrame A) := by
  unfold spreadFrame
  rw [show columnFrame (includeFrame n N A) = (fun i => includeFrame 1 N (columnFrame A i))
    from funext (columnFrame_step A)]
  exact disjointFrame_step Fin.castSucc (Fin.castSucc_injective n) (columnFrame A)

private theorem spreadRotation_step {n N : ℕ} (A : FiniteFrames n N) (t : I) :
    spreadRotation (includeFrame n N A) t =
      advance (includeFrame n) (Nat.mul_le_mul_right (n + 1) (Nat.le_succ N)) (spreadRotation A t) := by
  apply Subtype.ext
  ext j i
  rw [advanceFrame_apply]
  change Real.sqrt (1 - t.val) * moveMatrix (Fin.last n) 1 (includeFrame n N A).val j i +
    Real.sqrt t.val * (spreadFrame (includeFrame n N A)).val j i = _
  rw [moveMatrix_step, spreadFrame_step, advanceFrame_apply, advanceRows_apply]
  split <;> simp [spreadRotation, reservedFrame, *]

private def spreadInfiniteRotation {n : ℕ} (p : Frames n × I) : Frames n :=
  colimitDesc (fun N A => ofStage (includeFrame n) (N * (n + 1)) (spreadRotation A p.2))
    (fun _ A => by rw [spreadRotation_step, ofStage_advance]) p.1

private theorem continuous_spreadInfiniteRotation {n : ℕ} :
    Continuous (@spreadInfiniteRotation n) :=
  continuous_from_limit_prod _ (fun _ => (continuousOfStage _).comp continuous_spreadRotation)

private theorem spreadFrame_sign {n N : ℕ} (A : FiniteFrames n N)
    (g : Orthogonal n) (hg : IsSignChange g) :
    spreadFrame (finiteAction A g) = finiteAction (spreadFrame A) g := by
  have diag_mul (B : Matrix (Fin (N * (n + 1))) (Fin n) ℝ) (i j) :
      (B * g.val) i j = B i j * g.val j j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · intro k _ hk
      rw [hg k j hk, mul_zero]
    · simp
  apply Subtype.ext
  ext i j
  rw [spreadFrame_apply]
  change (if i.modNat = j.castSucc then (A.val * g.val) i.divNat j else 0) =
    ((spreadFrame A).val * g.val) i j
  rw [diag_mul, spreadFrame_apply, Matrix.mul_apply, Finset.sum_eq_single j]
  · split <;> simp
  · intro k _ hk
    rw [hg k j hk, mul_zero]
  · simp

private theorem spreadInfiniteRotation_sign {n : ℕ} (A : Frames n) (g : Orthogonal n)
    (hg : IsSignChange g) (t : I) :
    spreadInfiniteRotation (act A g, t) = act (spreadInfiniteRotation (A, t)) g := by
  induction A using Quot.inductionOn with
  | _ p =>
    apply congrArg (ofStage (includeFrame n) (p.1 * (n + 1)))
    apply Subtype.ext
    change Real.sqrt (1 - t.val) • moveMatrix (Fin.last n) 1 (p.2.val * g.val) +
      Real.sqrt t.val • (spreadFrame (finiteAction p.2 g)).val =
      (Real.sqrt (1 - t.val) • moveMatrix (Fin.last n) 1 p.2.val +
        Real.sqrt t.val • (spreadFrame p.2).val) * g.val
    rw [moveMatrix_mul, spreadFrame_sign _ _ hg, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
    rfl

private theorem spreadInfiniteRotation_zero {n : ℕ} (A : Frames n) :
    spreadInfiniteRotation (A, 0) = moveInfiniteFrame (Fin.last n) (A, 1) := by
  induction A using Quot.inductionOn with
  | _ p =>
    apply congrArg (ofStage (includeFrame n) (p.1 * (n + 1)))
    have h : spreadRotation p.2 0 = reservedFrame p.2 := by
      apply Subtype.ext
      simp [spreadRotation]
    rw [h]
    exact (normalizeFrame_of_orthonormal (reservedFrame p.2)
      (moveMatrix_gram_unit (Fin.last n) 1 p.2)).symm

private theorem spreadInfiniteRotation_one {n : ℕ} (A : Frames n) :
    frameFlag (spreadInfiniteRotation (A, 1)) = disjointFlagMap n (frameFlag A).val := by
  induction A using Quot.inductionOn with
  | _ p =>
    have h : spreadRotation p.2 1 = spreadFrame p.2 := by
      apply Subtype.ext
      simp [spreadRotation]
    apply Subtype.ext
    funext i
    change ofStage (coordinateInclusion 1) _ (finiteSpan (columnFrame (spreadRotation p.2 1) i)) =
      ofStage (coordinateInclusion 1) _ (tagLine i.castSucc (finiteSpan (columnFrame p.2 i)))
    rw [h]
    exact congrArg (ofStage (coordinateInclusion 1) _)
      (Subtype.ext (disjointFrame_column_projector _ _ _ _))

private theorem homotopic_flags_of_frameHomotopy {n : ℕ} (H : Frames n × I → Frames n)
    (hH : Continuous H)
    (hsg : ∀ A g, IsSignChange g → ∀ t, H (act A g, t) = act (H (A, t)) g)
    (f g : C(OrderedFlags n, OrderedFlags n))
    (hf : ∀ A, frameFlag (H (A, 0)) = f (frameFlag A))
    (hg : ∀ A, frameFlag (H (A, 1)) = g (frameFlag A)) : f.Homotopic g := by
  classical
  let hq := (isClosedMap_frameFlag n).isQuotientMap
    (continuous_frameFlag n) (frameFlag_surjective n)
  let F (L : OrderedFlags n) := (hq.surjective L).choose
  have hF (L : OrderedFlags n) : frameFlag (F L) = L := (hq.surjective L).choose_spec
  let G (p : OrderedFlags n × I) := frameFlag (H (F p.1, p.2))
  have he (A : Frames n) (t : I) : G (frameFlag A, t) = frameFlag (H (A, t)) := by
    obtain ⟨b, hb, he⟩ := (frameFlag_eq_iff _ _).1 (hF (frameFlag A)).symm
    change frameFlag (H (F (frameFlag A), t)) = _
    rw [← he, hsg A b hb, frameFlag_act_sign _ _ hb]
  have hc : Continuous G :=
    hq.continuous_lift_prod_left (((continuous_frameFlag n).comp hH).congr
      (fun p => (he p.1 p.2).symm))
  refine ⟨{ toFun := fun p => G (p.2, p.1)
            , continuous_toFun := hc.comp continuous_swap
            , map_zero_left := fun L => (hf (F L)).trans (congrArg f (hF L))
            , map_one_left := fun L => (hg (F L)).trans (congrArg g (hF L)) }⟩

theorem coreFlagComparison : coreFlagComparisonType := by
  intro n
  let f : C(OrderedFlags n, Fin n → BO 1) := ⟨Subtype.val, continuous_subtype_val⟩
  let g := disjointFlagMap n
  let m (L : OrderedFlags n) : OrderedFlags n :=
    frameFlag (moveInfiniteFrame (Fin.last n) ((frameFlag_surjective n L).choose, 1))
  have hm (A : Frames n) : m (frameFlag A) =
      frameFlag (moveInfiniteFrame (Fin.last n) (A, 1)) := by
    have he := (frameFlag_surjective n (frameFlag A)).choose_spec
    obtain ⟨b, hb, h⟩ := (frameFlag_eq_iff _ _).1 he.symm
    unfold m
    rw [← h, moveInfiniteFrame_action, frameFlag_act_sign _ _ hb]
  let hq := (isClosedMap_frameFlag n).isQuotientMap
    (continuous_frameFlag n) (frameFlag_surjective n)
  have hc : Continuous m := hq.continuous_iff.2
    (((continuous_frameFlag n).comp ((continuous_moveInfiniteFrame (Fin.last n)).comp
      (continuous_id.prodMk continuous_const))).congr (fun A => (hm A).symm))
  let m' : C(OrderedFlags n, OrderedFlags n) := ⟨m, hc⟩
  have h₁ : (ContinuousMap.id _).Homotopic m' :=
    homotopic_flags_of_frameHomotopy _ (continuous_moveInfiniteFrame (Fin.last n))
      (fun A b _ t => moveInfiniteFrame_action (Fin.last n) A b t) _ _
      (fun A => congrArg frameFlag (moveInfiniteFrame_zero (Fin.last n) A)) (fun A => (hm A).symm)
  have h₂ : m'.Homotopic (g.comp f) :=
    homotopic_flags_of_frameHomotopy _ continuous_spreadInfiniteRotation
      spreadInfiniteRotation_sign _ _
      (fun A => (congrArg frameFlag (spreadInfiniteRotation_zero A)).trans (hm A).symm)
      spreadInfiniteRotation_one
  have h₃ : (ContinuousMap.id (Fin n → BO 1)).Homotopic (f.comp g) := by
    have hh := ContinuousMap.Homotopic.piMap (fun i : Fin n =>
      tagInfiniteLine_homotopic i.castSucc)
    convert hh using 1
    · ext P i
      rfl
    · ext P i
      rfl
  exact ⟨⟨f, g, (h₁.trans h₂).symm, h₃.symm⟩, fun _ => rfl⟩

private abbrev ChartTotal {n M : ℕ} (A : FiniteFrames n M) :=
  {p : UniversalTotal n // universalProjection n p ∈ frameChart A}

private theorem sectionCoordinate_act {n M : ℕ} (A : FiniteFrames n M)
    (B : Frames n) (g : Orthogonal n) (h : span n B ∈ frameChart A) :
    frameSectionCoordinate A (act B g) = frameSectionCoordinate A B * g := by
  have hp : span n (act B g) ∈ frameChart A := (span_act B g).symm ▸ h
  refine (existsUnique_frameAction _ _ (span_frameSection A _ hp)).unique
    (act_frameSectionCoordinate A _ hp) ?_
  rw [span_act, ← act_mul, act_frameSectionCoordinate A B h]

private def chartVector {n M : ℕ} (A : FiniteFrames n M) (p : ChartTotal A) : Fin n → ℝ :=
  let q := (isQuotientMap_evalFrame n).surjective p.val |>.choose
  (frameSectionCoordinate A q.1).val *ᵥ q.2

private theorem chartVector_evalFrame {n M : ℕ} (A : FiniteFrames n M)
    (q : Frames n × (Fin n → ℝ)) (hq : universalProjection n (evalFrame q) ∈ frameChart A) :
    chartVector A ⟨evalFrame q, hq⟩ = (frameSectionCoordinate A q.1).val *ᵥ q.2 := by
  let p := (isQuotientMap_evalFrame n).surjective (evalFrame q) |>.choose
  have hp : evalFrame p = evalFrame q :=
    ((isQuotientMap_evalFrame n).surjective (evalFrame q)).choose_spec
  obtain ⟨g, hg, hv⟩ := (evalFrame_eq_iff p q).1 hp
  have hqp : span n q.1 ∈ frameChart A := projection_evalFrame q ▸ hq
  change (frameSectionCoordinate A p.1).val *ᵥ p.2 = _
  rw [hg, sectionCoordinate_act A q.1 g hqp, hv, Matrix.mulVec_mulVec]
  rfl

private theorem continuous_chartVector {n M : ℕ} (A : FiniteFrames n M) :
    Continuous (chartVector A) := by
  have ho : IsOpen (universalProjection n ⁻¹' frameChart A) :=
    (isOpen_frameChart A).preimage (continuousUniversalProjection n)
  apply ((isQuotientMap_evalFrame n).restrictPreimage_isOpen ho).continuous_iff.2
  let V := (evalFrame : Frames n × (Fin n → ℝ) → UniversalTotal n) ⁻¹'
    (universalProjection n ⁻¹' frameChart A)
  have hc : Continuous (fun q : V => frameSectionCoordinate A q.val.1) :=
    (continuousOn_iff_continuous_domRestrict.1 (continuousOn_frameSectionCoordinate A)).comp
      ((continuous_fst.comp continuous_subtype_val).subtype_mk
        (fun q : V => by
          change span n q.val.1 ∈ frameChart A
          rw [← projection_evalFrame q.val]
          exact q.property))
  exact ((continuous_subtype_val.comp hc).matrix_mulVec
    (continuous_snd.comp continuous_subtype_val)).congr
      (fun q : V => (chartVector_evalFrame A q.val q.property).symm)

private theorem evalFrame_chartVector {n M : ℕ} (A : FiniteFrames n M) (p : ChartTotal A) :
    evalFrame (frameSection A (universalProjection n p.val), chartVector A p) = p.val := by
  obtain ⟨⟨B, v⟩, h⟩ := (isQuotientMap_evalFrame n).surjective p.val
  have hp : universalProjection n (evalFrame (B, v)) ∈ frameChart A := h.symm ▸ p.property
  have hq : span n B ∈ frameChart A := projection_evalFrame (B, v) ▸ hp
  have he : p = ⟨evalFrame (B, v), hp⟩ := Subtype.ext h.symm
  rw [he]
  change evalFrame (frameSection A (universalProjection n (evalFrame (B, v))),
    chartVector A ⟨evalFrame (B, v), hp⟩) = _
  rw [chartVector_evalFrame, projection_evalFrame, ← evalFrame_action,
    act_frameSectionCoordinate A B hq]

/-- Local fiber-linear coordinates for the universal total space. -/
private def universalVectorChart {n M : ℕ} (A : FiniteFrames n M) :
    ChartTotal A ≃ₜ frameChart A × (Fin n → ℝ) where
  toFun p := (⟨universalProjection n p.val, p.property⟩, chartVector A p)
  invFun q := ⟨evalFrame (frameSection A q.1.val, q.2), by
    rw [projection_evalFrame, span_frameSection A q.1.val q.1.property]
    exact q.1.property⟩
  left_inv p := Subtype.ext (evalFrame_chartVector A p)
  right_inv q := by
    apply Prod.ext
    · exact Subtype.ext ((projection_evalFrame _).trans (span_frameSection A q.1.val q.1.property))
    · change chartVector A ⟨evalFrame (frameSection A q.1.val, q.2), _⟩ = q.2
      rw [chartVector_evalFrame]
      have hp : span n (frameSection A q.1.val) ∈ frameChart A :=
        (span_frameSection A q.1.val q.1.property).symm ▸ q.1.property
      have he : frameSectionCoordinate A (frameSection A q.1.val) = 1 := by
        apply (existsUnique_frameAction _ _ (span_frameSection A _ hp)).unique
          (act_frameSectionCoordinate A _ hp)
        rw [span_frameSection A q.1.val q.1.property, act_one]
      rw [he]
      exact Matrix.one_mulVec _
  continuous_toFun := (((continuousUniversalProjection n).comp continuous_subtype_val).subtype_mk
      (fun p : ChartTotal A => p.property)).prodMk (continuous_chartVector A)
  continuous_invFun := ((isQuotientMap_evalFrame n).continuous.comp
    (((continuousOn_iff_continuous_domRestrict.1 (continuousOn_frameSection A)).comp
      continuous_fst).prodMk continuous_snd)).subtype_mk _

private theorem linear_evalFrame {n : ℕ} (A : Frames n) :
    IsLinearMap ℝ (fun v : Fin n → ℝ => universalVector n (evalFrame (A, v))) := by
  induction A using Quot.inductionOn with
  | _ p =>
    rcases p with ⟨N, A⟩
    constructor
    · intro v w
      funext j
      change (if h : j < N then (A.val *ᵥ (v + w)) ⟨j, h⟩ else 0) =
        (if h : j < N then (A.val *ᵥ v) ⟨j, h⟩ else 0) +
        (if h : j < N then (A.val *ᵥ w) ⟨j, h⟩ else 0)
      by_cases h : j < N <;> simp [h, Matrix.mulVec_add]
    · intro c v
      funext j
      change (if h : j < N then (A.val *ᵥ (c • v)) ⟨j, h⟩ else 0) =
        c * (if h : j < N then (A.val *ᵥ v) ⟨j, h⟩ else 0)
      by_cases h : j < N <;> simp [h, Matrix.mulVec_smul]

theorem exists_universalVectorChart (n : ℕ) (P : BO n) :
    ∃ (U : Set (BO n)) (_ : IsOpen U) (_ : P ∈ U)
      (e : (U × (Fin n → ℝ)) ≃ₜ {p : UniversalTotal n // universalProjection n p ∈ U}),
      (∀ q, universalProjection n (e q).val = q.1.val) ∧
        ∀ u, IsLinearMap ℝ (fun v => universalVector n (e (u, v)).val) := by
  induction P using Quot.inductionOn with
  | _ p =>
    rcases p with ⟨N, P⟩
    obtain ⟨A, rfl⟩ := finiteSpan_surjective n N P
    refine ⟨frameChart A, isOpen_frameChart A, mem_frameChart_finiteSpan A,
      (universalVectorChart A).symm, ?_, ?_⟩
    · exact fun q => (projection_evalFrame _).trans (span_frameSection A q.1.val q.1.property)
    · exact fun u => linear_evalFrame (frameSection A u.val)

private theorem universalVector_eval_injective {n : ℕ} (A : Frames n) :
    Injective (fun v => universalVector n (evalFrame (A, v))) := by
  induction A using Quot.inductionOn with
  | _ p =>
    rcases p with ⟨N, A⟩
    intro v w h
    have he i := congrFun h (i : Fin N).val
    have hm : A.val *ᵥ v = A.val *ᵥ w := by
      ext i
      have hi := he i
      change (if h : i.val < N then (A.val *ᵥ v) ⟨i.val, h⟩ else 0) =
        (if h : i.val < N then (A.val *ᵥ w) ⟨i.val, h⟩ else 0) at hi
      simpa [i.is_lt] using hi
    have := congrArg (A.valᵀ *ᵥ ·) hm
    simpa only [Matrix.mulVec_mulVec, A.property, Matrix.one_mulVec] using this

private def pullbackChart {X : Type} [TopologicalSpace X] {n N : ℕ}
    (A : FiniteFrames n N) (f : C(X, BO n)) (hf : ∀ x, f x ∈ frameChart A) :
    UniversalPullback f ≃ₜ X × (Fin n → ℝ) where
  toFun p := (p.val.1, chartVector A ⟨p.val.2, p.property.symm ▸ hf p.val.1⟩)
  invFun p := ⟨(p.1, evalFrame (frameSection A (f p.1), p.2)),
    (projection_evalFrame _).trans (span_frameSection A _ (hf p.1))⟩
  left_inv p := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rfl
    change evalFrame (frameSection A (f p.val.1), chartVector A ⟨p.val.2, _⟩) = p.val.2
    exact (congrArg (fun b => evalFrame (frameSection A b,
      chartVector A ⟨p.val.2, p.property.symm ▸ hf p.val.1⟩)) p.property.symm).trans
      (evalFrame_chartVector A ⟨p.val.2, p.property.symm ▸ hf p.val.1⟩)
  right_inv p := by
    refine Prod.ext ?_ ?_
    · rfl
    have h := (universalVectorChart A).right_inv ((⟨f p.1, hf p.1⟩ : frameChart A), p.2)
    change chartVector A ⟨evalFrame (frameSection A (f p.1), p.2), _⟩ = p.2
    exact congrArg Prod.snd h
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_chartVector A).comp ((continuous_snd.comp continuous_subtype_val).subtype_mk
      (fun p : UniversalPullback f => p.property.symm ▸ hf p.val.1)))
  continuous_invFun := (continuous_fst.prodMk ((isQuotientMap_evalFrame n).continuous.comp
    (((continuousOn_iff_continuous_domRestrict.1 (continuousOn_frameSection A)).comp
      ((f.continuous.comp continuous_fst).subtype_mk (fun p : X × (Fin n → ℝ) => hf p.1))).prodMk
        continuous_snd))).subtype_mk _

/-- On a common chart, changing the classifying map transports the bundle by holding
the fiber coordinates fixed. -/
theorem isomorphicPullbacks_of_commonChart {X : Type} [TopologicalSpace X] {n N : ℕ}
    (A : FiniteFrames n N) (f g : C(X, BO n)) (hf : ∀ x, f x ∈ frameChart A)
    (hg : ∀ x, g x ∈ frameChart A) : IsomorphicPullbacks f g := by
  let ef := pullbackChart A f hf
  let eg := pullbackChart A g hg
  refine ⟨ef.trans eg.symm, fun _ => rfl, ?_⟩
  intro p q r a hpq hpr h
  let x := p.val.1
  let Fs := frameSection A (f x)
  let Gs := frameSection A (g x)
  have hp : p.val.2 = evalFrame (Fs, (ef p).2) := by
    exact (congrArg (fun p : UniversalPullback f => p.val.2) (ef.symm_apply_apply p)).symm
  have hq : q.val.2 = evalFrame (Fs, (ef q).2) := by
    have he := (congrArg (fun p : UniversalPullback f => p.val.2) (ef.symm_apply_apply q)).symm
    change _ = evalFrame (frameSection A (f q.val.1), (ef q).2) at he
    rwa [← hpq] at he
  have hr : r.val.2 = evalFrame (Fs, (ef r).2) := by
    have he := (congrArg (fun p : UniversalPullback f => p.val.2) (ef.symm_apply_apply r)).symm
    change _ = evalFrame (frameSection A (f r.val.1), (ef r).2) at he
    rwa [← hpr] at he
  have hF := linear_evalFrame Fs
  have hG := linear_evalFrame Gs
  have he : (ef r).2 = a • (ef p).2 + (ef q).2 := by
    apply universalVector_eval_injective Fs
    change universalVector n (evalFrame (Fs, (ef r).2)) =
      universalVector n (evalFrame (Fs, a • (ef p).2 + (ef q).2))
    rw [hF.map_add, hF.map_smul]
    simpa only [hp, hq, hr] using h
  change universalVector n (evalFrame (frameSection A (g r.val.1), (ef r).2)) =
    a • universalVector n (evalFrame (Gs, (ef p).2)) +
      universalVector n (evalFrame (frameSection A (g q.val.1), (ef q).2))
  rw [← hpq, ← hpr, he]
  exact (hG.map_add _ _).trans (congrArg (· + _) (hG.map_smul _ _))

theorem isomorphicPullbacks_refl {X : Type} [TopologicalSpace X] {n : ℕ} (f : C(X, BO n)) :
    IsomorphicPullbacks f f :=
  ⟨Homeomorph.refl _, fun _ => rfl, fun _ _ _ _ _ _ h => h⟩

theorem isomorphicPullbacks_trans {X : Type} [TopologicalSpace X] {n : ℕ}
    {f g h : C(X, BO n)} (hfg : IsomorphicPullbacks f g) (hgh : IsomorphicPullbacks g h) :
    IsomorphicPullbacks f h := by
  obtain ⟨e, he, hel⟩ := hfg
  obtain ⟨d, hd, hdl⟩ := hgh
  refine ⟨e.trans d, fun p => (hd (e p)).trans (he p), ?_⟩
  intro p q r a hpq hpr hr
  exact hdl (e p) (e q) (e r) a
    ((he p).trans (hpq.trans (he q).symm)) ((he p).trans (hpr.trans (he r).symm))
    (hel p q r a hpq hpr hr)

/-- A finite chain of maps joined in common trivializing charts has isomorphic endpoint pullbacks. -/
theorem isomorphicPullbacks_of_chartChain {X : Type} [TopologicalSpace X] {n k : ℕ}
    (f : Fin (k + 1) → C(X, BO n))
    (h : ∀ i : Fin k, ∃ (N : ℕ) (A : FiniteFrames n N),
      ∀ x, f i.castSucc x ∈ frameChart A ∧ f i.succ x ∈ frameChart A) :
    IsomorphicPullbacks (f 0) (f (Fin.last k)) := by
  induction k with
  | zero => exact isomorphicPullbacks_refl _
  | succ k ih =>
    let f' : Fin (k + 1) → C(X, BO n) := f ∘ Fin.castSucc
    have h' (i : Fin k) : ∃ (N : ℕ) (A : FiniteFrames n N),
        ∀ x, f' i.castSucc x ∈ frameChart A ∧ f' i.succ x ∈ frameChart A := by
      simpa only [f', Function.comp_apply, Fin.succ_castSucc] using h i.castSucc
    obtain ⟨N, A, hA⟩ := h (Fin.last k)
    exact isomorphicPullbacks_trans (ih f' h')
      (isomorphicPullbacks_of_commonChart A _ _ (fun x => (hA x).1) (fun x => (hA x).2))

end
end JointGeometry.UniversalClassifying
