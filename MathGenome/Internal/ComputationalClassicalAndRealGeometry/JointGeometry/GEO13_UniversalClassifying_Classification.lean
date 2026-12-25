import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_UniversalClassifying_Classification
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalClassifying_PullbackHomotopy
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalClassifying_CWNumerability
import Mathlib.Topology.VectorBundle.Constructions
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.UniversalClassifying

open Matrix Set Topology Function UniversalBundle Grassmann Filter
open scoped Matrix unitInterval Bundle

noncomputable section

open private evalFrame isQuotientMap_evalFrame projection_evalFrame
  universalVector_eval_injective normalizeFrame continuous_normalizeFrame
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalClassifying_Core
open private exists_vectorInFrame exists_framePair
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalClassifying_PullbackHomotopy

private theorem universalVector_injective_over {n : ℕ} {p q : UniversalTotal n}
    (h : universalProjection n p = universalProjection n q)
    (hv : universalVector n p = universalVector n q) : p = q := by
  obtain ⟨A, hA⟩ := (isQuotientMap_span n).surjective (universalProjection n q)
  obtain ⟨v, hv'⟩ := exists_vectorInFrame A p (h.trans hA.symm)
  obtain ⟨w, hw'⟩ := exists_vectorInFrame A q hA.symm
  rw [← hv', ← hw'] at hv ⊢
  rw [universalVector_eval_injective A hv]

private def frameVectors {n : ℕ} (A : Frames n) : Set (ℕ → ℝ) :=
  range (fun v : Fin n → ℝ ↦ universalVector n (evalFrame (A, v)))

private theorem simultaneous_frameRange {n N : ℕ} (A B : FiniteFrames n N)
    (h : frameVectors (ofStage (includeFrame n) N A) =
      frameVectors (ofStage (includeFrame n) N B)) : finiteSpan A = finiteSpan B := by
  have incl (A B : FiniteFrames n N)
      (h : frameVectors (ofStage (includeFrame n) N A) ⊆
        frameVectors (ofStage (includeFrame n) N B)) :
      (B.val * B.valᵀ) * A.val = A.val := by
    ext i j
    let v : Fin n → ℝ := Pi.single j 1
    obtain ⟨w, hw⟩ := h (mem_range_self v)
    have hw' : B.val *ᵥ w = A.val *ᵥ v := by
      funext k
      have hk := congrFun hw k.val
      change (if t : k.val < N then (B.val *ᵥ w) ⟨k.val, t⟩ else 0) =
        (if t : k.val < N then (A.val *ᵥ v) ⟨k.val, t⟩ else 0) at hk
      simpa only [dite_eq_left k.isLt] using hk
    have hv : (B.val * B.valᵀ) *ᵥ (A.val *ᵥ v) = A.val *ᵥ v := by
      rw [← hw', Matrix.mulVec_mulVec, Matrix.mul_assoc, B.property, Matrix.mul_one]
    have hi := congrFun hv i
    rw [Matrix.mulVec_mulVec] at hi
    simpa only [v, Matrix.mulVec_single_one, Matrix.col_apply] using hi
  have hBA := incl A B h.le
  have hAB := incl B A h.ge
  apply Subtype.ext
  change A.val * A.valᵀ = B.val * B.valᵀ
  have ht := congrArg Matrix.transpose hBA
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at ht
  calc
    A.val * A.valᵀ = A.val * (A.valᵀ * (B.val * B.valᵀ)) :=
      congrArg (A.val * ·) ht.symm
    _ = B.val * B.valᵀ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hAB]

private theorem span_eq_of_frameVectors {n : ℕ} {A B : Frames n}
    (h : frameVectors A = frameVectors B) : span n A = span n B := by
  obtain ⟨N, A', B', rfl, rfl⟩ := exists_framePair A B
  exact congrArg (ofStage (coordinateInclusion n) N) (simultaneous_frameRange A' B' h)

private def zeroExtend {N : ℕ} (v : Fin N → ℝ) (j : ℕ) : ℝ :=
  if h : j < N then v ⟨j, h⟩ else 0

private theorem continuous_zeroExtend {N : ℕ} : Continuous (@zeroExtend N) := by
  apply continuous_pi
  intro j
  by_cases hj : j < N
  · simpa only [zeroExtend, dite_eq_left hj] using
      (continuous_apply (⟨j, hj⟩ : Fin N) : Continuous fun v : Fin N → ℝ ↦ v ⟨j, hj⟩)
  · simpa only [zeroExtend, dite_eq_right hj] using
      (continuous_const : Continuous fun _ : Fin N → ℝ ↦ (0 : ℝ))

open private gram_isUnit continuousInverseOn continuousOfStage continuousLimit_iff from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalBundle
open private sqrtGram_isUnit_det gram_nonnegative from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalClassifying_Core
open scoped MatrixOrder Matrix.Norms.L2Operator

private def imageFrame {n N : ℕ} (F : Matrix (Fin N) (Fin n) ℝ)
    (hF : Injective F.mulVec) : FiniteFrames n N :=
  normalizeFrame F (gram_isUnit F hF)

private theorem continuous_imageFrame {X : Type} [TopologicalSpace X] {n N : ℕ}
    {F : X → Matrix (Fin N) (Fin n) ℝ} (hF : Continuous F)
    (hi : ∀ x, Injective (F x).mulVec) :
    Continuous (fun x ↦ imageFrame (F x) (hi x)) :=
  continuous_normalizeFrame hF (fun x ↦ gram_isUnit _ (hi x))

private theorem imageFrame_coord {n N : ℕ} (F : Matrix (Fin N) (Fin n) ℝ)
    (hF : Injective F.mulVec) (v : Fin n → ℝ) :
    (imageFrame F hF).val *ᵥ (CFC.sqrt (Fᵀ * F) *ᵥ v) = F *ᵥ v := by
  change (F * (CFC.sqrt (Fᵀ * F))⁻¹) *ᵥ (CFC.sqrt (Fᵀ * F) *ᵥ v) = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (sqrtGram_isUnit_det (gram_isUnit F hF)), Matrix.mul_one]

private theorem imageFrame_vectors {n N : ℕ} (F : Matrix (Fin N) (Fin n) ℝ)
    (hF : Injective F.mulVec) :
    frameVectors (ofStage (includeFrame n) N (imageFrame F hF)) =
      range (fun v ↦ zeroExtend (F *ᵥ v)) := by
  have hm (v : Fin n → ℝ) :
      universalVector n (evalFrame (ofStage (includeFrame n) N (imageFrame F hF), v)) =
        zeroExtend ((imageFrame F hF).val *ᵥ v) := rfl
  ext z
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨(CFC.sqrt (Fᵀ * F))⁻¹ *ᵥ v, ?_⟩
    dsimp only
    rw [hm, Matrix.mulVec_mulVec]
    rfl
  · rintro ⟨v, rfl⟩
    refine ⟨CFC.sqrt (Fᵀ * F) *ᵥ v, ?_⟩
    dsimp only
    rw [hm, imageFrame_coord]

/-- Express the image of a fiber in a finite chart, then recover its ambient range. -/
private theorem imageFrame_vectors_of_chart {n N : ℕ} {V : Type}
    (F : Matrix (Fin N) (Fin n) ℝ) (hF : Injective F.mulVec)
    (c : V ≃ (Fin n → ℝ)) (J : V → ℕ → ℝ)
    (h : ∀ v, zeroExtend (F *ᵥ c v) = J v) :
    frameVectors (ofStage (includeFrame n) N (imageFrame F hF)) = range J := by
  rw [imageFrame_vectors]
  ext z
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨c.symm v, by simpa only [Equiv.apply_symm_apply] using (h (c.symm v)).symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨c v, h v⟩

private theorem classifiedBy_transport {B : Type} [TopologicalSpace B] {n : ℕ}
    {E : B → Type} [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
    [TopologicalSpace (Bundle.TotalSpace (Fin n → ℝ) E)] {f g : C(B, BO n)}
    (hf : IsClassifiedBy E f) (hfg : IsomorphicPullbacks f g) : IsClassifiedBy E g := by
  obtain ⟨e, he, hlin⟩ := hf
  obtain ⟨d, hd, hrel⟩ := hfg
  refine ⟨e.trans d, fun p ↦ (hd (e p)).trans (he p), fun b ↦ ⟨?_, ?_⟩⟩
  · intro v w
    have hvw := hrel (e ⟨b, v⟩) (e ⟨b, w⟩) (e ⟨b, v + w⟩) 1
      ((he ⟨b, v⟩).trans (he ⟨b, w⟩).symm) ((he ⟨b, v⟩).trans (he ⟨b, v + w⟩).symm)
    simp only [one_smul] at hvw
    exact hvw ((hlin b).map_add v w)
  · intro a v
    have hzero := hrel (e ⟨b, (0 : E b)⟩) (e ⟨b, (0 : E b)⟩) (e ⟨b, (0 : E b)⟩) 1
      rfl rfl
    have h0 := (hlin b).mk'.map_zero
    change universalVector n (e ⟨b, (0 : E b)⟩).val.2 = 0 at h0
    rw [h0, one_smul, add_zero] at hzero
    have hz : universalVector n (d (e ⟨b, (0 : E b)⟩)).val.2 = 0 := by
      have hz' := hzero rfl
      apply add_left_cancel (a := universalVector n (d (e ⟨b, (0 : E b)⟩)).val.2)
      simpa only [one_smul, add_zero] using hz'.symm
    have hsmul := hrel (e ⟨b, v⟩) (e ⟨b, (0 : E b)⟩) (e ⟨b, a • v⟩) a
      ((he ⟨b, v⟩).trans (he ⟨b, 0⟩).symm) ((he ⟨b, v⟩).trans (he ⟨b, a • v⟩).symm)
    rw [hz, add_zero] at hsmul
    apply hsmul
    rw [h0, add_zero]
    exact (hlin b).map_smul a v

section NumerableEmbedding

variable {n : ℕ} {B : Type} [TopologicalSpace B] {E : B → Type}
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (Bundle.TotalSpace (Fin n → ℝ) E)]
  [FiberBundle (Fin n → ℝ) E] [VectorBundle ℝ (Fin n → ℝ) E]

private abbrev BundleChart (n : ℕ) (E : B → Type) [∀ b, TopologicalSpace (E b)]
    [TopologicalSpace (Bundle.TotalSpace (Fin n → ℝ) E)] [FiberBundle (Fin n → ℝ) E] :=
  {e : Bundle.Trivialization (Fin n → ℝ) (Bundle.TotalSpace.proj (F := Fin n → ℝ) (E := E)) //
    MemTrivializationAtlas e}

private instance chart_memAtlas (c : BundleChart n E) : MemTrivializationAtlas c.val := c.prop

private def chartPiece (W : ℕ → BundleChart n E → Set B) (k : ℕ)
    (p : Bundle.TotalSpace (Fin n → ℝ) E) : Fin n → ℝ := by
  classical
  exact if h : ∃ i, p.proj ∈ W k i then (h.choose.val p).2 else 0

omit [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [VectorBundle ℝ (Fin n → ℝ) E] in
private theorem chartPiece_eq {W : ℕ → BundleChart n E → Set B}
    (hW : ∀ k, Pairwise (Disjoint on W k)) {k : ℕ}
    {p : Bundle.TotalSpace (Fin n → ℝ) E} {i : BundleChart n E}
    (hi : p.proj ∈ W k i) : chartPiece W k p = (i.val p).2 := by
  have h : ∃ i, p.proj ∈ W k i := ⟨i, hi⟩
  rw [chartPiece, dite_eq_left h]
  have he : h.choose = i := by
    by_contra hn
    exact Set.disjoint_left.mp (hW k hn) h.choose_spec hi
  rw [he]

/-- Coordinates of a numerable trivialization, with extension by zero off its pieces. -/
private def weightedCoordinates (ρ : PartitionOfUnity ℕ B univ)
    (W : ℕ → BundleChart n E → Set B) (p : Bundle.TotalSpace (Fin n → ℝ) E)
    (k : ℕ) : Fin n → ℝ :=
  ρ k p.proj • chartPiece W k p

omit [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [VectorBundle ℝ (Fin n → ℝ) E] in
private theorem continuous_weightedCoordinates (ρ : PartitionOfUnity ℕ B univ)
    {W : ℕ → BundleChart n E → Set B} (ho : ∀ k i, IsOpen (W k i))
    (hd : ∀ k, Pairwise (Disjoint on W k)) (hs : ∀ k i, W k i ⊆ i.val.baseSet)
    (hρ : ρ.IsSubordinate (fun k ↦ ⋃ i, W k i)) (k : ℕ) :
    Continuous (fun p ↦ weightedCoordinates ρ W p k) := by
  let πE : Bundle.TotalSpace (Fin n → ℝ) E → B := Bundle.TotalSpace.proj
  have hπ : Continuous πE := FiberBundle.continuous_proj _ _
  refine continuous_of_tsupport fun p hp ↦ ?_
  have hsupport : tsupport (fun p ↦ weightedCoordinates ρ W p k) ⊆
      πE ⁻¹' tsupport (ρ k) := by
    apply closure_minimal _ ((isClosed_closure : IsClosed (tsupport (ρ k))).preimage hπ)
    intro q hq
    apply subset_closure
    change ρ k q.proj ≠ 0
    intro hz
    exact hq (by simp [weightedCoordinates, hz])
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hρ k (hsupport hp))
  have hcoord : ContinuousAt (fun q ↦ (i.val q).2) p := by
    have hmem : p ∈ i.val.source := by
      rw [i.val.source_eq]
      exact hs k i hi
    exact (continuous_snd.continuousAt.comp_continuousWithinAt
      (i.val.continuousOn p hmem)).continuousAt (i.val.open_source.mem_nhds hmem)
  apply (((ρ k).continuous.comp hπ).continuousAt.smul hcoord).congr
  filter_upwards [((ho k i).preimage hπ).mem_nhds hi] with q hq
  exact congrArg (fun v : Fin n → ℝ ↦ ρ k q.proj • v) (chartPiece_eq hd hq).symm

private theorem linear_weightedCoordinates (ρ : PartitionOfUnity ℕ B univ)
    {W : ℕ → BundleChart n E → Set B} (hd : ∀ k, Pairwise (Disjoint on W k))
    (hs : ∀ k i, W k i ⊆ i.val.baseSet) (b : B) (k : ℕ) :
    IsLinearMap ℝ (fun v : E b ↦ weightedCoordinates ρ W ⟨b, v⟩ k) := by
  by_cases h : ∃ i, b ∈ W k i
  · obtain ⟨i, hi⟩ := h
    have he (v : E b) :
        weightedCoordinates ρ W ⟨b, v⟩ k =
          (ρ k b • (i.val.linearEquivAt ℝ b (hs k i hi)).toLinearMap) v := by
      rw [weightedCoordinates, chartPiece_eq hd hi]
      rfl
    simp_rw [he]
    exact LinearMap.isLinear _
  · have he (v : E b) : weightedCoordinates ρ W ⟨b, v⟩ k = 0 := by
      simp [weightedCoordinates, chartPiece, h]
    simp_rw [he]
    exact (0 : E b →ₗ[ℝ] (Fin n → ℝ)).isLinear

private theorem injective_weightedCoordinates (ρ : PartitionOfUnity ℕ B univ)
    {W : ℕ → BundleChart n E → Set B} (hd : ∀ k, Pairwise (Disjoint on W k))
    (hs : ∀ k i, W k i ⊆ i.val.baseSet)
    (hρ : ρ.IsSubordinate (fun k ↦ ⋃ i, W k i)) (b : B) :
    Injective (fun v : E b ↦ fun k ↦ weightedCoordinates ρ W ⟨b, v⟩ k) := by
  have hk : ∃ k, ρ k b ≠ 0 := by
    by_contra! h
    simpa only [h, finsum_zero, zero_ne_one] using ρ.sum_eq_one (mem_univ b)
  obtain ⟨k, hk⟩ := hk
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hρ k (subset_closure (show b ∈ support (ρ k) from hk)))
  intro v w h
  have hvw := congrFun h k
  change ρ k b • chartPiece W k ⟨b, v⟩ = ρ k b • chartPiece W k ⟨b, w⟩ at hvw
  rw [chartPiece_eq hd hi, chartPiece_eq hd hi] at hvw
  exact (i.val.linearEquivAt ℝ b (hs k i hi)).injective
    ((smul_right_injective (Fin n → ℝ) hk) hvw)

private def embeddedCoordinates (ρ : PartitionOfUnity ℕ B univ)
    (W : ℕ → BundleChart n E → Set B) (p : Bundle.TotalSpace (Fin n → ℝ) E)
    (j : ℕ) : ℝ :=
  ((Encodable.decode₂ (ℕ × Fin n) j).map
    (fun q ↦ weightedCoordinates ρ W p q.1 q.2)).getD 0

omit [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [VectorBundle ℝ (Fin n → ℝ) E] in
private theorem continuous_embeddedCoordinates (ρ : PartitionOfUnity ℕ B univ)
    {W : ℕ → BundleChart n E → Set B} (ho : ∀ k i, IsOpen (W k i))
    (hd : ∀ k, Pairwise (Disjoint on W k)) (hs : ∀ k i, W k i ⊆ i.val.baseSet)
    (hρ : ρ.IsSubordinate (fun k ↦ ⋃ i, W k i)) :
    Continuous (embeddedCoordinates ρ W) := by
  apply continuous_pi
  intro j
  unfold embeddedCoordinates
  cases Encodable.decode₂ (ℕ × Fin n) j with
  | none => exact continuous_const
  | some q =>
    exact (continuous_apply q.2).comp (continuous_weightedCoordinates ρ ho hd hs hρ q.1)

private theorem linear_embeddedCoordinates (ρ : PartitionOfUnity ℕ B univ)
    {W : ℕ → BundleChart n E → Set B} (hd : ∀ k, Pairwise (Disjoint on W k))
    (hs : ∀ k i, W k i ⊆ i.val.baseSet) (b : B) :
    IsLinearMap ℝ (fun v : E b ↦ embeddedCoordinates ρ W ⟨b, v⟩) := by
  constructor
  · intro v w
    funext j
    change embeddedCoordinates ρ W ⟨b, v + w⟩ j =
      embeddedCoordinates ρ W ⟨b, v⟩ j + embeddedCoordinates ρ W ⟨b, w⟩ j
    unfold embeddedCoordinates
    cases Encodable.decode₂ (ℕ × Fin n) j with
    | none => exact (zero_add (0 : ℝ)).symm
    | some q => exact congrFun ((linear_weightedCoordinates ρ hd hs b q.1).map_add v w) q.2
  · intro c v
    funext j
    change embeddedCoordinates ρ W ⟨b, c • v⟩ j = c * embeddedCoordinates ρ W ⟨b, v⟩ j
    unfold embeddedCoordinates
    cases Encodable.decode₂ (ℕ × Fin n) j with
    | none => exact (mul_zero c).symm
    | some q => exact congrFun ((linear_weightedCoordinates ρ hd hs b q.1).map_smul c v) q.2

private theorem injective_embeddedCoordinates (ρ : PartitionOfUnity ℕ B univ)
    {W : ℕ → BundleChart n E → Set B} (hd : ∀ k, Pairwise (Disjoint on W k))
    (hs : ∀ k i, W k i ⊆ i.val.baseSet)
    (hρ : ρ.IsSubordinate (fun k ↦ ⋃ i, W k i)) (b : B) :
    Injective (fun v : E b ↦ embeddedCoordinates ρ W ⟨b, v⟩) := by
  intro v w hvw
  apply injective_weightedCoordinates ρ hd hs hρ b
  funext k j
  have h := congrFun hvw (Encodable.encode (k, j))
  simpa only [embeddedCoordinates, Encodable.decode₂_encode, Option.map_some,
    Option.getD_some] using h

omit [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [VectorBundle ℝ (Fin n → ℝ) E] in
private theorem eventually_embeddedCoordinates_finite (ρ : PartitionOfUnity ℕ B univ)
    (W : ℕ → BundleChart n E → Set B) (b : B) :
    ∃ N : ℕ, ∀ᶠ x in 𝓝 b, ∀ (v : E x) (j : ℕ), N ≤ j →
      embeddedCoordinates ρ W ⟨x, v⟩ j = 0 := by
  let S : Finset (ℕ × Fin n) := (ρ.fintsupport b).product Finset.univ
  let T := S.image Encodable.encode
  let N := T.sup id + 1
  refine ⟨N, (ρ.eventually_finsupport_subset b).mono ?_⟩
  intro x hx v j hj
  unfold embeddedCoordinates
  cases h : Encodable.decode₂ (ℕ × Fin n) j with
  | none => rfl
  | some q =>
    change weightedCoordinates ρ W ⟨x, v⟩ q.1 q.2 = 0
    have h0 : ρ q.1 x = 0 := by
      by_contra hn
      have hq : q ∈ S := Finset.mem_product.mpr
        ⟨hx ((ρ.mem_finsupport x).mpr hn), Finset.mem_univ _⟩
      have hT : j ∈ T :=
        Encodable.decode₂_eq_some.mp h ▸ Finset.mem_image_of_mem Encodable.encode hq
      have hle : j ≤ T.sup id := Finset.le_sup (f := id) hT
      omega
    simp [weightedCoordinates, h0]

private theorem exists_numerableEmbedding [T2Space B] [CWComplex (univ : Set B)] :
    ∃ J : Bundle.TotalSpace (Fin n → ℝ) E → (ℕ → ℝ), Continuous J ∧
      (∀ b, IsLinearMap ℝ (fun v : E b ↦ J ⟨b, v⟩)) ∧
      (∀ b, Injective (fun v : E b ↦ J ⟨b, v⟩)) ∧
      ∀ b, ∃ N : ℕ, ∀ᶠ x in 𝓝 b, ∀ (v : E x) (j : ℕ), N ≤ j → J ⟨x, v⟩ j = 0 := by
  let U : BundleChart n E → Set B := fun i ↦ i.val.baseSet
  have hu : (⋃ i, U i) = univ := by
    apply eq_univ_of_forall
    intro b
    exact mem_iUnion.mpr ⟨⟨trivializationAt (Fin n → ℝ) E b, inferInstance⟩,
      FiberBundle.mem_baseSet_trivializationAt' b⟩
  obtain ⟨ρ, W, ho, hd, hs, hρ⟩ := cwBundleNumerable B U (fun i ↦ i.val.open_baseSet) hu
  exact ⟨embeddedCoordinates ρ W, continuous_embeddedCoordinates ρ ho hd hs hρ,
    linear_embeddedCoordinates ρ hd hs, injective_embeddedCoordinates ρ hd hs hρ,
    eventually_embeddedCoordinates_finite ρ W⟩

private theorem exists_localImageMatrix
    (J : Bundle.TotalSpace (Fin n → ℝ) E → (ℕ → ℝ)) (hJ : Continuous J)
    (hl : ∀ b, IsLinearMap ℝ (fun v : E b ↦ J ⟨b, v⟩))
    (hi : ∀ b, Injective (fun v : E b ↦ J ⟨b, v⟩))
    (b : B) {N : ℕ}
    (hN : ∀ᶠ x in 𝓝 b, ∀ (v : E x) (j : ℕ), N ≤ j → J ⟨x, v⟩ j = 0) :
    ∃ (U : Set B) (_ : IsOpen U) (_ : b ∈ U) (c : BundleChart n E)
      (hc : U ⊆ c.val.baseSet) (F : U → Matrix (Fin N) (Fin n) ℝ),
      Continuous F ∧ (∀ x, Injective (F x).mulVec) ∧
      ∀ (x : U) (v : E x.val),
        zeroExtend (F x *ᵥ (c.val.linearEquivAt ℝ x.val (hc x.prop)) v) = J ⟨x.val, v⟩ := by
  let c := trivializationAt (Fin n → ℝ) E b
  obtain ⟨V, hV, hVo, hb⟩ := mem_nhds_iff.mp hN
  let U := V ∩ c.baseSet
  have hc : U ⊆ c.baseSet := inter_subset_right
  let L (x : U) : (Fin n → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
    ((LinearMap.funLeft ℝ ℝ (fun j : Fin N ↦ j.val)).comp (hl x.val).mk').comp
      (c.linearEquivAt ℝ x.val (hc x.prop)).symm.toLinearMap
  let F (x : U) := LinearMap.toMatrix' (L x)
  have hformula (x : U) (v : Fin n → ℝ) :
      F x *ᵥ v = fun j ↦ J ⟨x.val, c.symm x.val v⟩ j.val := by
    change (Matrix.toLin' (LinearMap.toMatrix' (L x))) v = _
    rw [Matrix.toLin'_toMatrix']
    rfl
  have hext (x : U) (v : Fin n → ℝ) :
      zeroExtend (F x *ᵥ v) = J ⟨x.val, c.symm x.val v⟩ := by
    funext j
    by_cases hj : j < N
    · simp only [zeroExtend, dite_eq_left hj, hformula]
    · simp only [zeroExtend, dite_eq_right hj]
      exact (hV x.prop.1 _ _ (Nat.le_of_not_gt hj)).symm
  refine ⟨U, hVo.inter c.open_baseSet, ⟨hb, FiberBundle.mem_baseSet_trivializationAt' b⟩,
    ⟨c, inferInstance⟩, hc, F, ?_, ?_, ?_⟩
  · apply continuous_matrix
    intro i j
    have hsec : Continuous (fun x : U ↦
        (⟨x.val, c.symm x.val (Pi.single j 1)⟩ : Bundle.TotalSpace (Fin n → ℝ) E)) :=
      (c.continuousOn_symm.comp_continuous (continuous_subtype_val.prodMk continuous_const)
        (fun x ↦ ⟨hc x.prop, mem_univ _⟩))
    apply ((continuous_apply i.val).comp (hJ.comp hsec)).congr
    intro x
    rw [show F x i j = L x (Pi.single j 1) i from LinearMap.toMatrix'_apply _ _ _]
    rfl
  · intro x v w hvw
    have h := congrArg zeroExtend hvw
    rw [hext, hext] at h
    have hs := hi x.val h
    exact (c.linearEquivAt ℝ x.val (hc x.prop)).symm.injective hs
  · intro x v
    rw [hext, ← Bundle.Trivialization.linearEquivAt_symm_apply (R := ℝ) c x.val (hc x.prop),
      LinearEquiv.symm_apply_apply]

private theorem exists_frameVectors_of_numerableEmbedding
    (J : Bundle.TotalSpace (Fin n → ℝ) E → (ℕ → ℝ)) (hJ : Continuous J)
    (hl : ∀ b, IsLinearMap ℝ (fun v : E b ↦ J ⟨b, v⟩))
    (hi : ∀ b, Injective (fun v : E b ↦ J ⟨b, v⟩))
    (hb : ∀ b, ∃ N : ℕ, ∀ᶠ x in 𝓝 b, ∀ (v : E x) (j : ℕ), N ≤ j → J ⟨x, v⟩ j = 0)
    (b : B) :
    ∃ A : Frames n, frameVectors A = range (fun v : E b ↦ J ⟨b, v⟩) := by
  obtain ⟨N, hN⟩ := hb b
  obtain ⟨U, ho, hu, c, hc, F, hF, hFi, hfe⟩ := exists_localImageMatrix J hJ hl hi b hN
  let x : U := ⟨b, hu⟩
  let e := c.val.linearEquivAt ℝ b (hc hu)
  exact ⟨ofStage (includeFrame n) N (imageFrame (F x) (hFi x)),
    imageFrame_vectors_of_chart (F x) (hFi x) e.toEquiv _ (hfe x)⟩

private theorem exists_imageClassifyingMap
    (J : Bundle.TotalSpace (Fin n → ℝ) E → (ℕ → ℝ)) (hJ : Continuous J)
    (hl : ∀ b, IsLinearMap ℝ (fun v : E b ↦ J ⟨b, v⟩))
    (hi : ∀ b, Injective (fun v : E b ↦ J ⟨b, v⟩))
    (hb : ∀ b, ∃ N : ℕ, ∀ᶠ x in 𝓝 b, ∀ (v : E x) (j : ℕ), N ≤ j → J ⟨x, v⟩ j = 0) :
    ∃ (f : C(B, BO n)) (A : B → Frames n), (∀ b, span n (A b) = f b) ∧
      ∀ b, frameVectors (A b) = range (fun v : E b ↦ J ⟨b, v⟩) := by
  choose A hA using exists_frameVectors_of_numerableEmbedding J hJ hl hi hb
  refine ⟨⟨fun x ↦ span n (A x), ?_⟩, A, fun _ ↦ rfl, hA⟩
  apply continuous_iff_continuousAt.2
  intro b
  obtain ⟨N, hN⟩ := hb b
  obtain ⟨U, ho, hu, c, hc, F, hF, hFi, hfe⟩ := exists_localImageMatrix J hJ hl hi b hN
  have hloc : Continuous (fun x : U ↦ span n (A x.val)) := by
    apply ((isQuotientMap_span n).continuous.comp
      ((continuousOfStage N).comp (continuous_imageFrame hF hFi))).congr
    intro x
    apply span_eq_of_frameVectors
    rw [hA]
    exact imageFrame_vectors_of_chart (F x) (hFi x)
      (c.val.linearEquivAt ℝ x.val (hc x.prop)).toEquiv _ (hfe x)
  exact ((continuousOn_iff_continuous_domRestrict.mpr hloc) b hu).continuousAt
    (ho.mem_nhds hu)

private theorem continuous_universalVector (n : ℕ) : Continuous (universalVector n) := by
  apply (continuousLimit_iff _).2
  intro N
  exact continuous_zeroExtend.comp (continuous_snd.comp continuous_subtype_val)

/-- A locally finite coordinate embedding gives a homeomorphism onto the actual pullback. -/
private theorem exists_classifiedBy [T2Space B] [CWComplex (univ : Set B)] :
    ∃ f : C(B, BO n), IsClassifiedBy E f := by
  obtain ⟨J, hJ, hl, hi, hb⟩ := exists_numerableEmbedding (E := E) (n := n)
  obtain ⟨f, A, hA, hR⟩ := exists_imageClassifyingMap J hJ hl hi hb
  have hw (p : Bundle.TotalSpace (Fin n → ℝ) E) :
      ∃ v, universalVector n (evalFrame (A p.proj, v)) = J p := by
    have hp : J p ∈ frameVectors (A p.proj) := by
      rw [hR]
      exact ⟨p.snd, by cases p; rfl⟩
    exact hp
  let liftJ (p : Bundle.TotalSpace (Fin n → ℝ) E) : UniversalTotal n :=
    evalFrame (A p.proj, (hw p).choose)
  have hp (p : Bundle.TotalSpace (Fin n → ℝ) E) : universalProjection n (liftJ p) = f p.proj :=
    (projection_evalFrame _).trans (hA p.proj)
  have hv (p : Bundle.TotalSpace (Fin n → ℝ) E) : universalVector n (liftJ p) = J p :=
    (hw p).choose_spec
  let g (p : Bundle.TotalSpace (Fin n → ℝ) E) : UniversalPullback f :=
    ⟨(p.proj, liftJ p), hp p⟩
  have hg : Bijective g := by
    constructor
    · rintro ⟨x, v⟩ ⟨y, w⟩ he
      have hxy := congrArg (fun q : UniversalPullback f ↦ q.val.1) he
      change x = y at hxy
      subst y
      have hvec := congrArg (fun q : UniversalPullback f ↦ universalVector n q.val.2) he
      change universalVector n (liftJ ⟨x, v⟩) = universalVector n (liftJ ⟨x, w⟩) at hvec
      rw [hv, hv] at hvec
      rw [hi x hvec]
    · intro q
      obtain ⟨v, hq⟩ := exists_vectorInFrame (A q.val.1) q.val.2
        (q.property.trans (hA q.val.1).symm)
      have hr : universalVector n q.val.2 ∈ frameVectors (A q.val.1) :=
        ⟨v, congrArg (universalVector n) hq⟩
      rw [hR] at hr
      obtain ⟨w, hw⟩ := hr
      refine ⟨⟨q.val.1, w⟩, Subtype.ext (Prod.ext rfl ?_)⟩
      exact universalVector_injective_over ((hp _).trans q.property.symm) ((hv _).trans hw)
  let e := Equiv.ofBijective g hg
  have hπ : Continuous (Bundle.TotalSpace.proj (F := Fin n → ℝ) (E := E)) :=
    FiberBundle.continuous_proj _ _
  have hπ' : Continuous (fun q : UniversalPullback f ↦ q.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have hform (q : UniversalPullback f) : (e.symm q).proj = q.val.1 :=
    congrArg (fun r : UniversalPullback f ↦ r.val.1) (e.apply_symm_apply q)
  have hvec (q : UniversalPullback f) : J (e.symm q) = universalVector n q.val.2 := by
    rw [← hv (e.symm q)]
    exact congrArg (fun r : UniversalPullback f ↦ universalVector n r.val.2)
      (e.apply_symm_apply q)
  have hforward : Continuous liftJ := by
    apply continuous_iff_continuousAt.2
    intro p
    obtain ⟨N, hN⟩ := hb p.proj
    obtain ⟨U, ho, hu, c, hc, F, hF, hFi, hfe⟩ :=
      exists_localImageMatrix J hJ hl hi p.proj hN
    let V := Bundle.TotalSpace.proj (F := Fin n → ℝ) (E := E) ⁻¹' U
    have hVo : IsOpen V := ho.preimage hπ
    let base (q : V) : U := ⟨q.val.proj, q.prop⟩
    let C (q : V) := (c.val q.val).2
    let D (x : U) := CFC.sqrt ((F x)ᵀ * F x)
    let L (q : V) := evalFrame (ofStage (includeFrame n) N (imageFrame (F (base q)) (hFi (base q))),
      D (base q) *ᵥ C q)
    have hbase : Continuous base := (hπ.comp continuous_subtype_val).subtype_mk _
    have hC : Continuous C := continuous_snd.comp
      (c.val.continuousOn.comp_continuous continuous_subtype_val (fun q ↦ by
        rw [c.val.source_eq]
        exact hc q.prop))
    have hD : Continuous D := CFC.continuousOn_sqrt.comp_continuous
      (hF.matrix_transpose.matrix_mul hF) (fun x ↦ gram_nonnegative (F x))
    have hL : Continuous L :=
      (isQuotientMap_evalFrame n).continuous.comp
        (((continuousOfStage N).comp ((continuous_imageFrame hF hFi).comp hbase)).prodMk
          ((hD.comp hbase).matrix_mulVec hC))
    have hloc (q : V) : L q = liftJ q.val := by
      let x := base q
      have hR' : frameVectors (ofStage (includeFrame n) N (imageFrame (F x) (hFi x))) =
          frameVectors (A x.val) := by
        rw [hR]
        exact imageFrame_vectors_of_chart (F x) (hFi x)
          (c.val.linearEquivAt ℝ x.val (hc x.prop)).toEquiv _ (hfe x)
      apply universalVector_injective_over
      · exact (projection_evalFrame _).trans ((span_eq_of_frameVectors hR').trans
          ((hA x.val).trans (hp q.val).symm))
      · rw [hv]
        change zeroExtend ((imageFrame (F x) (hFi x)).val *ᵥ (D x *ᵥ C q)) = J q.val
        rw [imageFrame_coord]
        exact hfe x q.val.snd
    have hcont : Continuous (fun q : V ↦ liftJ q.val) := hL.congr hloc
    exact ((continuousOn_iff_continuous_domRestrict.mpr hcont) p hu).continuousAt
      (hVo.mem_nhds hu)
  have hback : Continuous e.symm := by
    apply continuous_iff_continuousAt.2
    intro p
    obtain ⟨N, hN⟩ := hb p.val.1
    obtain ⟨U, ho, hu, c, hc, F, hF, hFi, hfe⟩ :=
      exists_localImageMatrix J hJ hl hi p.val.1 hN
    let V := (fun q : UniversalPullback f ↦ q.val.1) ⁻¹' U
    have hVo : IsOpen V := ho.preimage hπ'
    let base (q : V) : U := ⟨q.val.val.1, q.prop⟩
    -- The left inverse of the local full-column-rank matrix recovers the fiber coordinate.
    let K (x : U) := ((F x)ᵀ * F x)⁻¹ * (F x)ᵀ
    let w (q : V) (j : Fin N) := universalVector n q.val.val.2 j.val
    let L (q : V) : Bundle.TotalSpace (Fin n → ℝ) E :=
      ⟨(base q).val, c.val.symm (base q).val (K (base q) *ᵥ w q)⟩
    have hbase : Continuous base := (hπ'.comp continuous_subtype_val).subtype_mk _
    have hK : Continuous K :=
      (continuousInverseOn (hF.matrix_transpose.matrix_mul hF)
        (fun x ↦ (gram_isUnit (F x) (hFi x)).ne_zero)).matrix_mul hF.matrix_transpose
    have hw' : Continuous w := continuous_pi fun j ↦
      (continuous_apply j.val).comp ((continuous_universalVector n).comp
        ((continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val))
    have hL : Continuous L := c.val.continuousOn_symm.comp_continuous
      ((continuous_subtype_val.comp hbase).prodMk ((hK.comp hbase).matrix_mulVec hw'))
      (fun q ↦ ⟨hc q.prop, mem_univ _⟩)
    have hloc (q : V) : L q = e.symm q.val := by
      have h := hform q.val
      have hqv := hvec q.val
      generalize e.symm q.val = z at h hqv ⊢
      obtain ⟨x, v⟩ := z
      change x = q.val.val.1 at h
      subst x
      let b := base q
      let l := c.val.linearEquivAt ℝ b.val (hc b.prop)
      have hw'' : w q = F b *ᵥ l v := by
        funext j
        have hv' := congrFun (hqv.symm.trans (hfe b v).symm) j.val
        simpa only [zeroExtend, dite_eq_left j.isLt] using hv'
      have hcoord : K b *ᵥ w q = l v := by
        rw [hw'', Matrix.mulVec_mulVec]
        change (((F b)ᵀ * F b)⁻¹ * (F b)ᵀ * F b) *ᵥ l v = l v
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (gram_isUnit (F b) (hFi b)), Matrix.one_mulVec]
      change (⟨b.val, c.val.symm b.val (K b *ᵥ w q)⟩ : Bundle.TotalSpace (Fin n → ℝ) E) = _
      rw [hcoord, ← Bundle.Trivialization.linearEquivAt_symm_apply (R := ℝ) c.val b.val (hc b.prop)]
      exact congrArg (Bundle.TotalSpace.mk b.val) (l.symm_apply_apply v)
    have hcont : Continuous (fun q : V ↦ e.symm q.val) := hL.congr hloc
    exact ((continuousOn_iff_continuous_domRestrict.mpr hcont) p hu).continuousAt
      (hVo.mem_nhds hu)
  refine ⟨f, ⟨⟨e, (hπ.prodMk hforward).subtype_mk _, hback⟩, fun _ ↦ rfl, ?_⟩⟩
  intro b
  change IsLinearMap ℝ (fun v : E b ↦ universalVector n (liftJ ⟨b, v⟩))
  simp_rw [hv]
  exact hl b

open private characteristic exists_characteristic_preimage cw_isClosed
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalClassifying_CWNumerability
open private finiteSpan_surjective from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UniversalClassifying_Core

/-- The CW quotient tests continuity after product with the compact interval. -/
private theorem continuous_of_characteristic_prod [T2Space B] [CWComplex (univ : Set B)]
    {Y : Type} [TopologicalSpace Y] (H : I × B → Y)
    (h : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] (a : C(X, B)),
      Continuous (fun p : I × X ↦ H (p.1, a p.2))) :
    Continuous H := by
  let Cells := Σ d : ℕ, RelCWComplex.cell (univ : Set B) d
  let D (s : Cells) := Metric.closedBall (0 : Fin s.1 → ℝ) 1
  let q (p : Σ s : Cells, D s) := characteristic p.1.1 p.1.2 p.2
  have hq : IsQuotientMap q := by
    apply (isQuotientMap_iff_isClosed).mpr
    refine ⟨?_, fun S ↦ ⟨?_, ?_⟩⟩
    · intro b
      obtain ⟨d, j, y, hy⟩ := exists_characteristic_preimage b
      exact ⟨⟨⟨d, j⟩, y⟩, hy⟩
    · exact fun hS ↦ hS.preimage (continuous_sigma fun (s : Cells) ↦ (characteristic s.1 s.2).continuous)
    · intro hS
      apply cw_isClosed S
      intro d j
      exact hS.preimage (continuous_sigmaMk (i := (⟨d, j⟩ : Cells)))
  apply hq.continuous_lift_prod_right
  let G (x : Σ s : Cells, D s) : C(I, Y) := ⟨fun t ↦ H (t, q x), by
    let : CompactSpace (D x.1) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact (h _ (characteristic x.1.1 x.1.2)).comp (continuous_id.prodMk continuous_const)⟩
  have hG : Continuous G := by
    apply continuous_sigma
    intro s
    let : CompactSpace (D s) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact ContinuousMap.continuous_of_continuous_uncurry _ ((h _ (characteristic s.1 s.2)).comp continuous_swap)
  exact (ContinuousMap.continuous_uncurry_of_continuous ⟨G, hG⟩).comp continuous_swap

private theorem exists_imageMap_on_compactTest
    (J : I → Bundle.TotalSpace (Fin n → ℝ) E → (ℕ → ℝ))
    (hJ : Continuous (uncurry J))
    (hl : ∀ t b, IsLinearMap ℝ (fun v : E b ↦ J t ⟨b, v⟩))
    (hi : ∀ t b, Injective (fun v : E b ↦ J t ⟨b, v⟩))
    {X : Type} [TopologicalSpace X] (a : C(X, B)) (N : ℕ)
    (hN : ∀ (t : I) (x : X) (v : E (a x)) j, N ≤ j → J t ⟨a x, v⟩ j = 0) :
    ∃ (f : C(I × X, BO n)) (A : I × X → Frames n),
      (∀ p, span n (A p) = f p) ∧
      ∀ p, frameVectors (A p) = range (fun v : E (a p.2) ↦ J p.1 ⟨a p.2, v⟩) := by
  let a' : C(I × X, B) := ⟨fun p ↦ a p.2, a.continuous.comp continuous_snd⟩
  let J' (p : Bundle.TotalSpace (Fin n → ℝ) ((a' : I × X → B) *ᵖ E)) :=
    J p.proj.1 (Bundle.Pullback.lift a' p)
  have hj : Continuous J' := hJ.comp
    (((continuous_fst : Continuous (Prod.fst : I × X → I)).comp
      (Pullback.continuous_proj _ _ _)).prodMk (Pullback.continuous_lift _ _ _))
  exact exists_imageClassifyingMap J' hj (fun p ↦ hl p.1 (a p.2)) (fun p ↦ hi p.1 (a p.2))
    (fun _ ↦ ⟨N, Eventually.of_forall (fun p ↦ hN p.1 p.2)⟩)

private theorem exists_imageHomotopy [T2Space B] [CWComplex (univ : Set B)]
    (J : I → Bundle.TotalSpace (Fin n → ℝ) E → (ℕ → ℝ))
    (hJ : Continuous (uncurry J))
    (hl : ∀ t b, IsLinearMap ℝ (fun v : E b ↦ J t ⟨b, v⟩))
    (hi : ∀ t b, Injective (fun v : E b ↦ J t ⟨b, v⟩))
    (hb : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] (a : C(X, B)),
      ∃ N : ℕ, ∀ (t : I) (x : X) (v : E (a x)) j, N ≤ j → J t ⟨a x, v⟩ j = 0) :
    ∃ (H : C(I × B, BO n)) (A : I × B → Frames n), (∀ p, span n (A p) = H p) ∧
      ∀ p, frameVectors (A p) = range (fun v : E p.2 ↦ J p.1 ⟨p.2, v⟩) := by
  have hex (p : I × B) : ∃ A : Frames n,
      frameVectors A = range (fun v : E p.2 ↦ J p.1 ⟨p.2, v⟩) := by
    let a := ContinuousMap.const Unit p.2
    obtain ⟨N, hN⟩ := hb Unit a
    obtain ⟨_, A, _, hA⟩ := exists_imageMap_on_compactTest J hJ hl hi a N hN
    exact ⟨A (p.1, ()), hA (p.1, ())⟩
  choose A hA using hex
  refine ⟨⟨fun p ↦ span n (A p), ?_⟩, A, fun _ ↦ rfl, hA⟩
  apply continuous_of_characteristic_prod
  intro X _ _ a
  obtain ⟨N, hN⟩ := hb X a
  obtain ⟨f, D, hD, hR⟩ := exists_imageMap_on_compactTest J hJ hl hi a N hN
  apply f.continuous.congr
  intro p
  exact (hD p).symm.trans (span_eq_of_frameVectors ((hR p).trans (hA (p.1, a p.2)).symm))

private def pullbackCoordinates {f : C(B, BO n)}
    (e : Bundle.TotalSpace (Fin n → ℝ) E ≃ₜ UniversalPullback f)
    (p : Bundle.TotalSpace (Fin n → ℝ) E) : ℕ → ℝ :=
  universalVector n (e p).val.2

omit [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle (Fin n → ℝ) E] [VectorBundle ℝ (Fin n → ℝ) E] in
private theorem continuous_pullbackCoordinates {f : C(B, BO n)}
    (e : Bundle.TotalSpace (Fin n → ℝ) E ≃ₜ UniversalPullback f) :
    Continuous (pullbackCoordinates e) :=
  (continuous_universalVector n).comp ((continuous_snd.comp continuous_subtype_val).comp e.continuous)

omit [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle (Fin n → ℝ) E] [VectorBundle ℝ (Fin n → ℝ) E] in
private theorem pullbackCoordinates_range {f : C(B, BO n)}
    (e : Bundle.TotalSpace (Fin n → ℝ) E ≃ₜ UniversalPullback f)
    (he : ∀ p, (e p).val.1 = p.proj) (b : B) {A : Frames n} (hA : span n A = f b) :
    range (fun v : E b ↦ pullbackCoordinates e ⟨b, v⟩) = frameVectors A := by
  ext z
  constructor
  · rintro ⟨v, rfl⟩
    let q := e ⟨b, v⟩
    have hq : universalProjection n q.val.2 = span n A := q.property.trans
      ((congrArg f (he ⟨b, v⟩)).trans hA.symm)
    obtain ⟨w, hw⟩ := exists_vectorInFrame A q.val.2 hq
    exact ⟨w, congrArg (universalVector n) hw⟩
  · rintro ⟨v, rfl⟩
    let q : UniversalPullback f := ⟨(b, evalFrame (A, v)), (projection_evalFrame _).trans hA⟩
    obtain ⟨⟨x, w⟩, hw⟩ := e.surjective q
    have hx : x = b := (he ⟨x, w⟩).symm.trans
      (congrArg (fun p : UniversalPullback f ↦ p.val.1) hw)
    subst x
    exact ⟨w, congrArg (fun p : UniversalPullback f ↦ universalVector n p.val.2) hw⟩

omit [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle (Fin n → ℝ) E] [VectorBundle ℝ (Fin n → ℝ) E] in
private theorem pullbackCoordinates_injective {f : C(B, BO n)}
    (e : Bundle.TotalSpace (Fin n → ℝ) E ≃ₜ UniversalPullback f)
    (he : ∀ p, (e p).val.1 = p.proj) (b : B) :
    Injective (fun v : E b ↦ pullbackCoordinates e ⟨b, v⟩) := by
  intro v w hv
  have hp := (he ⟨b, v⟩).trans (he ⟨b, w⟩).symm
  have hz := universalVector_injective_over
    ((e ⟨b, v⟩).property.trans ((congrArg f hp).trans (e ⟨b, w⟩).property.symm)) hv
  exact Bundle.TotalSpace.mk_injective b (e.injective (Subtype.ext (Prod.ext hp hz)))

omit [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle (Fin n → ℝ) E] [VectorBundle ℝ (Fin n → ℝ) E] in
private theorem pullbackCoordinates_compactSupport {f : C(B, BO n)}
    (e : Bundle.TotalSpace (Fin n → ℝ) E ≃ₜ UniversalPullback f)
    (he : ∀ p, (e p).val.1 = p.proj)
    (X : Type) [TopologicalSpace X] [CompactSpace X] (a : C(X, B)) :
    ∃ N : ℕ, ∀ (x : X) (v : E (a x)) j, N ≤ j → pullbackCoordinates e ⟨a x, v⟩ j = 0 := by
  obtain ⟨N, f', hf'⟩ := finiteStageBO n X (f.comp a)
  refine ⟨N, ?_⟩
  intro x v j hj
  obtain ⟨A, hA⟩ := finiteSpan_surjective n N (f' x)
  have hspan : span n (ofStage (includeFrame n) N A) = f (a x) :=
    (congrArg (ofStage (coordinateInclusion n) N) hA).trans (hf' x)
  have hv := mem_range_self (f := fun v : E (a x) ↦ pullbackCoordinates e ⟨a x, v⟩) v
  rw [pullbackCoordinates_range e he (a x) hspan] at hv
  obtain ⟨w, hw⟩ := hv
  rw [← hw]
  change zeroExtend (A.val *ᵥ w) j = 0
  rw [zeroExtend, dite_eq_right (Nat.not_lt_of_ge hj)]

private def tagCoordinates (r : ℕ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun v j := if j % 2 = r then v (j / 2) else 0
  map_add' v w := by
    funext j
    by_cases h : j % 2 = r <;> simp [h]
  map_smul' c v := by
    funext j
    by_cases h : j % 2 = r <;> simp [h]

private theorem continuous_tagCoordinates (r : ℕ) : Continuous (tagCoordinates r) := by
  apply continuous_pi
  intro j
  by_cases h : j % 2 = r
  · simpa only [tagCoordinates, LinearMap.coe_mk, AddHom.coe_mk, ite_eq_left h] using
      (continuous_apply (j / 2) : Continuous fun v : ℕ → ℝ ↦ v (j / 2))
  · simpa only [tagCoordinates, LinearMap.coe_mk, AddHom.coe_mk, ite_eq_right h] using
      (continuous_const : Continuous fun _ : ℕ → ℝ ↦ (0 : ℝ))

private theorem tagCoordinates_apply_slot {r : ℕ} (hr : r < 2) (v : ℕ → ℝ) (j : ℕ) :
    tagCoordinates r v (2 * j + r) = v j := by
  change (if (2 * j + r) % 2 = r then v ((2 * j + r) / 2) else 0) = v j
  rw [ite_eq_left (by omega), show (2 * j + r) / 2 = j by omega]

private theorem tagCoordinates_apply_other {r s : ℕ} (hs : s < 2)
    (hrs : r ≠ s) (v : ℕ → ℝ) (j : ℕ) :
    tagCoordinates r v (2 * j + s) = 0 := by
  change (if (2 * j + s) % 2 = r then v ((2 * j + s) / 2) else 0) = 0
  rw [ite_eq_right (by omega)]

private def interpolate {D : Type} (J K : D → (ℕ → ℝ)) (t : I) (p : D) :=
  (1 - t.val) • J p + t.val • K p

private theorem continuous_interpolate {D : Type} [TopologicalSpace D]
    {J K : D → (ℕ → ℝ)} (hJ : Continuous J) (hK : Continuous K) :
    Continuous (uncurry (interpolate J K)) := by
  have ht : Continuous (fun p : I × D ↦ p.1.val) := continuous_subtype_val.comp continuous_fst
  exact ((continuous_const.sub ht).smul (hJ.comp continuous_snd)).add
    (ht.smul (hK.comp continuous_snd))

private theorem interpolate_zero {D : Type} (J K : D → (ℕ → ℝ)) (p : D) :
    interpolate J K 0 p = J p := by
  simp [interpolate]

private theorem interpolate_one {D : Type} (J K : D → (ℕ → ℝ)) (p : D) :
    interpolate J K 1 p = K p := by
  simp [interpolate]

/-- Moving a sequence to a residue class is injective throughout the linear interpolation. -/
private theorem interpolate_move_injective {r : ℕ} (hr : r < 2) (t : I) :
    Injective (interpolate id (tagCoordinates r) t) := by
  intro v w hvw
  by_cases ht : t = 1
  · subst t
    rw [interpolate_one, interpolate_one] at hvw
    funext j
    have h := congrFun hvw (2 * j + r)
    rwa [tagCoordinates_apply_slot hr, tagCoordinates_apply_slot hr] at h
  · have ht' : 1 - t.val ≠ 0 := sub_ne_zero.mpr (fun e ↦ ht (Subtype.ext e.symm))
    funext j
    have h := congrFun hvw j
    change (1 - t.val) * v j + t.val * tagCoordinates r v j =
      (1 - t.val) * w j + t.val * tagCoordinates r w j at h
    induction j using Nat.strong_induction_on with
    | h j ih =>
      change (1 - t.val) * v j + t.val * (if j % 2 = r then v (j / 2) else 0) =
        (1 - t.val) * w j + t.val * (if j % 2 = r then w (j / 2) else 0) at h
      by_cases hm : j % 2 = r
      · rw [ite_eq_left hm, ite_eq_left hm] at h
        obtain he | hlt := (Nat.div_le_self j 2).eq_or_lt
        · rw [he] at h
          linarith only [h]
        · rw [ih _ hlt (congrFun hvw _)] at h
          exact mul_left_cancel₀ ht' (add_right_cancel h)
      · rw [ite_eq_right hm, ite_eq_right hm, mul_zero, add_zero, add_zero] at h
        exact mul_left_cancel₀ ht' h

private theorem interpolate_tags_injective {D : Type}
    {J K : D → (ℕ → ℝ)} (hJ : Injective J) (hK : Injective K) (t : I) :
    Injective (interpolate (tagCoordinates 0 ∘ J) (tagCoordinates 1 ∘ K) t) := by
  intro v w hvw
  by_cases ht : t = 1
  · subst t
    rw [interpolate_one, interpolate_one] at hvw
    apply hK
    funext j
    have h := congrFun hvw (2 * j + 1)
    change tagCoordinates 1 (K v) (2 * j + 1) = tagCoordinates 1 (K w) (2 * j + 1) at h
    rwa [tagCoordinates_apply_slot (by decide), tagCoordinates_apply_slot (by decide)] at h
  · apply hJ
    funext j
    have h := congrFun hvw (2 * j + 0)
    change (1 - t.val) * tagCoordinates 0 (J v) (2 * j + 0) +
        t.val * tagCoordinates 1 (K v) (2 * j + 0) =
      (1 - t.val) * tagCoordinates 0 (J w) (2 * j + 0) +
        t.val * tagCoordinates 1 (K w) (2 * j + 0) at h
    rw [tagCoordinates_apply_slot (by decide), tagCoordinates_apply_slot (by decide),
      tagCoordinates_apply_other (by decide) (by decide),
      tagCoordinates_apply_other (by decide) (by decide), mul_zero, add_zero, add_zero] at h
    exact mul_left_cancel₀ (sub_ne_zero.mpr (fun e ↦ ht (Subtype.ext e.symm))) h

private theorem tagCoordinates_finite (r : ℕ) {N : ℕ} {v : ℕ → ℝ}
    (hv : ∀ j, N ≤ j → v j = 0) {j : ℕ} (hj : 2 * N ≤ j) :
    tagCoordinates r v j = 0 := by
  change (if j % 2 = r then v (j / 2) else 0) = 0
  rw [hv _ (by omega)]
  simp

private def HasFiniteSupportOnCompact (J : Bundle.TotalSpace (Fin n → ℝ) E → (ℕ → ℝ)) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] (a : C(X, B)),
    ∃ N : ℕ, ∀ (x : X) (v : E (a x)) j, N ≤ j → J ⟨a x, v⟩ j = 0

omit [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (Bundle.TotalSpace (Fin n → ℝ) E)]
  [FiberBundle (Fin n → ℝ) E] [VectorBundle ℝ (Fin n → ℝ) E] in
private theorem HasFiniteSupportOnCompact.tag {J : Bundle.TotalSpace (Fin n → ℝ) E → (ℕ → ℝ)}
    (hJ : HasFiniteSupportOnCompact J) (r : ℕ) :
    HasFiniteSupportOnCompact (tagCoordinates r ∘ J) := by
  intro X _ _ a
  obtain ⟨N, hN⟩ := hJ X a
  exact ⟨2 * N, fun x v _ hj ↦ tagCoordinates_finite r (hN x v) hj⟩

private theorem exists_interpolation [T2Space B] [CWComplex (univ : Set B)]
    {J K : Bundle.TotalSpace (Fin n → ℝ) E → (ℕ → ℝ)}
    (hJ : Continuous J) (hK : Continuous K)
    (hJl : ∀ b, IsLinearMap ℝ (fun v : E b ↦ J ⟨b, v⟩))
    (hKl : ∀ b, IsLinearMap ℝ (fun v : E b ↦ K ⟨b, v⟩))
    (hi : ∀ t b, Injective (fun v : E b ↦ interpolate J K t ⟨b, v⟩))
    (hJs : HasFiniteSupportOnCompact J) (hKs : HasFiniteSupportOnCompact K) :
    ∃ (H : C(I × B, BO n)) (A : I × B → Frames n), (∀ p, span n (A p) = H p) ∧
      (∀ b, frameVectors (A (0, b)) = range (fun v : E b ↦ J ⟨b, v⟩)) ∧
      (∀ b, frameVectors (A (1, b)) = range (fun v : E b ↦ K ⟨b, v⟩)) := by
  have hl (t : I) (b : B) :
      IsLinearMap ℝ (fun v : E b ↦ interpolate J K t ⟨b, v⟩) :=
    ((1 - t.val) • (hJl b).mk' + t.val • (hKl b).mk').isLinear
  have hs (X : Type) [TopologicalSpace X] [CompactSpace X] (a : C(X, B)) :
      ∃ N : ℕ, ∀ (t : I) (x : X) (v : E (a x)) j, N ≤ j →
        interpolate J K t ⟨a x, v⟩ j = 0 := by
    obtain ⟨M, hM⟩ := hJs X a
    obtain ⟨N, hN⟩ := hKs X a
    refine ⟨max M N, fun t x v j hj ↦ ?_⟩
    change (1 - t.val) * J ⟨a x, v⟩ j + t.val * K ⟨a x, v⟩ j = 0
    rw [hM x v j ((le_max_left _ _).trans hj), hN x v j ((le_max_right _ _).trans hj),
      mul_zero, mul_zero, add_zero]
  obtain ⟨H, A, hA, hR⟩ := exists_imageHomotopy (interpolate J K)
    (continuous_interpolate hJ hK) hl hi hs
  exact ⟨H, A, hA, fun b ↦ by simpa only [interpolate_zero] using hR (0, b),
    fun b ↦ by simpa only [interpolate_one] using hR (1, b)⟩

private theorem homotopic_of_classifiedBy [T2Space B] [CWComplex (univ : Set B)]
    {f g : C(B, BO n)} (hf : IsClassifiedBy E f) (hg : IsClassifiedBy E g) :
    f.Homotopic g := by
  obtain ⟨e, he, hel⟩ := hf
  obtain ⟨d, hd, hdl⟩ := hg
  let J := pullbackCoordinates e
  let K := pullbackCoordinates d
  have hj : Continuous J := continuous_pullbackCoordinates e
  have hk : Continuous K := continuous_pullbackCoordinates d
  have hji := pullbackCoordinates_injective e he
  have hki := pullbackCoordinates_injective d hd
  have hjs : HasFiniteSupportOnCompact J := pullbackCoordinates_compactSupport e he
  have hks : HasFiniteSupportOnCompact K := pullbackCoordinates_compactSupport d hd
  let J' := tagCoordinates 0 ∘ J
  let K' := tagCoordinates 1 ∘ K
  have hj' : Continuous J' := (continuous_tagCoordinates 0).comp hj
  have hk' : Continuous K' := (continuous_tagCoordinates 1).comp hk
  have hjl' (b : B) : IsLinearMap ℝ (fun v : E b ↦ J' ⟨b, v⟩) :=
    ((tagCoordinates 0).comp (hel b).mk').isLinear
  have hkl' (b : B) : IsLinearMap ℝ (fun v : E b ↦ K' ⟨b, v⟩) :=
    ((tagCoordinates 1).comp (hdl b).mk').isLinear
  -- Move the two embeddings to disjoint coordinate sets, then interpolate between them.
  obtain ⟨H₀, A₀, ha₀, h₀J, h₀J'⟩ := exists_interpolation hj hj' hel hjl'
    (fun t b ↦ (interpolate_move_injective (r := 0) (by decide) t).comp (hji b))
    hjs (hjs.tag 0)
  obtain ⟨H₁, A₁, ha₁, h₁K, h₁K'⟩ := exists_interpolation hk hk' hdl hkl'
    (fun t b ↦ (interpolate_move_injective (r := 1) (by decide) t).comp (hki b))
    hks (hks.tag 1)
  obtain ⟨H₂, A₂, ha₂, h₂J', h₂K'⟩ := exists_interpolation hj' hk' hjl' hkl'
    (fun t b ↦ interpolate_tags_injective (hji b) (hki b) t)
    (hjs.tag 0) (hks.tag 1)
  let f' : C(B, BO n) := ⟨fun b ↦ H₀ (1, b),
    H₀.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let g' : C(B, BO n) := ⟨fun b ↦ H₁ (1, b),
    H₁.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have h₀ : f.Homotopic f' := by
    refine ⟨⟨H₀, fun b ↦ ?_, fun _ ↦ rfl⟩⟩
    obtain ⟨A, hA⟩ := (isQuotientMap_span n).surjective (f b)
    exact (ha₀ (0, b)).symm.trans
      ((span_eq_of_frameVectors ((h₀J b).trans (pullbackCoordinates_range e he b hA))).trans hA)
  have h₁ : g.Homotopic g' := by
    refine ⟨⟨H₁, fun b ↦ ?_, fun _ ↦ rfl⟩⟩
    obtain ⟨A, hA⟩ := (isQuotientMap_span n).surjective (g b)
    exact (ha₁ (0, b)).symm.trans
      ((span_eq_of_frameVectors ((h₁K b).trans (pullbackCoordinates_range d hd b hA))).trans hA)
  have h₂ : f'.Homotopic g' := by
    refine ⟨⟨H₂, fun b ↦ ?_, fun b ↦ ?_⟩⟩
    · exact (ha₂ (0, b)).symm.trans
        ((span_eq_of_frameVectors ((h₂J' b).trans (h₀J' b).symm)).trans (ha₀ (1, b)))
    · exact (ha₂ (1, b)).symm.trans
        ((span_eq_of_frameVectors ((h₂K' b).trans (h₁K' b).symm)).trans (ha₁ (1, b)))
  exact h₀.trans (h₂.trans h₁.symm)

end NumerableEmbedding

theorem bundleClassificationProof :
    Specs.JointGeometry.GEO13_UniversalClassifying_Classification.bundleClassificationType := by
  intro n B _ _ _ E _ _ _ _ _ _
  obtain ⟨f, hf⟩ := exists_classifiedBy (E := E) (n := n)
  exact ⟨f, fun g ↦ ⟨homotopic_of_classifiedBy hf,
    fun h ↦ classifiedBy_transport hf (homotopicPullbacksProof n B f g h)⟩⟩

end
end JointGeometry.UniversalClassifying
