import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_05_Projection
import Mathlib.LinearAlgebra.Dimension.Finite

open Matrix BigOperators

namespace JointGeometry.GramProjection

private theorem cast_mulVec {E I : Type} [Fintype I]
    (A : Matrix E I ℚ) (x : I → ℚ) :
    realVector (A *ᵥ x) = realMatrix A *ᵥ realVector x := by
  funext i
  exact RingHom.map_mulVec (Rat.castHom ℝ) A x i

theorem independent_projection_formula : Expected.independent_projection_formula := by
  intro E I _ _ _ _ w hw A hA b y
  dsimp only
  let Dinv : Matrix I I ℚ := diagonal (fun i => (w i)⁻¹)
  let G := A * Dinv * Aᵀ
  let l := G⁻¹ *ᵥ (A *ᵥ y - b)
  let c := Dinv *ᵥ (Aᵀ *ᵥ l)
  have hDinv : Dinv.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_diagonal_of_self_adjoint _ (IsSelfAdjoint.all _))
      (fun x hx => ?_)
    simp only [dotProduct, star_trivial, Dinv, mulVec_diagonal]
    have hnonneg (i : I) : 0 ≤ x i * ((w i)⁻¹ * x i) := by
      rw [mul_left_comm]
      exact mul_nonneg (inv_pos.mpr (hw i)).le (mul_self_nonneg _)
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by simpa [funext_iff] using hx
    apply Finset.sum_pos' (fun i _ => hnonneg i)
    refine ⟨i, Finset.mem_univ _, ?_⟩
    rw [mul_left_comm]
    exact mul_pos (inv_pos.mpr (hw i)) (mul_self_pos.mpr hi)
  have hG : G.PosDef := by
    simpa only [G, conjTranspose_eq_transpose_of_trivial] using
      hDinv.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff.mpr hA)
  have hGl : G *ᵥ l = A *ᵥ y - b := by
    dsimp only [l]
    rw [mulVec_mulVec (A *ᵥ y - b) G G⁻¹, mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hG.isUnit),
      one_mulVec]
  have hc : A *ᵥ c = A *ᵥ y - b := by
    simpa only [c, ← mulVec_mulVec, G] using hGl
  change realMatrix A *ᵥ realVector (y - c) = realVector b ∧ _
  constructor
  · rw [← cast_mulVec, mulVec_sub, hc, sub_sub_cancel]
  · intro v hv
    have hh (i : I) :
        (w i : ℝ) * (realVector y i - realVector (y - c) i) =
          (realMatrix A)ᵀ.mulVec (realVector l) i := by
      have hq : w i * (y i - (y - c) i) = (Aᵀ *ᵥ l) i := by
        change w i * (y i - (y i - c i)) = _
        dsimp only [c, Dinv]
        rw [sub_sub_cancel, mulVec_diagonal, ← mul_assoc,
          mul_inv_cancel₀ (hw i).ne', one_mul]
      have hr := congrArg (Rat.castHom ℝ) hq
      change _ = (realMatrix (Aᵀ) *ᵥ realVector l) i
      rw [← cast_mulVec]
      change ((w i * (y i - (y i - c i)) : ℚ) : ℝ) = (((Aᵀ *ᵥ l) i : ℚ) : ℝ) at hr
      simpa only [realVector, Pi.sub_apply, Rat.cast_mul, Rat.cast_sub] using hr
    change (∑ i, (w i : ℝ) * (realVector y i - realVector (y - c) i) * v i) = 0
    simp_rw [hh, mul_comm _ (v _)]
    change v ⬝ᵥ ((realMatrix A)ᵀ *ᵥ realVector l) = 0
    rw [dotProduct_transpose_mulVec, hv, dotProduct_zero]

theorem empty_projection : Expected.empty_projection := by
  intro E I _ _ _ _ _ w A b y
  have he (x : E → ℚ) : x = 0 := funext fun i => isEmptyElim i
  dsimp only [projectionFormula]
  rw [he (A *ᵥ y - b), mulVec_zero, mulVec_zero, mulVec_zero, sub_zero]

private def assemble {K B : Type} {n : B → ℕ} (x : Entry n → K) : Blocks K n :=
  fun k => ⟨fun i j => if h : i ≤ j then x ⟨k, ⟨(i,j), h⟩⟩
      else x ⟨k, ⟨(j,i), le_of_not_ge h⟩⟩, Matrix.IsSymm.ext fun i j => by
    by_cases h : i = j
    · subst j
      rfl
    · rcases lt_or_gt_of_ne h with h' | h'
      · simp [h'.le, not_le.mpr h']
      · simp [h'.le, not_le.mpr h']⟩

@[simp] private theorem coordinates_assemble {K B : Type} {n : B → ℕ}
    (x : Entry n → K) : coordinates (assemble x) = x := by
  funext ⟨k, ⟨⟨i,j⟩, h⟩⟩
  simp [coordinates, assemble, h]

private theorem coordinates_injective {K B : Type} {n : B → ℕ} :
    Function.Injective (coordinates (K := K) (n := n)) := by
  intro X Y h
  funext k
  apply Subtype.ext
  ext i j
  by_cases hij : i ≤ j
  · exact congrFun h ⟨k, ⟨(i,j), hij⟩⟩
  · rw [← (X k).property.apply i j, ← (Y k).property.apply i j]
    exact congrFun h ⟨k, ⟨(j,i), le_of_not_ge hij⟩⟩

private def displacement {B : Type} {n : B → ℕ} (X Y : Blocks ℝ n) : Blocks ℝ n :=
  fun k => ⟨(X k).val - (Y k).val, Matrix.IsSymm.ext fun i j => by
    change (X k).val j i - (Y k).val j i = (X k).val i j - (Y k).val i j
    rw [← (X k).property.apply i j, ← (Y k).property.apply i j]⟩

private theorem sum_upper_entries {d : ℕ} (f : Fin d × Fin d → ℝ)
    (hf : ∀ i j, f (i,j) = f (j,i)) :
    (∑ p, f p) = ∑ p : UpperEntry d, (if p.val.1 = p.val.2 then 1 else 2) * f p.val := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin d × Fin d => p.1 ≤ p.2)]
  have hl :
      (∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => ¬ p.1 ≤ p.2), f p) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2), f p := by
    apply Finset.sum_bij (fun p _ => p.swap)
    · simp +contextual [not_le]
    · intro a _ b _ h
      exact Prod.swap_injective h
    · intro b hb
      exact ⟨b.swap, by simpa [not_le] using hb, Prod.swap_swap b⟩
    · rintro ⟨i,j⟩ _
      exact hf i j
  rw [hl, ← Finset.sum_subtype
    (Finset.univ.filter fun p : Fin d × Fin d => p.1 ≤ p.2)
    (fun p => by simp) (fun p => (if p.1 = p.2 then 1 else 2) * f p)]
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, Finset.sum_filter]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.le, h.ne, two_mul]
  · simp
  · simp [not_le.mpr h, not_lt.mpr h.le]

theorem frobenius_coordinates : Expected.frobenius_coordinates := by
  intro B _ n U V
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Fintype.sum_prod_type (f := fun p : Fin (n k) × Fin (n k) =>
    (U k).val p.1 p.2 * (V k).val p.1 p.2)]
  simpa [weight, coordinates, mul_assoc, apply_ite] using
    (sum_upper_entries (d := n k) (fun p => (U k).val p.1 p.2 * (V k).val p.1 p.2)
      (fun i j => by rw [(U k).property.apply j i, (V k).property.apply j i]))

/-- The feasibility and orthogonality characterization gives a nearest point for the
summed block Frobenius norm. This compares squared distances. -/
theorem IsFrobeniusProjection.minimizes_distance {B E : Type} [Fintype B] {n : B → ℕ}
    {A : Matrix E (Entry n) ℚ} {b : E → ℚ} {Y Q X : Blocks ℝ n}
    (hQ : IsFrobeniusProjection A b Y Q)
    (hX : realMatrix A *ᵥ coordinates X = realVector b) :
    (∑ k, ∑ i, ∑ j, ((Y k).val i j - (Q k).val i j)^2) ≤
      ∑ k, ∑ i, ∑ j, ((Y k).val i j - (X k).val i j)^2 := by
  have hsq :
      (∑ k, ∑ i, ∑ j, ((Y k).val i j - (X k).val i j)^2) =
      (∑ k, ∑ i, ∑ j, (((Y k).val i j - (Q k).val i j)^2 +
        ((X k).val i j - (Q k).val i j)^2 -
        2 * (((Y k).val i j - (Q k).val i j) * ((X k).val i j - (Q k).val i j)))) := by
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl (fun j _ => by ring)
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsq
  rw [hQ.2 X hX, mul_zero, sub_zero] at hsq
  rw [hsq]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg _)

private theorem weight_pos {B : Type} {n : B → ℕ} (p : Entry n) : 0 < weight p := by
  unfold weight
  split <;> decide

private theorem real_weight_pos {B : Type} {n : B → ℕ} (p : Entry n) :
    0 < (weight p : ℝ) := Rat.cast_pos.mpr (weight_pos p)

private theorem row_reduction {E I : Type} [Fintype I] (A : Matrix E I ℚ)
    (b : E → ℚ) {x₀ : I → ℝ} (hx₀ : realMatrix A *ᵥ x₀ = realVector b) :
    ∃ s : Set E, LinearIndependent ℚ (fun i : s => A.row i) ∧
      ∀ x : I → ℝ, (realMatrix A *ᵥ x = realVector b) ↔
        realMatrix (fun (i : s) j => A i j) *ᵥ x = realVector (fun i : s => b i) := by
  have he : LinearIndepOn ℚ A.row (∅ : Set E) := by simp
  obtain ⟨s, -, -, hspan, hs⟩ :=
    exists_linearIndepOn_extension he (Set.empty_subset (Set.univ : Set E))
  refine ⟨s, hs, fun x => ⟨fun hx => funext fun i => congrFun hx i.val, fun hx => ?_⟩⟩
  have hz : realMatrix (fun (i : s) j => A i j) *ᵥ (x - x₀) = 0 := by
    have hx₀' : realMatrix (fun (i : s) j => A i j) *ᵥ x₀ =
        realVector (fun i : s => b i) :=
      funext fun i => congrFun hx₀ i.val
    rw [mulVec_sub, hx, hx₀', sub_self]
  have hall : realMatrix A *ᵥ (x - x₀) = 0 := by
    funext i
    change realVector (A.row i) ⬝ᵥ (x - x₀) = 0
    have hi := hspan (Set.mem_image_of_mem A.row (Set.mem_univ i))
    refine Submodule.span_induction (p := fun a _ => realVector a ⬝ᵥ (x - x₀) = 0)
      (fun a ha => ?_) (by simp [realVector, dotProduct]) (fun a a' _ _ ha ha' => ?_)
      (fun r a _ ha => ?_) hi
    · obtain ⟨j, hj, rfl⟩ := ha
      exact congrFun hz ⟨j, hj⟩
    · have heq : realVector (a + a') = realVector a + realVector a' := by
        funext j
        exact Rat.cast_add _ _
      rw [heq, add_dotProduct, ha, ha', add_zero]
    · have heq : realVector (r • a) = (r : ℝ) • realVector a := by
        funext j
        exact Rat.cast_mul _ _
      rw [heq, smul_dotProduct, ha, smul_zero]
  rwa [mulVec_sub, hx₀, sub_eq_zero] at hall

theorem rational_frobenius_projection : Expected.rational_frobenius_projection := by
  classical
  intro B E _ n A b ⟨X₀, hX₀⟩ Y
  obtain ⟨s, hs, heq⟩ := row_reduction A b hX₀
  have : Finite s := hs.finite
  let _ : Fintype s := Fintype.ofFinite s
  let A' : Matrix s (Entry n) ℚ := fun i j => A i j
  let b' : s → ℚ := fun i => b i
  let z := projectionFormula weight A' b' (coordinates Y)
  let Q := assemble z
  have hQ : coordinates (realBlocks Q) = realVector z := by
    change realVector (coordinates Q) = _
    rw [show coordinates Q = z from coordinates_assemble z]
  obtain ⟨hfeas, horth⟩ := independent_projection_formula weight weight_pos A' hs b' (coordinates Y)
  change realMatrix A' *ᵥ realVector z = realVector b' at hfeas
  have hfull : realMatrix A *ᵥ coordinates (realBlocks Q) = realVector b :=
    (heq _).mpr (by rw [hQ]; exact hfeas)
  have hprojection : IsFrobeniusProjection A b (realBlocks Y) (realBlocks Q) := by
    refine ⟨hfull, fun X hX => ?_⟩
    change (∑ k, ∑ i, ∑ j, (displacement (realBlocks Y) (realBlocks Q) k).val i j *
      (displacement X (realBlocks Q) k).val i j) = 0
    rw [frobenius_coordinates]
    have ht : realMatrix A' *ᵥ (coordinates X - coordinates (realBlocks Q)) = 0 := by
      rw [mulVec_sub, (heq _).mp hX, (heq _).mp hfull, sub_self]
    have hh := horth _ ht
    change (∑ p : Entry n, (weight p : ℝ) *
      (realVector (coordinates Y) p - realVector z p) *
      (coordinates X p - coordinates (realBlocks Q) p)) = 0 at hh
    rw [← hQ] at hh
    exact hh
  refine ⟨Q, hprojection, fun R hR => ?_⟩
  let q := coordinates (realBlocks Q)
  let r := coordinates R
  let y := coordinates (realBlocks Y)
  have ho₁ := hprojection.2 R hR.1
  have ho₂ := hR.2 (realBlocks Q) hfull
  change (∑ k, ∑ i, ∑ j, (displacement (realBlocks Y) (realBlocks Q) k).val i j *
    (displacement R (realBlocks Q) k).val i j) = 0 at ho₁
  change (∑ k, ∑ i, ∑ j, (displacement (realBlocks Y) R k).val i j *
    (displacement (realBlocks Q) R k).val i j) = 0 at ho₂
  rw [frobenius_coordinates] at ho₁ ho₂
  change (∑ p : Entry n, (weight p : ℝ) * (y p - q p) * (r p - q p)) = 0 at ho₁
  change (∑ p : Entry n, (weight p : ℝ) * (y p - r p) * (q p - r p)) = 0 at ho₂
  have hz : (∑ p : Entry n, (weight p : ℝ) * (r p - q p)^2) = 0 := calc
    _ = (∑ p : Entry n, (weight p : ℝ) * (y p - q p) * (r p - q p)) +
        (∑ p : Entry n, (weight p : ℝ) * (y p - r p) * (q p - r p)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun p _ => by ring)
    _ = 0 := by rw [ho₁, ho₂, zero_add]
  apply coordinates_injective
  funext p
  have hp := (Fintype.sum_eq_zero_iff_of_nonneg
    (fun i : Entry n => mul_nonneg (real_weight_pos i).le (sq_nonneg (r i - q i)))).mp hz
  have hp := congrFun hp p
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hp).resolve_left (real_weight_pos p).ne'))

end JointGeometry.GramProjection
