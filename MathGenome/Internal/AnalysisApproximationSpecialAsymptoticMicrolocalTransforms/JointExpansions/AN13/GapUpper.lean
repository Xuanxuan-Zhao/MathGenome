import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.GapUpper
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Greedy
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace JointExpansions.AN13

open Matrix
open scoped Kronecker
universe u
variable (𝕂 : Type u) [RCLike 𝕂]

private lemma hadTwo : (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) 𝕂).IsHadamard := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [Unitary.mem_iff]
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma signs (k : ℕ) :
    ∃ H : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) 𝕂, H.IsHadamard ∧
      ∀ i j, H i j = 1 ∨ H i j = -1 := by
  induction k with
  | zero =>
    rw [pow_zero]
    refine ⟨1, ⟨?_, by simp, by simp⟩, ?_⟩ <;> intro i j <;>
      simp [Matrix.one_apply, Subsingleton.elim i j]
  | succ k ih =>
    obtain ⟨H, hH, hs⟩ := ih
    let e : Fin 2 × Fin (2 ^ k) ≃ Fin (2 ^ (k+1)) :=
      Fintype.equivOfCardEq (by simp [pow_succ, Nat.mul_comm])
    refine ⟨_, ((hadTwo 𝕂).kronecker hH).reindex e e, ?_⟩
    intro i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    rcases hs (e.symm i).2 (e.symm j).2 with h | h <;> rw [h] <;>
      generalize (e.symm i).1 = a <;> generalize (e.symm j).1 = b <;>
      fin_cases a <;> fin_cases b <;> simp

theorem exists_sign_unitary (m k : ℕ) (hm : m = 2 ^ k) :
    ∃ U : Matrix (Fin m) (Fin m) 𝕂, U ∈ unitary _ ∧
      ∀ i j, U i j = ((Real.sqrt m : ℝ) : 𝕂)⁻¹ ∨
        U i j = -((Real.sqrt m : ℝ) : 𝕂)⁻¹ := by
  obtain ⟨H, hH, hs⟩ : ∃ H : Matrix (Fin m) (Fin m) 𝕂, H.IsHadamard ∧
      ∀ i j, H i j = 1 ∨ H i j = -1 := hm.symm ▸ signs 𝕂 k
  let c : 𝕂 := (Real.sqrt m : 𝕂)⁻¹
  have hc : star c = c := by simp [c, RCLike.star_def]
  have hm0 : (m : 𝕂) ≠ 0 := by rw [hm]; simp
  have he : c * c * (m : 𝕂) = 1 := by
    have h : (Real.sqrt m : 𝕂) * (Real.sqrt m : 𝕂) = m := by
      rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (by positivity), RCLike.ofReal_natCast]
    unfold c
    rw [← mul_inv, h, inv_mul_cancel₀ hm0]
  refine ⟨c • H, ?_, ?_⟩
  · rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, hc]
    constructor <;> rw [smul_mul_assoc, mul_smul_comm] <;>
      simp only [hH.mul_conjTranspose, hH.conjTranspose_mul, Fintype.card_fin,
        smul_smul, ← mul_assoc, he, one_smul]
  · intro i j
    rcases hs i j with h | h <;> simp [h, c]

/-- Use the graph of the unitary, placing its two blocks in the standard
coordinate space through an equivalence of index sets. -/
theorem coordinate_width_upper (m k : ℕ) (hm : m = 2 ^ k) :
    kolmogorovWidth 𝕂 (Set.range (fun i : Fin (2 * m) => Pi.single i (1 : 𝕂))) m ≤
      1 / Real.sqrt m := by
  obtain ⟨U, hU, hs⟩ := exists_sign_unitary 𝕂 m k hm
  have hu : U * Uᴴ = 1 := (Unitary.mem_iff.mp hU).2
  have hn (i j) : ‖U i j‖ = 1 / Real.sqrt m := by
    rcases hs i j with h | h <;>
      simp [h, abs_of_nonneg (Real.sqrt_nonneg _), one_div]
  let e : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
    finSumFinEquiv.trans (finCongr (two_mul m).symm)
  let G : (Fin m → 𝕂) →ₗ[𝕂] (Fin (2 * m) → 𝕂) :=
    { toFun := fun x i => Sum.elim x (U *ᵥ x) (e.symm i)
      map_add' := by
        intro x y
        funext i
        simp only [Pi.add_apply, Matrix.mulVec_add]
        cases e.symm i <;> rfl
      map_smul' := by
        intro a x
        funext i
        simp only [RingHom.id_apply, Pi.smul_apply, Matrix.mulVec_smul]
        cases e.symm i <;> rfl }
  have left (x i) : G x (e (.inl i)) = x i := by simp [G]
  have right (x i) : G x (e (.inr i)) = (U *ᵥ x) i := by simp [G]
  have inj : Function.Injective G := by
    intro x y h
    funext i
    rw [← left x i, h, left]
  have dim : Module.finrank 𝕂 G.range = m := by
    rw [LinearMap.finrank_range_of_inj inj, Module.finrank_pi, Fintype.card_fin]
  unfold kolmogorovWidth Specs.JointExpansions.AN13.kolmogorovWidth
  refine le_trans (ciInf_le ?_ ⟨G.range, inferInstance, dim.le⟩) ?_
  · exact ⟨0, by rintro _ ⟨V, rfl⟩; exact Real.iSup_nonneg fun _ => Metric.infDist_nonneg⟩
  have hr : 0 ≤ 1 / Real.sqrt m := by positivity
  apply Real.iSup_le _ hr
  rintro ⟨_, i, rfl⟩
  obtain ⟨j, rfl⟩ := e.surjective i
  cases j with
  | inl j =>
    refine (Metric.infDist_le_dist_of_mem (show G (Pi.single j 1) ∈ G.range from
      ⟨_, rfl⟩)).trans ?_
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hr]
    intro l
    obtain ⟨a, rfl⟩ := e.surjective l
    cases a with
    | inl a => simp [left, Pi.single_apply]
    | inr a => simp [right, hn]
  | inr j =>
    refine (Metric.infDist_le_dist_of_mem (show G (Uᴴ *ᵥ Pi.single j 1) ∈ G.range from
      ⟨_, rfl⟩)).trans ?_
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hr]
    intro l
    obtain ⟨a, rfl⟩ := e.surjective l
    cases a with
    | inl a => simp [left, hn]
    | inr a =>
      simp only [Pi.sub_apply, right, Matrix.mulVec_mulVec, hu, Matrix.one_mulVec]
      simp [Pi.single_apply]

end JointExpansions.AN13
