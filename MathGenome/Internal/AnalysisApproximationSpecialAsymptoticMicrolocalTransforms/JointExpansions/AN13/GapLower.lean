import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Greedy
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace JointExpansions.AN13
open scoped InnerProductSpace
open Module
variable {𝕂 : Type*} [RCLike 𝕂]

private lemma complement_bound {n : ℕ} (W : Submodule 𝕂 (EuclideanSpace 𝕂 (Fin n)))
    (h : ∀ i : Fin n, ∃ y ∈ W, ‖EuclideanSpace.single i (1 : 𝕂) - y‖ ^ 2 ≤ (1:ℝ)/32) :
    (finrank 𝕂 Wᗮ : ℝ) ≤ n * (1/32 : ℝ) := by
  let b := stdOrthonormalBasis 𝕂 Wᗮ
  let v := fun j => (b j : EuclideanSpace 𝕂 (Fin n))
  have hv : Orthonormal 𝕂 v := b.orthonormal
  calc
    _ = ∑ j, ∑ i, ‖v j i‖ ^ 2 := by
      simp_rw [← EuclideanSpace.norm_sq_eq, hv.1]
      simp
    _ = ∑ i, ∑ j, ‖v j i‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ _i : Fin n, (1:ℝ)/32 := by
      refine Finset.sum_le_sum fun i _ => ?_
      obtain ⟨y, hy, he⟩ := h i
      refine le_trans ?_ he
      refine le_trans (le_of_eq ?_) (hv.sum_inner_products_le
        (EuclideanSpace.single i (1 : 𝕂) - y) (s := Finset.univ))
      refine Finset.sum_congr rfl fun j _ => ?_
      have hz : ⟪v j, y⟫_𝕂 = 0 := W.inner_left_of_mem_orthogonal hy (b j).property
      rw [inner_sub_right, hz, sub_zero, EuclideanSpace.inner_single_right, one_mul,
        RCLike.norm_conj]
    _ = _ := by simp

private lemma error_bound {m : ℕ} (hm : 0 < m) (i : Fin (2*m))
    (y : Fin (2*m) → 𝕂) (hy : dist (Pi.single i (1 : 𝕂)) y < 1 / (8 * Real.sqrt m)) :
    ‖EuclideanSpace.single i (1 : 𝕂) - WithLp.toLp 2 y‖ ^ 2 ≤ (1:ℝ)/32 := by
  rw [dist_eq_norm] at hy
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _j : Fin (2*m), (1 / (8 * Real.sqrt m)) ^ 2 := by
      refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have hj := (norm_le_pi_norm ((Pi.single i (1 : 𝕂) : Fin (2*m) → 𝕂) - y) j).trans hy.le
      simpa [EuclideanSpace.single, PiLp.single_apply, Pi.single_apply] using hj
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_mul, Nat.cast_ofNat, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
      have hp : (0:ℝ) < m := by exact_mod_cast hm
      field_simp
      <;> norm_num

private lemma point_le_error {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕂 X]
    {ι : Type*} [Finite ι] (e : ι → X) (V : Submodule 𝕂 X) (i : ι) :
    Metric.infDist (e i) (V : Set X) ≤
      Specs.JointExpansions.AN13.subspaceError (Set.range e) V := by
  let d := fun f : Set.range e => Metric.infDist f.val (V : Set X)
  exact le_ciSup (Set.finite_range d).bddAbove (⟨e i, i, rfl⟩ : Set.range e)

theorem coordinateWidth_lower (𝕂 : Type*) [RCLike 𝕂] (k : ℕ) :
    let m : ℕ := 2 ^ k
    1 / (8 * Real.sqrt m) ≤ kolmogorovWidth 𝕂
      (Set.range (fun i : Fin (2 * m) => Pi.single i (1 : 𝕂))) m := by
  intro m
  have hm : 0 < m := by unfold m; positivity
  let e : Fin (2*m) → Fin (2*m) → 𝕂 := fun i : Fin (2*m) => Pi.single i (1 : 𝕂)
  let A := {V : Submodule 𝕂 (Fin (2*m) → 𝕂) //
    FiniteDimensional 𝕂 V ∧ finrank 𝕂 V ≤ m}
  have : Nonempty A := ⟨⟨⊥, inferInstance, by simp⟩⟩
  unfold kolmogorovWidth Specs.JointExpansions.AN13.kolmogorovWidth
  apply le_ciInf
  intro V
  by_contra! h
  let T := (WithLp.linearEquiv 2 𝕂 (Fin (2*m) → 𝕂)).symm.toLinearMap
  let W := V.val.map T
  have hw : finrank 𝕂 W ≤ m := (Submodule.finrank_map_le T V.val).trans V.property.2
  have hd := W.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace, Fintype.card_fin] at hd
  have hc : m ≤ finrank 𝕂 Wᗮ := by omega
  have hsmall : (finrank 𝕂 Wᗮ : ℝ) ≤ (↑(2*m : ℕ) : ℝ) * (1/32 : ℝ) := by
    apply complement_bound W
    intro i
    have hi : Metric.infDist (e i) (V.val : Set _) < 1 / (8 * Real.sqrt m) := by
      exact (point_le_error e V.val i).trans_lt h
    obtain ⟨y, hy, hdist⟩ := (Metric.infDist_lt_iff ⟨0, V.val.zero_mem⟩).mp hi
    exact ⟨T y, ⟨y, hy, rfl⟩, error_bound hm i y hdist⟩
  push_cast at hsmall
  have hmc : (m : ℝ) ≤ finrank 𝕂 Wᗮ := by exact_mod_cast hc
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm
  linarith

end JointExpansions.AN13
