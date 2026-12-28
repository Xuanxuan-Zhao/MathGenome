import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DDoubles
noncomputable section
namespace JointTopology.DDoubles
open DoubleData Matrix Module
universe u v w

variable {m : ℕ}
private lemma blocks (A B : Block m) (P Q R U : Matrix (Fin m) (Fin m) ℝ) :
    joinFrames A B * fromBlocks P Q R U =
      joinFrames (A * P + B * R) (A * Q + B * U) := by
  ext i j
  cases j <;> simp [joinFrames, Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks]

private lemma swapDet (m : ℕ) :
    (fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) (1 : Matrix (Fin m) (Fin m) ℝ)
      (1 : Matrix (Fin m) (Fin m) ℝ) (0 : Matrix (Fin m) (Fin m) ℝ)).det =
        (-1 : ℝ)^m := by
  let I : Matrix (Fin m) (Fin m) ℝ := 1
  have h := Matrix.det_mul (fromBlocks I I (0 : Matrix (Fin m) (Fin m) ℝ) I)
    (fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) I I (0 : Matrix (Fin m) (Fin m) ℝ))
  rw [fromBlocks_multiply, det_fromBlocks_zero₂₁] at h
  simp only [I, Matrix.zero_mul, add_zero, zero_add, det_one, one_mul,
    det_fromBlocks_one₁₁, zero_sub, det_neg, Fintype.card_fin, mul_one] at h
  exact h.symm

theorem exchange : exchangeType := by
  intro m A B
  have h := Matrix.det_mul (joinFrames A B)
    (fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) (1 : Matrix (Fin m) (Fin m) ℝ)
      (1 : Matrix (Fin m) (Fin m) ℝ) (0 : Matrix (Fin m) (Fin m) ℝ))
  rw [blocks, swapDet] at h
  simp only [Matrix.mul_zero, Matrix.mul_one, zero_add, add_zero] at h
  unfold orderedSign
  rw [h]
  rcases Nat.even_or_odd m with he|ho
  · simp [he.neg_one_pow]
  · simp [ho.neg_one_pow, Real.sign_neg]

private lemma signPos (x y : ℝ) (h : 0 < y) : Real.sign (x*y) = Real.sign x := by
  rcases lt_trichotomy x 0 with hn|rfl|hp
  · rw [Real.sign_of_neg hn, Real.sign_of_neg (mul_neg_of_neg_of_pos hn h)]
  · simp
  · rw [Real.sign_of_pos hp, Real.sign_of_pos (mul_pos hp h)]

theorem orderedSign_change (A B : Block m) (P Q : Matrix (Fin m) (Fin m) ℝ)
    (hp : 0 < P.det) (hq : 0 < Q.det) :
    orderedSign (A * P) (B * Q) = orderedSign A B := by
  have h := Matrix.det_mul (joinFrames A B)
    (fromBlocks P (0 : Matrix (Fin m) (Fin m) ℝ) (0 : Matrix (Fin m) (Fin m) ℝ) Q)
  rw [blocks, det_fromBlocks_zero₂₁, Matrix.mul_zero, Matrix.mul_zero, add_zero, zero_add] at h
  unfold orderedSign
  rw [h, signPos _ _ (mul_pos hp hq)]

theorem orderedSign_even (A B : Block m) (hm : Even m) :
    orderedSign B A = orderedSign A B := by
  have h : ∀ {n : ℕ} (C D : Block n),
      orderedSign D C = (-1 : ℝ)^n * orderedSign C D := exchange
  rw [h A B, hm.neg_one_pow, one_mul]

theorem independent : independentType.{v,w} := by
  intro m V W _ _ _ _ e p q A L K h
  have hh : ∀ i, ∃ v, A v = K (q i) - L (q i) := by
    intro i
    change K (q i) - L (q i) ∈ LinearMap.range A
    rw [← Submodule.ker_mkQ (LinearMap.range A), LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact DFunLike.congr_fun h.symm (q i)
  choose g hg using hh
  let G := q.constr ℝ g
  have hk : A.comp G + L = K := by
    apply q.ext
    intro i
    simp [G, hg]
  have d := Matrix.det_mul (joinFrames (LinearMap.toMatrix p e A) (LinearMap.toMatrix p e L))
    (fromBlocks (p.toMatrix q) (LinearMap.toMatrix q p G)
      (0 : Matrix (Fin m) (Fin m) ℝ) (p.toMatrix q))
  rw [blocks, det_fromBlocks_zero₂₁, Matrix.mul_zero, add_zero,
    ← LinearMap.toMatrix_comp q p e, linearMap_toMatrix_mul_basis_toMatrix,
    linearMap_toMatrix_mul_basis_toMatrix, ← map_add, hk] at d
  have hn : (p.toMatrix q).det ≠ 0 := (p.isUnit_det q).ne_zero
  unfold zeroSign orderedSign
  rw [d, signPos _ _ (mul_self_pos.mpr hn)]

abbrev DoublePair : DoubleData.DoublePairType.{v,w} := @DoubleData.DoublePair.{v,w}
abbrev TripleFree : DoubleData.TripleFreeType.{v,w} := @DoubleData.TripleFree.{v,w}
abbrev AtValue : DoubleData.AtValueType.{u} := @DoubleData.AtValue.{u}
abbrev TransverseDouble : DoubleData.TransverseDoubleType.{u} := @DoubleData.TransverseDouble.{u}
abbrev joinFrames : DoubleData.joinFramesType := @DoubleData.joinFrames
abbrev orderedSign : DoubleData.orderedSignType := @DoubleData.orderedSign
abbrev HasOrderedSign : DoubleData.HasOrderedSignType.{u} := @DoubleData.HasOrderedSign.{u}
abbrev IsZeroDerivative : DoubleData.IsZeroDerivativeType.{u} := @DoubleData.IsZeroDerivative.{u}
abbrev zeroSign : DoubleData.zeroSignType.{v,w} := @DoubleData.zeroSign.{v,w}
abbrev HasZeroSign : DoubleData.HasZeroSignType.{u} := @DoubleData.HasZeroSign.{u}
end JointTopology.DDoubles
