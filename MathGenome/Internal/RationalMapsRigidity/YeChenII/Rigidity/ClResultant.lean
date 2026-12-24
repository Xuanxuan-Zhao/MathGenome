import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Homogeneous
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClResultant
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace YeChenII

open Polynomial
open ClResultantSpec (SylvesterIndex rowDegree)
open private coeff_dehomogenize natDegree_dehomogenize_le evalBinaryForm_one_zero
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Homogeneous

def sylvesterMatrix : ClResultantSpec.sylvesterMatrix_type := @ClResultantSpec.sylvesterMatrix
def binaryResultant : ClResultantSpec.binaryResultant_type := @ClResultantSpec.binaryResultant
def partialX : ClResultantSpec.partialX_type := @ClResultantSpec.partialX
def partialY : ClResultantSpec.partialY_type := @ClResultantSpec.partialY
def binaryDiscriminant : ClResultantSpec.binaryDiscriminant_type := @ClResultantSpec.binaryDiscriminant
def HasMultipleProjectiveRoot : ClResultantSpec.HasMultipleProjectiveRoot_type :=
  @ClResultantSpec.HasMultipleProjectiveRoot

private theorem coeff_column {n : ℕ} (A : BinaryForm (n + 1))
    (r : ℕ) (k : Fin (n + 1)) (u : ℂ) :
    (monomial (k : ℕ) u * dehomogenize A).coeff r =
      (if h : (k : ℕ) ≤ r ∧ r - k < n + 2 then A ⟨r - k, h.2⟩ else 0) * u := by
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  by_cases hkr : (k : ℕ) ≤ r
  · rw [ite_eq_left hkr]
    by_cases h : r - k < n + 2
    · rw [dite_eq_left ⟨hkr, h⟩]
      rw [show (dehomogenize A).coeff (r - k) = A ⟨r - k, h⟩ from
        coeff_dehomogenize A ⟨r - k, h⟩, mul_comm]
    · rw [dite_eq_right (fun hh => h hh.2),
        coeff_eq_zero_of_natDegree_lt ((natDegree_dehomogenize_le A).trans_lt (by omega))]
      simp
  · rw [ite_eq_right hkr, dite_eq_right (fun h => hkr h.1)]
    simp

theorem sylvesterMatrix_mulVec : ClResultantSpec.sylvesterMatrix_mulVec_type := by
  intro n A B u i
  change (sylvesterMatrix A B).mulVec u i = _
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sylvesterMatrix,
    ClResultantSpec.sylvesterMatrix, Sum.elim_inl, Sum.elim_inr,
    coeff_add, HomogeneousSpec.dehomogenize, Finset.sum_mul, finsetSum_coeff]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro k _ <;>
    exact (coeff_column _ _ k _).symm

private theorem sylvester_degree_le {n : ℕ} (A B : BinaryForm (n + 1))
    (U V : BinaryForm n) :
    (dehomogenize U * dehomogenize A + dehomogenize V * dehomogenize B).natDegree ≤
      n + (n + 1) :=
  natDegree_add_le_of_degree_le
    (natDegree_mul_le_of_le (natDegree_dehomogenize_le U) (natDegree_dehomogenize_le A))
    (natDegree_mul_le_of_le (natDegree_dehomogenize_le V) (natDegree_dehomogenize_le B))

private theorem sylvester_eq_of_mulVec {n : ℕ} (A B : BinaryForm (n + 1))
    (u : SylvesterIndex n → ℂ) (T : Polynomial ℂ) (hT : T.natDegree ≤ n + (n + 1))
    (hu : (sylvesterMatrix A B).mulVec u = fun i => T.coeff (rowDegree i)) :
    dehomogenize (fun k : Fin (n + 1) => u (.inl k)) * dehomogenize A +
      dehomogenize (fun k : Fin (n + 1) => u (.inr k)) * dehomogenize B = T := by
  ext r
  by_cases hr : r < (n + 1) + (n + 1)
  · let i : SylvesterIndex n := finSumFinEquiv.symm ⟨r, hr⟩
    have hir : (rowDegree i : ℕ) = r :=
      congrArg Fin.val (finSumFinEquiv.apply_symm_apply ⟨r, hr⟩)
    have h := congrFun hu i
    rw [sylvesterMatrix, sylvesterMatrix_mulVec, hir] at h
    exact h
  · rw [coeff_eq_zero_of_natDegree_lt ((sylvester_degree_le A B _ _).trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (hT.trans_lt (by omega))]

private theorem sylvester_kernel_of_full_right {n : ℕ} {P Q U V : Polynomial ℂ}
    (hC : IsCoprime P Q) (hQ : Q.natDegree = n + 1) (hU : U.natDegree ≤ n)
    (h : U * P + V * Q = 0) : U = 0 ∧ V = 0 := by
  have hQ0 : Q ≠ 0 := by
    intro hh
    simp [hh] at hQ
  have hdiv : Q ∣ U * P := by
    refine ⟨-V, ?_⟩
    calc
      U * P = -(V * Q) := eq_neg_of_add_eq_zero_left h
      _ = Q * (-V) := by ring
  have hdu : Q ∣ U := hC.symm.isRelPrime.dvd_of_dvd_mul_right hdiv
  have h0 : U = 0 := by
    by_contra hn
    have := natDegree_le_of_dvd hdu hn
    omega
  exact ⟨h0, (mul_eq_zero.mp (by simpa [h0] using h)).resolve_right hQ0⟩

theorem binaryResultant_ne_zero_iff_exactDegree :
    ClResultantSpec.binaryResultant_ne_zero_iff_exactDegree_type := by
  intro n A B
  let P := dehomogenize A
  let Q := dehomogenize B
  let M := sylvesterMatrix A B
  change M.det ≠ 0 ↔ Q ≠ 0 ∧ IsCoprime P Q ∧ max P.natDegree Q.natDegree = n + 1
  have hp : P.natDegree ≤ n + 1 := natDegree_dehomogenize_le A
  have hq : Q.natDegree ≤ n + 1 := natDegree_dehomogenize_le B
  constructor
  · intro h
    have hs : Function.Surjective M.mulVec :=
      Matrix.mulVec_surjective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det (A := M)).mpr (isUnit_iff_ne_zero.mpr h))
    obtain ⟨u, hu⟩ := hs (fun i => (1 : Polynomial ℂ).coeff (rowDegree i))
    have hc : IsCoprime P Q :=
      ⟨_, _, sylvester_eq_of_mulVec A B u 1 (by simp) hu⟩
    obtain ⟨v, hv⟩ := hs (fun i => ((X : Polynomial ℂ) ^ (n + (n + 1))).coeff (rowDegree i))
    have he := sylvester_eq_of_mulVec A B v _ (natDegree_X_pow_le _) hv
    have hm : max P.natDegree Q.natDegree = n + 1 := by
      apply le_antisymm (max_le hp hq)
      by_contra! hlt
      have hp' : P.natDegree ≤ n := by
        have := le_max_left P.natDegree Q.natDegree
        omega
      have hq' : Q.natDegree ≤ n := by
        have := le_max_right P.natDegree Q.natDegree
        omega
      have hd := natDegree_add_le_of_degree_le
        (natDegree_mul_le_of_le
          (natDegree_dehomogenize_le (fun k : Fin (n + 1) => v (.inl k))) hp')
        (natDegree_mul_le_of_le
          (natDegree_dehomogenize_le (fun k : Fin (n + 1) => v (.inr k))) hq')
      change (dehomogenize (fun k : Fin (n + 1) => v (.inl k)) * dehomogenize A +
        dehomogenize (fun k : Fin (n + 1) => v (.inr k)) * dehomogenize B).natDegree ≤ n + n at hd
      rw [he, natDegree_X_pow] at hd
      omega
    refine ⟨?_, hc, hm⟩
    intro hQ
    have hunit := hc.isUnit_of_dvd (show P ∣ Q by simp [hQ])
    have hd := natDegree_eq_of_degree_eq_some (isUnit_iff_degree_eq_zero.mp hunit)
    simp [hd, hQ] at hm
  · rintro ⟨_, hc, hm⟩
    apply isUnit_iff_ne_zero.mp
    apply (Matrix.isUnit_iff_isUnit_det (A := M)).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    change Function.Injective M.mulVecLin
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have he := sylvester_eq_of_mulVec A B u 0 (by simp) (by simpa only [coeff_zero] using! hu)
    let U := dehomogenize (fun k : Fin (n + 1) => u (.inl k))
    let V := dehomogenize (fun k : Fin (n + 1) => u (.inr k))
    change U * P + V * Q = 0 at he
    have hUV : U = 0 ∧ V = 0 := by
      rcases max_cases P.natDegree Q.natDegree with hP | hQ
      · exact (sylvester_kernel_of_full_right hc.symm (hP.1.symm.trans hm)
          (natDegree_dehomogenize_le _) (by simpa [add_comm] using he)).symm
      · exact sylvester_kernel_of_full_right hc (hQ.1.symm.trans hm)
          (natDegree_dehomogenize_le _) he
    funext i
    cases i with
    | inl k =>
      simpa only [U, coeff_dehomogenize, coeff_zero, Pi.zero_apply]
        using congrArg (fun p : Polynomial ℂ => p.coeff (k : ℕ)) hUV.1
    | inr k =>
      simpa only [V, coeff_dehomogenize, coeff_zero, Pi.zero_apply]
        using congrArg (fun p : Polynomial ℂ => p.coeff (k : ℕ)) hUV.2

theorem binaryResultant_ne_zero_iff_admissible :
    ClResultantSpec.binaryResultant_ne_zero_iff_admissible_type := by
  intro n A B
  exact (binaryResultant_ne_zero_iff_exactDegree A B).trans
    (admissible_iff_dehomogenize (d := n + 1) (by omega) (A, B)).symm

theorem binaryResultant_eq_zero_iff : ClResultantSpec.binaryResultant_eq_zero_iff_type := by
  intro n A B
  have h := not_congr (binaryResultant_ne_zero_iff_admissible A B)
  simpa only [not_not, IsAdmissible, RatdefsSpec.IsAdmissible, not_forall, not_imp,
    not_or, exists_prop] using h


private theorem dehomogenize_partialX {m : ℕ} (P : BinaryForm (m + 1)) :
    dehomogenize (partialX P : BinaryForm m) = (dehomogenize P).derivative := by
  ext r
  rw [coeff_derivative]
  by_cases hr : r < m + 1
  · rw [show (dehomogenize (partialX P : BinaryForm m)).coeff r =
        partialX P ⟨r, hr⟩ from coeff_dehomogenize _ ⟨r, hr⟩,
      show (dehomogenize P).coeff (r + 1) = P (Fin.succ ⟨r, hr⟩) from
        coeff_dehomogenize _ (Fin.succ ⟨r, hr⟩)]
    simp [partialX, ClResultantSpec.partialX, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_dehomogenize_le _).trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt ((natDegree_dehomogenize_le P).trans_lt (by omega)),
      zero_mul]

private theorem coeff_dehomogenize_partialY {m : ℕ} (P : BinaryForm (m + 1)) (r : ℕ) :
    (dehomogenize (partialY P : BinaryForm m)).coeff r =
      (m + 1 - r : ℕ) * (dehomogenize P).coeff r := by
  by_cases hr : r < m + 1
  · exact (coeff_dehomogenize (partialY P : BinaryForm m) ⟨r, hr⟩).trans
      (congrArg (fun a : ℂ => (m + 1 - r : ℕ) * a)
        (coeff_dehomogenize P (Fin.castSucc ⟨r, hr⟩)).symm)
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_dehomogenize_le _).trans_lt (by omega)),
      Nat.sub_eq_zero_of_le (by omega : m + 1 ≤ r), Nat.cast_zero, zero_mul]

private theorem euler_dehomogenize {m : ℕ} (P : BinaryForm (m + 1)) :
    X * dehomogenize (partialX P : BinaryForm m) + dehomogenize (partialY P : BinaryForm m) =
      C ((m + 1 : ℕ) : ℂ) * dehomogenize P := by
  ext r
  rw [coeff_add, dehomogenize_partialX, coeff_dehomogenize_partialY, coeff_C_mul]
  cases r with
  | zero => simp
  | succ k =>
    rw [coeff_X_mul, coeff_derivative]
    by_cases hk : k + 1 ≤ m + 1
    · rw [Nat.cast_sub hk]
      push_cast
      ring
    · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_dehomogenize_le P).trans_lt (by omega))]
      simp

private theorem common_projective_zero_iff_charts {m : ℕ} (A B : BinaryForm m) :
    (∃ x y : ℂ, (x, y) ≠ 0 ∧ RatdefsSpec.evalBinaryForm A x y = 0 ∧
      RatdefsSpec.evalBinaryForm B x y = 0) ↔
      (∃ z : ℂ, (dehomogenize A).eval z = 0 ∧ (dehomogenize B).eval z = 0) ∨
        (dehomogenize A).coeff m = 0 ∧ (dehomogenize B).coeff m = 0 := by
  constructor
  · rintro ⟨x, y, hxy, hA, hB⟩
    by_cases hy : y = 0
    · subst y
      have hx : x ≠ 0 := by
        intro hh
        exact hxy (by simp [hh])
      have hinfty (D : BinaryForm m) (hD : RatdefsSpec.evalBinaryForm D x 0 = 0) :
          (dehomogenize D).coeff m = 0 := by
        rw [← evalBinaryForm_one_zero]
        have h := evalBinaryForm_scale D x 1 0
        rw [mul_one, mul_zero, hD] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hx)
      exact Or.inr ⟨hinfty A hA, hinfty B hB⟩
    · have hfinite (D : BinaryForm m) (hD : RatdefsSpec.evalBinaryForm D x y = 0) :
          (dehomogenize D).eval (x / y) = 0 := by
        rw [eval_dehomogenize]
        have h := evalBinaryForm_scale D y (x / y) 1
        rw [mul_div_cancel₀ _ hy, mul_one, hD] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hy)
      exact Or.inl ⟨x / y, hfinite A hA, hfinite B hB⟩
  · rintro (⟨z, hA, hB⟩ | ⟨hA, hB⟩)
    · exact ⟨z, 1, by simp, by simpa only [eval_dehomogenize] using hA,
        by simpa only [eval_dehomogenize] using hB⟩
    · exact ⟨1, 0, by simp, by simpa only [evalBinaryForm_one_zero] using hA,
        by simpa only [evalBinaryForm_one_zero] using hB⟩

theorem binaryDiscriminant_eq_zero_iff : ClResultantSpec.binaryDiscriminant_eq_zero_iff_type := by
  intro n P _
  change ClResultantSpec.binaryResultant (partialX P : BinaryForm (n + 1)) (partialY P) = 0 ↔
    ClResultantSpec.HasMultipleProjectiveRoot P
  rw [binaryResultant_eq_zero_iff, common_projective_zero_iff_charts]
  unfold ClResultantSpec.HasMultipleProjectiveRoot
  apply or_congr
  · apply exists_congr
    intro z
    change (_ ∧ _) ↔ (dehomogenize P).eval z = 0 ∧ (dehomogenize P).derivative.eval z = 0
    rw [dehomogenize_partialX]
    have he := congrArg (fun q : Polynomial ℂ => q.eval z) (euler_dehomogenize P)
    simp only [eval_add, eval_mul, eval_X, eval_C, dehomogenize_partialX] at he
    have hn : ((n + 1 + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n + 1 + 1 ≠ 0)
    constructor
    · rintro ⟨hX, hY⟩
      rw [hX, hY, mul_zero, zero_add] at he
      exact ⟨(mul_eq_zero.mp he.symm).resolve_left hn, hX⟩
    · rintro ⟨hP, hX⟩
      rw [hX, hP, mul_zero, zero_add, mul_zero] at he
      exact ⟨hX, he⟩
  · change (dehomogenize (partialX P : BinaryForm (n + 1))).coeff (Fin.last (n + 1)) = 0 ∧
      (dehomogenize (partialY P : BinaryForm (n + 1))).coeff (Fin.last (n + 1)) = 0 ↔ _
    rw [coeff_dehomogenize, coeff_dehomogenize]
    have hlast : (Fin.last (n + 1)).succ = Fin.last (n + 2) := Fin.ext rfl
    have hn : ((n + 1 + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n + 1 + 1 ≠ 0)
    simp only [partialX, ClResultantSpec.partialX, partialY, ClResultantSpec.partialY, hlast,
      Fin.val_last, Nat.add_sub_cancel_left, Nat.cast_one, one_mul, mul_eq_zero, hn, false_or]

private theorem map_sylvesterMatrix {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    {n : ℕ} (A B : Fin (n + 2) → R) :
    f.mapMatrix (sylvesterMatrix A B) = sylvesterMatrix (f ∘ A) (f ∘ B) := by
  ext i j
  cases j <;> simp only [sylvesterMatrix, ClResultantSpec.sylvesterMatrix, RingHom.mapMatrix_apply, Matrix.map_apply,
    Sum.elim_inl, Sum.elim_inr, Function.comp_apply] <;> split <;> simp_all

private theorem sylvester_det_isHomogeneous {ι : Type*} {n : ℕ}
    (A B : Fin (n + 2) → MvPolynomial ι ℂ)
    (hA : ∀ k, (A k).IsHomogeneous 1) (hB : ∀ k, (B k).IsHomogeneous 1) :
    (sylvesterMatrix A B).det.IsHomogeneous ((n + 1) + (n + 1)) := by
  classical
  have hentry (i j : SylvesterIndex n) : (sylvesterMatrix A B i j).IsHomogeneous 1 := by
    cases j <;> simp only [sylvesterMatrix, ClResultantSpec.sylvesterMatrix,
      Sum.elim_inl, Sum.elim_inr] <;> split
    · exact hA _
    · exact MvPolynomial.isHomogeneous_zero _ _ _
    · exact hB _
    · exact MvPolynomial.isHomogeneous_zero _ _ _
  rw [Matrix.det_apply']
  apply MvPolynomial.IsHomogeneous.sum
  intro σ _
  have hp := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun j => sylvesterMatrix A B (σ j) j) (fun _ => 1) (fun j _ => hentry (σ j) j)
  have hdeg : (∑ _j : SylvesterIndex n, (1 : ℕ)) = (n + 1) + (n + 1) := by
    simp [Fintype.card_sum]
  rw [hdeg] at hp
  simpa only [map_intCast] using hp.C_mul ((Equiv.Perm.sign σ : ℤˣ) : ℤ)

theorem binaryResultant_polynomial : ClResultantSpec.binaryResultant_polynomial_type := by
  intro n
  refine ⟨(sylvesterMatrix
    (fun i => MvPolynomial.X (Sum.inl i) : Fin (n + 2) → MvPolynomial _ ℂ)
    (fun i => MvPolynomial.X (Sum.inr i))).det, sylvester_det_isHomogeneous _ _
      (fun k => MvPolynomial.isHomogeneous_X _ (Sum.inl k))
      (fun k => MvPolynomial.isHomogeneous_X _ (Sum.inr k)), ?_⟩
  intro A B
  rw [RingHom.map_det, map_sylvesterMatrix]
  simp [Function.comp_def, ClResultantSpec.binaryResultant, sylvesterMatrix]

theorem binaryDiscriminant_polynomial : ClResultantSpec.binaryDiscriminant_polynomial_type := by
  intro n
  let Xs : Fin (n + 3) → MvPolynomial (Fin (n + 3)) ℂ := MvPolynomial.X
  refine ⟨(sylvesterMatrix (partialX Xs) (partialY Xs)).det, ?_, ?_⟩
  · apply sylvester_det_isHomogeneous
    · intro i
      change ((((i : ℕ) + 1 : ℕ) : MvPolynomial (Fin (n + 3)) ℂ) *
        MvPolynomial.X i.succ).IsHomogeneous 1
      rw [← map_natCast (MvPolynomial.C (σ := Fin (n + 3)) (R := ℂ))]
      exact MvPolynomial.isHomogeneous_C_mul_X _ _
    · intro i
      change (((n + 1 + 1 - (i : ℕ) : ℕ) : MvPolynomial (Fin (n + 3)) ℂ) *
        MvPolynomial.X i.castSucc).IsHomogeneous 1
      rw [← map_natCast (MvPolynomial.C (σ := Fin (n + 3)) (R := ℂ))]
      exact MvPolynomial.isHomogeneous_C_mul_X _ _
  intro P
  rw [RingHom.map_det, map_sylvesterMatrix]
  simp only [Function.comp_def, ClResultantSpec.binaryDiscriminant,
    ClResultantSpec.binaryResultant, sylvesterMatrix, partialX, partialY,
    ClResultantSpec.partialX, ClResultantSpec.partialY, Xs, map_mul, map_natCast,
    MvPolynomial.eval_X]
  rfl

private theorem sylvesterMatrix_scale_col {n : ℕ} (A B : BinaryForm (n + 1)) (a b : ℂ)
    (i j : SylvesterIndex n) :
    sylvesterMatrix (a • A) (b • B) i j =
      Sum.elim (fun _ => a) (fun _ => b) j * sylvesterMatrix A B i j := by
  cases j <;> simp only [sylvesterMatrix, ClResultantSpec.sylvesterMatrix,
    Sum.elim_inl, Sum.elim_inr] <;> split <;> simp_all

theorem binaryResultant_scale : ClResultantSpec.binaryResultant_scale_type := by
  intro n A B a b
  change (sylvesterMatrix (a • A) (b • B)).det =
    a ^ (n + 1) * b ^ (n + 1) * (sylvesterMatrix A B).det
  simp only [Matrix.det_apply', sylvesterMatrix_scale_col, Finset.prod_mul_distrib]
  have h :
      (∏ j : SylvesterIndex n, Sum.elim (fun _ => a) (fun _ => b) j) =
        a ^ (n + 1) * b ^ (n + 1) := by
    simp [Fintype.prod_sum_type]
  rw [h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  ring

theorem binaryDiscriminant_scale : ClResultantSpec.binaryDiscriminant_scale_type := by
  intro n P c
  change binaryResultant (partialX (c • P) : BinaryForm (n + 1)) (partialY (c • P)) =
    c ^ ((n + 1) + (n + 1)) * binaryResultant (partialX P : BinaryForm (n + 1)) (partialY P)
  have hx : (partialX (c • P) : BinaryForm (n + 1)) = c • partialX P := by
    funext i
    simp [partialX, ClResultantSpec.partialX, mul_left_comm]
  have hy : (partialY (c • P) : BinaryForm (n + 1)) = c • partialY P := by
    funext i
    simp [partialY, ClResultantSpec.partialY, mul_left_comm]
  rw [hx, hy, binaryResultant, binaryResultant_scale]
  simp only [← pow_add]

end YeChenII
