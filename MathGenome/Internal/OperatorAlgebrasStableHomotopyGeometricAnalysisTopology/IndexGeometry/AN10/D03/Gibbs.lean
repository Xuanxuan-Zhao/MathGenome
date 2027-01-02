import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D03.Gibbs
noncomputable section
namespace IndexGeometry.AN10.D03.Gibbs
open Matrix
open scoped ComplexOrder ComplexConjugate
universe u
variable {n : Type u} [Fintype n] [DecidableEq n] (a : Density n)

lemma lam_pos (i : n) : 0 < lam a i := a.property.1.eigenvalues_pos i

lemma P_add (z w : ℂ) : P a (z+w) = P a z * P a w := by
  unfold P
  rw [← map_mul, diagonal_mul_diagonal]
  congr 2
  funext i
  exact Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (lam_pos a i).ne')

lemma P_zero : P a 0 = 1 := by
  simp only [P, Complex.cpow_zero, diagonal_one, map_one]

lemma P_one : P a 1 = a.val := by
  simp only [P, Complex.cpow_one]
  exact a.property.1.isHermitian.spectral_theorem.symm

lemma cancel (z : ℂ) : P a z * P a (-z) = 1 := by
  rw [← P_add, add_neg_cancel, P_zero]

lemma P_star (z : ℂ) : star (P a z) = P a (conj z) := by
  unfold P
  rw [← map_star]
  apply congrArg (frame a)
  ext i j
  by_cases h : i = j
  · subst j
    have harg : (lam a i : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg (lam_pos a i).le]
      exact Real.pi_ne_zero.symm
    simp [Matrix.star_apply, Complex.cpow_conj _ z harg]
  · simp [Matrix.star_apply, diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h)]

lemma omega_pos : (omega a).PosDef := by
  unfold omega P frame
  rw [Unitary.conjStarAlgAut_apply, Unitary.isUnit_coe.posDef_star_right_conjugate_iff,
    posDef_diagonal_iff]
  intro i
  rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by simp, ← Complex.ofReal_cpow (lam_pos a i).le]
  simpa using Real.rpow_pos_of_pos (lam_pos a i) (1/2 : ℝ)

lemma omega_sq : omega a * omega a = a.val := by
  unfold omega
  rw [← P_add, show (1/2 + 1/2 : ℂ) = 1 by ring, P_one]

lemma omega_star : star (omega a) = omega a := (omega_pos a).isHermitian.eq

theorem gns : Spec.gns.{u} := by
  intro n _ _ a
  refine ⟨fun X => ⟨(posSemidef_conjTranspose_mul_self X).trace_nonneg,
    trace_conjTranspose_mul_self_eq_zero_iff⟩, omega_pos a, omega_sq a, ?_, ?_, ?_, ?_, fun x y => (mul_assoc _ _ _).symm⟩
  · rw [hs, omega_star, omega_sq, a.property.2]
  · apply Function.bijective_iff_has_inverse.mpr
    refine ⟨fun x => x * P a (-(1/2)), ?_, ?_⟩
    · intro x
      simp only [omega, mul_assoc, cancel, mul_one]
    · intro x
      simp only [omega, mul_assoc, ← P_add, neg_add_cancel, P_zero, mul_one]
  · intro x y
    rw [hs, star_mul, omega_star, mul_assoc, trace_mul_comm (omega a), ← mul_assoc (star x),
      mul_assoc, omega_sq, trace_mul_comm]
  · intro x X Y
    rw [hs, hs, star_mul, mul_assoc]

lemma coords (z : ℂ) (X : Mat n) (i j : n) :
    (frame a).symm (D a z X) i j =
    (((lam a i / lam a j : ℝ) : ℂ) ^ z) * (frame a).symm X i j := by
  simp only [D, P, map_mul, StarAlgEquiv.symm_apply_apply, mul_diagonal, diagonal_mul,
    Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg (lam_pos a i).le (lam_pos a j).le,
    Complex.cpow_neg]
  rw [div_eq_mul_inv]
  ring

lemma on_unit (z : ℂ) (i j : n) :
    D a z (E a i j) = (((lam a i / lam a j : ℝ) : ℂ) ^ z) • E a i j := by
  suffices h : (frame a).symm (D a z (E a i j)) = (frame a).symm ((((lam a i / lam a j : ℝ) : ℂ) ^ z) • E a i j) from (frame a).symm.injective h
  ext k l
  rw [coords, map_smul, E, StarAlgEquiv.symm_apply_apply, Matrix.smul_apply, single_apply]
  split
  · next h => obtain ⟨rfl,rfl⟩ := h; rfl
  · simp

lemma D_one (X : Mat n) : D a 1 X = a.val * X * a.val⁻¹ := by
  have hi : a.val⁻¹ = P a (-1) := Matrix.inv_eq_left_inv (by
    rw [← P_one a, ← P_add, neg_add_cancel, P_zero])
  rw [D, P_one, hi]

lemma polar (X : Mat n) : S a X = star (D a (1/2) X) := by
  change star (X * P a (-(1/2))) * omega a = star (omega a * X * P a (-(1/2)))
  rw [star_mul, star_mul, star_mul, omega_star, mul_assoc]

lemma D_adjoint (z : ℂ) (X Y : Mat n) : hs (D a z X) Y = hs X (D a (conj z) Y) := by
  unfold hs D
  rw [star_mul, star_mul, P_star, P_star, map_neg, mul_assoc, trace_mul_comm (P a _)]
  simp only [mul_assoc]

lemma D_add (z w : ℂ) (X : Mat n) : D a z (D a w X) = D a (z+w) X := by
  unfold D
  rw [neg_add_rev, P_add, P_add]
  simp only [mul_assoc]

omit [DecidableEq n] in
lemma anti (X Y : Mat n) : hs (star X) (star Y) = hs Y X := by
  rw [hs, hs, star_star, trace_mul_comm]

lemma delta_pair (X Z : Mat n) :
    hs (S a X) (S a Z) = hs Z (a.val * X * a.val⁻¹) := by
  rw [polar, polar, anti, D_adjoint, show conj (1/2 : ℂ) = 1/2 by simp [map_ofNat],
    D_add, show (1/2 + 1/2 : ℂ) = 1 by ring, D_one]

lemma U_neg (t : ℝ) : U a (-t) = star (U a t) := by
  unfold U
  rw [P_star]
  simp

lemma U_unit (t : ℝ) : U a t ∈ unitary (Mat n) := by
  constructor <;> rw [← U_neg] <;> unfold U <;>
    rw [Complex.ofReal_neg, mul_neg, ← P_add] <;> simp [P_zero]

lemma U_add (s t : ℝ) : U a (s+t) = U a s * U a t := by
  unfold U
  rw [Complex.ofReal_add, mul_add, P_add]

lemma sigma_eq (t : ℝ) (x : Mat n) : sigma a t x = U a t * x * U a (-t) := by
  unfold sigma D U
  rw [Complex.ofReal_neg, mul_neg]

theorem modular : Spec.modular.{u} := by
  intro n _ _ a
  refine ⟨?_, ?_, D_one a, anti, ?_, ?_, polar a, fun i j => div_pos (lam_pos a i) (lam_pos a j),
    on_unit a, coords a, ?_⟩
  · intro x
    rw [S, mul_assoc, show omega a * P a (-(1/2)) = 1 from cancel a _, mul_one]
  · intro X Y
    constructor
    · intro h
      apply Matrix.ext_iff_trace_mul_left.mpr
      intro W
      have e := (h (star W)).symm.trans (delta_pair a X (star W))
      simpa only [hs, star_star] using e
    · rintro rfl Z
      exact delta_pair a X Z
  · intro X
    have h : 0 ≤ hs (D a (1/4) X) (D a (1/4) X) :=
      (posSemidef_conjTranspose_mul_self _).trace_nonneg
    have hc : conj (1/4 : ℂ) + 1/4 = 1/2 := by
      simp only [map_div₀, map_one, map_ofNat]
      ring
    rw [D_adjoint, D_add, hc] at h
    exact h
  · intro X
    rw [D_add, show (1/2 + 1/2 : ℂ) = 1 by ring]
  · intro t x X
    rw [← sigma_eq]
    unfold sigma D
    rw [neg_neg]
    simp only [mul_assoc, cancel, mul_one]

lemma left_cancel (t : ℝ) (x : Mat n) : star (U a t) * (U a t * x) = x := by
  rw [← mul_assoc, (U_unit a t).1, one_mul]

theorem change : Spec.change.{u} := by
  intro n _ _ a b
  refine ⟨U_unit a, sigma_eq a, fun t => by rw [U_neg]; rfl, ?_, ?_, ?_⟩
  · intro t
    exact (unitary (Mat n)).mul_mem (U_unit b t) (by
      constructor <;> rw [star_star]
      · exact (U_unit a t).2
      · exact (U_unit a t).1)
  · intro s t
    rw [sigma_eq, U_neg]
    simp only [cocycle, U_add, star_mul, mul_assoc, left_cancel]
  · intro t x
    rw [sigma_eq, sigma_eq, U_neg, U_neg]
    simp only [cocycle, star_mul, star_star, mul_assoc, left_cancel]

end IndexGeometry.AN10.D03.Gibbs
