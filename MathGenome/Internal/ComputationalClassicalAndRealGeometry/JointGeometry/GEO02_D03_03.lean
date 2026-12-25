import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_01_Matrix
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_03_Rational

namespace JointGeometry.GEO02_D03_03

open BoundedIdeal
open scoped Matrix

theorem linearWitnessHeights : Specs.linearWitnessHeights :=
  JointGeometry.rational_witness_heights

private theorem coeff_multipliers {n s B : ℕ} {f : Fin s → Poly ℚ n}
    (x : Col B f → ℚ) (i : Fin s) (a : Fin n →₀ ℕ) :
    (multipliers x i).coeff a = 0 ∨ ∃ c : Col B f, (multipliers x i).coeff a = x c := by
  classical
  simp only [multipliers, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases ha : ∃ e : ↥(columnExponents B (f i)), exponent e.val = a
  · obtain ⟨e, he⟩ := ha
    refine Or.inr ⟨⟨i, e⟩, ?_⟩
    rw [Fintype.sum_eq_single e]
    · simp [he]
    · intro g hge
      refine ite_eq_right fun hg => hge (Subtype.ext ?_)
      funext j
      exact congrArg (fun z : Fin n →₀ ℕ => z j) (hg.trans he.symm)
  · exact Or.inl (Finset.sum_eq_zero fun e _ => ite_eq_right fun he => ha ⟨e, he⟩)

theorem polynomialWitnessHeights : Specs.polynomialWitnessHeights := by
  classical
  intro n s B F G H f h r hF hH hcoeffF hcoeffG hw
  have hf (i : Fin s) : f i ≠ 0 := by
    intro hz
    apply hF i
    exact MvPolynomial.map_injective _ (Int.cast_injective (α := ℚ))
      (hz.trans (map_zero (MvPolynomial.map (Int.castRingHom ℚ))).symm)
  obtain ⟨hh, hy⟩ := (witnessIff B f h hf).mp hw
  rw [← Matrix.range_mulVecLin, LinearMap.mem_range] at hy
  let A : Matrix (Row n B) (Col B f) ℤ := Matrix.of fun j c =>
    if ∀ l, c.2.val l ≤ j.val l then
      (F c.1).coeff (exponent fun l => j.val l - c.2.val l)
    else 0
  let b : Row n B → ℤ := fun j => G.coeff (exponent j.val)
  have hA : A.map (fun z => (z : ℚ)) = coefficientMatrix B f := by
    ext j c
    simp only [A, coefficientMatrix, Matrix.map_apply, Matrix.of_apply, f,
      MvPolynomial.coeff_map, Int.coe_castRingHom]
    split <;> simp
  have hb : (fun j => (b j : ℚ)) = targetVector (B := B) h := by
    funext j
    simp [b, targetVector, h, MvPolynomial.coeff_map]
  have hA_bound (j : Row n B) (c : Col B f) : |(A j c : ℝ)| ≤ H := by
    simp only [A, Matrix.of_apply]
    split
    · exact hcoeffF _ _
    · simpa only [Int.cast_zero, abs_zero] using (zero_le_one.trans hH)
  have hb_bound (j : Row n B) : |(b j : ℝ)| ≤ H := hcoeffG _
  have hconsistent : ∃ y, (A.map fun z => (z : ℚ)).mulVec y = fun j => (b j : ℚ) := by
    rw [hA, hb]
    exact hy
  obtain ⟨x, hx, _, hxzero, hxheight⟩ :=
    JointGeometry.rational_witness_heights _ _ A b H hH hA_bound hb_bound hconsistent
  simp only [hA, hb] at hx hxzero hxheight
  refine ⟨multipliers x, (reconstruct B f h x hh).mp hx, ?_, ?_⟩
  · intro hr
    rw [hxzero hr]
    funext i
    simp [multipliers, MvPolynomial.monomial_zero]
  · intro hr i a
    rcases coeff_multipliers x i a with hz | ⟨c, hc⟩
    · rw [hz]
      have hone : 1 ≤ (r : ℝ) ^ ((r : ℝ) / 2) * H ^ r :=
        one_le_mul_of_one_le_of_one_le
          (Real.one_le_rpow (Nat.one_le_cast.mpr hr) (by positivity)) (one_le_pow₀ hH)
      simpa using And.intro (zero_le_one.trans hone) hone
    · rw [hc]
      exact hxheight hr c

private theorem integral_mul_of_den_dvd (q : ℚ) {d : ℕ} (hd : q.den ∣ d) :
    ∃ z : ℤ, (z : ℚ) = (d : ℚ) * q := by
  obtain ⟨k, rfl⟩ := hd
  refine ⟨(k : ℤ) * q.num, ?_⟩
  have hq : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have hnum : (q.num : ℚ) = q * (q.den : ℚ) := (div_eq_iff hq).mp q.num_div_den
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, hnum]
  ring

theorem clearDenominators : Specs.clearDenominators := by
  classical
  intro m n _ _ Q v
  let d : m → ℕ := fun i => (v i).den * ∏ j, (Q i j).den
  have hd (i : m) : 0 < d i :=
    Nat.mul_pos (v i).den_pos (Finset.prod_pos fun j _ => (Q i j).den_pos)
  have hdenA (i : m) (j : n) : (Q i j).den ∣ d i :=
    (Finset.dvd_prod_of_mem (fun k => (Q i k).den) (Finset.mem_univ j)).trans
      (dvd_mul_left _ _)
  have hdenb (i : m) : (v i).den ∣ d i := dvd_mul_right _ _
  choose a ha using fun i j => integral_mul_of_den_dvd (Q i j) (hdenA i j)
  choose b hb using fun i => integral_mul_of_den_dvd (v i) (hdenb i)
  let A : Matrix m n ℤ := Matrix.of a
  let P : Matrix m n ℚ := A.map fun z => (z : ℚ)
  have hA (i j) : P i j = (d i : ℚ) * Q i j := ha i j
  have hrank : P.rank = Q.rank := by
    have hmul : P = Matrix.diagonal (fun i => (d i : ℚ)) * Q := by
      ext i j
      rw [Matrix.diagonal_mul]
      exact hA i j
    rw [hmul]
    apply Matrix.rank_mul_eq_right_of_det_ne_zero
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (hd i).ne'
  have hsol (x : n → ℚ) : P.mulVec x = (fun i => (b i : ℚ)) ↔ Q.mulVec x = v := by
    have hrow (i : m) : P.mulVec x i = (d i : ℚ) * Q.mulVec x i := by
      simp only [Matrix.mulVec, dotProduct, hA, Finset.mul_sum, mul_assoc]
    constructor
    · intro hx
      funext i
      have hi := congrFun hx i
      rw [hrow, hb] at hi
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (hd i).ne') hi
    · intro hx
      funext i
      exact (hrow i).trans (by rw [hx, hb])
  refine ⟨d, A, b, hd, hA, hb, hrank, hsol, ?_⟩
  intro H hH hAH hbH ⟨y, hy⟩
  obtain ⟨x, hx, hsparse, hzero, hheight⟩ :=
    JointGeometry.rational_witness_heights m n A b H hH hAH hbH ⟨y, (hsol y).mpr hy⟩
  change (Finset.univ.filter (fun j => x j ≠ 0)).card ≤ P.rank at hsparse
  change P.rank = 0 → x = 0 at hzero
  change (0 < P.rank → _) at hheight
  rw [hrank] at hsparse hzero hheight
  exact ⟨x, (hsol x).mp hx, hsparse, hzero, hheight⟩

end JointGeometry.GEO02_D03_03
