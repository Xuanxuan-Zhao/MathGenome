import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_03_Rational
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_03_Hadamard
import Mathlib.Data.Rat.Lemmas

namespace JointGeometry

open Matrix

private theorem exists_column_basis {m n : Type} [Fintype m] [Fintype n]
    (Q : Matrix m n ℚ) :
    ∃ c : Fin Q.rank ↪ n,
      Submodule.span ℚ (Set.range (Q.col ∘ c)) = Submodule.span ℚ (Set.range Q.col) ∧
      LinearIndependent ℚ (Q.col ∘ c) := by
  rw [Q.rank_eq_finrank_span_cols]
  obtain ⟨f, hf, hspan, hind⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range Q.col)
  choose c hc using hf
  have hcf : Q.col ∘ c = f := funext hc
  have hinj : Function.Injective c := by
    intro i j hij
    exact hind.injective (by rw [← hcf]; exact congrArg Q.col hij)
  refine ⟨⟨c, hinj⟩, ?_⟩
  change Submodule.span ℚ (Set.range (Q.col ∘ c)) = _ ∧ LinearIndependent ℚ (Q.col ∘ c)
  rw [hcf]
  exact ⟨hspan, hind⟩

private theorem abs_cast_int_le_of_dvd {a b : ℤ} (h : a ∣ b) (hb : b ≠ 0) :
    |(a : ℝ)| ≤ |(b : ℝ)| := by
  simpa only [Nat.cast_natAbs, Int.cast_abs] using
    (Nat.cast_le.mpr (Int.natAbs_le_of_dvd_ne_zero h hb) : (a.natAbs : ℝ) ≤ b.natAbs)

private theorem reduced_height_of_divInt (a d : ℤ) (hd : d ≠ 0) :
    |((Rat.divInt a d).num : ℝ)| ≤ |(a : ℝ)| ∧ ((Rat.divInt a d).den : ℝ) ≤ |(d : ℝ)| := by
  constructor
  · by_cases ha : a = 0
    · simp [ha]
    · exact abs_cast_int_le_of_dvd (Rat.num_dvd a hd) ha
  · simpa using abs_cast_int_le_of_dvd (Rat.den_dvd a d) hd

/-- A consistent rational system with integral data admits a sparse solution
with the Hadamard bound on each reduced numerator and denominator. -/
theorem rational_witness_heights :
    Specs.JointGeometry.GEO02_D03_03_Rational.rational_witness_heights_type := by
  classical
  intro m n _ _ A b H Q r hH hA hb hconsistent
  obtain ⟨y, hy⟩ := hconsistent
  obtain ⟨c, hspan, hcols⟩ := exists_column_basis Q
  let B : Matrix m (Fin r) ℚ := Q.submatrix id c
  have hBcols : LinearIndependent ℚ B.col := hcols
  have hBrange : LinearMap.range B.mulVecLin = LinearMap.range Q.mulVecLin := by
    rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
    exact hspan
  obtain ⟨z, hz⟩ : (fun i => (b i : ℚ)) ∈ LinearMap.range B.mulVecLin := by
    rw [hBrange]
    exact ⟨y, hy⟩
  change B.mulVec z = (fun i => (b i : ℚ)) at hz
  let x : n → ℚ := Function.extend c z 0
  have hx_on (j : Fin r) : x (c j) = z j :=
    c.injective.extend_apply z 0 j
  have hx_off {j} (hj : j ∉ Set.range c) : x j = 0 :=
    Function.extend_apply' z (fun _ => 0) j hj
  have hmap (j : n) : j ∈ Finset.univ.map c ↔ j ∈ Set.range c := by simp
  have hxsol : Q.mulVec x = (fun i => (b i : ℚ)) := by
    rw [← hz]
    funext i
    simp only [Matrix.mulVec, dotProduct]
    calc
      ∑ j, Q i j * x j = ∑ j ∈ Finset.univ.map c, Q i j * x j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro j _ hj
        rw [hx_off (mt (hmap j).mpr hj), mul_zero]
      _ = ∑ j, B i j * z j := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl (fun k _ => by rw [hx_on]; rfl)
  refine ⟨x, hxsol, ?_, ?_, ?_⟩
  · calc
      (Finset.univ.filter fun j => x j ≠ 0).card ≤ (Finset.univ.map c).card := by
        apply Finset.card_le_card
        intro j hj
        apply (hmap j).mpr
        by_contra h
        exact (Finset.mem_filter.mp hj).2 (hx_off h)
      _ = r := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · intro hr
    funext j
    apply hx_off
    rintro ⟨k, -⟩
    exact Nat.not_lt_zero k.val (hr ▸ k.isLt)
  · intro hr
    -- A basis of the rows of the selected columns gives an invertible minor.
    have hrB : Bᵀ.rank = r := by
      have hrows : LinearIndependent ℚ Bᵀ.row := hBcols
      simpa only [Fintype.card_fin] using hrows.rank_matrix
    obtain ⟨a, _, ha⟩ := exists_column_basis Bᵀ
    let e : Fin r ≃ Fin Bᵀ.rank := finCongr hrB.symm
    let M : Matrix (Fin r) (Fin r) ℤ := A.submatrix (a ∘ e) c
    let N : Matrix (Fin r) (Fin r) ℚ := M.map fun v => (v : ℚ)
    let b' : Fin r → ℤ := b ∘ a ∘ e
    let v : Fin r → ℚ := fun i => (b' i : ℚ)
    have hNrows : LinearIndependent ℚ N.row := by
      change LinearIndependent ℚ ((Bᵀ.col ∘ a) ∘ e)
      exact ha.comp e e.injective
    have hNu : IsUnit N := Matrix.linearIndependent_row_iff_isUnit.mp hNrows
    have hNdet : N.det ≠ 0 := (N.isUnit_iff_isUnit_det.mp hNu).ne_zero
    have hdetCast : (M.det : ℚ) = N.det := Int.cast_det M
    have hMdet : M.det ≠ 0 := by
      intro h
      exact hNdet (by rw [← hdetCast, h, Int.cast_zero])
    have hv : N.mulVec z = v := by
      funext i
      exact congrFun hz (a (e i))
    have hzC (j : Fin r) : z j = Rat.divInt (M.updateCol j b').det M.det := by
      have hunit := N.isUnit_iff_isUnit_det.mp hNu
      have hinv : N⁻¹ *ᵥ v = z := by
        rw [← hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
      have hc := congrFun (N.det_smul_inv_mulVec_eq_cramer v hunit) j
      rw [hinv, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] at hc
      have hnumCast : ((M.updateCol j b').det : ℚ) = (N.updateCol j v).det := by
        rw [Int.cast_det, Matrix.map_updateCol]
        rfl
      rw [Rat.divInt_eq_div, hdetCast, hnumCast]
      exact (eq_div_iff hNdet).mpr ((mul_comm _ _).trans hc)
    have hden := det_abs_le_hadamard r M H hr hH (fun i j => hA (a (e i)) (c j))
    intro j
    by_cases hj : j ∈ Set.range c
    · obtain ⟨k, rfl⟩ := hj
      rw [hx_on, hzC]
      have hnum := det_abs_le_hadamard r (M.updateCol k b') H hr hH (by
        intro i l
        rw [Matrix.updateCol_apply]
        split
        · exact hb (a (e i))
        · exact hA (a (e i)) (c l))
      exact ⟨(reduced_height_of_divInt _ _ hMdet).1.trans hnum,
        (reduced_height_of_divInt _ _ hMdet).2.trans hden⟩
    · rw [hx_off hj]
      have hbound : 1 ≤ (r : ℝ) ^ ((r : ℝ) / 2) * H ^ r :=
        one_le_mul_of_one_le_of_one_le
          (Real.one_le_rpow (Nat.one_le_cast.mpr hr) (by positivity)) (one_le_pow₀ hH)
      simpa using And.intro (zero_le_one.trans hbound) hbound

end JointGeometry
