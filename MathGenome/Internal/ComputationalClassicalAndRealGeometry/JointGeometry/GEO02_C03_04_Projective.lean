import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C03_04_Projective

namespace JointGeometry.GEO02_C03_04_Projective

open Polynomial

private theorem eval_homogenize_second_zero {K : Type*} [Field K]
    (p : K[X]) (d : ℕ) (x : Fin 2 → K) (hx : x 1 = 0) :
    MvPolynomial.eval x (p.homogenize d) = p.coeff d * x 0 ^ d := by
  simp only [Polynomial.homogenize, MvPolynomial.eval_sum]
  rw [Finset.sum_eq_single (d, 0)]
  · simp [MvPolynomial.eval_monomial, Finsupp.update_eq_add_single]
  · intro ij hij hne
    have hsum := Finset.mem_antidiagonal.mp hij
    have hpos : ij.2 ≠ 0 := by
      intro hz
      exact hne (Prod.ext (by simpa [hz] using hsum) hz)
    rw [MvPolynomial.eval_monomial, Finsupp.update_eq_add_single,
      Finsupp.prod_add_index', Finsupp.prod_single_index, Finsupp.prod_single_index]
    all_goals simp [hx, hpos, pow_add]
  · simp

/-- Evaluation at `[1:0]` extracts the coefficient at the specified degree. -/
theorem homogenize_eval_at_infinity {K : Type*} [Field K] (f : K[X]) (m : ℕ) :
    MvPolynomial.eval (![1, 0] : Fin 2 → AlgebraicClosure K)
      ((f.map (algebraMap K (AlgebraicClosure K))).homogenize m) =
        algebraMap K (AlgebraicClosure K) (f.coeff m) := by
  rw [eval_homogenize_second_zero _ _ _ (by simp)]
  simp [coeff_map]

private theorem actual_resultant_eq_zero_iff {K : Type*} [Field K] {f g : K[X]}
    (hne : f ≠ 0 ∨ g ≠ 0) :
    f.resultant g = 0 ↔
      ∃ a : AlgebraicClosure K,
        f.eval₂ (algebraMap K (AlgebraicClosure K)) a = 0 ∧
        g.eval₂ (algebraMap K (AlgebraicClosure K)) a = 0 := by
  classical
  let φ := algebraMap K (AlgebraicClosure K)
  rw [resultant_eq_zero_iff, and_iff_right hne, ← EuclideanDomain.gcd_isUnit_iff,
    Polynomial.isUnit_iff_degree_eq_zero]
  simp_rw [← root_gcd_iff_root_left_right]
  have hdegree := degree_map_eq_of_injective φ.injective (EuclideanDomain.gcd f g)
  rw [← hdegree]
  simp_rw [eval₂_eq_eval_map]
  refine ⟨IsAlgClosed.exists_root _, ?_⟩
  rintro ⟨a, ha⟩ hd
  have he := eq_C_of_degree_eq_zero hd
  rw [he, eval_C] at ha
  rw [he, ha, map_zero, degree_zero] at hd
  exact WithBot.bot_ne_coe hd

private theorem fixed_resultant_eq_zero_iff {K : Type*} [Field K] (f g : K[X]) (m n : ℕ)
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (hm : 0 < m) (hn : 0 < n) :
    f.resultant g m n = 0 ↔
      (f.coeff m = 0 ∧ g.coeff n = 0) ∨
        ∃ a : AlgebraicClosure K,
          f.eval₂ (algebraMap K (AlgebraicClosure K)) a = 0 ∧
          g.eval₂ (algebraMap K (AlgebraicClosure K)) a = 0 := by
  by_cases hfm : f.natDegree = m
  · have hf0 : f ≠ 0 := by
      intro h
      simp [h] at hfm
      omega
    have hfc : f.coeff m ≠ 0 := by simpa [← hfm, coeff_natDegree] using hf0
    have hpad := resultant_add_right_deg f g m g.natDegree (n - g.natDegree) le_rfl
    rw [Nat.add_sub_of_le hg] at hpad
    rw [hpad, mul_eq_zero, or_iff_right (pow_ne_zero _ hfc)]
    simpa [hfm, hfc] using actual_resultant_eq_zero_iff (f := f) (g := g) (Or.inl hf0)
  · by_cases hgn : g.natDegree = n
    · have hg0 : g ≠ 0 := by
        intro h
        simp [h] at hgn
        omega
      have hgc : g.coeff n ≠ 0 := by simpa [← hgn, coeff_natDegree] using hg0
      have hpad := resultant_add_left_deg f g f.natDegree n (m - f.natDegree) le_rfl
      rw [Nat.add_sub_of_le hf] at hpad
      rw [hpad, mul_eq_zero,
        or_iff_right (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
          (pow_ne_zero _ hgc))]
      simpa [hgn, hgc] using actual_resultant_eq_zero_iff (f := f) (g := g) (Or.inr hg0)
    · have hf' : f.natDegree < m := lt_of_le_of_ne hf hfm
      have hg' : g.natDegree < n := lt_of_le_of_ne hg hgn
      simp [resultant_eq_zero_of_lt_lt f g m n hf' hg',
        coeff_eq_zero_of_natDegree_lt hf', coeff_eq_zero_of_natDegree_lt hg']

/-- The fixed-degree Sylvester resultant detects common zeros in the projective line. -/
theorem resultant_eq_zero_iff_projective_root {K : Type*} [Field K]
    (f g : K[X]) (m n : ℕ) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (hm : 0 < m) (hn : 0 < n) :
    f.resultant g m n = 0 ↔
      ∃ x : Fin 2 → AlgebraicClosure K, x ≠ 0 ∧
        MvPolynomial.eval x ((f.map (algebraMap K (AlgebraicClosure K))).homogenize m) = 0 ∧
        MvPolynomial.eval x ((g.map (algebraMap K (AlgebraicClosure K))).homogenize n) = 0 := by
  let φ := algebraMap K (AlgebraicClosure K)
  have hfinite (p : K[X]) (d : ℕ) (hp : p.natDegree ≤ d)
      (x : Fin 2 → AlgebraicClosure K) (hx : x 1 ≠ 0) :
      MvPolynomial.eval x ((p.map φ).homogenize d) = 0 ↔ p.eval₂ φ (x 0 / x 1) = 0 := by
    rw [eval_homogenize (by rwa [natDegree_map]) x hx, eval_map, mul_eq_zero,
      or_iff_left (pow_ne_zero _ hx)]
  have hinfinite (p : K[X]) (d : ℕ) (x : Fin 2 → AlgebraicClosure K)
      (hx0 : x 0 ≠ 0) (hx1 : x 1 = 0) :
      MvPolynomial.eval x ((p.map φ).homogenize d) = 0 ↔ p.coeff d = 0 := by
    rw [eval_homogenize_second_zero _ _ _ hx1, mul_eq_zero, or_iff_left (pow_ne_zero _ hx0),
      coeff_map]
    exact map_eq_zero_iff φ φ.injective
  rw [fixed_resultant_eq_zero_iff f g m n hf hg hm hn]
  constructor
  · rintro (⟨hf0, hg0⟩ | ⟨a, hfa, hga⟩)
    · refine ⟨![1, 0], ?_, ?_, ?_⟩
      · intro h
        simpa using congrFun h (0 : Fin 2)
      · simp [homogenize_eval_at_infinity, hf0]
      · simp [homogenize_eval_at_infinity, hg0]
    · have hx : (![a, 1] : Fin 2 → AlgebraicClosure K) 1 ≠ 0 := by simp
      refine ⟨![a, 1], ?_, (hfinite f m hf _ hx).2 ?_, (hfinite g n hg _ hx).2 ?_⟩
      · intro h
        exact hx (congrFun h 1)
      · simpa using hfa
      · simpa using hga
  · rintro ⟨x, hx, hfx, hgx⟩
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := by
        intro h
        apply hx
        funext i
        fin_cases i
        · exact h
        · exact hx1
      exact Or.inl ⟨(hinfinite f m x hx0 hx1).1 hfx, (hinfinite g n x hx0 hx1).1 hgx⟩
    · exact Or.inr ⟨x 0 / x 1, (hfinite f m hf x hx1).1 hfx, (hfinite g n hg x hx1).1 hgx⟩

end JointGeometry.GEO02_C03_04_Projective
