import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Substitute
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word
import Mathlib.Data.Nat.Choose.Bounds

open scoped BigOperators

namespace LocalUniformity.Substitute

open SubstituteSpec

universe u v

noncomputable section

private theorem binomial_expansion (a b x : ℝ) (j : ℕ) :
    (a * x + b) ^ j =
      ∑ i ∈ Finset.range (j + 1), binomialCoefficient a b j i * x ^ i := by
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro i _
  simp only [binomialCoefficient, mul_pow]
  ring

private theorem abs_binomialCoefficient_le {a b R : ℝ} (hR : 1 ≤ R)
    (ha : |a| ≤ R) (hb : |b| ≤ R) (j i : ℕ) :
    |binomialCoefficient a b j i| ≤ 2 ^ j * R ^ j := by
  by_cases hi : i ≤ j
  · have hc : (j.choose i : ℝ) ≤ 2 ^ j := by exact_mod_cast Nat.choose_le_two_pow j i
    rw [binomialCoefficient, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
      abs_pow, abs_pow]
    calc
      _ ≤ (2 ^ j * R ^ i) * R ^ (j - i) := by
        gcongr
      _ = 2 ^ j * R ^ j := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hi]
  · simp [binomialCoefficient, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi),
      show 0 ≤ R by positivity]

theorem product_binomial : productBinomialStatement := by
  intro m j a b x R hR ha hb
  constructor
  · simp_rw [binomial_expansion]
    exact Finset.prod_univ_sum _ _
  · intro i
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun l _ => abs_binomialCoefficient_le (hR l) (ha l) (hb l) (j l) (i l))

private def substitutedCoefficients {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {k : ℕ} (a b : ℝ) (X : Fin (k + 1) → V) (i : Fin (k + 1)) : V :=
  ∑ j : Fin (k + 1), binomialCoefficient a b j i • X j

private theorem substitutedCoefficients_eval {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {k : ℕ} (a b x : ℝ) (X : Fin (k + 1) → V) :
    (∑ j : Fin (k + 1), (a * x + b) ^ (j : ℕ) • X j) =
    ∑ i : Fin (k + 1), x ^ (i : ℕ) • substitutedCoefficients a b X i := by
  have hexpand (j : Fin (k + 1)) :
      (a * x + b) ^ (j : ℕ) =
        ∑ i : Fin (k + 1), binomialCoefficient a b j i * x ^ (i : ℕ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => binomialCoefficient a b j i * x ^ i),
      binomial_expansion]
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt)))
    intro i _ hi
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    simp [binomialCoefficient, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi)]
  simp only [substitutedCoefficients, Finset.smul_sum, smul_smul, hexpand, Finset.sum_smul]
  rw [Finset.sum_comm]
  congr 1
  ext i
  congr 1
  ext j
  rw [mul_comm]

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}

private theorem coordinate_substitutedCoefficients
    (B : AdaptedIntegralBasis M d) (a b : ℝ) (X : Fin (k + 1) → N.Algebra)
    (i : Fin (k + 1)) (l : Fin d) :
    B.basis.repr (substitutedCoefficients a b X i) l =
      ∑ j : Fin (k + 1), binomialCoefficient a b j i * B.basis.repr (X j) l := by
  simp [substitutedCoefficients, map_sum, Finsupp.finsetSum_apply, Finsupp.smul_apply]

private theorem coefficients_bound (B : AdaptedIntegralBasis M d)
    {Q R a b : ℝ} (hQ : 0 ≤ Q) (hR : 1 ≤ R) (ha : |a| ≤ R) (hb : |b| ≤ R)
    {X : Fin (k + 1) → N.Algebra}
    (hX : ∀ j, ‖fun l : Fin d => B.basis.repr (X j) l‖ ≤ Q) (i : Fin (k + 1)) :
    ‖fun l : Fin d => B.basis.repr (substitutedCoefficients a b X i) l‖ ≤ smoothBound k Q R := by
  have hR0 : 0 ≤ R := by positivity
  apply (pi_norm_le_iff_of_nonneg (by unfold smoothBound; positivity)).2
  intro l
  simp only [Real.norm_eq_abs, coordinate_substitutedCoefficients]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin (k + 1), (2 ^ k * R ^ k) * Q := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      have hcoord : |B.basis.repr (X j) l| ≤ Q := by
        simpa only [Real.norm_eq_abs] using (norm_le_pi_norm
          (fun l : Fin d => B.basis.repr (X j) l) l).trans (hX j)
      have hj : (j : ℕ) ≤ k := Nat.le_of_lt_succ j.isLt
      have hcoeff := abs_binomialCoefficient_le hR ha hb j i
      exact mul_le_mul (hcoeff.trans (by gcongr; norm_num)) hcoord (abs_nonneg _) (by positivity)
    _ = smoothBound k Q R := by simp [smoothBound, nsmul_eq_mul]; ring

theorem smooth_affine : smoothAffineStatement.{u,v} := by
  intro N k d M B g J I Q R a b hg hQ hR hI ha hb
  obtain ⟨had, hJ, X, hX, heval⟩ := hg
  let α := a * I.length / J.length
  let β := (a * I.v + b - J.v) / J.length
  refine ⟨Word.affine N k M.toFilteredLieGroup a b g had, hI,
    substitutedCoefficients α β X, coefficients_bound B hQ hR ha hb hX, ?_⟩
  intro t
  have harg : (a * t + b - J.v) / J.length =
      α * ((t - I.v) / I.length) + β := by
    dsimp [α, β]
    field_simp
    ring
  rw [heval, harg, substitutedCoefficients_eval]

theorem restriction : restrictionStatement.{u,v} := by
  intro N k d M B g J I Q hg hI hleft hright
  have hJ := hg.2.1
  obtain ⟨X, hX, _⟩ := hg.2.2
  have hQ := (norm_nonneg _).trans (hX 0)
  have hlen : I.length ≤ J.length := by linarith
  have hshift : I.v - J.v ≤ J.length := by linarith
  have h := smooth_affine B g J I Q 1 1 0 hg hQ (le_refl 1) hI
  simpa using h
    (by rw [one_mul, abs_of_pos (div_pos hI hJ)]; exact (div_le_one hJ).2 hlen)
    (by rw [one_mul, add_zero, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hleft) hJ.le)]
        exact (div_le_one hJ).2 hshift)


theorem smooth_reverse : smoothReverseStatement.{u,v} := by
  intro N k d M B g J I Q q r hg hQ hI hq _ hlen hshift
  have hJ := hg.2.1
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hqJ : 0 < (q : ℝ) * J.length := mul_pos hq' hJ
  have hlen' := (div_le_iff₀ hqJ).2 hlen
  have hQ₂ : Q ≤ Q ^ 2 + 1 := by
    nlinarith [mul_nonneg (show 0 ≤ Q by positivity) (sub_nonneg.mpr hQ)]
  have hslope : |(1 / (q : ℝ)) * I.length / J.length| ≤ Q ^ 2 + 1 := by
    rw [one_div, inv_mul_eq_div, div_div, abs_of_pos (div_pos hI hqJ)]
    exact hlen'.trans hQ₂
  have hconst :
      |((1 / (q : ℝ)) * I.v + -(r : ℝ) / q - J.v) / J.length| ≤ Q ^ 2 + 1 := by
    have h :
        ((1 / (q : ℝ)) * I.v + -(r : ℝ) / q - J.v) / J.length =
          (I.v - (r : ℝ) - (q : ℝ) * J.v) / ((q : ℝ) * J.length) := by
      field_simp
      ring
    rw [h, abs_div, abs_of_pos hqJ]
    apply (div_le_iff₀ hqJ).2
    calc
      _ ≤ Q * I.length + (q : ℝ) * J.length := hshift
      _ ≤ Q * (Q * ((q : ℝ) * J.length)) + (q : ℝ) * J.length := by gcongr
      _ = (Q ^ 2 + 1) * ((q : ℝ) * J.length) := by ring
  have h := smooth_affine B g J I Q (Q ^ 2 + 1) (1 / q) (-(r : ℝ) / q)
    hg (by positivity) (hQ.trans hQ₂) hI hslope hconst
  simpa only [sub_div, sub_eq_add_neg, neg_div, one_div, inv_mul_eq_div, add_div] using h

private theorem scaled_binomialCoefficient (a b : ℤ) {m : ℕ} (hm : 0 < m)
    {j i k : ℕ} (hjk : j ≤ k) (hij : i ≤ j) :
    (m : ℝ) ^ k * binomialCoefficient ((a : ℝ) / m) ((b : ℝ) / m) j i =
      (((j.choose i : ℤ) * a ^ i * b ^ (j - i) * (m : ℤ) ^ (k - j) : ℤ) : ℝ) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  rw [binomialCoefficient, div_pow, div_pow,
    show (m : ℝ) ^ k = (m : ℝ) ^ i * (m : ℝ) ^ (j - i) * (m : ℝ) ^ (k - j) by
      rw [← pow_add, ← pow_add, Nat.add_sub_of_le hij, Nat.add_sub_of_le hjk]]
  field_simp [hm']

private theorem rational_common (B : AdaptedIntegralBasis M d) (g : ℝ → N.G)
    (Q : ℝ) (a b : ℤ) {m : ℕ} (hm : 0 < m) (h : B.denominatorAtMost g Q) :
    B.denominatorAtMost (fun t => g ((a : ℝ) / m * t + (b : ℝ) / m))
      (Q * (m : ℝ) ^ k) := by
  obtain ⟨had, D, hD, hDQ, X, hX, heval⟩ := h
  let α : ℝ := (a : ℝ) / m
  let β : ℝ := (b : ℝ) / m
  refine ⟨Word.affine N k M.toFilteredLieGroup α β g had,
    D * m ^ k, Nat.mul_pos hD (pow_pos hm _), ?_,
    substitutedCoefficients α β X, ?_, ?_⟩
  · push_cast
    gcongr
  · intro i l
    choose z hz using hX
    refine ⟨∑ j : Fin (k + 1),
      (j.val.choose i : ℤ) * a ^ (i : ℕ) * b ^ (j.val - i) *
        (m : ℤ) ^ (k - j.val) * z j l, ?_⟩
    rw [coordinate_substitutedCoefficients]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : (i : ℕ) ≤ j
    · have hjk : (j : ℕ) ≤ k := Nat.le_of_lt_succ j.isLt
      have hbin := scaled_binomialCoefficient a b hm hjk hij
      push_cast at hbin
      calc
        _ = ((m : ℝ) ^ k * binomialCoefficient α β j i) *
            ((D : ℝ) * B.basis.repr (X j) l) := by ring
        _ = _ := by rw [hz, hbin]
    · have hzchoose := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hij)
      simp [binomialCoefficient, hzchoose]
  · intro t
    rw [heval, substitutedCoefficients_eval]

theorem rational_affine : rationalAffineStatement.{u,v} := by
  intro N k d M B g Q a b p q hg hp hq
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have h := rational_common B g Q (a * (q : ℤ)) (b * (p : ℤ)) (Nat.mul_pos hp hq) hg
  push_cast at h
  convert h using 2
  field_simp

theorem rational_reverse : rationalReverseStatement.{u,v} := by
  intro N k d M B g Q q r hg hq
  have h := rational_common B g Q 1 (-r) hq hg
  push_cast at h
  simpa only [sub_div, sub_eq_add_neg, neg_div, one_div, inv_mul_eq_div, add_div] using h

theorem rational_translate : rationalTranslateStatement.{u,v} := by
  intro N k d M B g Q r hg
  simpa using rational_reverse B g Q 1 r hg (by decide)

theorem translate : translateStatement.{u,v} := by
  intro N k d M B g Q L H v₀ hg hQ hL hv hLH
  have hH := hg.2.1
  have hQ' : 0 < Q := by positivity
  have hLQ : L ≤ Q * H := by
    have := (div_le_iff₀ hQ').1 hLH
    linarith
  have hLQ' := (div_le_iff₀ hH).2 hLQ
  have hQ₂ : Q ≤ Q ^ 2 := by nlinarith [mul_nonneg hQ'.le (sub_nonneg.mpr hQ)]
  have h := smooth_affine B g ⟨0, H⟩ ⟨0, L⟩ Q (Q ^ 2) 1 (-(v₀ : ℝ))
    hg hQ'.le (hQ.trans hQ₂) hL
    (by simpa [abs_of_pos (div_pos hL hH)] using hLQ'.trans hQ₂)
    (by
      simp only [mul_zero, zero_add, sub_zero, abs_div, abs_neg, abs_of_pos hH]
      apply (div_le_iff₀ hH).2
      calc
        _ ≤ Q * L := hv
        _ ≤ Q * (Q * H) := mul_le_mul_of_nonneg_left hLQ hQ'.le
        _ = Q ^ 2 * H := by ring)
  obtain ⟨had, _, X, hX, heval⟩ := h
  refine ⟨by simpa [sub_eq_add_neg] using had,
    fun i => (L ^ (i : ℕ))⁻¹ • X i, ?_, ?_⟩
  · intro i
    have hcoord :
        (fun l : Fin d => B.basis.repr ((L ^ (i : ℕ))⁻¹ • X i) l) =
          (L ^ (i : ℕ))⁻¹ • (fun l : Fin d => B.basis.repr (X i) l) := by
      ext l
      simp [Finsupp.smul_apply]
    rw [hcoord, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simpa [div_eq_mul_inv, mul_comm] using
      mul_le_mul_of_nonneg_left (hX i) (show 0 ≤ (L ^ (i : ℕ))⁻¹ by positivity)
  · intro t
    rw [sub_eq_add_neg, ← one_mul t, heval]
    simp only [one_mul, sub_zero, div_pow, smul_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [div_eq_mul_inv]

end

end LocalUniformity.Substitute
