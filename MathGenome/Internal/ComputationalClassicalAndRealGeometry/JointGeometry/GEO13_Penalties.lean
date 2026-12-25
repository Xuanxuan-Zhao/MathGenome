import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cones
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Penalties
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace JointGeometry.GEO13

open scoped BigOperators
open MvPolynomial

private theorem exists_continuous_penalty {X : Type*} [TopologicalSpace X] {k : ℕ}
    {D : Set X} (hD : IsCompact D) {f : X → ℝ} (hf : Continuous f)
    {g : Fin k → X → ℝ} (hg : ∀ i, Continuous (g i))
    (hpos : ∀ x ∈ D, (∀ i, 0 ≤ g i x) → 0 < f x) :
    ∃ e c : ℝ, 0 < e ∧ 0 ≤ c ∧ ∀ x ∈ D,
      e ≤ f x - c * ∑ i, (max 0 (-g i x)) ^ 2 * g i x := by
  classical
  let K : Set X := {x | ∀ i, 0 ≤ g i x}
  have hKclosed : IsClosed K := by
    have hEq : K = ⋂ i, {x | (0 : ℝ) ≤ g i x} := by
      ext x
      change (∀ i, 0 ≤ g i x) ↔ _
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le continuous_const (hg i)
  obtain ⟨m, hm, hmin⟩ := (hD.inter_right hKclosed).exists_forall_le' hf.continuousOn
    (a := 0) (fun x hx => hpos x hx.1 hx.2)
  let e := m / 2
  have he : 0 < e := half_pos hm
  let E : Set X := D ∩ {x | f x ≤ e}
  have hE : IsCompact E := hD.inter_right (isClosed_le hf continuous_const)
  let P (x : X) := ∑ i, (max 0 (-g i x)) ^ 3
  have hP : Continuous P :=
    continuous_finsetSum _ fun i _ => (continuous_const.max (hg i).neg).pow 3
  have hPn (x : X) : 0 ≤ P x :=
    Finset.sum_nonneg fun _ _ => pow_nonneg (le_max_left _ _) _
  have hPp (x : X) (hx : x ∈ E) : 0 < P x := by
    have hn : ¬ ∀ i, 0 ≤ g i x := by
      intro h
      have h₁ := hmin x ⟨hx.1, h⟩
      have h₂ : f x ≤ m / 2 := hx.2
      linarith
    obtain ⟨i, hi⟩ := not_forall.mp hn
    have hp : 0 < max 0 (-g i x) := (neg_pos.mpr (lt_of_not_ge hi)).trans_le (le_max_right _ _)
    exact (pow_pos hp 3).trans_le
      (Finset.single_le_sum (fun j _ => pow_nonneg (le_max_left 0 (-g j x)) 3)
        (Finset.mem_univ i))
  obtain ⟨r, hr, hbound⟩ := hE.exists_forall_le' hP.continuousOn hPp
  obtain ⟨L, hL⟩ := hD.bddBelow_image hf.continuousOn
  let c := max 0 (e - L) / r
  have hc : 0 ≤ c := div_nonneg (le_max_left _ _) hr.le
  refine ⟨e, c, he, hc, fun x hx => ?_⟩
  have hsum : (∑ i, (max 0 (-g i x)) ^ 2 * g i x) = -P x := by
    rw [show -P x = ∑ i, -((max 0 (-g i x)) ^ 3) from
      (Finset.sum_neg_distrib ..).symm]
    apply Finset.sum_congr rfl
    intro i _
    rcases le_total 0 (g i x) with hi | hi
    · simp [max_eq_left (neg_nonpos.mpr hi)]
    · rw [max_eq_right (neg_nonneg.mpr hi)]
      ring
  rw [hsum, mul_neg, sub_neg_eq_add]
  by_cases hxe : f x ≤ e
  · have hcf : max 0 (e - L) = c * r := ((div_mul_cancel₀ _ hr.ne') : c * r = _).symm
    have hcr := mul_le_mul_of_nonneg_left (hbound x ⟨hx, hxe⟩) hc
    have hlx := hL (Set.mem_image_of_mem f hx)
    have hmax : e - L ≤ max 0 (e - L) := le_max_right _ _
    linarith
  · exact (le_of_lt (lt_of_not_ge hxe)).trans (le_add_of_nonneg_right (mul_nonneg hc (hPn x)))

private def polynomialFunctions (n : ℕ) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] C(Fin n → ℝ, ℝ) :=
  aeval fun i => ⟨fun x => x i, continuous_apply i⟩

private theorem polynomialFunctions_apply {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) : polynomialFunctions n p x = eval x p := by
  unfold polynomialFunctions
  change (ContinuousMap.evalAlgHom ℝ ℝ x) (aeval _ p) = _
  rw [MvPolynomial.comp_aeval_apply]
  rfl

private theorem exists_polynomial_approximation {n : ℕ} {D : Set (Fin n → ℝ)}
    (hD : IsCompact D) {a : (Fin n → ℝ) → ℝ} (ha : Continuous a)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : MvPolynomial (Fin n) ℝ, ∀ x ∈ D, |eval x b - a x| < δ := by
  have hsep : (polynomialFunctions n).range.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h
      exact hxy (funext h)
    refine ⟨_, ⟨polynomialFunctions n (X i), ⟨⟨X i, rfl⟩, rfl⟩⟩, ?_⟩
    simpa only [polynomialFunctions_apply, eval_X] using hi
  obtain ⟨q, ⟨b, rfl⟩, hq⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      hsep ⟨a, ha⟩ hD hδ
  exact ⟨b, fun x hx => by
    have hh := hq x hx
    change ‖polynomialFunctions n b x - a x‖ < δ at hh
    simpa only [polynomialFunctions_apply, Real.norm_eq_abs] using hh⟩

private theorem exists_polynomial_square_approximation {n : ℕ} {D : Set (Fin n → ℝ)}
    (hD : IsCompact D) {a g : (Fin n → ℝ) → ℝ} (ha : Continuous a) (hg : Continuous g)
    (c : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ b : MvPolynomial (Fin n) ℝ, ∀ x ∈ D,
      |c * ((eval x b) ^ 2 * g x - (a x) ^ 2 * g x)| ≤ d := by
  let W (x : Fin n → ℝ) := |c| * ((1 + 2 * |a x|) * |g x|)
  have hW : Continuous W :=
    continuous_const.mul ((continuous_const.add (continuous_const.mul ha.abs)).mul hg.abs)
  obtain ⟨M, hM⟩ := hD.bddAbove_image hW.continuousOn
  let R := max 1 M
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  let δ := min 1 (d / R)
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hd hR)
  obtain ⟨b, hb⟩ := exists_polynomial_approximation hD ha hδ
  refine ⟨b, fun x hx => ?_⟩
  have hdiff := (hb x hx).le
  have hsum : |eval x b + a x| ≤ 1 + 2 * |a x| := calc
    |eval x b + a x| = |(eval x b - a x) + 2 * a x| := by
      congr 1
      ring
    _ ≤ |eval x b - a x| + |2 * a x| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact add_le_add (hdiff.trans (min_le_left _ _)) le_rfl
  calc
    |c * ((eval x b) ^ 2 * g x - (a x) ^ 2 * g x)| =
        |eval x b - a x| * (|c| * (|eval x b + a x| * |g x|)) := by
      rw [show c * ((eval x b) ^ 2 * g x - (a x) ^ 2 * g x) =
        (eval x b - a x) * (c * ((eval x b + a x) * g x)) by ring]
      simp only [abs_mul]
    _ ≤ |eval x b - a x| * W x :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum (abs_nonneg _))
          (abs_nonneg _)) (abs_nonneg _)
    _ ≤ δ * R :=
      mul_le_mul hdiff ((hM (Set.mem_image_of_mem W hx)).trans (le_max_right _ _))
        (by dsimp [W]; positivity) hδ.le
    _ ≤ d := (le_div_iff₀ hR).mp (min_le_right _ _)

/-- On the enclosing box, subtracting a nonnegative multiple of polynomial
square penalties gives a polynomial bounded below by a positive constant. -/
theorem exists_polynomial_penalty : Specs.JointGeometry.GEO13.exists_polynomial_penalty := by
  classical
  intro n k g f B _ D _hKD hpos
  have hD : IsCompact D := isCompact_univ_pi fun _ => isCompact_Icc
  let a (i : Fin k) (x : Fin n → ℝ) := max 0 (-eval x (g i))
  have ha (i : Fin k) : Continuous (a i) :=
    continuous_const.max (continuous_eval (p := g i)).neg
  obtain ⟨e, c, he, hc, hpen⟩ := exists_continuous_penalty hD
    (continuous_eval (p := f)) (g := fun i x => eval x (g i))
    (fun i => continuous_eval (p := g i)) (fun x _ hx => hpos x hx)
  let d := (e / 2) / ((k : ℝ) + 1)
  have hd : 0 < d := div_pos (half_pos he) (by positivity)
  have happrox (i : Fin k) := exists_polynomial_square_approximation hD (ha i)
    (continuous_eval (p := g i)) c hd
  choose b hb using happrox
  refine ⟨e / 2, c, half_pos he, hc, b, fun x hx => ?_⟩
  have herr :
      c * ((∑ i, (eval x (b i)) ^ 2 * eval x (g i)) -
        ∑ i, (a i x) ^ 2 * eval x (g i)) ≤ e / 2 := calc
    _ = ∑ i, c * ((eval x (b i)) ^ 2 * eval x (g i) -
        (a i x) ^ 2 * eval x (g i)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ ∑ _i : Fin k, d := Finset.sum_le_sum fun i _ => (le_abs_self _).trans (hb i x hx)
    _ = (k : ℝ) * d := by simp
    _ ≤ e / 2 := by
      have hde : d * ((k : ℝ) + 1) = e / 2 := div_mul_cancel₀ _ (by positivity)
      linarith [hd.le]
  have hbase : e ≤ eval x f - c * ∑ i, (a i x) ^ 2 * eval x (g i) := hpen x hx
  linarith only [hbase, herr]

end JointGeometry.GEO13
