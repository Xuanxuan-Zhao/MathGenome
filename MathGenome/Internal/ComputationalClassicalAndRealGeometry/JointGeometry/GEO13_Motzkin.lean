import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Motzkin
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cones
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BoxIdentity
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace JointGeometry.GEO13_Motzkin

open MvPolynomial
open scoped BigOperators

noncomputable section

abbrev motzkin := Specs.JointGeometry.GEO13_Motzkin.motzkin

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem motzkin_nonneg [IsRealClosed R] (a : Fin 2 → R) : 0 ≤ eval a (motzkin R) := by
  let x := a 0
  let y := a 1
  simp only [motzkin, Specs.JointGeometry.GEO13_Motzkin.motzkin, map_sub, map_add,
    map_mul, map_pow, map_one, eval_X, eval_C]
  change 0 ≤ x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 + 1 - 3 * (x ^ 2 * y ^ 2)
  have h : (1 + x ^ 2) * (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 + 1 - 3 * (x ^ 2 * y ^ 2)) =
      (1 - x ^ 2 * y ^ 2) ^ 2 + (x * (1 - y ^ 2)) ^ 2 + (x * y * (1 - x ^ 2)) ^ 2 := by
    ring
  refine nonneg_of_mul_nonneg_right ?_ (by positivity : 0 < 1 + x ^ 2)
  rw [h]
  positivity

private abbrev Exponent := Fin 2 →₀ ℕ

private def exponent (a b : ℕ) : Exponent :=
  Finsupp.single 0 a + Finsupp.single 1 b

@[simp] private theorem exponent_zero (a b : ℕ) : exponent a b 0 = a := by
  simp [exponent]

@[simp] private theorem exponent_one (a b : ℕ) : exponent a b 1 = b := by
  simp [exponent]

private theorem exponent_coordinates (d : Exponent) : exponent (d 0) (d 1) = d := by
  ext i
  fin_cases i <;> simp

private theorem exponent_injective {a b c d : ℕ} (h : exponent a b = exponent c d) :
    a = c ∧ b = d := by
  exact ⟨by simpa using congrArg (fun e : Exponent => e 0) h,
    by simpa using congrArg (fun e : Exponent => e 1) h⟩

private theorem weight_coordinates (w : Fin 2 → ℤ) (d : Exponent) :
    Finsupp.weight w d = (d 0 : ℤ) * w 0 + (d 1 : ℤ) * w 1 := by
  calc
    _ = Finsupp.weight w (exponent (d 0) (d 1)) :=
      congrArg (Finsupp.weight w) (exponent_coordinates d).symm
    _ = _ := by simp [exponent, Finsupp.weight_single]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem motzkin_monomials :
    motzkin R = monomial (exponent 4 2) 1 + monomial (exponent 2 4) 1 + 1 -
      monomial (exponent 2 2) 3 := by
  simp [motzkin, Specs.JointGeometry.GEO13_Motzkin.motzkin, exponent, X_pow_eq_monomial,
    monomial_mul_monomial, C_mul_monomial]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem motzkin_support {d : Exponent} (h : d ∈ (motzkin R).support) :
    d = exponent 4 2 ∨ d = exponent 2 4 ∨ d = 0 ∨ d = exponent 2 2 := by
  classical
  by_contra! hn
  have hc := mem_support_iff.mp h
  rw [motzkin_monomials] at hc
  simp [coeff_monomial, coeff_one, Ne.symm hn.1, Ne.symm hn.2.1, Ne.symm hn.2.2.1,
    Ne.symm hn.2.2.2] at hc

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- At twice a common upper weight bound the coefficient of a square comes
entirely from the product of its two parts of maximal allowed weight. -/
private theorem component_sq (w : Fin 2 → ℤ) (r : ℤ) (p : MvPolynomial (Fin 2) R)
    (hp : ∀ d ∈ p.support, Finsupp.weight w d ≤ r) :
    weightedHomogeneousComponent w (r + r) (p ^ 2) =
      (weightedHomogeneousComponent w r p) ^ 2 := by
  classical
  ext d
  simp only [pow_two, coeff_weightedHomogeneousComponent, coeff_mul]
  split_ifs with hd
  · apply Finset.sum_congr rfl
    intro ab hab
    have hw : Finsupp.weight w ab.1 + Finsupp.weight w ab.2 = r + r := by
      rw [← map_add, Finset.mem_antidiagonal.mp hab, hd]
    by_cases ha : p.coeff ab.1 = 0
    · simp [ha]
    by_cases hb : p.coeff ab.2 = 0
    · simp [hb]
    have h₁ := hp _ (mem_support_iff.mpr ha)
    have h₂ := hp _ (mem_support_iff.mpr hb)
    have h₃ : Finsupp.weight w ab.1 = r := by omega
    have h₄ : Finsupp.weight w ab.2 = r := by omega
    simp [h₃, h₄]
  · symm
    apply Finset.sum_eq_zero
    intro ab hab
    by_cases h₁ : Finsupp.weight w ab.1 = r
    · have h₂ : Finsupp.weight w ab.2 ≠ r := by
        intro he
        apply hd
        rw [← Finset.mem_antidiagonal.mp hab, map_add, h₁, he]
      simp [h₂]
    · simp [h₁]

private theorem sum_sq_ne_zero {m : ℕ} (p : Fin m → MvPolynomial (Fin 2) R)
    (j : Fin m) (hj : p j ≠ 0) : ∑ i, p i ^ 2 ≠ 0 := by
  have hbox : (Set.univ.pi (fun _ : Fin 2 => Set.Ioo (-1 : R) 1)).Nonempty :=
    ⟨fun _ => 0, fun _ _ => ⟨neg_lt_zero.mpr zero_lt_one, zero_lt_one⟩⟩
  obtain ⟨a, _, ha⟩ := GEO13_BoxIdentity.exists_eval_ne_zero_on_openBox (p j) _ _ hj hbox
  intro he
  have heval : (∑ i, (eval a (p i)) ^ 2) = 0 := by
    simpa only [map_sum, map_pow, map_zero] using congrArg (eval a) he
  have hjpos : 0 < (eval a (p j)) ^ 2 := sq_pos_of_ne_zero ha
  have hle : (eval a (p j)) ^ 2 ≤ ∑ i, (eval a (p i)) ^ 2 :=
    Finset.single_le_sum (f := fun i => (eval a (p i)) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  exact (ne_of_gt (hjpos.trans_le hle)) heval

/-- A bound of twice `b` on the weights of a square sum gives the bound
`b` on every summand. Integer weights may be negative. -/
private theorem summand_weight_le (w : Fin 2 → ℤ) (b : ℤ) {m : ℕ}
    (p : Fin m → MvPolynomial (Fin 2) R)
    (h : ∀ d ∈ (∑ j, p j ^ 2).support, Finsupp.weight w d ≤ b + b)
    (i : Fin m) (d : Exponent) (hd : d ∈ (p i).support) :
    Finsupp.weight w d ≤ b := by
  classical
  let S := (Finset.univ : Finset (Fin m)).biUnion (fun j => (p j).support)
  have hS (j : Fin m) {e : Exponent} (he : e ∈ (p j).support) : e ∈ S :=
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, he⟩
  obtain ⟨e, he, hmax⟩ := Finset.exists_max_image S (Finsupp.weight w) ⟨d, hS i hd⟩
  let r := Finsupp.weight w e
  obtain ⟨j, _, hej⟩ := Finset.mem_biUnion.mp he
  have hj : weightedHomogeneousComponent w r (p j) ≠ 0 := by
    intro heq
    have hcoeff : (weightedHomogeneousComponent w r (p j)).coeff e = 0 := by simp [heq]
    rw [coeff_weightedHomogeneousComponent, ite_eq_left rfl] at hcoeff
    exact mem_support_iff.mp hej hcoeff
  have htop : weightedHomogeneousComponent w (r + r) (∑ j, p j ^ 2) ≠ 0 := by
    rw [map_sum]
    simp_rw [component_sq w r _ (fun f hf => hmax f (hS _ hf))]
    exact sum_sq_ne_zero _ j hj
  by_contra! hbad
  apply htop
  apply weightedHomogeneousComponent_eq_zero'
  intro f hf hfweight
  have := h f hf
  have := hmax d (hS i hd)
  change Finsupp.weight w f = r + r at hfweight
  change Finsupp.weight w d ≤ r at this
  omega

private def weights (a b : ℤ) : Fin 2 → ℤ :=
  fun i => if i = 0 then a else b

private theorem weight_weights (a b : ℤ) (d : Exponent) :
    Finsupp.weight (weights a b) d = (d 0 : ℤ) * a + (d 1 : ℤ) * b := by
  simp [weight_coordinates, weights]

/-- The three inequalities describing the half triangle of the Motzkin support. -/
private def InHalfTriangle (d : Exponent) : Prop :=
  d 0 ≤ 2 * d 1 ∧ d 1 ≤ 2 * d 0 ∧ d 0 + d 1 ≤ 3

private theorem support_in_half_triangle {m : ℕ} (p : Fin m → MvPolynomial (Fin 2) R)
    (h : motzkin R = ∑ j, p j ^ 2) (i : Fin m) (d : Exponent) (hd : d ∈ (p i).support) :
    InHalfTriangle d := by
  have hbound (a b c : ℤ) (h₁ : 4 * a + 2 * b ≤ c + c)
      (h₂ : 2 * a + 4 * b ≤ c + c) (h₃ : 0 ≤ c + c) (h₄ : 2 * a + 2 * b ≤ c + c) :
      Finsupp.weight (weights a b) d ≤ c := by
    apply summand_weight_le (weights a b) c p _ i d hd
    intro e he
    rw [← h] at he
    rcases motzkin_support he with rfl | rfl | rfl | rfl
    · simpa [weight_weights] using h₁
    · simpa [weight_weights] using h₂
    · simpa [weight_weights] using h₃
    · simpa [weight_weights] using h₄
  have h₁ := hbound 1 (-2) 0 (by decide) (by decide) (by decide) (by decide)
  have h₂ := hbound (-2) 1 0 (by decide) (by decide) (by decide) (by decide)
  have h₃ := hbound 1 1 3 (by decide) (by decide) (by decide) (by decide)
  simp only [weight_weights, mul_one] at h₁ h₂ h₃
  have h₁' : (d 0 : ℤ) - 2 * (d 1 : ℤ) ≤ 0 := by linarith
  have h₂' : (d 1 : ℤ) - 2 * (d 0 : ℤ) ≤ 0 := by linarith
  unfold InHalfTriangle
  omega

/-- Among exponents in the half triangle, only two copies of (1,1)
can add to (2,2). -/
private theorem pair_at_two_two {s t : Exponent}
    (hs : InHalfTriangle s) (ht : InHalfTriangle t) (h : s + t = exponent 2 2) :
    (s, t) = (exponent 1 1, exponent 1 1) := by
  have h₀ : s 0 + t 0 = 2 := by
    simpa only [Finsupp.add_apply, exponent_zero] using congrArg (fun d : Exponent => d 0) h
  have h₁ : s 1 + t 1 = 2 := by
    simpa only [Finsupp.add_apply, exponent_one] using congrArg (fun d : Exponent => d 1) h
  rcases hs with ⟨hs₀, hs₁, hs₂⟩
  rcases ht with ⟨ht₀, ht₁, ht₂⟩
  have hsp : s 0 = 1 ∧ s 1 = 1 := by omega
  have htp : t 0 = 1 ∧ t 1 = 1 := by omega
  exact Prod.ext (by rw [← exponent_coordinates s, hsp.1, hsp.2])
    (by rw [← exponent_coordinates t, htp.1, htp.2])

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem coeff_sq_two_two (p : MvPolynomial (Fin 2) R)
    (hp : ∀ d ∈ p.support, InHalfTriangle d) :
    (p ^ 2).coeff (exponent 2 2) = p.coeff (exponent 1 1) ^ 2 := by
  classical
  rw [pow_two, coeff_mul, pow_two]
  refine Finset.sum_eq_single_of_mem (exponent 1 1, exponent 1 1) ?_ ?_
  · apply Finset.mem_antidiagonal.mpr
    ext i
    fin_cases i <;> simp
  · intro ab hab hne
    by_contra hprod
    have ha := mem_support_iff.mpr (left_ne_zero_of_mul hprod)
    have hb := mem_support_iff.mpr (right_ne_zero_of_mul hprod)
    exact hne (pair_at_two_two (hp _ ha) (hp _ hb) (Finset.mem_antidiagonal.mp hab))

theorem motzkin_not_sumOfSquares (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] : motzkin R ∉ GEO13.sumOfSquares (MvPolynomial (Fin 2) R) := by
  classical
  rintro ⟨m, p, hp⟩
  have hcoeff : (motzkin R).coeff (exponent 2 2) = -3 := by
    have h₁ : exponent 4 2 ≠ exponent 2 2 := fun h => by
      have := (exponent_injective h).1
      omega
    have h₂ : exponent 2 4 ≠ exponent 2 2 := fun h => by
      have := (exponent_injective h).2
      omega
    have h₀ : 0 ≠ exponent 2 2 := fun h => by
      have h' := congrArg (fun e : Exponent => e 0) h
      simp at h'
    rw [motzkin_monomials]
    simp [coeff_one, h₀, h₁, h₂]
  have heq := congrArg (fun q : MvPolynomial (Fin 2) R => q.coeff (exponent 2 2)) hp
  rw [hcoeff, coeff_sum] at heq
  simp_rw [coeff_sq_two_two _ (support_in_half_triangle p hp _)] at heq
  have hnonneg : 0 ≤ ∑ j, (p j).coeff (exponent 1 1) ^ 2 :=
    Finset.sum_nonneg (fun j _ => sq_nonneg _)
  linarith only [heq, hnonneg]

end

end JointGeometry.GEO13_Motzkin
