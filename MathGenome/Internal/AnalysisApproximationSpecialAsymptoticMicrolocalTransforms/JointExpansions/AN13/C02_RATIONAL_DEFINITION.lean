import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C02_RATIONAL_DEFINITION
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.IntervalPoly
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace JointExpansions.AN13
open Polynomial

def intervalRationals := rationalClass
def intervalDefect {a b : ℝ} := @rationalDefect a b

variable {a b : ℝ} {f : C(Set.Icc a b, ℝ)} {p q r s : ℝ[X]}

private theorem denom_ne (hab : a < b) (h : RepresentsRatio f p q) : q ≠ 0 := by
  intro he
  exact (h ⟨a, le_rfl, hab.le⟩).1 (by simp [he])

theorem ratioCross (hab : a < b) {f : C(Set.Icc a b, ℝ)} {p q r s : ℝ[X]}
     (h : RepresentsRatio f p q)
    (k : RepresentsRatio f r s) : p * s = r * q := by
  apply intervalRestrict_injective ℝ a b hab
  ext x
  simp only [intervalRestrict_apply, RCLike.ofReal_real_eq_id, id_eq, eval_mul]
  exact (div_eq_div_iff (h x).1 (k x).1).mp ((h x).2.symm.trans (k x).2)

theorem ratioUniqueness (hab : a < b) {f : C(Set.Icc a b, ℝ)} {p q r s : ℝ[X]}
     (h : RepresentsRatio f p q)
    (k : RepresentsRatio f r s) (hp : IsCoprime p q) (hr : IsCoprime r s) :
    q ∣ s ∧ s ∣ q ∧ (∃ c : ℝ, c ≠ 0 ∧ r = Polynomial.C c * p ∧ s = Polynomial.C c * q) ∧
    p.degree = r.degree ∧ q.degree = s.degree ∧
    ∀ m n, ratioDefect m n p q = ratioDefect m n r s := by
  have e := ratioCross hab h k
  have d : q ∣ s := hp.symm.dvd_of_dvd_mul_left (by rw [e]; exact dvd_mul_left _ _)
  have d' : s ∣ q := hr.symm.dvd_of_dvd_mul_left (by rw [← e]; exact dvd_mul_left _ _)
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd d d'
  obtain ⟨c, hc, ec⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have es : s = Polynomial.C c * q := by rw [ec, mul_comm, hu]
  have er : r = Polynomial.C c * p := by
    apply mul_right_cancel₀ (denom_ne hab h)
    rw [← e, es, mul_left_comm, mul_assoc]
  refine ⟨d, d', ⟨c, hc.ne_zero, er, es⟩, ?_, ?_, ?_⟩
  · rw [er, degree_C_mul hc.ne_zero]
  · rw [es, degree_C_mul hc.ne_zero]
  · intro m n
    simp [ratioDefect, er, es, natDegree_C_mul hc.ne_zero, hc.ne_zero]

theorem rationalDefectEq (hab : a < b) {m n : ℕ} {f : C(Set.Icc a b, ℝ)} {p q : ℝ[X]}
     (h : ReducedRatio m n f p q) :
    rationalDefect m n f = ratioDefect m n p q := by
  have he : {d | ∃ r s, ReducedRatio m n f r s ∧ ratioDefect m n r s = d} =
      {ratioDefect m n p q} := by
    ext d
    constructor
    · rintro ⟨r, s, k, rfl⟩
      exact (ratioUniqueness hab k.2.2.1 h.2.2.1 k.2.2.2.1 h.2.2.2.1).2.2.2.2.2 m n
    · rintro (rfl : d = _)
      exact ⟨p, q, h, rfl⟩
  rw [rationalDefect, he, csInf_singleton]

theorem zeroRatio (hab : a < b) (m n : ℕ) :
    ReducedRatio m n (0 : C(Set.Icc a b, ℝ)) 0 1 ∧
    rationalDefect m n (0 : C(Set.Icc a b, ℝ)) = n := by
  have h : ReducedRatio m n (0 : C(Set.Icc a b, ℝ)) 0 1 :=
    ⟨by simp, by simp, by intro x; simp, isCoprime_one_right, by simp, by simp⟩
  exact ⟨h, by rw [rationalDefectEq hab h]; simp [ratioDefect]⟩

private theorem normalizeSign {m n : ℕ} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n)
    (h : RepresentsRatio f p q) (hc : IsCoprime p q) (hn : p ≠ 0) :
    f ∈ rationalClass a b m n := by
  by_cases pos : ∀ x : Set.Icc a b, 0 < q.eval x.val
  · exact ⟨p, q, hp, hq, h, hc, pos, fun e => (hn e).elim⟩
  push Not at pos
  obtain ⟨x, hx⟩ := pos
  have neg : ∀ y : Set.Icc a b, q.eval y.val < 0 := by
    intro y
    by_contra! hy
    obtain ⟨z, hz, ez⟩ := isPreconnected_Icc.intermediate_value x.property y.property
      q.continuous.continuousOn (show 0 ∈ Set.Icc (q.eval x.val) (q.eval y.val) from ⟨hx, hy⟩)
    exact (h ⟨z, hz⟩).1 ez
  refine ⟨-p, -q, by rwa [natDegree_neg], by rwa [natDegree_neg], ?_, hc.neg_neg, ?_, ?_⟩
  · intro y
    simpa only [eval_neg, neg_ne_zero, neg_div_neg_eq] using h y
  · intro y
    rw [eval_neg, neg_pos]
    exact neg y
  · exact fun e => (hn (neg_eq_zero.mp e)).elim

theorem ratioNormalization (hab : a < b) (m n : ℕ) (f : C(Set.Icc a b, ℝ)) :
    f ∈ rationalClass a b m n ↔
    ∃ p q : ℝ[X], p.natDegree ≤ m ∧ q.natDegree ≤ n ∧ RepresentsRatio f p q := by
  classical
  constructor
  · rintro ⟨p, q, hp, hq, h, _⟩
    exact ⟨p, q, hp, hq, h⟩
  rintro ⟨p, q, hp, hq, h⟩
  by_cases ep : p = 0
  · have ef : f = 0 := by
      ext x
      simp [(h x).2, ep]
    rw [ef]
    exact ⟨0, 1, (zeroRatio hab m n).1⟩
  letI := EuclideanDomain.gcdMonoid ℝ[X]
  have eq := denom_ne hab h
  let g := gcd p q
  have eg : g ≠ 0 := gcd_ne_zero_of_right eq
  have gp : g * (p / g) = p := EuclideanDomain.mul_div_cancel' eg (gcd_dvd_left p q)
  have gq : g * (q / g) = q := EuclideanDomain.mul_div_cancel' eg (gcd_dvd_right p q)
  have dp : p / g ∣ p := ⟨g, by rw [mul_comm, gp]⟩
  have dq : q / g ∣ q := ⟨g, by rw [mul_comm, gq]⟩
  refine normalizeSign ((natDegree_le_of_dvd dp ep).trans hp)
    ((natDegree_le_of_dvd dq eq).trans hq) ?_ (isCoprime_div_gcd_div_gcd eq)
    (left_div_gcd_ne_zero ep)
  intro x
  have nz := (h x).1
  rw [← gq, eval_mul] at nz
  obtain ⟨ng, nq⟩ := mul_ne_zero_iff.mp nz
  refine ⟨nq, (h x).2.trans ?_⟩
  conv_lhs => rw [← gp, ← gq, eval_mul, eval_mul]
  exact mul_div_mul_left _ _ ng

end JointExpansions.AN13
