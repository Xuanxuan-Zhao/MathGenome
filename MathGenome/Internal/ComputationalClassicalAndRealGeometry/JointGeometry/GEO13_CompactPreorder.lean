import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CompactPreorder
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C03_03
import Mathlib.Analysis.Real.Sqrt
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.LinearCombination

namespace JointGeometry.GEO13_CompactPreorder

open JointGeometry.GEO13 MvPolynomial
open private sum_mem_of_closed from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Generated

private abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ

section Cone

variable {A : Type*} [CommRing A] {P : Set A}

private theorem pow_mem (hP : IsPreordering P) {a : A} (ha : a ∈ P) (m : ℕ) :
    a ^ m ∈ P := by
  induction m with
  | zero => simpa using hP.1 (1 : A)
  | succ m ih => rw [pow_succ]; exact hP.2.2 ih ha

private theorem mul_sub_mul_mem (hP : IsPreordering P) {a b c d : A}
    (hab : a - b ∈ P) (hcd : c - d ∈ P) (hb : b ∈ P) (hc : c ∈ P) :
    a * c - b * d ∈ P := by
  rw [show a * c - b * d = (a - b) * c + b * (c - d) by ring]
  exact hP.2.1 (hP.2.2 hab hc) (hP.2.2 hb hcd)

private theorem add_differences_mem (hP : IsPreordering P) {a b c : A}
    (hab : a - b ∈ P) (hbc : b - c ∈ P) : a - c ∈ P := by
  rw [show a - c = (a - b) + (b - c) by ring]
  exact hP.2.1 hab hbc

/-- Iteration of the strict certificate, with the even powers grouped
as powers of a square. -/
private theorem certificate_power_bound (hP : IsPreordering P)
    {D L p q : A} (hD : D ∈ P) (hL : L ∈ P) (hp : p ∈ P) (hq : q ∈ P)
    (hcert : p * (L - D) = 1 + q) (r : ℕ) :
    L ^ (r + 1) * p - D ^ r ∈ P := by
  have hstep : L * p - D * p ∈ P := by
    rw [show L * p - D * p = p * (L - D) by ring, hcert]
    exact hP.2.1 hP.toIsQuadraticModule.1 hq
  have hiter (m : ℕ) : L ^ m * p - D ^ m * p ∈ P := by
    induction m with
    | zero => simpa using hP.toIsQuadraticModule.zero_mem
    | succ m ih =>
      rw [pow_succ L, pow_succ D]
      rw [show L ^ m * L * p - D ^ m * D * p =
        L ^ m * (L * p - D * p) + D * (L ^ m * p - D ^ m * p) by ring]
      exact hP.2.1 (hP.2.2 (pow_mem hP hL m) hstep) (hP.2.2 hD ih)
  have hbase : L * p - 1 ∈ P := by
    have heq : L * p - 1 = D * p + q := by
      linear_combination hcert
    rw [heq]
    exact hP.2.1 (hP.2.2 hD hp) hq
  rw [pow_succ]
  rw [show L ^ r * L * p - D ^ r =
    L * (L ^ r * p - D ^ r * p) + D ^ r * (L * p - 1) by ring]
  exact hP.2.1 (hP.2.2 hL (hiter r)) (hP.2.2 (pow_mem hP hD r) hbase)

end Cone

variable {n : ℕ}

private noncomputable def H (n : ℕ) : Poly n := 1 + ∑ i : Fin n, X i ^ 2

private theorem const_mem {P : Set (Poly n)} (hP : IsPreordering P)
    {a : ℝ} (ha : 0 ≤ a) : C a ∈ P := by
  simpa only [← map_pow, Real.sq_sqrt ha] using hP.1 (C (Real.sqrt a))

private theorem half_const_mul_two : C (1 / 2 : ℝ) * 2 = (1 : Poly n) := by
  rw [← map_ofNat C 2, ← map_mul]
  norm_num

private theorem H_sub_one_mem {P : Set (Poly n)} (hP : IsPreordering P) :
    H n - 1 ∈ P := by
  rw [H, add_sub_cancel_left]
  exact sum_mem_of_closed hP.toIsQuadraticModule.zero_mem hP.2.1 _ _ fun i _ =>
    hP.1 (X i)

private theorem H_mem {P : Set (Poly n)} (hP : IsPreordering P) : H n ∈ P := by
  simpa using hP.2.1 (H_sub_one_mem hP) hP.toIsQuadraticModule.1

private theorem H_pow_sub_mem {P : Set (Poly n)} (hP : IsPreordering P)
    {a b : ℕ} (hab : a ≤ b) : H n ^ b - H n ^ a ∈ P := by
  induction b, hab using Nat.le_induction with
  | base => simpa using hP.toIsQuadraticModule.zero_mem
  | succ b _ ih =>
    apply add_differences_mem hP _ ih
    rw [pow_succ, ← mul_sub_one]
    exact hP.2.2 (pow_mem hP (H_mem hP) b) (H_sub_one_mem hP)

/-- Compare the product of coordinate squares with the same number
of factors of H using multiplicative closure of the cone. -/
private theorem H_pow_sub_monomial_sq_mem {P : Set (Poly n)} (hP : IsPreordering P)
    (d : Fin n →₀ ℕ) {k : ℕ} (hd : d.sum (fun _ e => e) ≤ k) :
    H n ^ k - (monomial d 1) ^ 2 ∈ P := by
  classical
  apply add_differences_mem hP (H_pow_sub_mem hP hd)
  rw [monic_monomial_eq, Finsupp.sum, Finsupp.prod]
  have hcoord (i : Fin n) : H n - X i ^ 2 ∈ P := by
    rw [H, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [show 1 + (X i ^ 2 + ∑ j ∈ Finset.univ.erase i, X j ^ 2) - X i ^ 2 =
      1 + ∑ j ∈ Finset.univ.erase i, X j ^ 2 by ring]
    exact hP.2.1 hP.toIsQuadraticModule.1
      (sum_mem_of_closed hP.toIsQuadraticModule.zero_mem hP.2.1 _ _ fun j _ => hP.1 (X j))
  have hcoordPow (i : Fin n) (m : ℕ) : H n ^ m - (X i ^ m) ^ 2 ∈ P := by
    rw [← pow_mul, mul_comm m, pow_mul]
    induction m with
    | zero => simpa using hP.toIsQuadraticModule.zero_mem
    | succ m ih =>
      rw [pow_succ, pow_succ]
      exact mul_sub_mul_mem hP ih (hcoord i) (pow_mem hP (hP.1 (X i)) m) (H_mem hP)
  generalize d.support = s
  induction s using Finset.induction_on with
  | empty => simpa using hP.toIsQuadraticModule.zero_mem
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, pow_add, mul_pow]
    exact mul_sub_mul_mem hP (hcoordPow i (d i)) ih (hP.1 _)
      (pow_mem hP (H_mem hP) _)

/-- Each monomial is dominated by H to any power at least its total
degree, with the coefficient replaced by its absolute value. -/
private theorem monomial_bound {P : Set (Poly n)} (hP : IsPreordering P)
    (d : Fin n →₀ ℕ) {k : ℕ} (hd : d.sum (fun _ e => e) ≤ k) (a : ℝ) :
    C |a| * H n ^ k - monomial d a ∈ P := by
  let m : Poly n := monomial d 1
  have hm : H n ^ k - m ^ 2 ∈ P := H_pow_sub_monomial_sq_mem hP d hd
  have h1 : H n ^ k - 1 ∈ P := by simpa using H_pow_sub_mem hP (Nat.zero_le k)
  have hscale : C (1 / 2 : ℝ) ∈ P := const_mem hP (by norm_num)
  have hplus : H n ^ k + m ∈ P := by
    have heq : H n ^ k + m =
        C (1 / 2 : ℝ) * ((H n ^ k - 1) + (H n ^ k - m ^ 2) + (1 + m) ^ 2) := by
      linear_combination -(H n ^ k + m) * half_const_mul_two (n := n)
    rw [heq]
    exact hP.2.2 hscale (hP.2.1 (hP.2.1 h1 hm) (hP.1 _))
  have hminus : H n ^ k - m ∈ P := by
    have heq : H n ^ k - m =
        C (1 / 2 : ℝ) * ((H n ^ k - 1) + (H n ^ k - m ^ 2) + (1 - m) ^ 2) := by
      linear_combination -(H n ^ k - m) * half_const_mul_two (n := n)
    rw [heq]
    exact hP.2.2 hscale (hP.2.1 (hP.2.1 h1 hm) (hP.1 _))
  have hm' : monomial d a = C a * m := by
    dsimp [m]
    rw [C_mul_monomial, mul_one]
  rw [hm']
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha, ← mul_sub]
    exact hP.2.2 (const_mem hP ha) hminus
  · have hn := le_of_lt (lt_of_not_ge ha)
    rw [abs_of_nonpos hn, map_neg]
    rw [show -C a * H n ^ k - C a * m = C (-a) * (H n ^ k + m) by
      simp only [map_neg]
      ring]
    exact hP.2.2 (const_mem hP (neg_nonneg.mpr hn)) hplus

private theorem polynomial_bound {P : Set (Poly n)} (hP : IsPreordering P)
    (p : Poly n) {k : ℕ} (hk : p.totalDegree ≤ k) :
    ∃ c : ℝ, 0 < c ∧ C c * H n ^ k - p ∈ P := by
  classical
  -- Adding one makes the dominating constant positive even for zero support.
  let s : ℝ := ∑ d ∈ p.support, |p.coeff d|
  refine ⟨s + 1, add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_lt_one, ?_⟩
  have hs : C s * H n ^ k - p ∈ P := by
    have heq : C s * H n ^ k - p =
        ∑ d ∈ p.support, (C |p.coeff d| * H n ^ k - monomial d (p.coeff d)) := by
      simp only [s, map_sum, Finset.sum_mul, Finset.sum_sub_distrib, ← p.as_sum]
    rw [heq]
    exact sum_mem_of_closed hP.toIsQuadraticModule.zero_mem hP.2.1 _ _ fun d hd =>
      monomial_bound hP d ((le_totalDegree hd).trans hk) (p.coeff d)
  rw [map_add, map_one, add_mul, one_mul]
  rw [show C s * H n ^ k + H n ^ k - p = (C s * H n ^ k - p) + H n ^ k by ring]
  exact hP.2.1 hs (pow_mem hP (H_mem hP) k)

theorem compactBallCertificate : Specs.JointGeometry.GEO13_CompactPreorder.CompactBallCertificate := by
  intro n k g hcompact
  let T := generatedPreordering g
  have hT : IsPreordering T := (generatedPreordering_isLeast g).1.1
  -- Boundedness of the image also applies to the empty basic closed set.
  obtain ⟨b, hb⟩ := hcompact.bddAbove_image (MvPolynomial.continuous_eval (p := H n)).continuousOn
  let lam : ℝ := max b 0 + 1
  have hlam : 0 < lam := add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one
  have hpos : ∀ x ∈ basicClosedSet g, 0 < eval x (C lam ^ 2 - H n ^ 2) := by
    intro x hx
    have hb' : eval x (H n) ≤ b := hb ⟨x, hx, rfl⟩
    have hx0 : 0 ≤ eval x (H n) := by
      simp only [H, map_add, map_one, map_sum, map_pow, eval_X]
      exact add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hxlt : eval x (H n) < lam :=
      lt_of_le_of_lt (hb'.trans (le_max_left _ _)) (lt_add_of_pos_right _ zero_lt_one)
    simp only [map_sub, map_pow, eval_C]
    exact sub_pos.mpr (pow_lt_pow_left₀ hxlt hx0 (by decide))
  obtain ⟨p, hp, q, hq, hcert⟩ :=
    (JointGeometry.GEO13_C03_03.strictPositivityIffCertificate g _).mp hpos
  let m := max 1 p.totalDegree
  obtain ⟨c, hc, hdom⟩ := polynomial_bound hT p (le_max_right 1 p.totalDegree)
  let L : Poly n := C lam ^ 2
  have hL : L ∈ T := hT.1 _
  have hbound : L ^ (m + 1) * p - (H n ^ 2) ^ m ∈ T :=
    certificate_power_bound hT (hT.1 _) hL hp hq hcert m
  let a : ℝ := (lam ^ 2) ^ (m + 1) * c
  have ha : 0 < a := mul_pos (pow_pos (pow_pos hlam _) _) hc
  have hquad : C a * H n ^ m - (H n ^ m) ^ 2 ∈ T := by
    have heq : C a = L ^ (m + 1) * C c := by simp only [a, L, map_mul, map_pow]
    rw [heq, mul_assoc, ← pow_mul (H n) m 2, mul_comm m 2, pow_mul (H n) 2 m]
    exact add_differences_mem hT (by
      rw [← mul_sub]
      exact hT.2.2 (pow_mem hT hL (m + 1)) hdom) hbound
  -- Complete the square, then add a second square to get a linear bound.
  let u : ℝ := a / 2
  have hu : C u + C u = (C a : Poly n) := by
    rw [← map_add, show u + u = a by dsimp [u]; ring]
  have hsq : C (u ^ 2) - (H n ^ m - C u) ^ 2 ∈ T := by
    rw [map_pow]
    convert hquad using 1
    linear_combination H n ^ m * hu
  let N : ℝ := (u ^ 2 + 1) / 2 + u
  have hN : C N - H n ^ m ∈ T := by
    have heq : C N - H n ^ m =
        C (1 / 2 : ℝ) * (C (u ^ 2) - (H n ^ m - C u) ^ 2 + (H n ^ m - C u - 1) ^ 2) := by
      dsimp only [N]
      rw [div_eq_mul_one_div (u ^ 2 + 1) 2]
      simp only [map_add, map_mul, map_pow, map_one]
      linear_combination -(C u - H n ^ m) * half_const_mul_two (n := n)
    rw [heq]
    exact hT.2.2 (const_mem hT (by norm_num)) (hT.2.1 hsq (hT.1 _))
  refine ⟨N + 1, by dsimp [N, u]; positivity, ?_⟩
  have hNH : C N - H n ∈ T := add_differences_mem hT hN
    (by simpa only [pow_one] using H_pow_sub_mem hT (le_max_left 1 p.totalDegree))
  have heq : C (N + 1) - (∑ i : Fin n, X i ^ 2) = (C N - H n) + C (2 : ℝ) := by
    simp only [H, map_add, map_one, map_ofNat]
    ring
  rw [heq]
  exact hT.2.1 hNH (const_mem hT (by norm_num))

end JointGeometry.GEO13_CompactPreorder
