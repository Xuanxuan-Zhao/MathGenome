import Mathlib.Data.Nat.Prime.Factorial
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MargolisCarryPolynomial
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Choose.Basic

noncomputable section
namespace IndexGeometry.TOP05.CarryPolynomial
open Finset PowerSeries
variable (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] [Algebra (ZMod p) R]

private def E (a : R) : PowerSeries R :=
  PowerSeries.mk fun i => algebraMap (ZMod p) R ((i.factorial : ZMod p)⁻¹) * a^i

private lemma fact_ne {n : ℕ} (hn : n < p) : (n.factorial : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  rwa [Ne,ZMod.natCast_eq_zero_iff,hp.dvd_factorial,not_le]

private lemma weight_choose {n i : ℕ} (hn : n < p) (hi : i ≤ n) :
    (n.factorial : ZMod p)⁻¹ * (n.choose i : ZMod p) =
    (i.factorial : ZMod p)⁻¹ * ((n-i).factorial : ZMod p)⁻¹ := by
  have h : (n.choose i : ZMod p) * (i.factorial : ZMod p) *
      ((n-i).factorial : ZMod p) = n.factorial := by
    rw [← Nat.cast_mul,← Nat.cast_mul,Nat.choose_mul_factorial_mul_factorial hi]
  have ha := fact_ne p hn
  have hb := fact_ne p (hi.trans_lt hn)
  have hc := fact_ne p (show n-i < p by omega)
  field_simp
  linear_combination h

private lemma low (a b : R) {n : ℕ} (hn : n < p) :
    coeff n (E p a * E p b) = coeff n (E p (a+b)) := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    coeff i (E p a) * coeff j (E p b))]
  simp only [E, coeff_mk, add_pow, mul_sum]
  apply sum_congr rfl
  intro i hi
  have h := congrArg (algebraMap (ZMod p) R) (weight_choose p hn (Nat.le_of_lt_succ (mem_range.mp hi)))
  simp only [map_mul, map_natCast] at h
  linear_combination -(a^i * b^(n-i)) * h

private lemma top (a b : R) : coeff p (E p a * E p b) = W p a b := by
  have hp : p.Prime := Fact.out
  have hz : (p.factorial : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (hp.dvd_factorial.mpr le_rfl)
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    coeff i (E p a) * coeff j (E p b)), W, sum_Ico_eq_sub _ hp.pos, sum_range_succ]
  simp [E, hz]

theorem symmetry (a b : R) : W p a b = W p b a := by
  rw [← top, ← top, mul_comm]

private lemma triple (a b c : R) :
    coeff p (E p a * E p b * E p c) = W p a b + W p (a+b) c := by
  rw [← top p (a+b), coeff_mul, coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      coeff i (E p a * E p b) * coeff j (E p c)),
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      coeff i (E p (a+b)) * coeff j (E p c)), sum_range_succ, sum_range_succ]
  have hp : p.Prime := Fact.out
  have hz : (p.factorial : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (hp.dvd_factorial.mpr le_rfl)
  rw [top, add_comm (W p a b), add_assoc]
  congr 1
  · exact sum_congr rfl fun i hi => by rw [low p a b (mem_range.mp hi)]
  · simp [E, hz]

theorem additive (a b c : R) :
    W p a b + W p (a+b) c = W p b c + W p a (b+c) := by
  rw [symmetry p a (b+c), ← triple, ← triple]
  congr 1
  ac_rfl

private lemma square (a b : R) (ha : a^p = 0) (hb : b^p = 0) :
    W p a b ^ 2 = 0 := by
  rw [sq, W, sum_mul]
  apply sum_eq_zero
  intro i hi
  rw [mul_sum]
  apply sum_eq_zero
  intro j hj
  by_cases h : p ≤ i+j
  · have he := pow_eq_zero_of_le h ha
    rw [pow_add] at he
    grind
  · have he := pow_eq_zero_of_le (show p ≤ p-i+(p-j) by omega) hb
    rw [pow_add] at he
    grind

theorem multiplicative (a b c : R) (h2 : p ≠ 2)
    (ha : a^p = 0) (hb : b^p = 0) (hc : c^p = 0) :
    W p a b * W p (a+b) c = W p b c * W p a (b+c) := by
  nontriviality R
  have : CharP R p := (Algebra.charP_iff (ZMod p) R p).mp inferInstance
  have hab : (a+b)^p = 0 := by rw [add_pow_char, ha, hb, zero_add]
  have hbc : (b+c)^p = 0 := by rw [add_pow_char, hb, hc, zero_add]
  have hp : p.Prime := Fact.out
  have h : (2 : ZMod p) ≠ 0 := by
    have hl := hp.two_le
    simpa using (show (↑(2 : ℕ) : ZMod p) ≠ 0 from by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hu : IsUnit (2 : R) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr h).map (algebraMap (ZMod p) R)
  apply hu.mul_left_cancel
  have hs := congrArg (fun x : R => x^2) (additive p a b c)
  rw [add_sq, square p a b ha hb, square p (a+b) c hab hc,
    add_sq, square p b c hb hc, square p a (b+c) ha hbc] at hs
  simpa only [zero_add, add_zero, mul_assoc] using hs

theorem scale (a b t : R) : W p (a*t) (b*t) = W p a b * t^p := by
  rw [W, W, sum_mul]
  apply sum_congr rfl
  intro i hi
  have he := Nat.add_sub_of_le (mem_Ico.mp hi).2.le
  rw [mul_pow, mul_pow, ← show t^i * t^(p-i) = t^p by rw [← pow_add, he]]
  ring

private def joinPair (a b : R × R) : R × R :=
  (a.1+b.1, a.2+b.2+W p a.1 b.1)

private local instance : Std.Associative (joinPair p (R := R)) where
  assoc a b c := by
    simp only [joinPair, Prod.mk.injEq]
    exact ⟨add_assoc .., by linear_combination additive p a.1 b.1 c.1⟩

private local instance : Std.Commutative (joinPair p (R := R)) where
  comm a b := by
    simp only [joinPair, Prod.mk.injEq]
    rw [symmetry p a.1 b.1, add_comm a.1, add_comm a.2]
    exact ⟨rfl,rfl⟩

private lemma flatten (a b c d e f : R) :
    W p a b + W p (a+b) d + W p (a+b+d) c + W p (a+b+d+c) (e+f) + W p e f =
    W p b c + W p (b+c) f + W p a (b+c+f) + W p (a+(b+c+f)) (d+e) + W p d e := by
  have h : joinPair p
      (joinPair p (joinPair p (joinPair p (a,0) (b,0)) (d,0)) (c,0))
      (joinPair p (e,0) (f,0)) =
      joinPair p (joinPair p (a,0) (joinPair p (joinPair p (b,0) (c,0)) (f,0)))
      (joinPair p (d,0) (e,0)) := by ac_rfl
  have hs := congrArg Prod.snd h
  simp only [joinPair, zero_add, add_zero] at hs
  linear_combination hs

theorem initial (a b c : R × R × R) (ha : a.1^p = 0) :
    L p b c - L p (compose a b) c + L p a (compose b c) - L p a b =
      W p a.1 b.1 * c.2.1^p := by
  have h := flatten p a.2.2 b.2.2 c.2.2 (a.1*b.2.1) (a.1*c.2.1) (b.1*c.2.1)
  have hz : W p (a.1*b.2.1) (a.1*c.2.1) = 0 := by
    rw [mul_comm a.1, mul_comm a.1, scale, ha, mul_zero]
  rw [hz, scale] at h
  simp only [L, compose, add_mul, mul_add]
  linear_combination -h

end IndexGeometry.TOP05.CarryPolynomial
