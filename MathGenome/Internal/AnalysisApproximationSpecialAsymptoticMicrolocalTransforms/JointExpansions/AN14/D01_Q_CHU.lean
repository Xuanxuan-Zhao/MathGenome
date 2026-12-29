import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.D01_Q_CHU
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.D01_BASIC
import Mathlib.Tactic.FieldSimp

namespace JointExpansions.AN14
open Specs Finset
noncomputable section
namespace Chu
variable {q c : ℂ}

lemma lastFactor (x q : ℂ) (k : ℕ) :
    Specs.qProd x q (k+1) = Specs.qProd x q k * (1-x*q^k) :=
  prod_range_succ _ _

lemma firstFactor (x q : ℂ) (k : ℕ) :
    Specs.qProd x q (k+1) = (1-x) * Specs.qProd (x*q) q k := by
  unfold Specs.qProd
  rw [prod_range_succ', mul_comm]
  simp only [pow_zero, mul_one, pow_succ', mul_assoc]

def A (q : ℂ) (m k : ℕ) :=
  Specs.qProd (q^m)⁻¹ q k / Specs.qProd q q k * q^k

lemma stepA (h0 : q ≠ 0) (hq : ‖q‖ < 1) (m k : ℕ) :
    A q (m+1) (k+1) = A q m (k+1) - (q^m)⁻¹ * A q m k := by
  have hn : 1-q*q^k ≠ 0 := by
    intro h
    have e := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one, ← pow_succ', norm_pow] at e
    exact (pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)).ne e.symm
  have he : (q^(m+1))⁻¹ * q = (q^m)⁻¹ := by rw [pow_succ]; field_simp
  unfold A
  rw [firstFactor, he, lastFactor q, lastFactor (q^m)⁻¹, pow_succ q m, pow_succ q k]
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp
  ring

def T (q : ℂ) (m : ℕ) (b c : ℂ) (k : ℕ) :=
  A q m k * (Specs.qProd b q k / Specs.qProd c q k)

lemma stepT (h0 : q ≠ 0) (hq : ‖q‖ < 1) (m k : ℕ) (b c : ℂ) :
    T q (m+1) b c (k+1) = T q m b c (k+1) -
      ((q^m)⁻¹ * ((1-b)/(1-c))) * T q m (b*q) (c*q) k := by
  unfold T
  rw [stepA h0 hq, firstFactor, firstFactor c, mul_div_mul_comm]
  ring

def N (q b c : ℂ) (m : ℕ) := ∏ j ∈ range m, (b-c*q^j)
def R (q b c : ℂ) (m : ℕ) := N q b c m / Specs.qProd c q m

lemma stepR (h0 : q ≠ 0) (m : ℕ) (b c : ℂ) (hc : ∀ j : ℕ, c ≠ (q^j)⁻¹) :
    R q b c (m+1) = R q b c m -
      ((q^m)⁻¹ * ((1-b)/(1-c))) * R q (b*q) (c*q) m := by
  have hs : N q (b*q) (c*q) m = q^m * N q b c m := by
    unfold N
    rw [← card_range m, ← prod_const, card_range, ← prod_mul_distrib]
    exact prod_congr rfl fun j _ => by ring
  have hl : N q b c (m+1) = N q b c m * (b-c*q^m) := prod_range_succ _ _
  have hn : 1-c*q^m ≠ 0 := fun h =>
    hc m (eq_inv_of_mul_eq_one_left (sub_eq_zero.mp h).symm)
  unfold R
  rw [hs, hl, mul_assoc (q^m)⁻¹, ← mul_div_mul_comm, ← firstFactor, lastFactor]
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp
  ring

@[simp] lemma Tzero (q b c : ℂ) (m : ℕ) : T q m b c 0 = 1 := by
  simp [T, A, Specs.qProd]

lemma sums (h0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℕ) (b c : ℂ)
    (hc : ∀ j : ℕ, c ≠ (q^j)⁻¹) : HasSum (T q m b c) (R q b c m) := by
  induction m generalizing b c with
  | zero =>
    rw [← hasSum_nat_add_iff' 1, sum_range_one, Tzero]
    have hz : (fun k => T q 0 b c (k+1)) = fun _ : ℕ => (0 : ℂ) := by
      funext k
      unfold T A
      rw [firstFactor]
      simp
    rw [hz]
    simp [R, N, Specs.qProd]
  | succ m ih =>
    have hc' : ∀ j : ℕ, c*q ≠ (q^j)⁻¹ := by
      intro j h
      apply hc (j+1)
      rw [pow_succ, mul_inv, ← h]
      field_simp
    have ht := (hasSum_nat_add_iff' 1).mpr (ih b c hc)
    rw [sum_range_one, Tzero] at ht
    rw [← hasSum_nat_add_iff' 1, sum_range_one, Tzero, stepR h0 m b c hc,
      sub_right_comm]
    simp_rw [stepT h0 hq]
    exact ht.sub ((ih (b*q) (c*q) hc').mul_left _)

end Chu
open Chu

theorem qChu : Specs.qChu := by
  intro q h0 hq m b c hc
  constructor
  · have he : Specs.basicTerm ![(q^m)⁻¹, b] ![c] q q = T q m b c := by
      funext k
      simp [Specs.basicTerm, Fin.prod_univ_two, T, A, div_eq_mul_inv]
      <;> ring
    unfold Specs.basicPhi
    rw [he]
    exact (sums (norm_pos_iff.mp h0) hq m b c hc).tsum_eq
  · intro hb
    unfold Specs.qProd
    rw [← card_range m, ← prod_const, card_range, ← prod_mul_distrib]
    exact prod_congr rfl fun j _ => by field_simp

end
end JointExpansions.AN14
