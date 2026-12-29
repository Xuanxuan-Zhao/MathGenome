import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.D03_FOURIER_SCALE
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.D03_JACKSON_BERNSTEIN
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.FourierWeights
import Batteries.Tactic.OpenPrivate

open scoped ENNReal NNReal
noncomputable section
namespace JointExpansions.AN13
open FourierWeights FourierScaleSpec
open private equivBounds from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.KSampling
open private equalLoci from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.D03_JACKSON_BERNSTEIN
open private shifted_bound from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.D03_ERROR_NORM

namespace FourierScale
private lemma locate (n j : ℕ) (h : 2^j < n) :
    ∃ l : ℕ, 2^(j+l) < n ∧ n ≤ 2^(j+l+1) := by
  have e : ∃ l : ℕ, n ≤ 2^(j+l+1) :=
    ⟨n, Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  refine ⟨Nat.find e, ?_, Nat.find_spec e⟩
  cases hl : Nat.find e with
  | zero => exact h
  | succ l =>
    exact lt_of_not_ge (Nat.find_min e (show l < Nat.find e by omega))

private lemma sqRoot (x : ℝ≥0∞) : (x ^ (2 : ℝ)⁻¹)^2 = x := by
  rw [← ENNReal.rpow_two, ENNReal.rpow_inv_rpow (by norm_num)]

private lemma sqCompare {x y : ℝ≥0∞} (h : x^2 ≤ y^2) : x ≤ y := by
  rwa [← ENNReal.rpow_two, ← ENNReal.rpow_two, ENNReal.rpow_le_rpow_iff (by norm_num)] at h

private lemma rootSum (a : ℕ → ℝ≥0∞) :
    (∑' j, a j) ^ (2 : ℝ)⁻¹ ≤ ∑' j, (a j) ^ (2 : ℝ)⁻¹ := by
  apply sqCompare
  rw [sqRoot, sq, ← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro j
  exact (sqRoot (a j)).symm.le.trans (by
    rw [sq]
    exact mul_le_mul_right (ENNReal.le_tsum (f := fun i => (a i) ^ (2 : ℝ)⁻¹) j) _)

variable (S : Scheme ℂ X)
    (ht : ∀ n f, HasSum (tail n f) (schemeError S n f ^ 2))
include ht in
private lemma tailBlocks (f : X) (j : ℕ) :
    (ENNReal.ofReal (schemeError S (2^j) f))^2 = ∑' l : ℕ, block f (j+l) := by
  have h := ht (2^j) f
  rw [← ENNReal.ofReal_pow (show 0 ≤ schemeError S (2^j) f from Metric.infDist_nonneg), ← h.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (by intro k; unfold tail; split <;> positivity) h.summable]
  unfold block
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro k
  unfold tail
  have hn : (2^j : ℕ+).val = 2^j := by simp
  by_cases hk : k.natAbs ≤ 2^j
  · rw [ite_eq_left (hk.trans hn.ge), ENNReal.ofReal_zero]
    symm
    apply ENNReal.tsum_eq_zero.mpr
    intro l
    exact ite_eq_right (fun H => (not_lt.mpr (hk.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right j l)))) H.1)
  obtain ⟨l,hl⟩ := locate _ j (lt_of_not_ge hk)
  rw [ite_eq_right (fun h => hk (h.trans hn.le)), tsum_eq_single l, ite_eq_left hl]
  · rfl
  intro m hm
  apply ite_eq_right
  intro H
  rcases lt_or_gt_of_ne hm with h'|h'
  · exact (not_lt.mpr (H.2.trans (Nat.pow_le_pow_right (by decide) (by omega)))) hl.1
  · exact (not_lt.mpr (hl.2.trans (Nat.pow_le_pow_right (by decide) (by omega)))) H.1

private def W (s : OrderParam) (j : ℕ) := ((2 : ℝ≥0∞)^j)^s.val
private lemma Wpow (s : OrderParam) (j : ℕ) : W s j = ((2 : ℝ≥0∞)^s.val)^j := by
  unfold W
  rw [← ENNReal.rpow_natCast_mul, mul_comm, ENNReal.rpow_mul_natCast]

private def sample (s : OrderParam) (f : X) (j : ℕ) :=
  W s j * ENNReal.ofReal (schemeError S (2^j) f)

include ht in
private lemma estimates (s : OrderParam) (f : X) (j : ℕ) :
    shell s f j ≤ (2 : ℝ≥0∞)^s.val * sample S s f j ∧
    sample S s f j ≤ ∑' l : ℕ, ((2 : ℝ≥0∞)^(-s.val))^l * shell s f (j+l) := by
  let c := (2 : ℝ≥0∞)^s.val
  have hc : 1 ≤ c := ENNReal.one_le_rpow (by norm_num) s.property
  have hf : c ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg s.property.le ENNReal.ofNat_ne_top).ne
  change W s (j+1) * _ ≤ c * (W s j * _) ∧ W s j * _ ≤ _
  constructor
  · rw [Wpow, Wpow, pow_succ', mul_assoc]
    apply mul_le_mul_right
    apply mul_le_mul_right
    apply sqCompare
    rw [sqRoot, tailBlocks S ht]
    simpa using ENNReal.le_tsum (f := fun l => block f (j+l)) 0
  have he : ENNReal.ofReal (schemeError S (2^j) f) ≤
      ∑' l : ℕ, (block f (j+l)) ^ (2 : ℝ)⁻¹ := by
    refine le_trans ?_ (rootSum (fun l => block f (j+l)))
    apply sqCompare
    rw [sqRoot, tailBlocks S ht]
  refine (mul_le_mul_right he (W s j)).trans ?_
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro l
  change W s j * _ ≤ _ * (W s (j+l+1) * _)
  rw [← mul_assoc, Wpow, Wpow, ENNReal.rpow_neg, pow_succ, pow_add, ← mul_assoc,
    mul_left_comm, ← mul_pow, ENNReal.inv_mul_cancel (one_pos.trans_le hc).ne' hf,
    one_pow, mul_one]
  exact mul_le_mul_left (le_mul_of_one_le_right zero_le hc) _


include ht in
theorem shell_equiv (s : OrderParam) (q : ScaleExponent) :
    scaleEquivalent (approximationNorm S s q) (shellNorm s q) := by
  obtain ⟨c,d,_,_,he⟩ := errorSampling.{0,0} s q
  let ρ := (2 : ℝ≥0∞)^(-s.val)
  have hr : 0 < ρ := by unfold ρ; positivity
  obtain ⟨H,_,hh⟩ := geometricHardy ρ hr
    (ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos s.property)) q
  obtain ⟨P,hP,hp⟩ := shifted_bound q 0 ((2 : ℝ≥0∞)^s.val)
    (ENNReal.rpow_lt_top_of_nonneg s.property.le ENNReal.ofNat_ne_top).ne
  obtain ⟨Q,hQ,hq⟩ := shifted_bound q 0 1 (by finiteness)
  refine equivBounds (1 + c * (Q * H)) (1 + P * d) (by finiteness) (by finiteness) ?_
  intro f
  have h1 : ellQ q (shell s f) ≤ P * ellQ q (sample S s f) := by
    refine hp _ _ _ _ le_rfl le_rfl (by simp) ?_
    intro j
    exact (estimates S ht s f j).1.trans (mul_le_mul_right le_self_add _)
  have h2 : ellQ q (sample S s f) ≤ Q * (H * ellQ q (shell s f)) := by
    refine hq _ _ _ _ (hh (shell s f)).2 (hh (shell s f)).2 (by simp) ?_
    intro j
    rw [one_mul]
    exact (estimates S ht s f j).2.trans le_self_add
  have e : errorTerm S s q ≤ fun g => c * ellQ q (sample S s g) :=
    fun g => (he S g).2.2.1
  have b : ellQ q (sample S s f) ≤ d * errorTerm S s q f := (he S f).2.2.2
  unfold approximationNorm SchemeSpec.approximationNorm shellNorm
  constructor
  · rw [add_mul, one_mul, mul_assoc, mul_assoc]
    exact add_le_add le_self_add ((e f).trans (mul_le_mul_right
      (h2.trans (mul_le_mul_right (mul_le_mul_right le_add_self _) _)) _))
  · rw [add_mul, one_mul, mul_assoc]
    exact add_le_add le_self_add (h1.trans (mul_le_mul_right
      (b.trans (mul_le_mul_right le_add_self _)) _))

private def part (s : OrderParam) (f : X) (k : ℤ) (j : ℕ) :=
  W s (j+1)^2 * (if 2^j < k.natAbs ∧ k.natAbs ≤ 2^(j+1) then mass f k else 0)

private lemma shellSum (s : OrderParam) (f : X) :
    (ellQ two (shell s f))^2 = ∑' k, ∑' j, part s f k j := by
  unfold ellQ ScaleDataSpec.ellQ
  have hn : two.val ≠ ⊤ := ENNReal.ofNat_ne_top
  have hr : two.val.toReal = 2 := by norm_num [two]
  rw [ite_eq_right hn, hr, sqRoot, ENNReal.tsum_comm (f := part s f)]
  apply tsum_congr
  intro j
  unfold part shell block W
  rw [ENNReal.rpow_two, mul_pow, sqRoot, ENNReal.tsum_mul_left]

private lemma partEq (s : OrderParam) (f : X) (k : ℤ) (j : ℕ)
    (h : 2^j < k.natAbs ∧ k.natAbs ≤ 2^(j+1)) :
    ∑' m, part s f k m = W s (j+1)^2 * mass f k := by
  rw [tsum_eq_single j]
  · simp [part,h]
  intro m hm
  unfold part
  rw [ite_eq_right, mul_zero]
  intro H
  rcases lt_or_gt_of_ne hm with h'|h'
  · exact (not_lt.mpr (H.2.trans (Nat.pow_le_pow_right (by decide) (by omega)))) h.1
  · exact (not_lt.mpr (h.2.trans (Nat.pow_le_pow_right (by decide) (by omega)))) H.1

private def U (s : OrderParam) (k : ℤ) := (1 + (k.natAbs : ℝ≥0∞))^s.val

private lemma energyEq (s : OrderParam) (f : X) (k : ℤ) :
    ENNReal.ofReal (energy s f k) = U s k ^ 2 * mass f k := by
  unfold energy U mass
  rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg
    (by positivity) (mul_nonneg (by norm_num) s.property.le), ENNReal.ofReal_add
    (by positivity) (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_natCast,
    mul_comm (2 : ℝ), ENNReal.rpow_mul, ENNReal.rpow_two]

private lemma pointwise (s : OrderParam) (f : X) (k : ℤ) :
    let c := (2 : ℝ≥0∞)^s.val
    let E := ENNReal.ofReal (energy s f k)
    let B := ∑' j, part s f k j
    mass f k ≤ E ∧ B ≤ c^2 * E ∧ E ≤ c^2 * (mass f k + B) := by
  intro c E B
  unfold E B
  rw [energyEq]
  have hu : 1 ≤ U s k := ENNReal.one_le_rpow le_self_add s.property
  refine ⟨le_mul_of_one_le_left zero_le (one_le_pow₀ hu), ?_⟩
  by_cases hk : k.natAbs ≤ 1
  · have hb : (∑' j, part s f k j) = 0 := by
      apply ENNReal.tsum_eq_zero.mpr
      intro j
      have hh : k.natAbs ≤ 2^j := hk.trans (one_le_pow₀ (by decide))
      simp [part, not_lt.mpr hh]
    rw [hb, add_zero]
    refine ⟨zero_le, mul_le_mul_left (pow_le_pow_left₀ zero_le ?_ _) _⟩
    apply ENNReal.rpow_le_rpow _ s.property.le
    exact_mod_cast (show 1 + k.natAbs ≤ 2 by omega)
  obtain ⟨j,hj⟩ := locate k.natAbs 0 (by simpa using lt_of_not_ge hk)
  rw [Nat.zero_add] at hj
  rw [partEq s f k j hj]
  have h1 : W s (j+1) ≤ c * U s k := by
    unfold W c U
    rw [← ENNReal.mul_rpow_of_nonneg _ _ s.property.le]
    apply ENNReal.rpow_le_rpow _ s.property.le
    exact_mod_cast (show 2^(j+1) ≤ 2 * (1+k.natAbs) by rw [pow_succ]; omega)
  have h2 : U s k ≤ c * W s (j+1) := by
    unfold W c U
    rw [← ENNReal.mul_rpow_of_nonneg _ _ s.property.le]
    apply ENNReal.rpow_le_rpow _ s.property.le
    exact_mod_cast (show 1+k.natAbs ≤ 2 * 2^(j+1) by omega)
  constructor
  · rw [← mul_assoc, ← mul_pow]
    exact mul_le_mul_left (pow_le_pow_left₀ zero_le h1 _) _
  refine le_trans ?_ (mul_le_mul_right le_add_self _)
  rw [← mul_assoc, ← mul_pow]
  exact mul_le_mul_left (pow_le_pow_left₀ zero_le h2 _) _

private lemma ambient (f : X) : (ENNReal.ofReal ‖f‖)^2 = ∑' k, mass f k := by
  rw [← ENNReal.ofReal_pow (norm_nonneg f), ← (parseval f).tsum_eq]
  exact ENNReal.ofReal_tsum_of_nonneg (fun k => sq_nonneg _) (parseval f).summable

theorem sobolev_equiv (s : OrderParam) : scaleEquivalent (shellNorm s two) (sobolev s) := by
  let c := (2 : ℝ≥0∞)^s.val
  have hc : c ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg s.property.le ENNReal.ofNat_ne_top).ne
  refine equivBounds (1+c) c (by finiteness) hc ?_
  intro f
  change ENNReal.ofReal ‖f‖ + ellQ two (shell s f) ≤ _ ∧
    sobolev s f ≤ c * (ENNReal.ofReal ‖f‖ + ellQ two (shell s f))
  constructor
  · rw [add_mul, one_mul]
    apply add_le_add
    · apply sqCompare
      unfold sobolev
      rw [ambient, sqRoot]
      exact ENNReal.tsum_le_tsum fun k => (pointwise s f k).1
    · apply sqCompare
      unfold sobolev
      rw [shellSum, mul_pow, sqRoot, ← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun k => (pointwise s f k).2.1
  apply sqCompare
  unfold sobolev
  rw [sqRoot, mul_pow]
  have h : ∀ a b : ℝ≥0∞, a^2 + b^2 ≤ (a+b)^2 := by
    intro a b
    simpa only [ENNReal.rpow_two] using
      ENNReal.add_rpow_le_rpow_add a b (show (1 : ℝ) ≤ 2 by norm_num)
  refine le_trans ?_ (mul_le_mul_right (h _ _) _)
  rw [ambient, shellSum, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun k => (pointwise s f k).2.2

theorem finite_sobolev (s : OrderParam) :
    finiteLocus (sobolev s) = {f | Summable (energy s f)} := by
  ext f
  change sobolev s f < ⊤ ↔ Summable (energy s f)
  unfold sobolev
  rw [lt_top_iff_ne_top, Ne, ENNReal.rpow_eq_top_iff_of_pos (by norm_num)]
  have hn (k : ℤ) : 0 ≤ energy s f k := by unfold energy; positivity
  constructor
  · intro h
    simpa only [ENNReal.toReal_ofReal (hn _)] using ENNReal.summable_toReal h
  intro h
  rw [← ENNReal.ofReal_tsum_of_nonneg hn h]
  exact ENNReal.ofReal_ne_top

end FourierScale

theorem fourierScale : FourierScaleSpec.statement := by
  obtain ⟨S,hκ,hV,ht⟩ := FourierWeights.scheme
  refine ⟨S,hκ,hV,?_⟩
  intro r
  obtain ⟨i,hi,hn,hj,hb⟩ := FourierWeights.weights r
  refine ⟨i,hi,hn,?_⟩
  intro s hs θ
  have he := FourierScale.shell_equiv S ht s
  refine ⟨?_, (equalLoci (he two)).trans ((equalLoci
    (FourierScale.sobolev_equiv s)).trans (FourierScale.finite_sobolev s)),
    FourierScale.sobolev_equiv s⟩
  intro q
  have inc (n : ℕ+) : S.V n ⊆ Set.range i.val := by
    rw [hV]
    intro v hv
    obtain ⟨y,hy,_⟩ := hb n v hv
    exact ⟨y,hy⟩
  have H := jacksonBernstein S i r.val 1 (2 ^ r.val) r.property one_pos
    (by positivity) inc (by
      intro n y
      unfold schemeError SchemeSpec.schemeError
      rw [hV, one_mul]
      exact hj n y) (by
      intro n y hy
      rw [hV] at hy
      obtain ⟨z,hz,h⟩ := hb n _ hy
      rwa [i.property hz] at h) s hs q
  exact ⟨H.1,H.2,he q⟩

end JointExpansions.AN13
