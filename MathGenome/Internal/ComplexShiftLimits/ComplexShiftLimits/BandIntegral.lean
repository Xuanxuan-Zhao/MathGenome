import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.BandIntegral
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Mertens
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

open scoped BigOperators
open Finset MeasureTheory

namespace ComplexShiftLimits

open BandIntegralSpec

private noncomputable def weight (p : ℕ) : ℝ := 1 / (p : ℝ)
private noncomputable def frequency (p : ℕ) : ℝ := Real.log (p : ℝ)

private theorem weight_nonneg (p : ℕ) : 0 ≤ weight p := by
  unfold weight
  positivity

private theorem mem_primesUpTo_iff {p : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    p ∈ LocalUniformity.primesUpTo x ↔ p.Prime ∧ (p : ℝ) ≤ x := by
  unfold LocalUniformity.primesUpTo
  rw [mem_filter, mem_Icc, Nat.le_floor_iff hx]
  exact ⟨fun ⟨⟨_, hp⟩, h⟩ => ⟨h, hp⟩, fun ⟨h, hp⟩ => ⟨⟨h.one_lt.le, hp⟩, h⟩⟩

private theorem mem_band_iff {p N : ℕ} {a b : ℝ} :
    p ∈ primeBand N a b ↔ p.Prime ∧ (N : ℝ) ^ a < (p : ℝ) ∧ (p : ℝ) ≤ (N : ℝ) ^ b := by
  unfold primeBand
  rw [mem_filter, mem_primesUpTo_iff (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
  tauto

private theorem weighted_nonneg (p : ℕ) : 0 ≤ frequency p / (p : ℝ) := by
  by_cases h : p = 0
  · simp [h]
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h))
      (Nat.cast_nonneg _)

private theorem weighted_interval_le {C : ℝ}
    (hC : ∀ x : ℝ, 3 ≤ x →
      |(∑ p ∈ LocalUniformity.primesUpTo x, frequency p / (p : ℝ)) - Real.log x| ≤ C)
    {l r : ℝ} (hl : 3 ≤ l) (hlr : l ≤ r) :
    ∑ p ∈ LocalUniformity.primesUpTo r \ LocalUniformity.primesUpTo l,
        frequency p / (p : ℝ) ≤ Real.log r - Real.log l + 2 * C := by
  have hs : LocalUniformity.primesUpTo l ⊆ LocalUniformity.primesUpTo r := by
    intro p hp
    rw [mem_primesUpTo_iff (by linarith)] at hp
    exact (mem_primesUpTo_iff (by linarith)).mpr ⟨hp.1, hp.2.trans hlr⟩
  have he := sum_sdiff (f := fun p => frequency p / (p : ℝ)) hs
  have h1 := (abs_le.mp (hC l hl)).1
  have h2 := (abs_le.mp (hC r (hl.trans hlr))).2
  linarith

private theorem band_log_lower {N p : ℕ} {a b : ℝ} (hN : 0 < N)
    (hp : p ∈ primeBand N a b) : a * Real.log (N : ℝ) ≤ frequency p := by
  have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hh := Real.log_le_log (Real.rpow_pos_of_pos hpos a) (mem_band_iff.mp hp).2.1.le
  simpa [frequency, Real.log_rpow hpos, mul_comm] using hh

private theorem mass_mul_le {N : ℕ} {a b D : ℝ} (hN : 0 < N) {s : Finset ℕ}
    (hs : s ⊆ primeBand N a b)
    (h : ∑ p ∈ s, frequency p / (p : ℝ) ≤ D) :
    (∑ p ∈ s, weight p) * (a * Real.log (N : ℝ)) ≤ D := by
  rw [sum_mul]
  refine (sum_le_sum fun p hp => ?_).trans h
  calc
    weight p * (a * Real.log (N : ℝ)) ≤ weight p * frequency p :=
      mul_le_mul_of_nonneg_left (band_log_lower hN (hs hp)) (weight_nonneg p)
    _ = frequency p / (p : ℝ) := by simp [weight, div_eq_mul_inv, mul_comm]

private theorem log_interval_mass {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∀ x : ℝ, 3 ≤ x →
      |(∑ p ∈ LocalUniformity.primesUpTo x, frequency p / (p : ℝ)) - Real.log x| ≤ C)
    {N : ℕ} {a b : ℝ} (hN : 0 < N) (hcut : 3 ≤ (N : ℝ) ^ a)
    {s : Finset ℕ} (hs : s ⊆ primeBand N a b) {x y : ℝ} (hxy : y - x ≤ 2)
    (hfreq : ∀ p ∈ s, x < frequency p ∧ frequency p ≤ y) :
    (∑ p ∈ s, weight p) * (a * Real.log (N : ℝ)) ≤ 2 + 2 * C := by
  apply mass_mul_le hN hs
  let l := max ((N : ℝ) ^ a) (Real.exp x)
  let r := Real.exp y
  have hl : 3 ≤ l := hcut.trans (le_max_left _ _)
  have h₁ (p) (hp : p ∈ s) : l < (p : ℝ) := by
    refine max_lt (mem_band_iff.mp (hs hp)).2.1 ?_
    rw [← Real.exp_log (Nat.cast_pos.mpr (mem_band_iff.mp (hs hp)).1.pos)]
    exact Real.exp_lt_exp.mpr (hfreq p hp).1
  have h₂ (p) (hp : p ∈ s) : (p : ℝ) ≤ r := by
    have hh := Real.exp_le_exp.mpr (hfreq p hp).2
    simpa [frequency, Real.exp_log (Nat.cast_pos.mpr (mem_band_iff.mp (hs hp)).1.pos)] using hh
  by_cases he : s = ∅
  · simp [he, show 0 ≤ 2 + 2 * C by positivity]
  obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.mpr he
  have hlr : l ≤ r := (h₁ p hp).le.trans (h₂ p hp)
  have hsub : s ⊆ LocalUniformity.primesUpTo r \ LocalUniformity.primesUpTo l := by
    intro q hq
    rw [mem_sdiff, mem_primesUpTo_iff (by linarith), mem_primesUpTo_iff (by linarith)]
    exact ⟨⟨(mem_band_iff.mp (hs hq)).1, h₂ q hq⟩, fun hh => (h₁ q hq).not_ge hh.2⟩
  have hlog : x ≤ Real.log l := by
    simpa using Real.log_le_log (Real.exp_pos x) (le_max_right ((N : ℝ) ^ a) (Real.exp x))
  calc
    _ ≤ ∑ p ∈ LocalUniformity.primesUpTo r \ LocalUniformity.primesUpTo l,
        frequency p / (p : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => weighted_nonneg q
    _ ≤ Real.log r - Real.log l + 2 * C := weighted_interval_le hC hl hlr
    _ ≤ 2 + 2 * C := by dsimp [r]; rw [Real.log_exp]; linarith

private noncomputable def shell (x : ℝ) (p : ℕ) : ℕ := ⌊|frequency p - x|⌋₊

private noncomputable def gaussian (d : ℝ) : ℝ := Real.exp (-(d ^ 2 / 4))

private theorem gaussian_le_shell (x : ℝ) (p : ℕ) :
    gaussian (frequency p - x) ≤ Real.exp 1 * Real.exp (-(shell x p : ℝ)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hk : (shell x p : ℝ) ≤ |frequency p - x| := Nat.floor_le (abs_nonneg _)
  have hh := sq_nonneg (|frequency p - x| - 2)
  rw [sub_sq, sq_abs] at hh
  linarith

private theorem shell_mass {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∀ x : ℝ, 3 ≤ x →
      |(∑ p ∈ LocalUniformity.primesUpTo x, frequency p / (p : ℝ)) - Real.log x| ≤ C)
    {N : ℕ} {a b : ℝ} (hN : 0 < N) (hcut : 3 ≤ (N : ℝ) ^ a)
    (x : ℝ) (k : ℕ) :
    (∑ p ∈ (primeBand N a b).filter (fun p => shell x p = k), weight p) *
      (a * Real.log (N : ℝ)) ≤ 4 + 4 * C := by
  let s := (primeBand N a b).filter (fun p => shell x p = k)
  have hf (p : ℕ) (hp : p ∈ s) :
      (k : ℝ) ≤ |frequency p - x| ∧ |frequency p - x| < k + 1 := by
    have hh := (mem_filter.mp hp).2
    exact ⟨by rw [← hh]; exact Nat.floor_le (abs_nonneg _),
      by rw [← hh]; exact Nat.lt_floor_add_one _⟩
  have hs : s ⊆ primeBand N a b := filter_subset _ _
  have hr := log_interval_mass hC₀ hC hN hcut
    ((filter_subset (fun p => x ≤ frequency p) s).trans hs)
    (x := x + k - 1) (y := x + k + 1) (by linarith)
    (fun p hp => by
      obtain ⟨hp, hr⟩ := mem_filter.mp hp
      have hh := hf p hp
      rw [abs_of_nonneg (sub_nonneg.mpr hr)] at hh
      constructor <;> linarith)
  have hl := log_interval_mass hC₀ hC hN hcut
    ((filter_subset (fun p => ¬x ≤ frequency p) s).trans hs)
    (x := x - k - 1) (y := x - k) (by linarith)
    (fun p hp => by
      obtain ⟨hp, hl⟩ := mem_filter.mp hp
      have hh := hf p hp
      rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hl))] at hh
      constructor <;> linarith)
  change (∑ p ∈ s, weight p) * (a * Real.log (N : ℝ)) ≤ _
  have hsplit := sum_filter_add_sum_filter_not s (fun p => x ≤ frequency p) weight
  rw [← hsplit, add_mul]
  linarith

private noncomputable def geometricMass : ℝ := ∑' n : ℕ, Real.exp (-(n : ℝ))

private theorem geometricMass_nonneg : 0 ≤ geometricMass :=
  tsum_nonneg fun _ => Real.exp_nonneg _

private theorem gaussian_row_le {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∀ x : ℝ, 3 ≤ x →
      |(∑ p ∈ LocalUniformity.primesUpTo x, frequency p / (p : ℝ)) - Real.log x| ≤ C)
    {N : ℕ} {a b : ℝ} (hN : 0 < N) (hcut : 3 ≤ (N : ℝ) ^ a)
    (haN : 0 < a * Real.log (N : ℝ)) (x : ℝ) :
    ∑ p ∈ primeBand N a b, weight p * gaussian (frequency p - x) ≤
      Real.exp 1 * geometricMass * ((4 + 4 * C) / (a * Real.log (N : ℝ))) := by
  let s := primeBand N a b
  let ks := s.image (shell x)
  let f := fun k : ℕ => Real.exp (-(k : ℝ))
  let M := (4 + 4 * C) / (a * Real.log (N : ℝ))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hmass (k : ℕ) : ∑ p ∈ s.filter (fun p => shell x p = k), weight p ≤ M :=
    (le_div_iff₀ haN).mpr (shell_mass hC₀ hC hN hcut x k)
  have hks : ∑ k ∈ ks, f k ≤ geometricMass :=
    Real.summable_exp_neg_nat.sum_le_tsum ks (fun k _ => Real.exp_nonneg _)
  change ∑ p ∈ s, weight p * gaussian (frequency p - x) ≤ _
  calc
    _ ≤ ∑ p ∈ s, weight p * (Real.exp 1 * f (shell x p)) :=
      sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (gaussian_le_shell x p) (weight_nonneg p)
    _ = ∑ k ∈ ks, (∑ p ∈ s.filter (fun p => shell x p = k), weight p) *
        (Real.exp 1 * f k) := by
      rw [← sum_fiberwise_of_maps_to (g := shell x)
        (t := ks) (fun p hp => mem_image_of_mem _ hp)]
      apply sum_congr rfl
      intro k hk
      rw [sum_mul]
      apply sum_congr rfl
      intro p hp
      rw [(mem_filter.mp hp).2]
    _ ≤ ∑ k ∈ ks, M * (Real.exp 1 * f k) :=
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hmass k) (by dsimp [f]; positivity)
    _ ≤ _ := by
      simp_rw [← mul_assoc, ← mul_sum]
      calc
        _ ≤ M * Real.exp 1 * geometricMass :=
          mul_le_mul_of_nonneg_left hks (mul_nonneg hM (Real.exp_nonneg _))
        _ = _ := by dsimp [M]; ring


private noncomputable def oscillation (d t : ℝ) : ℂ :=
  Complex.exp ((d : ℂ) * (t : ℂ) * Complex.I)

private theorem norm_oscillation (d t : ℝ) : ‖oscillation d t‖ = 1 := by
  simp [oscillation, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private noncomputable def gaussianTerm (d t : ℝ) : ℂ :=
  Complex.exp ((-1 : ℂ) * (t : ℂ) ^ 2 + ((d : ℂ) * Complex.I) * (t : ℂ) + 0)

private theorem integrable_gaussianTerm (d : ℝ) : Integrable (gaussianTerm d) :=
  integrable_cexp_quadratic' (by simp : ((-1 : ℂ)).re < 0) _ _

private noncomputable def gaussianConstant : ℝ :=
  ‖(Real.pi : ℂ) ^ (1 / 2 : ℂ)‖

private theorem norm_integral_gaussianTerm (d : ℝ) :
    ‖∫ t : ℝ, gaussianTerm d t‖ = gaussianConstant * gaussian d := by
  unfold gaussianTerm
  rw [integral_cexp_quadratic (by simp : ((-1 : ℂ)).re < 0)]
  have he : (0 : ℂ) - ((d : ℂ) * Complex.I) ^ 2 / (4 * -1) =
      ((-(d ^ 2 / 4) : ℝ) : ℂ) := by
    push_cast
    rw [mul_pow, Complex.I_sq]
    ring
  rw [he, neg_neg, div_one, norm_mul, Complex.norm_exp, Complex.ofReal_re]
  rfl

private theorem gaussian_pair (z w : ℂ) (x y t : ℝ) :
    (Real.exp (-(t ^ 2)) : ℂ) * ((z * oscillation (-x) t) *
      starRingEnd ℂ (w * oscillation (-y) t)) =
      (z * starRingEnd ℂ w) * gaussianTerm (y - x) t := by
  simp only [oscillation, gaussianTerm, map_mul, ← Complex.exp_conj, Complex.conj_I,
    Complex.conj_ofReal]
  rw [Complex.ofReal_exp]
  rw [show ∀ a b c d e : ℂ, a * ((b * c) * (d * e)) = (b * d) * (a * c * e) by
    intros; ring]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem exponential_sum_integral {ι : Type*} (s : Finset ι)
    (z : ι → ℂ) (x : ι → ℝ) (w : ι → ℝ) (hw : ∀ p ∈ s, ‖z p‖ ≤ w p) :
    (∫ t in (0 : ℝ)..1, ‖∑ p ∈ s, z p * oscillation (-x p) t‖ ^ 2) ≤
      (Real.exp 1 * gaussianConstant) *
        ∑ p ∈ s, ∑ q ∈ s, w p * (w q * gaussian (x q - x p)) := by
  let P := fun t : ℝ => ∑ p ∈ s, z p * oscillation (-x p) t
  let G := fun t : ℝ => Real.exp (-(t ^ 2)) * ‖P t‖ ^ 2
  let F := fun p q t => (z p * starRingEnd ℂ (z q)) * gaussianTerm (x q - x p) t
  have hP : Continuous P := continuous_finsetSum _ fun _ _ => by unfold oscillation; fun_prop
  have hG : Continuous G := by dsimp [G]; fun_prop
  have hF (p q) : Integrable (F p q) := (integrable_gaussianTerm _).const_mul _
  have hexpand (t : ℝ) : (G t : ℂ) = ∑ p ∈ s, ∑ q ∈ s, F p q t := by
    dsimp [G]
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [P, map_sum]
    rw [sum_mul]
    simp only [mul_sum]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ =>
      gaussian_pair (z p) (z q) (x p) (x q) t
  have hints : Integrable G := by
    have h : Integrable (fun t => (G t : ℂ)) := by
      simp_rw [hexpand]
      apply integrable_finsetSum
      intro p _
      exact integrable_finsetSum _ fun q _ => hF p q
    simpa using h.re
  have hbound :
      (∫ t in (0 : ℝ)..1, ‖P t‖ ^ 2) ≤ Real.exp 1 * ∫ t in (0 : ℝ)..1, G t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on zero_le_one
      ((hP.norm.pow 2).intervalIntegrable 0 1) ((hG.const_mul _).intervalIntegrable 0 1)
    intro t ht
    rw [Set.mem_Icc] at ht
    have hsq : t ^ 2 ≤ 1 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    have he : 1 ≤ Real.exp (1 + -(t ^ 2)) := Real.one_le_exp_iff.mpr (by linarith)
    dsimp [G]
    rw [← mul_assoc, ← Real.exp_add]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right he (sq_nonneg ‖P t‖)
  have hfull : (∫ t in (0 : ℝ)..1, G t) ≤ ∫ t : ℝ, G t := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_le_integral hints (Filter.Eventually.of_forall fun t => by
      dsimp [G]; positivity)
  have hwhole : (∫ t : ℝ, G t) ≤ gaussianConstant *
      ∑ p ∈ s, ∑ q ∈ s, w p * (w q * gaussian (x q - x p)) := by
    have hnonneg : 0 ≤ ∫ t : ℝ, G t := integral_nonneg fun t => by dsimp [G]; positivity
    rw [← Complex.norm_of_nonneg hnonneg, ← integral_complex_ofReal]
    simp_rw [hexpand]
    rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ (fun q _ => hF p q))]
    simp_rw [integral_finsetSum _ fun q _ => hF _ q]
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro q hq
    have hpw := (norm_nonneg _).trans (hw p hp)
    have hqw := (norm_nonneg _).trans (hw q hq)
    dsimp [F]
    rw [integral_const_mul, norm_mul, norm_mul, Complex.norm_conj, norm_integral_gaussianTerm]
    calc
      _ ≤ (w p * w q) * (gaussianConstant * gaussian (x q - x p)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (hw p hp) (hw q hq) (norm_nonneg _) hpw)
          (by unfold gaussianConstant gaussian; positivity)
      _ = _ := by ring
  change (∫ t in (0 : ℝ)..1, ‖P t‖ ^ 2) ≤ _
  rw [mul_assoc]
  exact hbound.trans (mul_le_mul_of_nonneg_left (hfull.trans hwhole) (Real.exp_nonneg _))


private noncomputable def shiftedCoefficient (v : ℕ → ℂ) (σ u : ℝ) (p : ℕ) : ℂ :=
  v p * Complex.exp (↑(-σ * frequency p)) * oscillation (-frequency p) u

private theorem norm_shiftedCoefficient {v : ℕ → ℂ} {σ u : ℝ} {p : ℕ}
    (hσ : 1 ≤ σ) (hp : p.Prime) (hv : ‖v p‖ ≤ 1) :
    ‖shiftedCoefficient v σ u p‖ ≤ weight p := by
  have hlog : 0 ≤ frequency p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  unfold shiftedCoefficient
  rw [norm_mul, norm_mul, norm_oscillation, mul_one, Complex.norm_exp, Complex.ofReal_re]
  calc
    _ ≤ 1 * Real.exp (-σ * frequency p) :=
      mul_le_mul_of_nonneg_right hv (Real.exp_nonneg _)
    _ ≤ weight p := by
      rw [one_mul, weight, one_div, ← Real.exp_log hpos, ← Real.exp_neg]
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_right hσ hlog
      change -σ * frequency p ≤ -frequency p
      linarith

private theorem polynomial_shift {N : ℕ} {a b : ℝ} (v : ℕ → ℂ) (σ u t : ℝ) :
    bandPolynomial N a b v (↑σ + (↑(t + u) : ℂ) * Complex.I) =
      ∑ p ∈ primeBand N a b, shiftedCoefficient v σ u p * oscillation (-frequency p) t := by
  unfold bandPolynomial
  apply sum_congr rfl
  intro p hp
  have pp := (mem_band_iff.mp hp).1
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast pp.ne_zero), ← Complex.natCast_log]
  unfold shiftedCoefficient oscillation
  rw [show ∀ z h i j : ℂ, z * h * i * j = z * (h * i * j) by intros; ring]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 2
  change (↑(frequency p) : ℂ) * _ = _
  push_cast
  ring

/-- The squared unit-interval integral of the band's Dirichlet polynomial is
bounded by a constant times the reciprocal of the logarithmic cutoff. -/
theorem bandIntegral : BandIntegralSpec.bandIntegralStatement := by
  intro a b ha hab hb
  obtain ⟨C, hC₀, hC⟩ := weightedMertens
  let L := (b + C) / a
  let R := Real.exp 1 * geometricMass * ((4 + 4 * C) / a)
  let K := Real.exp 1 * gaussianConstant
  let N₀ := max 2 ⌈Real.exp (max 1 (Real.log 3 / a))⌉₊
  have hb₀ : 0 < b := ha.trans hab
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hR : 0 ≤ R :=
    mul_nonneg (mul_nonneg (Real.exp_nonneg _) geometricMass_nonneg) (by positivity)
  have hK : 0 ≤ K := by unfold K gaussianConstant; positivity
  refine ⟨K * (L * R), N₀, by positivity, le_max_left _ _, ?_⟩
  intro N hN v hv u
  have hN₂ : 2 ≤ N := (le_max_left _ _ : 2 ≤ N₀).trans hN
  have hNpos : 0 < N := by omega
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hNlog : max 1 (Real.log 3 / a) ≤ Real.log (N : ℝ) := by
    have hh : Real.exp (max 1 (Real.log 3 / a)) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hN))
    simpa using Real.log_le_log (Real.exp_pos _) hh
  have hlog₁ := (le_max_left (1 : ℝ) (Real.log 3 / a)).trans hNlog
  have hlog : 0 < Real.log (N : ℝ) := zero_lt_one.trans_le hlog₁
  have hcut : (3 : ℝ) ≤ (N : ℝ) ^ a := by
    rw [Real.rpow_def_of_pos hNr, ← Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    apply Real.exp_le_exp.mpr
    exact (div_le_iff₀ ha).mp ((le_max_right (1 : ℝ) (Real.log 3 / a)).trans hNlog)
  let s := primeBand N a b
  have hupper : 3 ≤ (N : ℝ) ^ b :=
    hcut.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) hab.le)
  have hweighted : ∑ p ∈ s, frequency p / (p : ℝ) ≤ b * Real.log (N : ℝ) + C := by
    have hsub : s ⊆ LocalUniformity.primesUpTo ((N : ℝ) ^ b) := filter_subset _ _
    refine (sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => weighted_nonneg p).trans ?_
    have hh := (abs_le.mp (hC _ hupper)).2
    rw [Real.log_rpow hNr] at hh
    simpa only [frequency] using (sub_le_iff_le_add.mp hh).trans_eq (add_comm _ _)
  have hmass : ∑ p ∈ s, weight p ≤ L := by
    have hh := mass_mul_le hNpos (Subset.rfl : s ⊆ primeBand N a b) hweighted
    have hCL := mul_le_mul_of_nonneg_left hlog₁ hC₀
    have htotal : (∑ p ∈ s, weight p) * (a * Real.log (N : ℝ)) ≤
        (b + C) * Real.log (N : ℝ) := by linarith
    apply (le_div_iff₀ ha).mpr
    apply (le_of_mul_le_mul_right _ hlog)
    simpa only [mul_assoc] using htotal
  have hrow (x : ℝ) : ∑ q ∈ s, weight q * gaussian (frequency q - x) ≤
      R / Real.log (N : ℝ) := by
    have hh := gaussian_row_le hC₀ hC hNpos hcut (mul_pos ha hlog) (b := b) x
    refine hh.trans_eq ?_
    dsimp [R]
    rw [div_mul_eq_div_div, mul_div_assoc]
  have hsum : (∑ p ∈ s, ∑ q ∈ s, weight p * (weight q * gaussian (frequency q - frequency p))) ≤
      L * (R / Real.log (N : ℝ)) := by
    simp_rw [← mul_sum]
    calc
      _ ≤ ∑ p ∈ s, weight p * (R / Real.log (N : ℝ)) :=
        sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hrow (frequency p)) (weight_nonneg p)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hmass (div_nonneg hR hlog.le)
  let σ := 1 + 1 / Real.log (N : ℝ)
  have hσ : 1 ≤ σ := by dsimp [σ]; linarith [div_nonneg zero_le_one hlog.le]
  let f := fun t : ℝ => ‖bandPolynomial N a b v (↑σ + (t : ℂ) * Complex.I)‖ ^ 2
  change (∫ t in u..(u + 1), f t) ≤ _
  have htranslate : (∫ t in (0 : ℝ)..1, f (t + u)) = ∫ t in u..(u + 1), f t := by
    simpa only [zero_add, add_comm (1 : ℝ) u] using
      (intervalIntegral.integral_comp_add_right (a := 0) (b := 1) f u)
  rw [← htranslate]
  dsimp only [f]
  simp_rw [polynomial_shift]
  calc
    _ ≤ K * ∑ p ∈ s, ∑ q ∈ s, weight p * (weight q * gaussian (frequency q - frequency p)) :=
      exponential_sum_integral s _ frequency weight fun p hp =>
        norm_shiftedCoefficient hσ (mem_band_iff.mp hp).1 (hv p hp)
    _ ≤ K * (L * (R / Real.log (N : ℝ))) := mul_le_mul_of_nonneg_left hsum hK
    _ = _ := by ring

end ComplexShiftLimits
