import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PositionalMixing
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PrimeKernel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PositionalSquare
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PrimeEstimates
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PrimeKernel
open MeasureTheory Set Metric
open scoped BigOperators ContDiff ComplexConjugate FourierTransform

namespace LocalUniformity.PositionalMixing

noncomputable section
open Classical PositionalMixingSpec

open private phase norm_phase phase_mul_conj angular_eq_fourierInv card_on_interval
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.PositionalSquare

private theorem mem_primes {P : ℝ} {p : ℕ} :
    p ∈ primesUpTo P ↔ p.Prime ∧ (p : ℝ) ≤ P := by
  simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hp, hx⟩, hprime⟩
    exact ⟨hprime, (Nat.le_floor_iff' (by omega : p ≠ 0)).mp hx⟩
  · rintro ⟨hp, hx⟩
    exact ⟨⟨hp.one_lt.le, Nat.le_floor hx⟩, hp⟩

private theorem mem_band {T : ℝ} {p : ℕ} :
    p ∈ primeBand T ↔ p.Prime ∧ T ≤ (p : ℝ) ∧ (p : ℝ) < 2 * T := by
  simp only [primeBand, Finset.mem_filter, mem_primes]
  constructor
  · rintro ⟨⟨hp, _⟩, h⟩
    exact ⟨hp, h⟩
  · rintro ⟨hp, hl, hu⟩
    exact ⟨⟨hp, hu.le⟩, hl, hu⟩

private theorem exists_cutoff :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ (fun x => (φ x : ℂ)) ∧
      HasCompactSupport (fun x => (φ x : ℂ)) ∧
      tsupport (fun x => (φ x : ℂ)) ⊆ Ioo (1 / 2 : ℝ) 3 ∧
      (∀ x, 0 ≤ φ x) ∧ (∀ x ∈ Icc (1 : ℝ) 2, 1 ≤ φ x) := by
  let g : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  have hs : tsupport (fun x => (g x : ℂ)) = tsupport g := by
    unfold tsupport
    congr 1
    ext x
    simp
  refine ⟨g, Complex.ofRealCLM.contDiff.comp g.contDiff, ?_, ?_, g.nonneg', ?_⟩
  · simpa [HasCompactSupport, hs] using g.hasCompactSupport
  · rw [hs, g.tsupport_eq]
    intro x hx
    change dist x (3 / 2 : ℝ) ≤ 3 / 4 at hx
    rw [Real.dist_eq, abs_le] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx
    apply le_of_eq
    symm
    apply g.one_of_mem_closedBall
    change dist x (3 / 2 : ℝ) ≤ 1 / 2
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem cpow_phase {p t : ℝ} (hp : 0 < p) :
    (p : ℂ) ^ ((t : ℂ) * Complex.I) = phase t (Real.log p) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne'),
    ← Complex.ofReal_log hp.le, phase, Complex.ofReal_mul]
  congr 1
  ring

private def primeWeight (φ : ℝ → ℝ) (T : ℝ) (p : ℕ) : ℝ :=
  φ ((p : ℝ) / T) * Real.log p

private def primePolynomial (φ : ℝ → ℝ) (T t : ℝ) : ℂ :=
  ∑ p ∈ primesUpTo (3 * T), (primeWeight φ T p : ℂ) * phase t (Real.log p)

private theorem primePolynomial_eq (φ : ℝ → ℝ) {T : ℝ} (hT : 0 < T) (t : ℝ)
    (hs : tsupport (fun x => (φ x : ℂ)) ⊆ Ioo (1 / 2 : ℝ) 3) :
    primePolynomial φ T t = PrimeKernelSpec.primeSum (fun x => (φ x : ℂ))
      (1 : DirichletCharacter ℂ 1) T t := by
  classical
  unfold PrimeKernelSpec.primeSum primePolynomial
  symm
  rw [tsum_eq_sum (s := primesUpTo (3 * T))]
  · apply Finset.sum_congr rfl
    intro p hp
    have hp' := (mem_primes.mp hp).1
    rw [ite_eq_left hp', MulChar.one_apply (isUnit_of_subsingleton _), mul_one]
    rw [primeWeight, Complex.ofReal_mul, ← Complex.ofReal_natCast,
      cpow_phase (p := (p : ℝ)) (t := t) (by exact_mod_cast hp'.pos)]
  · intro p hp
    by_cases h : p.Prime
    · rw [ite_eq_left h]
      have he : (φ ((p : ℝ) / T) : ℂ) = 0 := by
        by_contra hn
        have hm := (hs (subset_closure (s := Function.support (fun x => (φ x : ℂ))) hn)).2
        exact hp (mem_primes.mpr ⟨h, ((div_lt_iff₀ hT).mp hm).le⟩)
      dsimp only
      rw [he, zero_mul, zero_mul, zero_mul]
    · rw [ite_eq_right h]

private theorem halfOpen_lower (h : PrimeEstimatesSpec.dyadicPrimesStatement) :
    ∃ c T₀ : ℝ, 0 < c ∧ 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      c * (T / Real.log T) ≤ ((primeBand T).card : ℝ) := by
  obtain ⟨c, _, P₀, hc, _, hP₀, h⟩ := h
  let T₀ := max P₀ ((4 / c) ^ 2)
  refine ⟨c / 2, T₀, by positivity, hP₀.trans (le_max_left _ _), ?_⟩
  intro T hT
  have h2 : 2 ≤ T := hP₀.trans ((le_max_left _ _).trans hT)
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  have hsqrt : 0 < Real.sqrt T := Real.sqrt_pos_of_pos (by linarith)
  have hlog' : Real.log T ≤ 2 * Real.sqrt T := by
    have h := Real.log_le_sub_one_of_pos hsqrt
    have he := Real.log_pow (Real.sqrt T) 2
    rw [Real.sq_sqrt (by linarith : 0 ≤ T)] at he
    norm_num at he
    linarith
  have hroot : 4 / c ≤ Real.sqrt T := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 / c)]
    exact Real.sqrt_le_sqrt ((le_max_right _ _).trans hT)
  have hone : 1 ≤ c / 2 * (T / Real.log T) := by
    have hk := (div_le_iff₀ hc).mp hroot
    have hi : Real.sqrt T / 2 ≤ T / Real.log T := by
      rw [le_div_iff₀ hlog]
      nlinarith [mul_le_mul_of_nonneg_left hlog' hsqrt.le,
        Real.sq_sqrt (show 0 ≤ T by linarith)]
    linarith [mul_le_mul_of_nonneg_left hi hc.le]
  let closed := (primesUpTo (2 * T)).filter fun p : ℕ => T ≤ (p : ℝ)
  have hsub : closed ⊆ insert ⌊2 * T⌋₊ (primeBand T) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hm := mem_primes.mp hp'.1
    by_cases ht : (p : ℝ) < 2 * T
    · exact Finset.mem_insert_of_mem (mem_band.mpr ⟨hm.1, hp'.2, ht⟩)
    · have he := hm.2.antisymm (le_of_not_gt ht)
      rw [← he, Nat.floor_natCast]
      exact Finset.mem_insert_self _ _
  have hcard : (closed.card : ℝ) ≤ (primeBand T).card + 1 := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hlower := (h T ((le_max_left _ _).trans hT)).1
  change c * (T / Real.log T) ≤ (closed.card : ℝ) at hlower
  linarith

private def decay (t : ℝ) : ℝ := (1 + t ^ 2)⁻¹

private def primeError (ρ N T : ℝ) : ℝ :=
  Real.log N * T ^ (-ρ) + T ^ (-(1 / 2 : ℝ)) * Real.log (2 * T) ^ 2

private theorem kernel_bound
    (hpole : PrimeKernelSpec.poleDecayStatement)
    (herror : PrimeKernelSpec.smoothedEstimateStatement)
    (Δ : ℝ) (hΔ : 0 < Δ) (hΔ' : Δ ≤ WidthSpec.delta)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ (fun x => (φ x : ℂ)))
    (hc : HasCompactSupport (fun x => (φ x : ℂ)))
    (hs : tsupport (fun x => (φ x : ℂ)) ⊆ Ioo (1 / 2 : ℝ) 3) :
    ∃ D : ℝ, 0 < D ∧ ∀ N T t : ℝ, 2 ≤ N → 2 ≤ T → |t| ≤ N →
      ‖primePolynomial φ T t‖ ^ 2 ≤
        D * T ^ 2 * (decay t + primeError (WidthSpec.rho0 Δ) N T ^ 2) := by
  obtain ⟨A, hA, hPole⟩ := hpole _ hφ hc hs 2
  obtain ⟨B, hB, hErr⟩ := herror Δ hΔ hΔ' _ hφ hc hs
  let D := 1 + 4 * A ^ 2 + 32 * B ^ 2
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro N T t hN hT ht
  let ρ := WidthSpec.rho0 Δ
  let χ : DirichletCharacter ℂ 1 := 1
  let K := primePolynomial φ T t
  let R := PrimeKernelSpec.poleTerm (fun x => (φ x : ℂ)) χ T t
  let κ := primeError ρ N T
  have hT0 : 0 < T := by linarith
  have hN0 : 0 < N := by linarith
  have hl : Real.log (2 * (1 : ℕ) * (3 + |t|)) ≤ 4 * Real.log N := by
    simp only [Nat.cast_one, mul_one]
    rw [← show Real.log (N ^ (4 : ℕ)) = 4 * Real.log N by norm_num [Real.log_pow]]
    apply Real.log_le_log (by positivity)
    have hsq : 2 * N + 6 ≤ N ^ 4 := by
      nlinarith [sq_nonneg (N - 2), mul_nonneg (show 0 ≤ N - 2 by linarith)
        (show 0 ≤ N ^ 3 + 2 * N ^ 2 + 4 * N + 6 by positivity)]
    linarith
  have hpow : T ^ (1 - ρ) = T * T ^ (-ρ) := by
    rw [sub_eq_add_neg, Real.rpow_add hT0, Real.rpow_one]
  have hpow' : Real.sqrt T = T * T ^ (-(1 / 2 : ℝ)) := by
    calc
      Real.sqrt T = T ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := by rw [Real.sqrt_eq_rpow]; congr 1; norm_num
      _ = _ := by rw [Real.rpow_add hT0, Real.rpow_one]
  have he : ‖K - R‖ ≤ 4 * B * T * κ := by
    have h := hErr 1 χ T t hT
    rw [← primePolynomial_eq φ hT0 t hs] at h
    change ‖K - R‖ ≤ _ at h
    apply h.trans
    change B * (T ^ (1 - ρ) * _ + _) ≤ _
    rw [hpow, hpow']
    dsimp [κ, primeError]
    have hu := mul_le_mul_of_nonneg_left hl
      (show 0 ≤ T * T ^ (-ρ) by positivity)
    have hv : 0 ≤ T * T ^ (-(1 / 2 : ℝ)) * Real.log (2 * T) ^ 2 := by positivity
    apply (mul_le_mul_of_nonneg_left (show _ ≤ 4 * T *
      (Real.log N * T ^ (-ρ) + T ^ (-(1 / 2 : ℝ)) * Real.log (2 * T) ^ 2) from by
        ring_nf at hu hv ⊢
        linarith only [hu, hv]) hB).trans_eq
    ring
  have hdec : (1 / (1 + |t|) ^ 2) ^ 2 ≤ decay t := by
    have hh : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by
      nlinarith [abs_nonneg t, sq_abs t]
    have hq : 1 ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t, sq_nonneg |t|]
    rw [decay, div_pow, one_pow, one_div]
    apply inv_anti₀ (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ (1 + |t|) ^ 2 by positivity)]
  have hR : ‖R‖ ^ 2 ≤ A ^ 2 * T ^ 2 * decay t := by
    have h := hPole 1 χ T t hT
    change ‖R‖ ≤ _ at h
    have h' := pow_le_pow_left₀ (norm_nonneg R) h 2
    apply h'.trans
    rw [show A * (T / (1 + |t|) ^ 2) = A * T * (1 / (1 + |t|) ^ 2) by ring,
      mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left hdec (by positivity)
  have hE : ‖K - R‖ ^ 2 ≤ 16 * B ^ 2 * T ^ 2 * κ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans_eq ?_
    ring
  have hk : ‖K‖ ≤ ‖R‖ + ‖K - R‖ := by
    rw [add_comm]
    simpa only [sub_add_cancel] using norm_add_le (K - R) R
  have hk2 := pow_le_pow_left₀ (norm_nonneg K) hk 2
  calc
    ‖K‖ ^ 2 ≤ 2 * ‖R‖ ^ 2 + 2 * ‖K - R‖ ^ 2 := by
      nlinarith only [hk2, sq_nonneg (‖R‖ - ‖K - R‖)]
    _ ≤ 2 * (A ^ 2 * T ^ 2 * decay t) + 2 * (16 * B ^ 2 * T ^ 2 * κ ^ 2) := by
      linarith only [hR, hE]
    _ ≤ D * T ^ 2 * (decay t + κ ^ 2) := by
      dsimp [D]
      have hd : 0 ≤ decay t := by unfold decay; positivity
      nlinarith only [mul_nonneg (sq_nonneg T) hd,
        mul_nonneg (sq_nonneg T) (sq_nonneg κ),
        mul_nonneg (sq_nonneg A) (mul_nonneg (sq_nonneg T) hd),
        mul_nonneg (sq_nonneg A) (mul_nonneg (sq_nonneg T) (sq_nonneg κ)),
        mul_nonneg (sq_nonneg B) (mul_nonneg (sq_nonneg T) hd)]

private theorem position_log_gap {u v m d : ℝ} (hm : 0 < m) (hu : m ≤ u)
    (hv : m ≤ v) (hd : |u - v| ≤ d) :
    |Real.log u - Real.log v| ≤ d / m := by
  have hu' := hm.trans_le hu
  have hv' := hm.trans_le hv
  have step {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hmy : m ≤ y) (hxy : x - y ≤ d) :
      Real.log x - Real.log y ≤ d / m := by
    have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [Real.log_div hx.ne' hy.ne'] at h
    apply h.trans
    rw [show x / y - 1 = (x - y) / y by rw [sub_div, div_self hy.ne'],
      div_le_div_iff₀ hy hm]
    have hd' : 0 ≤ d := (abs_nonneg _).trans hd
    exact (mul_le_mul_of_nonneg_right hxy hm.le).trans (mul_le_mul_of_nonneg_left hmy hd')
  exact abs_le.mpr ⟨by linarith [step hv' hu' hu (by linarith [(abs_le.mp hd).1])],
    step hu' hv' hv (abs_le.mp hd).2⟩

private theorem angular_inversion (W : SchwartzMap ℝ ℝ) (N : ℝ) (hN : 0 < N)
    (hF : tsupport (GinvSpec.angularFourier fun t => (W t : ℂ)) ⊆ Icc (-1 : ℝ) 1)
    (z : ℝ) :
    (W (N * z) : ℂ) = (2 * Real.pi * N)⁻¹ •
      ∫ t in Icc (-N) N, GinvSpec.angularFourier (fun y => (W y : ℂ)) (t / N) *
        phase t (-z) := by
  let Wc : SchwartzMap ℝ ℂ := W.postcompCLM Complex.ofRealCLM
  let F := GinvSpec.angularFourier (fun y => (W y : ℂ))
  let g (t : ℝ) := F (t / N) * phase t (-z)
  let R := 2 * Real.pi * N
  have hR : 0 < R := by dsimp [R]; positivity
  have hcomp (s : ℝ) : g (R * s) =
      Complex.exp (-(↑(2 * Real.pi * (N * z * s)) : ℂ) * Complex.I) *
        (𝓕⁻ Wc) s := by
    have he : R * s / N / (2 * Real.pi) = s := by
      dsimp [R]
      field_simp [hN.ne', Real.pi_ne_zero]
    have hf : (fun y => (W y : ℂ)) = (Wc : ℝ → ℂ) := rfl
    dsimp only [g, F]
    rw [angular_eq_fourierInv, he, hf, ← SchwartzMap.fourierInv_coe, mul_comm]
    congr 1
    unfold phase
    rw [← Complex.ofReal_neg]
    congr 2
    dsimp [R]
    ring
  have hzero (t : ℝ) (ht : t ∉ Icc (-N) N) : g t = 0 := by
    have ho : t / N ∉ Icc (-1 : ℝ) 1 := by
      intro h
      apply ht
      exact ⟨by simpa using (le_div_iff₀ hN).mp h.1,
        by simpa using (div_le_iff₀ hN).mp h.2⟩
    have he : F (t / N) = 0 := by
      by_contra hn
      exact ho (hF (subset_closure (s := Function.support F) hn))
    simp [g, he]
  change Wc (N * z) = R⁻¹ • ∫ t in Icc (-N) N, g t
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    ← abs_of_pos (inv_pos.mpr hR), ← Measure.integral_comp_mul_left]
  conv_rhs => simp only [hcomp]
  have hi : 𝓕 (𝓕⁻ Wc : SchwartzMap ℝ ℂ) = Wc := FourierTransform.fourier_fourierInv_eq Wc
  conv_lhs => rw [← hi]
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with t
  simp only [smul_eq_mul]
  congr 2
  rw [real_inner_comm, Real.inner_apply]
  push_cast
  ring

private def positions {ι : Type*} (s : Finset ι) (x : ι → ℝ) (t : ℝ) : ℂ :=
  ∑ i ∈ s, phase t (Real.log (x i))

private theorem continuous_positions {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    Continuous (positions s x) := by
  unfold positions phase
  fun_prop

private theorem continuous_primePolynomial (φ : ℝ → ℝ) (T : ℝ) :
    Continuous (primePolynomial φ T) := by
  unfold primePolynomial phase
  fun_prop

private theorem quadruple_fourier_bound {ι : Type*} (A B : Finset ι) (x : ι → ℝ)
    (φ : ℝ → ℝ) (hφ : ∀ y, 0 ≤ φ y) (hφ' : ∀ y ∈ Icc (1 : ℝ) 2, 1 ≤ φ y)
    (a C₀ N T : ℝ) (ha : 0 < a) (hN : 0 < N) (hT : 2 ≤ T)
    (hA : ∀ i ∈ A, a * N ≤ x i) (hB : ∀ i ∈ B, a * N ≤ x i)
    (W : SchwartzMap ℝ ℝ) (hW : ∀ y, 0 ≤ W y)
    (hmajor : ∀ y ∈ Icc (-(C₀ / a)) (C₀ / a), 1 ≤ W y)
    (hF : tsupport (GinvSpec.angularFourier fun y => (W y : ℂ)) ⊆ Icc (-1 : ℝ) 1) :
    ((closeQuadruples A B x T C₀).card : ℝ) * Real.log T ^ 2 ≤
      ((∫ y : ℝ, W y) / (2 * Real.pi * N)) *
        ∫ t in Icc (-N) N, ‖positions A x t‖ * ‖positions B x t‖ *
          ‖primePolynomial φ T t‖ ^ 2 := by
  let P := primesUpTo (3 * T)
  let s := (A ×ˢ B) ×ˢ (P ×ˢ P)
  let w := primeWeight φ T
  let z (j : (ι × ι) × (ℕ × ℕ)) :=
    (Real.log (x j.1.1) - Real.log (x j.1.2)) +
    (Real.log j.2.1 - Real.log j.2.2)
  let c (j : (ι × ι) × (ℕ × ℕ)) := w j.2.1 * w j.2.2
  let F := GinvSpec.angularFourier (fun y => (W y : ℂ))
  let U := Icc (-N) N
  have hT0 : 0 < T := by linarith
  have hlog : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hw (p : ℕ) : 0 ≤ w p := by
    apply mul_nonneg (hφ _)
    by_cases hp : p = 0
    · simp [hp]
    · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp)
  have hw' {p : ℕ} (hp : p ∈ primeBand T) : Real.log T ≤ w p := by
    obtain ⟨_, hl, hu⟩ := mem_band.mp hp
    have hh := hφ' (p / T) ⟨(le_div_iff₀ hT0).mpr (by linarith),
      (div_le_iff₀ hT0).mpr hu.le⟩
    exact (Real.log_le_log hT0 hl).trans (by
      simpa [w, primeWeight] using mul_le_mul_of_nonneg_right hh
        (hlog.trans (Real.log_le_log hT0 hl)))
  have hsub : closeQuadruples A B x T C₀ ⊆ s := by
    intro j hj
    have h := Finset.mem_product.mp (Finset.mem_filter.mp hj).1
    have hband : primeBand T ⊆ P := by
      intro p hp
      obtain ⟨hp, _, hu⟩ := mem_band.mp hp
      exact mem_primes.mpr ⟨hp, by linarith⟩
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp h.2
    exact Finset.mem_product.mpr ⟨h.1, Finset.mem_product.mpr ⟨hband hp, hband hq⟩⟩
  have hmajor' (j) (hj : j ∈ closeQuadruples A B x T C₀) : 1 ≤ W (N * z j) := by
    obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hj
    obtain ⟨hij, hpq⟩ := Finset.mem_product.mp hm
    obtain ⟨hi, hj'⟩ := Finset.mem_product.mp hij
    have hp := (mem_band.mp (Finset.mem_product.mp hpq).1).2.1
    have hq := (mem_band.mp (Finset.mem_product.mp hpq).2).2.1
    have hx := (mul_pos ha hN).trans_le (hA j.1.1 hi)
    have hy := (mul_pos ha hN).trans_le (hB j.1.2 hj')
    have hm0 : 0 < T * (a * N) := by positivity
    have hmp := mul_le_mul hp (hA j.1.1 hi) (by positivity) (hT0.trans_le hp).le
    have hmq := mul_le_mul hq (hB j.1.2 hj') (by positivity) (hT0.trans_le hq).le
    have hgap := position_log_gap hm0 hmp hmq hd
    rw [Real.log_mul (hT0.trans_le hp).ne' hx.ne',
      Real.log_mul (hT0.trans_le hq).ne' hy.ne',
      show Real.log (j.2.1 : ℝ) + Real.log (x j.1.1) -
        (Real.log (j.2.2 : ℝ) + Real.log (x j.1.2)) = z j by dsimp [z]; ring] at hgap
    apply hmajor
    apply abs_le.mp
    rw [abs_mul, abs_of_pos hN]
    exact (mul_le_mul_of_nonneg_left hgap hN.le).trans_eq (by field_simp)
  have hsum : ((closeQuadruples A B x T C₀).card : ℝ) * Real.log T ^ 2 ≤
      ∑ j ∈ s, c j * W (N * z j) := by
    calc
      _ = ∑ _j ∈ closeQuadruples A B x T C₀, Real.log T ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ j ∈ closeQuadruples A B x T C₀, c j * W (N * z j) := by
        apply Finset.sum_le_sum
        intro j hj
        have hpq := Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hj).1).2
        have hc : 0 ≤ c j := mul_nonneg (hw _) (hw _)
        have h := mul_le_mul (hw' hpq.1) (hw' hpq.2) hlog (hw j.2.1)
        exact (by simpa [pow_two, c] using h : Real.log T ^ 2 ≤ c j).trans
          (by simpa using mul_le_mul_of_nonneg_left (hmajor' j hj) hc)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun j _ _ => mul_nonneg (mul_nonneg (hw _) (hw _)) (hW _))
  let H (j : (ι × ι) × (ℕ × ℕ)) (t : ℝ) := (c j : ℂ) * (F (t / N) * phase t (-z j))
  have hFc : Continuous F := by
    let Wc : SchwartzMap ℝ ℂ := W.postcompCLM Complex.ofRealCLM
    have he (t : ℝ) : F t = (𝓕⁻ Wc) (t / (2 * Real.pi)) := by
      rw [show F = GinvSpec.angularFourier (Wc : ℝ → ℂ) from rfl,
        angular_eq_fourierInv, ← SchwartzMap.fourierInv_coe]
    simp_rw [show F = _ from funext he]
    fun_prop
  have hH (j) : IntegrableOn (H j) U :=
    (show Continuous (H j) by unfold H phase; fun_prop).continuousOn.integrableOn_compact
      isCompact_Icc
  have hexp (t : ℝ) :
      (∑ j ∈ s, H j t) =
        F (t / N) * (positions B x t * conj (positions A x t)) *
          ((primePolynomial φ T t) * conj (primePolynomial φ T t)) := by
    rw [show F (t / N) * (positions B x t * conj (positions A x t)) *
        (primePolynomial φ T t * conj (primePolynomial φ T t)) =
      conj (positions A x t) * (positions B x t *
        (conj (primePolynomial φ T t) * (primePolynomial φ T t * F (t / N)))) by ring]
    simp only [positions, primePolynomial, map_sum, s, H, Finset.sum_product, Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    simp only [c, z, w, Complex.ofReal_mul, map_mul, Complex.conj_ofReal]
    have hphase (x y : ℝ) : phase t x * phase t y = phase t (x + y) := by
      rw [phase, phase, phase, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [show conj (phase t (Real.log (x i))) * (phase t (Real.log (x j)) *
        ((↑(primeWeight φ T p) * conj (phase t (Real.log p))) *
          (↑(primeWeight φ T q) * phase t (Real.log q) * F (t / N)))) =
      ↑(primeWeight φ T p) * ↑(primeWeight φ T q) * (F (t / N) *
        ((phase t (Real.log (x j)) * conj (phase t (Real.log (x i)))) *
          (phase t (Real.log q) * conj (phase t (Real.log p))))) by ring,
      phase_mul_conj, phase_mul_conj, hphase]
    congr 3
    ring
  have hFbound (t : ℝ) : ‖F t‖ ≤ ∫ y : ℝ, W y := by
    unfold F GinvSpec.angularFourier
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    congr 1
    funext y
    rw [← Complex.ofReal_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW y), mul_one]
  have heq : ((∑ j ∈ s, c j * W (N * z j) : ℝ) : ℂ) =
      (2 * Real.pi * N)⁻¹ • ∫ t in U, ∑ j ∈ s, H j t := by
    push_cast
    rw [integral_finsetSum s fun j _ => hH j, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [angular_inversion W N hN hF, mul_smul_comm]
    simp only [H, F, U, integral_const_mul]
  apply hsum.trans
  have hn (j) : 0 ≤ c j * W (N * z j) := mul_nonneg (mul_nonneg (hw _) (hw _)) (hW _)
  have hR : 0 < 2 * Real.pi * N := by positivity
  have hnorm := congrArg norm heq
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun j _ => hn j),
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)] at hnorm
  rw [hnorm, div_eq_mul_inv, mul_comm (∫ y : ℝ, W y) _,
    mul_assoc ((2 * Real.pi * N)⁻¹)]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hR).le
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  apply setIntegral_mono_on (integrable_finsetSum s fun j _ => hH j).norm
    ((show Continuous (fun t => (∫ y : ℝ, W y) *
      (‖positions A x t‖ * ‖positions B x t‖ * ‖primePolynomial φ T t‖ ^ 2)) by
        have h1 := continuous_positions A x
        have h2 := continuous_positions B x
        have h3 := continuous_primePolynomial φ T
        fun_prop).continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc
  intro t _
  rw [hexp, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
  rw [show ‖F (t / N)‖ * (‖positions B x t‖ * ‖positions A x t‖) *
    (‖primePolynomial φ T t‖ * ‖primePolynomial φ T t‖) =
    ‖F (t / N)‖ * (‖positions A x t‖ * ‖positions B x t‖ * ‖primePolynomial φ T t‖ ^ 2)
    by ring]
  exact mul_le_mul_of_nonneg_right (hFbound _) (by positivity)

private theorem unit_interval_card {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ |x i - x j|)
    (y : ℝ) : (s.filter fun i => x i ∈ Ico y (y + 1)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨his, hil, hiu⟩ := Finset.mem_filter.mp hi
  obtain ⟨hjs, hjl, hju⟩ := Finset.mem_filter.mp hj
  by_contra hij
  have h := hsep i his j hjs hij
  rw [le_abs] at h
  rcases h with h | h <;> linarith

private theorem positions_bound {ι : Type*} (s : Finset ι) (x : ι → ℝ) (t : ℝ) :
    ‖positions s x t‖ ≤ (s.card : ℝ) := by
  apply (norm_sum_le _ _).trans_eq
  simp [norm_phase]

private theorem integral_positions_product {ι : Type*} (A B : Finset ι) (x : ι → ℝ)
    (N M : ℝ) (hM : 0 ≤ M)
    (hA : (∫ t in Icc (-N) N, ‖positions A x t‖ ^ 2) ≤ M * (A.card : ℝ))
    (hB : (∫ t in Icc (-N) N, ‖positions B x t‖ ^ 2) ≤ M * (B.card : ℝ)) :
    (∫ t in Icc (-N) N, ‖positions A x t‖ * ‖positions B x t‖) ≤
      M * Real.sqrt ((A.card : ℝ) * B.card) := by
  let μ := volume.restrict (Icc (-N) N)
  let f (t : ℝ) := ‖positions A x t‖
  let g (t : ℝ) := ‖positions B x t‖
  have hf : Continuous f := (continuous_positions A x).norm
  have hg : Continuous g := (continuous_positions B x).norm
  have hfp : MemLp f 2 μ := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    ((hf.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
  have hgp : MemLp g 2 μ := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
    ((hg.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall (fun t => norm_nonneg (positions A x t)) : 0 ≤ᵐ[μ] f)
    (Filter.Eventually.of_forall (fun t => norm_nonneg (positions B x t)) : 0 ≤ᵐ[μ] g)
    (by simpa using hfp) (by simpa using hgp)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  refine h.trans ?_
  change Real.sqrt (∫ t in Icc (-N) N, ‖positions A x t‖ ^ 2) *
    Real.sqrt (∫ t in Icc (-N) N, ‖positions B x t‖ ^ 2) ≤ _
  apply (mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq
  rw [Real.sqrt_mul hM, Real.sqrt_mul hM, Real.sqrt_mul (by positivity : 0 ≤ (A.card : ℝ))]
  calc
    _ = (Real.sqrt M) ^ 2 * (Real.sqrt (A.card : ℝ) * Real.sqrt (B.card : ℝ)) := by ring
    _ = _ := by rw [Real.sq_sqrt hM]

private theorem kernel_integral {ι : Type*} (A B : Finset ι) (x : ι → ℝ)
    (φ : ℝ → ℝ) (N T D κ M : ℝ) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hK : ∀ t ∈ Icc (-N) N, ‖primePolynomial φ T t‖ ^ 2 ≤ D * T ^ 2 * (decay t + κ ^ 2))
    (hA : (∫ t in Icc (-N) N, ‖positions A x t‖ ^ 2) ≤ M * (A.card : ℝ))
    (hB : (∫ t in Icc (-N) N, ‖positions B x t‖ ^ 2) ≤ M * (B.card : ℝ)) :
    (∫ t in Icc (-N) N, ‖positions A x t‖ * ‖positions B x t‖ * ‖primePolynomial φ T t‖ ^ 2)
      ≤ D * T ^ 2 * (Real.pi * ((A.card : ℝ) * B.card) +
        κ ^ 2 * (M * Real.sqrt ((A.card : ℝ) * B.card))) := by
  let U := Icc (-N) N
  let f (t : ℝ) := ‖positions A x t‖ * ‖positions B x t‖
  let d : ℝ := (A.card : ℝ) * B.card
  have hf : Continuous f := (continuous_positions A x).norm.mul (continuous_positions B x).norm
  have hg := (continuous_primePolynomial φ T).norm.pow 2
  have hdecay : Continuous decay := by
    unfold decay
    exact (continuous_const.add (continuous_id.pow 2)).inv₀ (fun t => ne_of_gt (by nlinarith [sq_nonneg t] : 0 < 1 + t ^ 2))
  have hp : IntegrableOn (fun t => d * decay t) U :=
    (continuous_const.mul hdecay).continuousOn.integrableOn_compact isCompact_Icc
  have hq : IntegrableOn (fun t => κ ^ 2 * f t) U :=
    (continuous_const.mul hf).continuousOn.integrableOn_compact isCompact_Icc
  have hd (t : ℝ) : 0 ≤ decay t := by unfold decay; positivity
  have hfirst : (∫ t in U, d * decay t) ≤ Real.pi * d := by
    rw [integral_const_mul, mul_comm Real.pi]
    apply mul_le_mul_of_nonneg_left _ (by dsimp [d]; positivity)
    exact (setIntegral_le_integral integrable_inv_one_add_sq
      (Filter.Eventually.of_forall hd)).trans_eq integral_univ_inv_one_add_sq
  have hsecond : (∫ t in U, κ ^ 2 * f t) ≤ κ ^ 2 * (M * Real.sqrt d) := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_positions_product A B x N M hM hA hB) (sq_nonneg _)
  calc
    _ ≤ ∫ t in U, (D * T ^ 2) * (d * decay t + κ ^ 2 * f t) := by
      apply setIntegral_mono_on ((hf.mul hg).continuousOn.integrableOn_compact isCompact_Icc)
        ((hp.add hq).const_mul _) measurableSet_Icc
      intro t ht
      have hf0 : 0 ≤ f t := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hfd : f t ≤ d := mul_le_mul (positions_bound A x t) (positions_bound B x t)
        (norm_nonneg _) (by positivity)
      calc
        _ ≤ f t * (D * T ^ 2 * (decay t + κ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hK t ht) hf0
        _ = (D * T ^ 2) * (f t * decay t + κ ^ 2 * f t) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (add_le_add_left (mul_le_mul_of_nonneg_right hfd (hd t)) _) (by positivity)
    _ ≤ _ := by
      rw [integral_const_mul, integral_add hp hq]
      exact mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (by positivity)

private theorem packing_row {ι : Type*} (A B : Finset ι) (x : ι → ℝ) (T C₀ : ℝ)
    (hT : 0 < T) (hC₀ : 0 ≤ C₀)
    (hsep : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → 1 ≤ |x i - x j|) :
    (closeQuadruples A B x T C₀).card ≤
      A.card * (primeBand T).card ^ 2 * (⌈2 * C₀⌉₊ + 1) := by
  let s := closeQuadruples A B x T C₀
  let r := A ×ˢ (primeBand T ×ˢ primeBand T)
  let f (j : (ι × ι) × (ℕ × ℕ)) := (j.1.1, j.2)
  let n := ⌈2 * C₀⌉₊ + 1
  have hn : 2 * C₀ < (n : ℝ) := by
    dsimp [n]
    push_cast
    linarith [Nat.le_ceil (2 * C₀)]
  have hmaps : Set.MapsTo f (s : Set _) r := by
    intro j hj
    have h := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).1
    exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp h.1).1, h.2⟩
  have hrow (k : ι × ℕ × ℕ) (hk : k ∈ r) : (s.filter fun j => f j = k).card ≤ n := by
    let y := (k.2.1 : ℝ) * x k.1 / (k.2.2 : ℝ)
    have hq := (mem_band.mp (Finset.mem_product.mp (Finset.mem_product.mp hk).2).2).2.1
    have hq0 := hT.trans_le hq
    have hd : C₀ * T / (k.2.2 : ℝ) ≤ C₀ := by
      rw [div_le_iff₀ hq0]
      exact mul_le_mul_of_nonneg_left hq hC₀
    refine (Finset.card_le_card_of_injOn (fun j : (ι × ι) × (ℕ × ℕ) => j.1.2)
      (t := B.filter fun j => x j ∈ Ico (y - C₀) (y - C₀ + n))
      ?_ ?_).trans ?_
    · intro j hj
      obtain ⟨hj', he⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
      obtain ⟨hmem, hgap⟩ := Finset.mem_filter.mp hj'
      have hB := (Finset.mem_product.mp (Finset.mem_product.mp hmem).1).2
      change (j.1.1, j.2) = k at he
      subst k
      have hb : |y - x j.1.2| ≤ C₀ := by
        apply le_trans _ hd
        rw [show y - x j.1.2 = ((j.2.1 : ℝ) * x j.1.1 -
          (j.2.2 : ℝ) * x j.1.2) / j.2.2 by dsimp [y]; field_simp,
          abs_div, abs_of_pos hq0]
        exact div_le_div_of_nonneg_right hgap hq0.le
      exact Finset.mem_filter.mpr ⟨hB, by
        change y - C₀ ≤ x j.1.2 ∧ x j.1.2 < y - C₀ + n
        exact ⟨by linarith [(abs_le.mp hb).2], by linarith [(abs_le.mp hb).1]⟩⟩
    · rintro ⟨⟨i, j⟩, p, q⟩ hi ⟨⟨i', j'⟩, p', q'⟩ hi' e
      have he := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.trans
        (Finset.mem_filter.mp (Finset.mem_coe.mp hi')).2.symm
      change (i, p, q) = (i', p', q') at he
      change j = j' at e
      simp_all
    · simpa using card_on_interval B x 1 (unit_interval_card B x hsep) (y - C₀) n
  calc
    s.card = ∑ k ∈ r, (s.filter fun j => f j = k).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _k ∈ r, n := Finset.sum_le_sum hrow
    _ = _ := by simp [r, n, pow_two, mul_assoc]

private theorem abs_close_swap {ι : Type*} (A B : Finset ι) (x : ι → ℝ) (T C₀ : ℝ) :
    (closeQuadruples A B x T C₀).card = (closeQuadruples B A x T C₀).card := by
  let e : ((ι × ι) × (ℕ × ℕ)) ≃ (ι × ι) × (ℕ × ℕ) :=
    Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.prodComm _ _)
  apply Finset.card_bijective e e.bijective
  rintro ⟨⟨i, j⟩, p, q⟩
  simp [e, closeQuadruples, abs_sub_comm ((p : ℝ) * x i) ((q : ℝ) * x j),
    and_left_comm, and_comm, and_assoc]

private theorem packing_bound {ι : Type*} (A B : Finset ι) (x : ι → ℝ) (T C₀ : ℝ)
    (hT : 0 < T) (hC₀ : 0 ≤ C₀)
    (hA : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ |x i - x j|)
    (hB : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → 1 ≤ |x i - x j|) :
    ((closeQuadruples A B x T C₀).card : ℝ) ≤
      ((⌈2 * C₀⌉₊ + 1 : ℕ) : ℝ) * ((primeBand T).card : ℝ) ^ 2 *
        Real.sqrt ((A.card : ℝ) * B.card) := by
  rcases le_total A.card B.card with h | h
  · have hh := packing_row A B x T C₀ hT hC₀ hB
    have he : (A.card : ℝ) ≤ Real.sqrt ((A.card : ℝ) * B.card) := by
      apply Real.le_sqrt_of_sq_le
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)
    calc
      _ ≤ (A.card : ℝ) * ((primeBand T).card : ℝ) ^ 2 * ↑(⌈2 * C₀⌉₊ + (1 : ℕ)) := by
        exact_mod_cast hh
      _ ≤ _ := by
        rw [mul_comm (A.card : ℝ), mul_assoc, mul_comm (A.card : ℝ), ← mul_assoc,
          mul_comm (((primeBand T).card : ℝ) ^ 2)]
        exact mul_le_mul_of_nonneg_left he
          (show 0 ≤ ((⌈2 * C₀⌉₊ + 1 : ℕ) : ℝ) * ((primeBand T).card : ℝ) ^ 2 by positivity)
  · rw [abs_close_swap A B]
    have hh := packing_row B A x T C₀ hT hC₀ hA
    have he : (B.card : ℝ) ≤ Real.sqrt ((A.card : ℝ) * B.card) := by
      apply Real.le_sqrt_of_sq_le
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
    calc
      _ ≤ (B.card : ℝ) * ((primeBand T).card : ℝ) ^ 2 * ↑(⌈2 * C₀⌉₊ + (1 : ℕ)) := by
        exact_mod_cast hh
      _ ≤ _ := by
        rw [mul_comm (B.card : ℝ), mul_assoc, mul_comm (B.card : ℝ), ← mul_assoc,
          mul_comm (((primeBand T).card : ℝ) ^ 2)]
        exact mul_le_mul_of_nonneg_left he
          (show 0 ≤ ((⌈2 * C₀⌉₊ + 1 : ℕ) : ℝ) * ((primeBand T).card : ℝ) ^ 2 by positivity)

universe u

/-- Conditional proof using the two smooth kernel bounds and the dyadic prime count. -/
theorem positionalMixing_conditional
    (hpole : PrimeKernelSpec.poleDecayStatement)
    (herror : PrimeKernelSpec.smoothedEstimateStatement)
    (hdyadic : PrimeEstimatesSpec.dyadicPrimesStatement) :
    mixingStatement.{u} := by
  intro Δ hΔ hΔ' a b C₀ ha hab hC₀
  obtain ⟨φ, hφ, hφc, hφs, hφ0, hφ1⟩ := exists_cutoff
  obtain ⟨D, hD, hK⟩ := kernel_bound hpole herror Δ hΔ hΔ' φ hφ hφc hφs
  obtain ⟨c, T₀, hc, hT₀, hband⟩ := halfOpen_lower hdyadic
  obtain ⟨W, hW, hW1, hWf⟩ :=
    PositionalSquare.bandlimitedMajorant (-(C₀ / a)) (C₀ / a)
  obtain ⟨M, hM, hMS⟩ := PositionalSquare.positionalMeanSquare.{u} a b ha hab
  let mass := ∫ y : ℝ, W y
  have hmass : 0 ≤ mass := integral_nonneg hW
  let k := T₀ ^ (-(1 / 2 : ℝ)) * Real.log 2 ^ 2
  have hk : 0 < k := by
    have h₀ : 0 < T₀ := by linarith
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [k]
    positivity
  let J : ℝ := ((⌈2 * C₀⌉₊ + 1 : ℕ) : ℝ)
  let K := (mass * D / (2 * Real.pi)) * (Real.pi + 2 * M)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  let C := 2 + J / k ^ 2 + K / c ^ 2
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro ι L A B x N T hN hT hAL hBL hx hsep
  dsimp only
  let d : ℝ := (A.card : ℝ) * B.card
  let v : ℝ := (primeBand T).card
  let κ := primeError (WidthSpec.rho0 Δ) N T
  let E : ℝ := (closeQuadruples A B x T C₀).card
  let R := d / N + κ ^ 2 * Real.sqrt d
  change E ≤ C * v ^ 2 * R
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hN0 : 0 < N := by linarith
  have hT0 : 0 < T := by linarith
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hR1 : d / N ≤ R := le_add_of_nonneg_right (by positivity)
  have hR2 : κ ^ 2 * Real.sqrt d ≤ R := le_add_of_nonneg_left (by positivity)
  have hsepA i (hi : i ∈ A) j (hj : j ∈ A) := hsep i (hAL hi) j (hAL hj)
  have hsepB i (hi : i ∈ B) j (hj : j ∈ B) := hsep i (hBL hi) j (hBL hj)
  by_cases hN' : 2 ≤ N
  · by_cases hT' : T₀ ≤ T
    · have hT2 := hT₀.trans hT'
      have hl : 0 < Real.log T := Real.log_pos (by linarith)
      have hMpos (s : Finset ι) (hs : s ⊆ L)
          (hss : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ |x i - x j|) :
          (∫ t in Icc (-N) N, ‖positions s x t‖ ^ 2) ≤
            (2 * M * N) * (s.card : ℝ) := by
        have h := hMS s x (fun _ => 1) N 1 0 N hN0 hN
          (fun i hi => hx i (hs hi)) (unit_interval_card s x hss)
        simpa [positions, phase, Complex.ofReal_mul, Finset.sum_const, nsmul_eq_mul,
          ← two_mul, mul_left_comm M 2, mul_assoc] using h
      have hI := kernel_integral A B x φ N T D κ (2 * M * N) hD.le (by positivity)
        (fun t ht => hK N T t hN' hT2 (abs_le.mpr ht))
        (hMpos A hAL hsepA) (hMpos B hBL hsepB)
      have hF := quadruple_fourier_bound A B x φ hφ0 hφ1 a C₀ N T ha hN0 hT2
        (fun i hi => (hx i (hAL hi)).1) (fun i hi => (hx i (hBL hi)).1) W hW hW1 hWf
      have hm : 0 ≤ mass / (2 * Real.pi * N) := by positivity
      have hpoly : d * Real.pi / N + (2 * M) * (κ ^ 2 * Real.sqrt d) ≤
          (Real.pi + 2 * M) * R := by
        have h1 := mul_le_mul_of_nonneg_left hR1 Real.pi_pos.le
        have h2 := mul_le_mul_of_nonneg_left hR2 (show 0 ≤ 2 * M by positivity)
        linarith only [h1, h2, show d * Real.pi / N + (2 * M) * (κ ^ 2 * Real.sqrt d) =
          Real.pi * (d / N) + (2 * M) * (κ ^ 2 * Real.sqrt d) by ring,
          show (Real.pi + 2 * M) * R = Real.pi * R + (2 * M) * R by ring]
      have hF' : E * Real.log T ^ 2 ≤ K * T ^ 2 * R := by
        refine hF.trans ((mul_le_mul_of_nonneg_left hI hm).trans ?_)
        calc
          _ = (mass * D / (2 * Real.pi) * T ^ 2) *
            (d * Real.pi / N + (2 * M) * (κ ^ 2 * Real.sqrt d)) := by
              change mass / (2 * Real.pi * N) *
                (D * T ^ 2 * (Real.pi * d + κ ^ 2 * (2 * M * N * Real.sqrt d))) = _
              field_simp
          _ ≤ _ := (mul_le_mul_of_nonneg_left hpoly (by positivity)).trans_eq (by dsimp [K]; ring)
      have hTv : T ≤ v * Real.log T / c := by
        have h := hband T hT'
        change c * (T / Real.log T) ≤ v at h
        rwa [← mul_div_assoc, div_le_iff₀ hl, mul_comm c T, ← le_div_iff₀ hc] at h
      have hnorm : E ≤ (K / c ^ 2) * v ^ 2 * R := by
        rw [← mul_le_mul_iff_left₀ (show 0 < Real.log T ^ 2 by positivity)]
        calc
          _ = E * Real.log T ^ 2 := by ring
          _ ≤ K * T ^ 2 * R := hF'
          _ ≤ K * (v * Real.log T / c) ^ 2 * R :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT0.le hTv 2) hK0) hR
          _ = _ := by ring
      exact hnorm.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show K / c ^ 2 ≤ C by dsimp [C]; linarith [div_nonneg hJ (sq_nonneg k)])
        (sq_nonneg v)) hR)
    · -- A fixed lower bound on the error term absorbs packing at bounded prime scales.
      have ht : T ≤ T₀ := le_of_lt (lt_of_not_ge hT')
      have h1 : T₀ ^ (-(1 / 2 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hT0 ht (by norm_num)
      have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h3 := Real.log_le_log (show 0 < (2 : ℝ) by norm_num)
        (show 2 ≤ 2 * T by linarith)
      have hkκ : k ≤ κ := by
        dsimp [k, κ, primeError]
        have h := mul_le_mul h1 (pow_le_pow_left₀ h2.le h3 2) (sq_nonneg _) (by positivity)
        exact h.trans (le_add_of_nonneg_left
          (mul_nonneg (Real.log_nonneg hN) (by positivity)))
      have hpack := packing_bound A B x T C₀ hT0 hC₀ hsepA hsepB
      change E ≤ J * v ^ 2 * Real.sqrt d at hpack
      have hkk : 1 ≤ (1 / k ^ 2) * κ ^ 2 := by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        simpa using pow_le_pow_left₀ hk.le hkκ 2
      have hsmall : J * v ^ 2 * Real.sqrt d ≤ J / k ^ 2 * v ^ 2 * (κ ^ 2 * Real.sqrt d) := by
        calc
          _ ≤ (J * v ^ 2 * Real.sqrt d) * ((1 / k ^ 2) * κ ^ 2) := by
            simpa using mul_le_mul_of_nonneg_left hkk (by positivity : 0 ≤ J * v ^ 2 * Real.sqrt d)
          _ = _ := by ring
      exact hpack.trans (hsmall.trans ((mul_le_mul_of_nonneg_left hR2 (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (show J / k ^ 2 ≤ C by dsimp [C]; linarith [div_nonneg hK0 (sq_nonneg c)])
          (sq_nonneg v)) hR)))
  · -- At bounded position scales the full Cartesian product is sufficient.
    have ht : N ≤ 2 := le_of_lt (lt_of_not_ge hN')
    have htriv : E ≤ v ^ 2 * d := by
      have h := Finset.card_le_card (Finset.filter_subset
        (fun j => |(j.2.1 : ℝ) * x j.1.1 - (j.2.2 : ℝ) * x j.1.2| ≤ C₀ * T)
        ((A ×ˢ B) ×ˢ (primeBand T ×ˢ primeBand T)))
      change (closeQuadruples A B x T C₀).card ≤ _ at h
      have hh : E ≤ d * (v * v) := by
        dsimp [E, d, v]
        simp only [Finset.card_product] at h
        exact_mod_cast h
      simpa [pow_two, mul_comm d] using hh
    have hsmall : d ≤ 2 * (d / N) := by
      rw [← mul_div_assoc, le_div_iff₀ hN0]
      linarith only [mul_le_mul_of_nonneg_left ht hd]
    refine htriv.trans ((mul_le_mul_of_nonneg_left (hsmall.trans
      (mul_le_mul_of_nonneg_left hR1 (by norm_num))) (sq_nonneg v)).trans ?_)
    rw [mul_comm (v ^ 2) (2 * R), mul_assoc, mul_comm R (v ^ 2), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show 2 ≤ C by dsimp [C]; linarith [div_nonneg hK0 (sq_nonneg c), div_nonneg hJ (sq_nonneg k)])
      (sq_nonneg v)) hR

end
end LocalUniformity.PositionalMixing

universe v8_closure_09188aad78480f04_u0
theorem _root_.«LocalUniformity».«PositionalMixing».«positionalMixing» : _root_.«LocalUniformity».«PositionalMixingSpec».«mixingStatement».{v8_closure_09188aad78480f04_u0} :=
  @_root_.«LocalUniformity».«PositionalMixing».«positionalMixing_conditional».{v8_closure_09188aad78480f04_u0} (@_root_.«LocalUniformity».«PrimeKernel».«poleDecay») (@_root_.«LocalUniformity».«PrimeKernel».«smoothedEstimate») (@_root_.«LocalUniformity».«PrimeEstimates».«dyadicPrimes»)
