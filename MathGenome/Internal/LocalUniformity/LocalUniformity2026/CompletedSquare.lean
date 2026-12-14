import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CompletedSquare
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZExtract
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.QuadraticLargeSieve
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeparate
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZGamma
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZMask
import Mathlib.Data.Nat.Log
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZExtract
open Filter
open scoped BigOperators ContDiff Topology

namespace LocalUniformity.Eisenstein.CompletedSquare

noncomputable section

open SieveNormSpec SeparationSpec CompletedSpec ReflectSpec ZExtractSpec ZMaskSpec
open Hyperbolic
open ZSeriesSpec (PrimaryPrime)
open KubSpec (Group level)
open ZQuotientSpec (Geometry)
open ZEnergySpec (VolumeFrame)
open UniqueFactorizationMonoid

set_option linter.style.haveILetI false

open private transpose_bound from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSieveNorm
open private elementsInDisk elementsInDisk_finite norm_of_generator idealMul idealNorm_mul
  normCard normCard_one factor_pairs_card exponentsEquiv from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount
open private valuation_eq_count principal_nonzero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open private summable_lattice_inverse_pow from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSieveKernel
open private band_odd_factors band_card_bound quadratic_symbol_factors prime_quadratic_norm
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.QuadraticLargeSieve
open private exists_quotient_with_lower_entry from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Theta

private def columnWindow : Window ℝ where
  core := Set.Icc 1 2
  outer := Set.Ioo (1 / 2) 3
  compact_core := isCompact_Icc
  open_outer := isOpen_Ioo
  core_subset := fun _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- The dual matrix has the same Euclidean bound by transposition of the sieve. -/
theorem dualBandBound (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer))
    (hS : ValidExclusions moduli S) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
    ∀ z : Band S N → ℂ,
      (∑ᶠ m : Band S M,
        ‖∑ᶠ n, z n * quadraticSymbol m.val (normalizedGenerator n.val)‖ ^ 2) ≤
        C * (2 * M * N) ^ ε * (M + N) * SieveNormSpec.mass z := by
  obtain ⟨C, hC, hs⟩ := QuadraticLargeSieve.large_sieve moduli S hS ε hε
  refine ⟨C, hC, ?_⟩
  intro M N hM hN z
  letI := ZSieveNorm.finite_band S M
  letI := ZSieveNorm.finite_band S N
  letI := Fintype.ofFinite (Band S M)
  letI := Fintype.ofFinite (Band S N)
  let b := C * (2 * M * N) ^ ε * (M + N)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hsw : C * (2 * N * M) ^ ε * (N + M) = b := by
    dsimp [b]
    rw [mul_right_comm (2 : ℝ) N M, add_comm N M]
  simp only [SieveNormSpec.mass, finsum_eq_sum_of_fintype]
  apply transpose_bound (B := @entry S N M) hb _ z
  intro y
  simpa only [outputMass, SieveNormSpec.mass, finsum_eq_sum_of_fintype, hsw]
    using hs N M hN hM y

private theorem normQuadraticBand {moduli S M} (hS : ValidExclusions moduli S)
    (m : Band S M) (b : Integer) : ‖quadraticSymbol m.val b‖ ≤ 1 := by
  obtain ⟨s, hs⟩ := band_odd_factors hS m
  rw [quadratic_symbol_factors hs, Complex.norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun P hP =>
    prime_quadratic_norm (hs.1 P hP).1 (hs.1 P hP).2 _)

open private gaussianRate gaussianRate_pos from MathGenome.Internal.LocalUniformity.LocalUniformity2026.QuadraticFormula
open private rowGaussian rowGaussian_pos rowGaussian_mass gaussian_matrix_bound
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.QuadraticLargeSieve

private theorem band_gaussian_restriction {S : Set (Ideal Integer)} {L : ℝ}
    [Fintype (Band S L)] (hL : 1 ≤ L) (f : Integer → ℂ)
    (hf : Summable (fun n => ‖f n‖ ^ 2 * rowGaussian L n)) :
    (∑ m : Band S L, ‖f (normalizedGenerator m.val)‖ ^ 2) ≤
      Real.exp (2 * gaussianRate) * ∑' n, ‖f n‖ ^ 2 * rowGaussian L n := by
  classical
  let g (m : Band S L) := normalizedGenerator m.val
  have hg : Function.Injective g := by
    intro i j h
    have he := congrArg principal h
    change principal (normalizedGenerator i.val) = principal (normalizedGenerator j.val) at he
    apply Subtype.ext
    apply Subtype.ext
    simpa only [(Eis.normalized_generator_spec _).1.1] using he
  have hpoint (m : Band S L) : 1 ≤ Real.exp (2 * gaussianRate) * rowGaussian L (g m) := by
    rw [rowGaussian, ← Real.exp_add]
    apply Real.one_le_exp_iff.mpr
    have hq : normSquared (embedding (g m)) ≤ 2 * L :=
      (norm_of_generator m.val (Eis.normalized_generator_spec m.val).1.1).symm.le.trans
        m.property.2.2.2.le
    have hrate : 0 ≤ gaussianRate / L := div_nonneg gaussianRate_pos.le (by positivity)
    have := mul_le_mul_of_nonneg_left hq hrate
    rw [show gaussianRate / L * (2 * L) = 2 * gaussianRate by field_simp] at this
    linarith
  calc
    _ ≤ ∑ m : Band S L, Real.exp (2 * gaussianRate) * (‖f (g m)‖ ^ 2 * rowGaussian L (g m)) := by
      apply Finset.sum_le_sum
      intro m _
      rw [show Real.exp (2 * gaussianRate) * (‖f (g m)‖ ^ 2 * rowGaussian L (g m)) =
        ‖f (g m)‖ ^ 2 * (Real.exp (2 * gaussianRate) * rowGaussian L (g m)) by ring]
      exact le_mul_of_one_le_right (sq_nonneg _) (hpoint m)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      have ht := hf.sum_le_tsum (Finset.univ.image g)
        (fun n _ => mul_nonneg (sq_nonneg _) (rowGaussian_pos L n).le)
      rwa [Finset.sum_image (fun _ _ _ _ he => hg he)] at ht

/-- The complete-period Gaussian estimate gives a linear large-sieve bound
when the longer band has length at least twice the cube of the shorter one. -/
theorem longBandBound (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer))
    (hS : ValidExclusions moduli S) :
    ∃ C : ℝ, 0 < C ∧ ∀ L P : ℝ, 1 ≤ L → 1 ≤ P → 2 * P ^ 3 ≤ L →
      ∀ z : Band S P → ℂ, outputMass (M := L) z ≤ C * L * SieveNormSpec.mass z := by
  obtain ⟨A, hA, ha⟩ := band_card_bound
  obtain ⟨B, hB, hb⟩ := rowGaussian_mass
  obtain ⟨E, hE, he⟩ := QuadraticLargeSieve.long_row_gaussian_cancellation 1 1
    zero_lt_one zero_lt_one
  refine ⟨Real.exp (2 * gaussianRate) * (B + E * A), by positivity, ?_⟩
  intro L P hL hP hlong z
  classical
  letI := ZSieveNorm.finite_band S L
  letI := ZSieveNorm.finite_band S P
  letI := Fintype.ofFinite (Band S L)
  letI := Fintype.ofFinite (Band S P)
  let f (j : Band S P) (n : Integer) := quadraticSymbol j.val n
  have hoff (i j : Band S P) (h : i ≠ j) :
      ‖∑' n, (f i n * star (f j n)) * (rowGaussian L n : ℂ)‖ ≤ E * L / P := by
    obtain ⟨U, hU⟩ := band_odd_factors hS i
    obtain ⟨V, hV⟩ := band_odd_factors hS j
    obtain ⟨b, hn, hq, p, hp, hz, hperiod⟩ :=
      QuadraticLargeSieve.quadratic_column_complete_period hU hV
        (fun h' => h (Subtype.ext h'))
    have ht : (idealNorm i.val : ℝ) * idealNorm j.val ≤ 4 * P ^ 2 :=
      (mul_le_mul i.property.2.2.2.le j.property.2.2.2.le
        (by positivity) (by positivity)).trans_eq (by ring)
    have hLP : 1 * (P ^ 2 * (2 * P) ^ (1 : ℝ)) ≤ L := by
      rw [Real.rpow_one, one_mul, show P ^ 2 * (2 * P) = 2 * P ^ 3 by ring]
      exact hlong
    simpa only [f, hperiod, rowGaussian] using he L P hL hP hLP b hn (hq.trans ht) p hp hz
  obtain ⟨hs, hsum⟩ := gaussian_matrix_bound (by positivity : 0 < L) (by positivity : 0 < P)
    hE.le f (normQuadraticBand hS) z (hb L hL) hoff
  have hc : (Fintype.card (Band S P) : ℝ) / P ≤ A := by
    apply (div_le_iff₀ (by positivity)).2
    simpa only [Nat.card_eq_fintype_card] using ha S P hP
  simp only [outputMass, SieveNormSpec.mass, finsum_eq_sum_of_fintype]
  calc
    _ ≤ Real.exp (2 * gaussianRate) * ∑' n, ‖∑ j, z j * f j n‖ ^ 2 * rowGaussian L n :=
      band_gaussian_restriction hL _ hs
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left hsum (Real.exp_nonneg _) |>.trans ?_
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hc hE.le) B)
          (Real.exp_nonneg _)) (by positivity)) (by positivity)

/-- In the dual orientation all epsilon loss may be placed on the row length. -/
theorem dualBandBound_rowLoss (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer))
    (hS : ValidExclusions moduli S) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
    ∀ z : Band S N → ℂ,
      (∑ᶠ m : Band S M,
        ‖∑ᶠ n, z n * quadraticSymbol m.val (normalizedGenerator n.val)‖ ^ 2) ≤
        C * (2 * M) ^ ε * (M + N) * SieveNormSpec.mass z := by
  obtain ⟨Cs, hCs, hs⟩ := dualBandBound moduli S hS (ε / 4) (by positivity)
  obtain ⟨Cl, hCl, hl⟩ := longBandBound moduli S hS
  refine ⟨max Cs Cl, lt_of_lt_of_le hCs (le_max_left ..), ?_⟩
  intro M N hM hN z
  letI := ZSieveNorm.finite_band S M
  letI := ZSieveNorm.finite_band S N
  letI := Fintype.ofFinite (Band S M)
  letI := Fintype.ofFinite (Band S N)
  have hz : 0 ≤ SieveNormSpec.mass z := by
    simp only [SieveNormSpec.mass, finsum_eq_sum_of_fintype]
    positivity
  by_cases h : 2 * M ^ 3 ≤ N
  · have ht : (∑ᶠ m : Band S M,
        ‖∑ᶠ n, z n * quadraticSymbol m.val (normalizedGenerator n.val)‖ ^ 2) ≤
          Cl * N * SieveNormSpec.mass z := by
      simp only [SieveNormSpec.mass, finsum_eq_sum_of_fintype]
      apply transpose_bound (B := @entry S N M) (by positivity) _ z
      intro y
      simpa only [outputMass, SieveNormSpec.mass, finsum_eq_sum_of_fintype] using hl N M hN hM h y
    refine ht.trans ?_
    have hr : 1 ≤ (2 * M) ^ ε := Real.one_le_rpow (by linarith) hε.le
    calc
      _ ≤ max Cs Cl * (1 : ℝ) * (M + N) * SieveNormSpec.mass z := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (le_max_right Cs Cl) (show N ≤ M + N by linarith) (by positivity) (by positivity)) hz
      _ ≤ _ := by gcongr
  · have hp : (2 * M * N) ^ (ε / 4) ≤ (2 * M) ^ ε := by
      calc
        _ ≤ ((2 * M) ^ (4 : ℕ)) ^ (ε / 4) := by
          apply Real.rpow_le_rpow (by positivity) _ (by positivity)
          have hn := mul_le_mul_of_nonneg_left (le_of_not_ge h) (by positivity : 0 ≤ 2 * M)
          nlinarith [pow_nonneg (show 0 ≤ M by linarith) 4]
        _ = _ := by
          rw [← Real.rpow_natCast (2 * M) 4, ← Real.rpow_mul (by positivity)]
          congr 1
          push_cast
          ring
    exact (hs M N hM hN z).trans (by gcongr; exact le_max_left ..)

/-- A single dual column band with a row-dependent smooth test. -/
theorem smoothDualBand (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer))
    (hS : ValidExclusions moduli S) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N : ℝ), 1 ≤ M → 1 ≤ N →
      ∀ (c : Band S N → ℂ) (d : Band S M → ℂ) (K : Band S M → ℝ → ℂ) (U : ℝ),
        0 ≤ U → (∀ m, ‖d m‖ ≤ 1) →
        (∀ m, HasCjBound 2 (Set.Ioo (1 / 2) 3) (K m) U) →
        (∑ᶠ m : Band S M, ‖d m *
          ∑ᶠ n : Band S N, c n * quadraticSymbol m.val (normalizedGenerator n.val) *
            K m ((idealNorm n.val : ℝ) / N)‖ ^ 2) ≤
          C * (2 * M) ^ ε * (M + N) * U ^ 2 * SieveNormSpec.mass c := by
  obtain ⟨Cl, hCl, hl⟩ := dualBandBound_rowLoss moduli S hS ε hε
  obtain ⟨Cs, hCs, hs⟩ := Separation.linear ℝ columnWindow 0 2 (by simp)
  refine ⟨Cs ^ 2 * Cl, by positivity, ?_⟩
  intro M N hM hN c d K U hU hd hK
  classical
  letI := ZSieveNorm.finite_band S M
  letI := ZSieveNorm.finite_band S N
  letI := Fintype.ofFinite (Band S M)
  letI := Fintype.ofFinite (Band S N)
  let a (m : Band S M) (n : Band S N) :=
    d m * (c n * quadraticSymbol m.val (normalizedGenerator n.val))
  let x (n : Band S N) := (idealNorm n.val : ℝ) / N
  let b := Cl * (2 * M) ^ ε * (M + N) * SieveNormSpec.mass c
  have hb : 0 ≤ b := by
    simp only [b, SieveNormSpec.mass, finsum_eq_sum_of_fintype]
    positivity
  have hx (n : Band S N) : x n ∈ columnWindow.core :=
    ⟨(le_div_iff₀ (by positivity)).2 (by simpa using n.property.2.2.1),
      (div_le_iff₀ (by positivity)).2 n.property.2.2.2.le⟩
  have hr : SmoothRows columnWindow 0 Finset.univ Finset.univ a x (Real.sqrt b) := by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    intro test _ _ ht
    have ht' (n : Band S N) : ‖test (x n)‖ ≤ 1 := by
      simpa using (ht (x n) (Set.mem_univ _) ).2 0 le_rfl
    let z (n : Band S N) := c n * test (x n)
    have hz : SieveNormSpec.mass z ≤ SieveNormSpec.mass c := by
      simp only [SieveNormSpec.mass, finsum_eq_sum_of_fintype]
      apply Finset.sum_le_sum
      intro n _
      rw [show ‖z n‖ = ‖c n‖ * ‖test (x n)‖ by simp [z]]
      gcongr
      simpa using mul_le_mul_of_nonneg_left (ht' n) (norm_nonneg (c n))
    apply Real.sqrt_le_sqrt
    simp only [columnSum, a]
    have hm (m : Band S M) : (∑ n, (d m * (c n *
        quadraticSymbol m.val (normalizedGenerator n.val))) * test (x n)) =
        d m * ∑ n, z n * quadraticSymbol m.val (normalizedGenerator n.val) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      dsimp [z]
      ring
    simp only [hm]
    calc
      _ ≤ ∑ m : Band S M,
          ‖∑ n : Band S N, z n * quadraticSymbol m.val (normalizedGenerator n.val)‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro m _
        rw [norm_mul]
        gcongr
        simpa using mul_le_mul_of_nonneg_right (hd m) (norm_nonneg _)
      _ ≤ Cl * (2 * M) ^ ε * (M + N) * SieveNormSpec.mass z := by
        simpa only [finsum_eq_sum_of_fintype] using hl M N hM hN z
      _ ≤ b := by dsimp only [b]; gcongr
  have h := hs (Finset.univ : Finset (Band S M)) (Finset.univ : Finset (Band S N))
    a x K U (Real.sqrt b) hU (fun n _ => hx n) (fun m _ => hK m) hr
  have hsq := pow_le_pow_left₀ (show 0 ≤ rowNorm Finset.univ
      (fun m => ∑ n : Band S N, a m n * K m (x n)) from Real.sqrt_nonneg _) h 2
  simp only [rowNorm, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at hsq
  simp only [finsum_eq_sum_of_fintype]
  have hm (m : Band S M) : (∑ n : Band S N, a m n * K m (x n)) =
      d m * ∑ n : Band S N, c n * quadraticSymbol m.val (normalizedGenerator n.val) *
        K m ((idealNorm n.val : ℝ) / N) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    dsimp only [a, x]
    ring
  simp_rw [hm] at hsq
  convert hsq using 1
  rw [mul_pow, mul_pow, Real.sq_sqrt hb]
  dsimp [b]
  ring

def eulerDerivative (F : ℝ → ℂ) : ℝ → ℂ := fun x => x • deriv F x

private theorem deriv_differentiableOn_positive {F : ℝ → ℂ}
    (hF : ContDiffOn ℝ 2 F (Set.Ioi 0)) : DifferentiableOn ℝ (deriv F) (Set.Ioi 0) := by
  have h := (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin
    (n := 1) (isOpen_Ioi.uniqueDiffOn : UniqueDiffOn ℝ (Set.Ioi (0 : ℝ)))).1 hF
  apply (h.2.differentiableOn (by decide)).congr
  intro x hx
  rw [iteratedDerivWithin_of_isOpen isOpen_Ioi hx, iteratedDeriv_one]

private theorem scaledKernelBound {F : ℝ → ℂ} {A t r : ℝ}
    (hF : ContDiffOn ℝ 2 F (Set.Ioi 0))
    (hA : 0 ≤ A) (ht : 0 < t) (hr : r ∈ Set.Icc (1 : ℝ) 2)
    (hE : ∀ i ≤ 2, ∀ x : ℝ, 0 < x →
      ‖eulerDerivative^[i] F x‖ ≤ A / (1 + x) ^ 6) :
    HasCjBound 2 (Set.Ioo (1 / 2) 3) (fun y => F ((t / r ^ 2) * y))
      ((8 : ℝ) ^ 7 * A / (1 + t) ^ 6) := by
  intro y hy
  let s := t / r ^ 2
  let x := s * y
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr.1
  have hs : 0 < s := by dsimp [s]; positivity
  have hy0 : 0 < y := by linarith [hy.1]
  have hx : 0 < x := mul_pos hs hy0
  have hdiff (v : ℝ) (hv : 0 < v) : DifferentiableAt ℝ F v :=
    (hF.differentiableOn (by decide) v hv).differentiableAt (Ioi_mem_nhds hv)
  have hddiff : DifferentiableAt ℝ (deriv F) x :=
    (deriv_differentiableOn_positive hF x hx).differentiableAt (Ioi_mem_nhds hx)
  have hlinear (v : ℝ) : HasDerivAt (fun w : ℝ => s * w) s v := by
    simpa using (hasDerivAt_id v).const_mul s
  have hfirst (v : ℝ) (hv : 0 < v) :
      deriv (fun w => F (s * w)) v = s • deriv F (s * v) :=
    ((hdiff _ (mul_pos hs hv)).hasDerivAt.scomp v (hlinear v)).deriv
  have hsecond : deriv (deriv (fun w => F (s * w))) y =
      s • (s • deriv (deriv F) x) := by
    have he : deriv (fun w => F (s * w)) =ᶠ[𝓝 y] fun v => s • deriv F (s * v) :=
      Filter.Eventually.mono (Ioi_mem_nhds hy0) hfirst
    rw [he.deriv_eq]
    exact ((hddiff.hasDerivAt.scomp y (hlinear y)).const_smul s).deriv
  have hEulerDeriv : deriv (eulerDerivative F) x =
      x • deriv (deriv F) x + deriv F x := by
    change deriv ((id : ℝ → ℝ) • deriv F) x = _
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id x).smul hddiff.hasDerivAt).deriv
  let B := A / (1 + x) ^ 6
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have h0 : ‖F x‖ ≤ B := hE 0 (by decide) x hx
  have h1 : ‖x • deriv F x‖ ≤ B := hE 1 (by decide) x hx
  have h2 : ‖x • (x • deriv (deriv F) x + deriv F x)‖ ≤ B := by
    have h := hE 2 (by decide) x hx
    change ‖x • deriv (eulerDerivative F) x‖ ≤ B at h
    rwa [hEulerDeriv] at h
  have hfirstNorm : ‖s • deriv F x‖ ≤ 2 * B := by
    have heq : y * ‖s • deriv F x‖ = ‖x • deriv F x‖ := by
      simp [Real.norm_eq_abs, abs_of_pos hs, abs_of_pos hy0, x]
      ring
    nlinarith [mul_nonneg (show 0 ≤ y - 1 / 2 by linarith [hy.1])
      (norm_nonneg (s • deriv F x))]
  have hsecondNorm : ‖s • (s • deriv (deriv F) x)‖ ≤ 8 * B := by
    let D := deriv (deriv F) x
    have hb : ‖x • (x • D)‖ ≤ 2 * B := by
      have heq : x • (x • D) = x • (x • D + deriv F x) - x • deriv F x := by
        rw [smul_add, add_sub_cancel_right]
      rw [heq]
      exact (norm_sub_le _ _).trans (by linarith)
    have heq : y ^ 2 * ‖s • (s • D)‖ = ‖x • (x • D)‖ := by
      simp [Real.norm_eq_abs, abs_of_pos hs, abs_of_pos hy0, x]
      ring
    have hy2 : (1 / 4 : ℝ) ≤ y ^ 2 := by nlinarith [hy.1]
    change ‖s • (s • D)‖ ≤ 8 * B
    nlinarith [mul_nonneg (sub_nonneg.mpr hy2) (norm_nonneg (s • (s • D)))]
  have hscale : t ≤ 8 * x := by
    have hr2 : r ^ 2 ≤ 4 := by nlinarith [hr.2, hr0]
    have hs_eq : s * r ^ 2 = t := div_mul_cancel₀ _ (pow_ne_zero _ hr0.ne')
    dsimp [x]
    calc
      t = s * r ^ 2 := hs_eq.symm
      _ ≤ s * 4 := by gcongr
      _ ≤ 8 * (s * y) := by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hy.1.le)]
  have hbound : 8 * B ≤ 8 ^ 7 * A / (1 + t) ^ 6 := by
    have hpos : 0 < 1 + x := by positivity
    have hpow : (1 + t) ^ 6 ≤ (8 * (1 + x)) ^ 6 := by
      gcongr
      linarith
    dsimp [B]
    calc
      8 * (A / (1 + x) ^ 6) = (8 : ℝ)^7 * A / (8 * (1 + x))^6 := by
        rw [mul_pow, pow_succ' (8 : ℝ) 6]
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
  refine ⟨(hF.contDiffAt (Ioi_mem_nhds hx)).comp y (contDiffAt_const.mul contDiffAt_id), ?_⟩
  intro j hj
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  change ‖iteratedDeriv j (fun w => F (s * w)) y‖ ≤ _
  interval_cases j
  · simpa only [iteratedDeriv_zero] using h0.trans (by linarith)
  · simpa only [iteratedDeriv_one, hfirst y hy0] using hfirstNorm.trans (by linarith)
  · rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one, hsecond]
    exact hsecondNorm.trans hbound


theorem finiteRows (H : ℝ) : Finite (CompletedSquareSpec.Rows H) := by
  let f (k : CompletedSquareSpec.Rows H) : elementsInDisk (Real.sqrt H) :=
    ⟨k.val.val, Real.le_sqrt_of_sq_le k.property⟩
  haveI := (elementsInDisk_finite (Real.sqrt H)).to_subtype
  exact Finite.of_injective f fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : elementsInDisk _ => x.val) h))

theorem split_norm {S : Set (Ideal Integer)} {k : NonzeroElement} {f : GoodIdeal S}
    (a : Split S k f) :
    normSquared (embedding k.val) =
      (idealNorm a.v : ℝ) ^ 2 * idealNorm a.t * idealNorm a.m.val.val := by
  have hu : normSquared (embedding (a.u : Integer)) = 1 := by
    let unitIdeal : NonzeroIdeal := ⟨⊤, top_ne_bot⟩
    have heu : principal (a.u : Integer) = unitIdeal.val :=
      Ideal.span_singleton_eq_top.mpr a.u.isUnit
    have hq : idealNorm unitIdeal = 1 := by
      change normCard (⊤ : Ideal Integer) = 1
      rw [← Ideal.one_eq_top]
      exact normCard_one
    simpa [normSquared, hq] using (norm_of_generator unitIdeal heu).symm
  have hnorm (I : NonzeroIdeal) : ‖embedding (normalizedGenerator I)‖ ^ 2 =
      (idealNorm I : ℝ) := (norm_of_generator I (Eis.normalized_generator_spec I).1.1).symm
  rw [a.row_eq]
  simp only [normSquared, map_mul, map_pow, norm_mul, norm_pow]
  simp only [normSquared] at hu
  rw [mul_pow, mul_pow, mul_pow, hu, one_mul, hnorm a.t, hnorm a.m.val.val,
    ← pow_mul, show (2 : ℕ) * 2 = 2 * 2 by rfl, pow_mul, hnorm a.v]
  ring

def bandOfRow {moduli S} {D : ResidueData moduli S} {h₀ L}
    {ξ : ResidueCharacter D} {f : GoodIdeal S} {u v t g H M}
    (A : RowIndex (h₀ := h₀) (L := L) ξ f u v t g H M) : Band S M :=
  let m := rowM A
  ⟨m.val.val, m.val.property, m.property, (Classical.choose_spec A.property.2.2.2).2.2.2.2⟩

theorem eq_row_of_eq_band {moduli S} {D : ResidueData moduli S} {h₀ L}
    {ξ : ResidueCharacter D} {f : GoodIdeal S} {u v t g H M}
    {A B : RowIndex (h₀ := h₀) (L := L) ξ f u v t g H M}
    (h : bandOfRow A = bandOfRow B) : A.val.k = B.val.k := by
  have hm : (rowM A).val.val = (rowM B).val.val := congrArg (fun x : Band S M => x.val) h
  let a := Classical.choose A.property.2.2.2
  let b := Classical.choose B.property.2.2.2
  have ha := Classical.choose_spec A.property.2.2.2
  have hb := Classical.choose_spec B.property.2.2.2
  change a.m.val.val = b.m.val.val at hm
  apply Subtype.ext
  rw [a.row_eq, b.row_eq, ha.1, hb.1, ha.2.1, hb.2.1, ha.2.2.1, hb.2.2.1, hm]

theorem extractionCost {S : Set (Ideal Integer)} (f : GoodIdeal S)
    (v t g : NonzeroIdeal) (hg : g.val = f.val.val * v.val ^ 2)
    {A Y₀ H X C : ℝ} (hH : 0 ≤ H) (hX : 0 < X) (hA : 0 ≤ A)
    (hA₁ : A ≤ 1)
    (hscale : A ^ 2 * Y₀ ≤ C * (H / ((idealNorm v : ℝ) ^ 2 * idealNorm t)) ^ 2 *
      (idealNorm t : ℝ) ^ 2 * idealNorm g) :
    A ^ 2 * (H / ((idealNorm v : ℝ) ^ 2 * idealNorm t) + Y₀ / X) ≤
      max 1 C * (H + H ^ 2 * (idealNorm f.val : ℝ) / X) / (idealNorm v : ℝ) ^ 2 := by
  let qv : ℝ := idealNorm v
  let qt : ℝ := idealNorm t
  let qf : ℝ := idealNorm f.val
  have hv : 0 < qv := by dsimp [qv]; exact_mod_cast ZCount.ideal_norm_pos v
  have ht : 1 ≤ qt := by dsimp [qt]; exact_mod_cast Nat.succ_le_of_lt (ZCount.ideal_norm_pos t)
  have hf : 0 < qf := by dsimp [qf]; exact_mod_cast ZCount.ideal_norm_pos f.val
  have hgv : (idealNorm g : ℝ) = qf * qv ^ 2 := by
    let vv := idealMul (v, v)
    have hgv : g = idealMul (f.val, vv) := Subtype.ext (by simpa [vv, idealMul, pow_two] using hg)
    rw [hgv, idealNorm_mul, show idealNorm vv = idealNorm v * idealNorm v from idealNorm_mul _]
    push_cast
    simp [qv, qf, pow_two]
  change A ^ 2 * Y₀ ≤ C * (H / (qv ^ 2 * qt)) ^ 2 * qt ^ 2 * idealNorm g at hscale
  rw [hgv, show C * (H / (qv ^ 2 * qt)) ^ 2 * qt ^ 2 * (qf * qv ^ 2) =
    C * (H ^ 2 * qf) / qv ^ 2 by field_simp] at hscale
  have hrow : A ^ 2 * (H / (qv ^ 2 * qt)) ≤ H / qv ^ 2 := by
    have hd : H / (qv ^ 2 * qt) ≤ H / qv ^ 2 :=
      div_le_div_of_nonneg_left hH (by positivity)
        (le_mul_of_one_le_right (by positivity) ht)
    have hA₂ : A ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hA hA₁ 2
    exact (mul_le_mul_of_nonneg_right hA₂ (by positivity)).trans (by simpa using hd)
  change A ^ 2 * (H / (qv ^ 2 * qt) + Y₀ / X) ≤
    max 1 C * (H + H ^ 2 * qf / X) / qv ^ 2
  rw [mul_add, ← mul_div_assoc (A ^ 2) Y₀ X]
  calc
    _ ≤ H / qv ^ 2 + (C * (H ^ 2 * qf) / qv ^ 2) / X :=
      add_le_add hrow (div_le_div_of_nonneg_right hscale hX.le)
    _ = (H + C * (H ^ 2 * qf / X)) / qv ^ 2 := by ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [mul_add]
      exact add_le_add (by simpa using mul_le_mul_of_nonneg_right (le_max_left 1 C) hH)
        (mul_le_mul_of_nonneg_right (le_max_right 1 C) (by positivity))


def squarefreeOfBand {S N} (n : Band S N) : SquarefreeGoodIdeal S :=
  ⟨⟨n.val, n.property.1⟩, n.property.2.1⟩

/-- The extracted summand for fixed unit, ramified exponent and cube ideal,
on one band of the good squarefree variable. -/
theorem extractedBand (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer))
    (hS : ValidExclusions moduli S) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N Y A W : ℝ), 1 ≤ M → 1 ≤ N → 0 < Y → 0 ≤ A → 0 ≤ W →
      ∀ (u : Integerˣ) (l : ℕ) (b : NonzeroIdeal) (hb : IsPrimary (normalizedGenerator b))
        (F : ℝ → ℂ) (c : DualIndex S → ℂ) (d : Band S M → ℂ),
        (∀ m, ‖d m‖ ≤ 1) →
        (∀ z, ‖c z‖ ≤ A * dualWeight z) →
        ContDiffOn ℝ 2 F (Set.Ioi 0) →
        (∀ i ≤ 2, ∀ x : ℝ, 0 < x → ‖eulerDerivative^[i] F x‖ ≤ W / (1 + x) ^ 6) →
        let z := fun n : Band S N => (⟨u, l, squarefreeOfBand n, b, hb⟩ : DualIndex S)
        let scale := (3 : ℝ) ^ l * N * (idealNorm b : ℝ) ^ 3 / Y
        (∑ᶠ m : Band S M, ‖d m * ∑ᶠ n : Band S N,
          c (z n) * quadraticSymbol m.val (normalizedGenerator n.val) *
            quadraticSymbol m.val (normalizedGenerator b) *
            F (dualNorm (z n) / (Y * ((idealNorm m.val : ℝ) / M) ^ 2))‖ ^ 2) ≤
          C * (2 * M) ^ ε * (M + N) *
            (A * (3 : ℝ) ^ (-(l : ℝ) / 3) / idealNorm b) ^ 2 *
            (W / (1 + scale) ^ 6) ^ 2 := by
  obtain ⟨Cs, hCs, hs⟩ := smoothDualBand moduli S hS ε hε
  obtain ⟨Cc, hCc, hc⟩ := band_card_bound
  refine ⟨Cs * Cc * ((8 : ℝ) ^ 7) ^ 2, by positivity, ?_⟩
  intro M N Y A W hM hN hY hA hW u l b hb F c d hd hcoeff hF hE z scale
  let qb : ℝ := idealNorm b
  have hqb : 0 < qb := by dsimp [qb]; exact_mod_cast ZCount.ideal_norm_pos b
  have hscale : 0 < scale := by dsimp [scale]; change 0 < (3 : ℝ) ^ l * N * qb ^ 3 / Y; positivity
  let w := A * (3 : ℝ) ^ (-(l : ℝ) / 3) / qb
  have hw : 0 ≤ w := by dsimp [w]; positivity
  let d' (m : Band S M) := d m * quadraticSymbol m.val (normalizedGenerator b)
  let K (m : Band S M) (x : ℝ) := F ((scale / ((idealNorm m.val : ℝ) / M) ^ 2) * x)
  have hr (m : Band S M) : (idealNorm m.val : ℝ) / M ∈ Set.Icc (1 : ℝ) 2 :=
    ⟨(le_div_iff₀ (by positivity)).2 (by simpa using m.property.2.2.1),
      (div_le_iff₀ (by positivity)).2 m.property.2.2.2.le⟩
  have hd' (m : Band S M) : ‖d' m‖ ≤ 1 := by
    rw [show ‖d' m‖ = ‖d m‖ * ‖quadraticSymbol m.val (normalizedGenerator b)‖ by simp [d']]
    simpa using mul_le_mul (hd m) (normQuadraticBand hS m _) (norm_nonneg _) zero_le_one
  let U := ((8 : ℝ)^7 * W / (1 + scale)^6)
  have hk (m : Band S M) : HasCjBound 2 (Set.Ioo (1 / 2) 3) (K m) U :=
    scaledKernelBound hF hW hscale (hr m) hE
  have hmass : SieveNormSpec.mass (fun n => c (z n)) ≤ Cc * w ^ 2 := by
    have := ZSieveNorm.finite_band S N
    let := Fintype.ofFinite (Band S N)
    rw [SieveNormSpec.mass, finsum_eq_sum_of_fintype]
    have hn (n : Band S N) : ‖c (z n)‖ ≤ w / Real.sqrt N := by
      refine (hcoeff (z n)).trans ?_
      change A * ((3 : ℝ) ^ (-(l : ℝ) / 3) / (Real.sqrt (idealNorm n.val) * qb)) ≤ _
      have hx : 0 < Real.sqrt N := by positivity
      have hxn : Real.sqrt N ≤ Real.sqrt (idealNorm n.val) := Real.sqrt_le_sqrt n.property.2.2.1
      calc
        _ = w / Real.sqrt (idealNorm n.val) := by
          have hp : 0 < Real.sqrt (idealNorm n.val : ℝ) := hx.trans_le hxn
          dsimp only [w]
          field_simp
        _ ≤ _ := div_le_div_of_nonneg_left hw hx hxn
    have hn₂ (n : Band S N) : ‖c (z n)‖ ^ 2 ≤ w ^ 2 / N := by
      simpa only [div_pow, Real.sq_sqrt (by positivity : 0 ≤ N)] using
        pow_le_pow_left₀ (norm_nonneg _) (hn n) 2
    calc
      _ ≤ ∑ _n : Band S N, w ^ 2 / N := Finset.sum_le_sum (fun n _ => hn₂ n)
      _ ≤ Cc * w ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        calc
          _ ≤ Cc * N * (w ^ 2 / N) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            simpa only [Nat.card_eq_fintype_card] using hc S N hN
          _ = _ := by field_simp
  have h := hs M N hM hN (fun n => c (z n)) d' K U (by dsimp [U]; positivity) hd' hk
  have hre (m : Band S M) (n : Band S N) :
      K m ((idealNorm n.val : ℝ) / N) =
        F (dualNorm (z n) / (Y * ((idealNorm m.val : ℝ) / M) ^ 2)) := by
    dsimp only [K, scale, z, dualNorm, squarefreeOfBand]
    congr 1
    have hm : 0 < (idealNorm m.val : ℝ) / M := zero_lt_one.trans_le (hr m).1
    field_simp
  have hrow (m : Band S M) :
      d' m * (∑ᶠ n : Band S N, c (z n) * quadraticSymbol m.val (normalizedGenerator n.val) *
          K m ((idealNorm n.val : ℝ) / N)) =
      d m * ∑ᶠ n : Band S N, c (z n) * quadraticSymbol m.val (normalizedGenerator n.val) *
        quadraticSymbol m.val (normalizedGenerator b) *
        F (dualNorm (z n) / (Y * ((idealNorm m.val : ℝ) / M) ^ 2)) := by
    have := ZSieveNorm.finite_band S N
    let := Fintype.ofFinite (Band S N)
    simp only [finsum_eq_sum_of_fintype, hre, d', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    ring
  simp_rw [hrow] at h
  refine h.trans ?_
  calc
    _ ≤ Cs * (2 * M) ^ ε * (M + N) * U ^ 2 * (Cc * w ^ 2) := by gcongr
    _ = _ := by dsimp [U, w, qb]; ring


theorem summable_inverse_ideal_norm_sq : Summable (fun I : NonzeroIdeal =>
    ((idealNorm I : ℝ) ^ 2)⁻¹) := by
  let g (I : NonzeroIdeal) : NonzeroElement :=
    ⟨normalizedGenerator I, (principal_nonzero _).mp (by
      rw [(Eis.normalized_generator_spec I).1.1]
      exact I.property)⟩
  have hg : Function.Injective g := by
    intro I J h
    apply Subtype.ext
    have hh := congrArg (fun z : NonzeroElement => principal z.val) h
    change principal (normalizedGenerator I) = principal (normalizedGenerator J) at hh
    simpa only [(Eis.normalized_generator_spec _).1.1] using hh
  have hs := (summable_lattice_inverse_pow 4 (by decide)).comp_injective hg
  convert hs using 1
  ext I
  change ((idealNorm I : ℝ) ^ 2)⁻¹ = (‖embedding (normalizedGenerator I)‖ ^ 4)⁻¹
  rw [norm_of_generator I (Eis.normalized_generator_spec I).1.1, ← pow_mul]

def supportedSquarefree (S : Set (Ideal Integer)) (g : NonzeroIdeal) :=
  {t : NonzeroIdeal // CoeffSpec.Squarefree t ∧ ∀ P : NonzeroIdeal,
    P.val.IsPrime → t.val ≤ P.val → P.val ∈ S ∨ g.val ≤ P.val}

def exclusionProduct {moduli S} (hS : ValidExclusions moduli S) : NonzeroIdeal :=
  ⟨∏ P ∈ hS.2.1.toFinset, P, Finset.prod_ne_zero_iff.mpr fun P hP =>
    (hS.2.2.1 P (hS.2.1.mem_toFinset.mp hP)).1⟩

private theorem exclusionProduct_le {moduli S} (hS : ValidExclusions moduli S)
    {P : Ideal Integer} (hP : P ∈ S) : (exclusionProduct hS).val ≤ P := by
  classical
  have hm : P ∈ hS.2.1.toFinset := hS.2.1.mem_toFinset.mpr hP
  change (∏ Q ∈ hS.2.1.toFinset, Q) ≤ P
  rw [← Ideal.dvd_iff_le]
  exact Finset.dvd_prod_of_mem id hm

private theorem supportedSquarefree_dvd {moduli S} (hS : ValidExclusions moduli S)
    {g : NonzeroIdeal} (t : supportedSquarefree S g) :
    t.val.val ∣ (idealMul (g, exclusionProduct hS)).val := by
  classical
  let G := idealMul (g, exclusionProduct hS)
  apply (dvd_iff_normalizedFactors_le_normalizedFactors t.val.property G.property).2
  rw [Multiset.le_iff_count]
  intro P
  rw [← valuation_eq_count, ← valuation_eq_count]
  change idealValuation P t.val ≤ idealValuation P G
  by_cases hp : 0 < idealValuation P t.val
  · have hn : P ∈ normalizedFactors t.val.val := by
      change 0 < Eis.idealValuation P t.val at hp
      rw [valuation_eq_count] at hp
      exact Multiset.count_pos.mp hp
    have hprime := prime_of_normalized_factor P hn
    have hp' := Ideal.isPrime_of_prime hprime
    have ht : t.val.val ≤ P := by
      simpa using (Eis.valuation_le_iff P t.val hp' hprime.ne_zero 1).mp hp
    apply (t.property.1 P).trans
    apply (Eis.valuation_le_iff P G hp' hprime.ne_zero 1).mpr
    rw [pow_one]
    rcases t.property.2 ⟨P, hprime.ne_zero⟩ hp' ht with hPS | hgP
    · exact Ideal.mul_le_right.trans (exclusionProduct_le hS hPS)
    · exact Ideal.mul_le_left.trans hgP
  · simpa only [Nat.eq_zero_of_not_pos hp] using Nat.zero_le (idealValuation P G)

theorem supportedSquarefree_card {moduli S} (hS : ValidExclusions moduli S)
    (g : NonzeroIdeal) :
    Nat.card (supportedSquarefree S g) ≤ idealDivisorCount (idealMul (g, exclusionProduct hS)) := by
  let G := idealMul (g, exclusionProduct hS)
  have hd (t : supportedSquarefree S g) : ∃ I : NonzeroIdeal, idealMul (t.val, I) = G := by
    obtain ⟨I, hI⟩ := supportedSquarefree_dvd hS t
    have hI₀ : I ≠ ⊥ := fun hz => G.property (by rw [hI, hz, Ideal.mul_bot])
    exact ⟨⟨I, hI₀⟩, Subtype.ext hI.symm⟩
  let f (t : supportedSquarefree S g) : {p : NonzeroIdeal × NonzeroIdeal // idealMul p = G} :=
    ⟨(t.val, Classical.choose (hd t)), Classical.choose_spec (hd t)⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun x => x.val.1) h)
  letI : Finite {p : NonzeroIdeal × NonzeroIdeal // idealMul p = G} :=
    Finite.of_equiv _ (exponentsEquiv G).symm
  exact (Nat.card_le_card_of_injective f hf).trans_eq (factor_pairs_card G)

/-- Decay pays for both outer band sums, including a reflected scale below one. -/
theorem dyadic_decay_bound {M N B Y L η : ℝ}
    (hM : 0 ≤ M) (hN : 1 ≤ N) (hB : 1 ≤ B) (hY : 0 < Y) (hL : 1 ≤ L)
    (hη : 0 ≤ η) (hη₁ : η ≤ 1) :
    let W := max 1 Y
    N ^ η * Real.sqrt (M + N) / (1 + L * N * B ^ 3 / Y) ^ 6 ≤
      W ^ (2 * η) * Real.sqrt (M + W) * (N ^ η)⁻¹ * (B ^ η)⁻¹ := by
  intro W
  let Q := 1 + L * N * B ^ 3 / Y
  have hW : 1 ≤ W := le_max_left .. 
  have hYW : Y ≤ W := le_max_right ..
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hW₀ : 0 < W := zero_lt_one.trans_le hW
  have hQ : 1 ≤ Q := by
    dsimp [Q]
    exact le_add_of_nonneg_right (by positivity)
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ
  have hsize : N * B ^ 3 ≤ W * Q := calc
    _ ≤ L * (N * B ^ 3) := le_mul_of_one_le_left (by positivity) hL
    _ = Y * (L * N * B ^ 3 / Y) := by field_simp
    _ ≤ W * Q := by
      apply mul_le_mul hYW _ (by positivity) hW₀.le
      dsimp [Q]
      linarith
  have hrad : Real.sqrt (M + N) ≤ Real.sqrt (M + W) * Q := calc
    _ ≤ Real.sqrt ((M + W) * Q) := by
      apply Real.sqrt_le_sqrt
      have h₁ : N ≤ N * B ^ 3 :=
        le_mul_of_one_le_right hN₀.le (one_le_pow₀ hB)
      have h₂ : M ≤ M * Q := le_mul_of_one_le_right hM hQ
      rw [add_mul]
      exact add_le_add h₂ (h₁.trans hsize)
    _ = Real.sqrt (M + W) * Real.sqrt Q := Real.sqrt_mul (by positivity) _
    _ ≤ _ := by
      gcongr
      exact Real.sqrt_le_self_iff.mpr (Or.inr hQ)
  have hrp : N ^ η * N ^ η * B ^ η ≤ W ^ (2 * η) * Q ^ (2 * η) := calc
    _ = N ^ (2 * η) * B ^ η := by
      rw [two_mul, Real.rpow_add hN₀]
    _ ≤ N ^ (2 * η) * (B ^ 3) ^ (2 * η) := by
      gcongr
      calc
        B ^ η ≤ B ^ (2 * η) := Real.rpow_le_rpow_of_exponent_le hB (by linarith)
        _ ≤ (B ^ 3) ^ (2 * η) := Real.rpow_le_rpow hB₀.le
          (by simpa using pow_le_pow_right₀ hB (show (1 : ℕ) ≤ 3 by decide))
          (by positivity)
    _ = (N * B ^ 3) ^ (2 * η) := by rw [Real.mul_rpow hN₀.le (by positivity)]
    _ ≤ (W * Q) ^ (2 * η) := Real.rpow_le_rpow (by positivity) hsize (by positivity)
    _ = _ := Real.mul_rpow hW₀.le hQ₀.le
  have hQpow : Q ^ (2 * η) * Q ≤ Q ^ 6 := by
    conv_lhs => arg 2; rw [← Real.rpow_one Q]
    rw [← Real.rpow_natCast Q 6, ← Real.rpow_add hQ₀]
    exact Real.rpow_le_rpow_of_exponent_le hQ (by norm_num; linarith)
  change N ^ η * Real.sqrt (M + N) / Q ^ 6 ≤
    W ^ (2 * η) * Real.sqrt (M + W) * (N ^ η)⁻¹ * (B ^ η)⁻¹
  have hden : 0 < Q ^ 6 * N ^ η * B ^ η := by positivity
  calc
    _ = (N ^ η * N ^ η * B ^ η * Real.sqrt (M + N)) / (Q ^ 6 * N ^ η * B ^ η) := by
      field_simp
    _ ≤ (W ^ (2 * η) * Q ^ (2 * η) * (Real.sqrt (M + W) * Q)) /
        (Q ^ 6 * N ^ η * B ^ η) := by
      exact div_le_div_of_nonneg_right (mul_le_mul hrp hrad (by positivity) (by positivity)) hden.le
    _ = (W ^ (2 * η) * Real.sqrt (M + W) * (Q ^ (2 * η) * Q)) /
        (Q ^ 6 * N ^ η * B ^ η) := by ring
    _ ≤ W ^ (2 * η) * Real.sqrt (M + W) * Q ^ 6 / (Q ^ 6 * N ^ η * B ^ η) := by
      gcongr
    _ = _ := by field_simp

theorem thetaData_of_construction
    (hθ : ThetaSpec.constructionStatement) (hsupp : ZRecursionSpec.supportStatement)
    (π : PrimaryPrime) (H : Subgroup Group) (hH : Geometry H (level * π.val))
    (hinv : ZContinuationSpec.CommonInvariance ThetaSpec.trivial π H)
    (d : VolumeFrame H) :
    ∃ h₀ θ, ThetaData h₀ θ := by
  obtain ⟨u, m, hh, hd, _, hsignal, hconstruction⟩ := hθ
  let h₀ := (u : Integer) * ramifiedInteger ^ m
  obtain ⟨r, c, _, _, hsmooth, hexp, htranslated, hcongruence⟩ := hconstruction π H hH hinv d
  refine ⟨h₀, ThetaSpec.normalizedResidue h₀ r,
    ⟨⟨⟨u, m, rfl⟩, hh⟩, hsignal, hsmooth, ?_, htranslated, hcongruence⟩⟩
  obtain ⟨C, hC, _, hbound⟩ := hsupp.2
  let a := ‖ZRecursionSpec.d ThetaSpec.trivial h₀‖
  refine ⟨C / a, c, div_nonneg hC (norm_nonneg _), ⟨?_, ?_⟩, hexp⟩
  · intro h hh' hbad
    simp [ThetaSpec.coefficient, hsupp.1 ThetaSpec.trivial h hh' hbad]
  · intro u' j n b hn hsq hb
    rw [ThetaSpec.coefficient, norm_star, norm_div]
    change ‖ZRecursionSpec.d ThetaSpec.trivial _‖ / a ≤ _
    calc
      _ ≤ (C * (3 : ℝ) ^ (j / 6 : ℝ) * ‖embedding b‖) / a :=
        div_le_div_of_nonneg_right (hbound _ _ _ _ _ hn hsq hb) (norm_nonneg _)
      _ = _ := by ring

/-- A fixed mask period allows a choice of one certified row per original element. -/
theorem rows_of_masks
    (hfactor : ZMaskSpec.factorizationStatement) (hmask : ZMaskSpec.maskStatement)
    {moduli S} (D : ResidueData moduli S) (h₀ : Integer) (hh₀ : admissibleBase h₀) :
    ∃ (L : Integer) (hL : L ≠ 0), FixedSpec.Supported S L ∧ level ∣ L ∧
      normalizedGenerator (elementIdeal L hL) = L ∧
      ∀ (ξ : ResidueCharacter D) (f : GoodIdeal S),
        ∃ row : NonzeroElement → Row D h₀ L, ∀ k, (row k).k = k ∧
          (row k).f = f ∧ (row k).ξ = ξ := by
  obtain ⟨L, hL, hsup, hdiv, hgen, hm⟩ := hmask D h₀ hh₀
  refine ⟨L, hL, hsup, hdiv, hgen, ?_⟩
  intro ξ f
  have h (k : NonzeroElement) :
      ∃ A : Row D h₀ L, A.k = k ∧ A.f = f ∧ A.ξ = ξ := by
    obtain ⟨hw, _, ξ₀, hfac⟩ := hfactor D ξ k f
    obtain ⟨φ, hφ⟩ := hm ξ₀ k f hw
    exact ⟨⟨ξ, ξ₀, k, f, hw, φ, hfac, hφ⟩, rfl, rfl, rfl⟩
  exact ⟨fun k => Classical.choose (h k), fun k => Classical.choose_spec (h k)⟩

private theorem norm_dyadic_band (I : NonzeroIdeal) :
    InDyadicBand ((2 : ℝ) ^ Nat.log 2 (idealNorm I)) (idealNorm I : ℝ) := by
  constructor
  · exact_mod_cast Nat.pow_log_le_self 2 (ZCount.ideal_norm_pos I).ne'
  · rw [mul_comm, ← pow_succ]
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (idealNorm I)

/-- Every original row covered by the split premise belongs to a dyadic
extraction group whose lower endpoint is at least one. -/
theorem row_mem_extraction_group (hsplit : splitStatement)
    {moduli S} {D : ResidueData moduli S} {h₀ L} (A : Row D h₀ L)
    (H : ℝ) (hH : normSquared (embedding A.k.val) ≤ H) :
    ∃ (u : Integerˣ) (v t g : NonzeroIdeal) (j : ℕ)
      (B : RowIndex (h₀ := h₀) (L := L) A.ξ A.f u v t g H ((2 : ℝ) ^ j)),
      B.val = A ∧ g.val = A.f.val.val * v.val ^ 2 ∧ CoeffSpec.Squarefree t ∧
      (∀ P : NonzeroIdeal, P.val.IsPrime → t.val ≤ P.val → P.val ∈ S ∨ g.val ≤ P.val) ∧
      (2 : ℝ) ^ j ≤ H / ((idealNorm v : ℝ) ^ 2 * idealNorm t) := by
  obtain ⟨a, hnorm, _⟩ := hsplit D A.k A.f A.hw H hH
  let j := Nat.log 2 (idealNorm a.m.val.val)
  have hband := norm_dyadic_band a.m.val.val
  let B : RowIndex (h₀ := h₀) (L := L) A.ξ A.f a.u a.v a.t a.g H ((2 : ℝ) ^ j) :=
    ⟨A, rfl, rfl, hH, a, rfl, rfl, rfl, rfl, hband⟩
  exact ⟨a.u, a.v, a.t, a.g, j, B, rfl, a.g_eq, a.t_squarefree, a.t_supported,
    hband.1.trans hnorm⟩

/-- The (C^{40}) test norm provides the two Euler derivatives needed for
the one-dimensional smooth separation. -/
theorem sharp_kernel_control (R : CompactRatios) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Test R) (K : ℝ), 0 ≤ K →
    (∀ j : ℕ, j ≤ 40 → ∀ x : ℝ, ‖iteratedDeriv j V.val x‖ ≤ K) →
    ContDiffOn ℝ 2 (ZGammaSpec.sharp V.val) (Set.Ioi 0) ∧
      ∀ i ≤ 2, ∀ x : ℝ, 0 < x →
        ‖eulerDerivative^[i] (ZGammaSpec.sharp V.val) x‖ ≤ C * K / (1 + x) ^ 6 := by
  obtain ⟨C, hC, h⟩ := ZGamma.sharpEstimate R.lower R.upper R.lower_pos R.lower_le_upper
  refine ⟨C, hC, ?_⟩
  intro V K hK hderiv
  have hsupp : tsupport V.val ⊆ Set.Icc R.lower R.upper :=
    closure_minimal V.property.2 isClosed_Icc
  have htest : GinvSpec.IsMellinTest V.val :=
    ⟨V.property.1, isCompact_Icc.of_isClosed_subset isClosed_closure hsupp,
      fun _ hx => R.lower_pos.trans_le (hsupp hx).1⟩
  obtain ⟨hcd, hdecay⟩ := h V.val htest hsupp K hK hderiv
  exact ⟨hcd.of_le (by decide), fun i hi => hdecay i (hi.trans (by decide))⟩

/-- The divisor losses in an extraction group are taken at norm at most (Hq_f). -/
theorem group_norm_bound {S : Set (Ideal Integer)} {k : NonzeroElement}
    {f : GoodIdeal S} (a : Split S k f) (I : NonzeroIdeal)
    (hI : I.val = a.t.val * a.g.val) {H : ℝ}
    (hH : normSquared (embedding k.val) ≤ H) :
    (idealNorm I : ℝ) ≤ H * idealNorm f.val := by
  let vv := idealMul (a.v, a.v)
  have hg : a.g = idealMul (f.val, vv) :=
    Subtype.ext (by simpa [vv, idealMul, pow_two] using a.g_eq)
  have hI' : I = idealMul (a.t, a.g) := Subtype.ext hI
  have hm : 1 ≤ (idealNorm a.m.val.val : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (ZCount.ideal_norm_pos a.m.val.val)
  have hsmall : (idealNorm a.v : ℝ) ^ 2 * idealNorm a.t ≤ H := by
    rw [split_norm a] at hH
    exact (le_mul_of_one_le_right (by positivity) hm).trans hH
  rw [hI', idealNorm_mul, hg, idealNorm_mul,
    show idealNorm vv = idealNorm a.v * idealNorm a.v from idealNorm_mul _]
  push_cast
  calc
    _ = ((idealNorm a.v : ℝ) ^ 2 * idealNorm a.t) * idealNorm f.val := by ring
    _ ≤ _ := by gcongr

/-- A single group of originally distinct rows embeds into its squarefree band.
The extension by zero permits the application of a full-band estimate. -/
theorem extendBandRows
    {moduli S} {D : ResidueData moduli S} {h₀ L} {ξ : ResidueCharacter D} {f : GoodIdeal S}
    {u v t g H M} {ι : Type} [Finite ι]
    (A : ι → RowIndex (h₀ := h₀) (L := L) ξ f u v t g H M)
    (hinj : Function.Injective fun i => (A i).val.k)
    (d : ι → ℂ) (B : ℝ) (hB : 0 ≤ B) (hd : ∀ i, ‖d i‖ ≤ B) :
    ∃ e : Band S M → ℂ, (∀ m, ‖e m‖ ≤ B) ∧
      (∀ m, e m ≠ 0 → ∃ i, bandOfRow (A i) = m) ∧
      ∀ F : Band S M → ℂ, (∑ᶠ i, ‖d i * F (bandOfRow (A i))‖ ^ 2) =
        ∑ᶠ m, ‖e m * F m‖ ^ 2 := by
  classical
  let p := fun i => bandOfRow (A i)
  have hp : Function.Injective p := fun _ _ h => hinj (eq_row_of_eq_band h)
  let e := Function.extend p d (fun _ => 0)
  refine ⟨e, ?_, ?_, ?_⟩
  · intro m
    by_cases h : ∃ i, p i = m
    · obtain ⟨i, rfl⟩ := h
      simpa only [e, hp.extend_apply] using hd i
    · simpa only [e, Function.extend_apply' _ _ _ h, norm_zero] using hB
  · intro m hm
    by_contra hn
    apply hm
    exact Function.extend_apply' _ _ _ hn
  · intro F
    have := ZSieveNorm.finite_band S M
    let := Fintype.ofFinite (Band S M)
    let := Fintype.ofFinite ι
    simp only [finsum_eq_sum_of_fintype]
    calc
      _ = ∑ m ∈ Finset.univ.image p, ‖e m * F m‖ ^ 2 := by
        rw [Finset.sum_image (fun i _ j _ h => hp h)]
        exact Finset.sum_congr rfl fun i _ => by simp only [e, hp.extend_apply, p]
      _ = _ := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro m _ hm
        have hh : ¬ ∃ i, p i = m := by simpa only [Finset.mem_image, Finset.mem_univ, true_and] using hm
        simp [e, Function.extend_apply' _ _ _ hh]

/-- A dyadic moment bound at any positive scale, including when the scale is
smaller than the first dyadic length. -/
theorem dyadicMoment (p : ℝ) (hp : 0 < p) (hp₆ : p < 6) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 0 < U →
      let w := fun j : ℕ => ((2 : ℝ) ^ j) ^ p / (1 + (2 : ℝ) ^ j / U) ^ 6
      Summable w ∧ ∑' j, w j ≤ C * U ^ p := by
  let r := (2 : ℝ) ^ (-p)
  let s := (2 : ℝ) ^ (p - 6)
  have hr : 0 < r := by dsimp [r]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hr₁ : r < 1 := by
    dsimp [r]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hs₁ : s < 1 := by
    dsimp [s]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have sr := summable_geometric_of_lt_one hr.le hr₁
  have ss := summable_geometric_of_lt_one hs.le hs₁
  let C := (1 - r)⁻¹ + (1 - s)⁻¹
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro U hU w
  have hex : ∃ k : ℕ, U < (2 : ℝ)^k := pow_unbounded_of_one_lt U (by norm_num)
  let k := Nat.find hex
  have hk : U < (2 : ℝ)^k := Nat.find_spec hex
  have hk' : ∀ j : ℕ, j < k → (2 : ℝ)^j ≤ U := fun j hj => le_of_not_gt (Nat.find_min hex hj)
  have hhead (j : ℕ) (hj : j < k) : w j ≤ U ^ p * r ^ (k - 1 - j) := by
    have hj' : j ≤ k - 1 := by omega
    have he : j + (k - 1 - j) = k - 1 := Nat.add_sub_of_le hj'
    have hpw : ((2 : ℝ)^(k - 1)) ^ p ≤ U ^ p :=
      Real.rpow_le_rpow (by positivity) (hk' _ (by omega)) hp.le
    calc
      _ ≤ ((2 : ℝ) ^ j) ^ p := div_le_self (by positivity) (one_le_pow₀ (by linarith [show 0 ≤ (2 : ℝ)^j / U by positivity]))
      _ = (((2 : ℝ) ^ (k - 1)) ^ p) * r ^ (k - 1 - j) := by
        have hprod : (2 : ℝ) ^ (k - 1) = (2 : ℝ)^j * (2 : ℝ)^(k - 1 - j) := by
          rw [← pow_add, he]
        rw [hprod, Real.mul_rpow (by positivity) (by positivity)]
        have e (n : ℕ) : r ^ n = (((2 : ℝ) ^ n) ^ p)⁻¹ := by
          dsimp [r]
          rw [Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), inv_pow, ← Real.rpow_natCast ((2 : ℝ)^p),
            ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), ← Real.rpow_natCast (2 : ℝ),
            ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), mul_comm p]
        rw [e]
        field_simp
      _ ≤ _ := by gcongr
  have htail (j : ℕ) : w (k + j) ≤ U ^ p * s ^ j := by
    let x := (2 : ℝ) ^ (k + j) / U
    have hx : (2 : ℝ)^j ≤ x := by
      apply (le_div_iff₀ hU).2
      rw [pow_add]
      exact mul_le_mul_of_nonneg_left hk.le (by positivity) |>.trans_eq (mul_comm _ _)
    have hxpos : 0 < x := by dsimp [x]; positivity
    have hw : w (k + j) = U ^ p * (x ^ p / (1 + x) ^ 6) := by
      dsimp [w]
      rw [← mul_div_assoc, ← Real.mul_rpow hU.le hxpos.le]
      congr 2
      dsimp [x]
      field_simp
    rw [hw]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ x ^ p / x ^ (6 : ℕ) := by gcongr; linarith
      _ = x ^ (p - 6) := by rw [Real.rpow_sub hxpos]; norm_num
      _ ≤ (((2 : ℝ) ^ j) ^ (p - 6)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hx (by linarith)
      _ = s ^ j := by
        dsimp [s]
        rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
          ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), mul_comm (j : ℝ)]
  have hws : Summable (fun j => w (j + k)) :=
    Summable.of_nonneg_of_le (by intro j; dsimp [w]; positivity)
      (by simpa only [add_comm] using htail) (ss.mul_left _)
  have hw := (summable_nat_add_iff k).1 hws
  refine ⟨hw, ?_⟩
  rw [← hw.sum_add_tsum_nat_add k]
  have hhs : (∑ j ∈ Finset.range k, w j) ≤ U ^ p * (1 - r)⁻¹ := by
    have hh := Finset.sum_le_sum (fun j hj => hhead j (Finset.mem_range.mp hj))
    have hsub : (∑ j ∈ Finset.range k, r ^ (k - 1 - j)) = ∑ j ∈ Finset.range k, r ^ j := by
      rw [Finset.sum_range_reflect]
    rw [← Finset.mul_sum, hsub] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left (sr.sum_le_tsum _ (fun _ _ => by positivity)) (by positivity)) |>.trans_eq ?_
    rw [tsum_geometric_of_lt_one hr.le hr₁]
  have hts : (∑' j : ℕ, w (j + k)) ≤ U ^ p * (1 - s)⁻¹ := by
    refine (hws.tsum_le_tsum (by simpa only [add_comm] using htail) (ss.mul_left _)).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one hs.le hs₁]
  exact (add_le_add hhs hts).trans_eq (by dsimp [C]; ring)

/-- Sum the column bands before summing the cube ideals. The extra negative
power of the cube norm makes this bound summable over all cube ideals. -/
theorem dyadicKernelRowSum (δ : ℝ) (hδ : 0 < δ) (hδ₂ : δ ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M Y B L : ℝ), 1 ≤ M → 0 < Y → 1 ≤ B → 1 ≤ L →
      let F := fun j : ℕ => Real.sqrt (M + (2 : ℝ) ^ j) /
        (1 + L * (2 : ℝ)^j * B ^ 3 / Y) ^ 6
      Summable F ∧ ∑' j, F j ≤ C * M ^ δ * Real.sqrt (M + Y) / B ^ (3 * δ) := by
  obtain ⟨C₁, h₁, hm₁⟩ := dyadicMoment δ hδ (by linarith)
  obtain ⟨C₂, h₂, hm₂⟩ := dyadicMoment (1 / 2) (by norm_num) (by norm_num)
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro M Y B L hM hY hB hL F
  let U := Y / (L * B ^ 3)
  have hU : 0 < U := by dsimp [U]; positivity
  have hM₀ : 0 < M := by linarith
  have hB₀ : 0 < B := by linarith
  have hW : 0 < M + Y := by positivity
  let a (p : ℝ) (j : ℕ) := ((2 : ℝ)^j) ^ p / (1 + (2 : ℝ)^j / U)^6
  obtain ⟨s₁, hb₁⟩ := hm₁ U hU
  obtain ⟨s₂, hb₂⟩ := hm₂ U hU
  change Summable (a δ) at s₁
  change Summable (a (1/2)) at s₂
  have hF j : F j ≤ Real.sqrt M * a δ j + a (1/2) j := by
    dsimp only [F, a]
    rw [show L * (2 : ℝ)^j * B^3 / Y = (2 : ℝ)^j / U by dsimp [U]; field_simp]
    rw [← mul_div_assoc, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← Real.sqrt_eq_rpow]
    have ht : Real.sqrt (M + (2 : ℝ)^j) ≤ Real.sqrt M + Real.sqrt ((2 : ℝ)^j) := by
      apply (Real.sqrt_le_left (by positivity)).2
      nlinarith [Real.sq_sqrt hM₀.le, Real.sq_sqrt (by positivity : 0 ≤ (2 : ℝ)^j),
        mul_nonneg (Real.sqrt_nonneg M) (Real.sqrt_nonneg ((2 : ℝ)^j))]
    refine ht.trans ?_
    have hpow : 1 ≤ ((2 : ℝ)^j)^δ := Real.one_le_rpow (one_le_pow₀ (by norm_num)) hδ.le
    exact add_le_add_left (le_mul_of_one_le_right (Real.sqrt_nonneg _) hpow) _
  have hsum := (s₁.mul_left (Real.sqrt M)).add s₂
  have hfs : Summable F := Summable.of_nonneg_of_le (by intro j; dsimp [F]; positivity) hF hsum
  refine ⟨hfs, (hfs.tsum_le_tsum hF hsum).trans ?_⟩
  rw [Summable.tsum_add (s₁.mul_left (Real.sqrt M)) s₂, tsum_mul_left]
  have hU' : U ≤ Y / B^3 := by
    dsimp only [U]
    exact div_le_div_of_nonneg_left hY.le (by positivity)
      (le_mul_of_one_le_left (by positivity) hL)
  have hpw (p : ℝ) (hp : δ ≤ p) : U ^ p ≤ Y ^ p / B ^ (3 * δ) := by
    have hp₀ : 0 ≤ p := hδ.le.trans hp
    calc
      _ ≤ (Y / B ^ 3) ^ p := Real.rpow_le_rpow hU.le hU' hp₀
      _ = Y ^ p / B ^ (3 * p) := by
        rw [Real.div_rpow hY.le (by positivity)]
        congr 1
        rw [Real.rpow_mul hB₀.le]
        norm_num
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le hB (by linarith))
  have hM' : Real.sqrt M * Y ^ δ ≤ M ^ δ * Real.sqrt (M + Y) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    calc
      _ = M ^ δ * (M ^ (1/2 - δ) * Y ^ δ) := by
        rw [← mul_assoc, ← Real.rpow_add hM₀]
        ring_nf
      _ ≤ M ^ δ * ((M + Y) ^ (1/2 - δ) * (M + Y) ^ δ) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (Real.rpow_le_rpow hM₀.le (by linarith) (by linarith))
            (Real.rpow_le_rpow hY.le (by linarith) hδ.le) (by positivity) (by positivity))
          (by positivity)
      _ = _ := by rw [← Real.rpow_add hW]; ring_nf
  have hY' : Y ^ (1/2 : ℝ) ≤ M ^ δ * Real.sqrt (M + Y) :=
    (Real.sqrt_eq_rpow Y ▸ Real.sqrt_le_sqrt (show Y ≤ M + Y by linarith)).trans
      (le_mul_of_one_le_left (Real.sqrt_nonneg _) (Real.one_le_rpow hM hδ.le))
  have hfirst : Real.sqrt M * (C₁ * U ^ δ) ≤
      C₁ * (M ^ δ * Real.sqrt (M + Y) / B ^ (3 * δ)) := by
    calc
      _ ≤ Real.sqrt M * (C₁ * (Y ^ δ / B ^ (3 * δ))) := by gcongr; exact hpw δ le_rfl
      _ = C₁ * ((Real.sqrt M * Y ^ δ) / B ^ (3 * δ)) := by ring
      _ ≤ _ := by gcongr
  have hsecond : C₂ * U ^ (1/2 : ℝ) ≤ C₂ * (M ^ δ * Real.sqrt (M + Y) / B ^ (3 * δ)) :=
    mul_le_mul_of_nonneg_left ((hpw (1/2) hδ₂).trans (by gcongr)) h₂.le
  have hs₁ : ∑' j, a δ j ≤ C₁ * U ^ δ := hb₁
  have hs₂ : ∑' j, a (1/2) j ≤ C₂ * U ^ (1/2 : ℝ) := hb₂
  calc
    _ ≤ Real.sqrt M * (C₁ * U ^ δ) + C₂ * U ^ (1/2 : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left hs₁ (Real.sqrt_nonneg _)) hs₂
    _ ≤ _ := (add_le_add hfirst hsecond).trans_eq (by ring)


open private cellBasis lattice_eq_span norm_of_generator from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount

theorem summable_ideal_norm_rpow {r : ℝ} (hr : r < -1) :
    Summable fun I : NonzeroIdeal => (idealNorm I : ℝ) ^ r := by
  let L := Submodule.span ℤ (Set.range cellBasis)
  have hL : Module.finrank ℤ L = 2 := by
    rw [ZLattice.rank ℝ L, Complex.finrank_real_complex]
  have h (I : NonzeroIdeal) : embedding (normalizedGenerator I) ∈ L := by
    rw [← SetLike.mem_coe, ← lattice_eq_span]
    exact ⟨normalizedGenerator I, rfl⟩
  let f (I : NonzeroIdeal) : L := ⟨embedding (normalizedGenerator I), h I⟩
  have hf : Function.Injective f := by
    intro I J h
    have he : embedding (normalizedGenerator I) = embedding (normalizedGenerator J) :=
      congrArg (fun z : L => z.val) h
    apply Subtype.ext
    have hp := congrArg principal (embedding_injective he)
    simpa only [(Eis.normalized_generator_spec _).1.1] using hp
  have hs := (ZLattice.summable_norm_rpow L (2 * r) (by rw [hL]; push_cast; linarith)).comp_injective hf
  convert hs using 1
  ext I
  change (idealNorm I : ℝ) ^ r = ‖embedding (normalizedGenerator I)‖ ^ (2 * r)
  rw [norm_of_generator I (Eis.normalized_generator_spec I).1.1, ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg _)]
  norm_num


private theorem summable_mul_product {ι κ : Type} {f : ι → ℝ} {g : κ → ℝ}
    (hf : Summable f) (hg : Summable g) (hnf : ∀ i, 0 ≤ f i) (hng : ∀ k, 0 ≤ g k) :
    Summable (fun x : ι × κ => f x.1 * g x.2) := by
  apply (summable_prod_of_nonneg (fun x : ι × κ => mul_nonneg (hnf x.1) (hng x.2))).2
  refine ⟨fun x => hg.mul_left (f x), ?_⟩
  simpa only [tsum_mul_left] using hf.mul_right (∑' y, g y)

/-- Minkowski for a family of absolutely summable vectors on a finite row set. -/
theorem finiteRows_tsum_bound {ι α : Type} [Fintype ι] {T : α → ι → ℂ}
    {W : α → ℝ} (hW : Summable W)
    (h : ∀ a, Real.sqrt (∑ i, ‖T a i‖ ^ 2) ≤ W a) :
    Real.sqrt (∑ i, ‖∑' a, T a i‖ ^ 2) ≤ ∑' a, W a := by
  let V (a : α) : PiLp 2 (fun _ : ι => ℂ) := WithLp.toLp 2 (T a)
  have hv (a : α) : ‖V a‖ ≤ W a := by
    rw [PiLp.norm_eq_of_L2]
    exact h a
  have hs := hW.of_norm_bounded hv
  have he (i : ι) : (∑' a, V a) i = ∑' a, T a i :=
    let pr := PiLp.proj (𝕜 := ℂ) 2 (fun _ : ι => ℂ) i
    (hs.hasSum.map pr.toAddMonoidHom pr.continuous).tsum_eq.symm
  have hb : (∑' a, ‖V a‖) ≤ ∑' a, W a :=
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hv hW).tsum_le_tsum hv hW
  have hn := (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hv hW)).trans hb
  simpa only [PiLp.norm_eq_of_L2, he] using hn


abbrev CubeIdeal := {b : NonzeroIdeal // IsPrimary (normalizedGenerator b)}

abbrev DualBandLabel := Integerˣ × ℕ × CubeIdeal × ℕ

open private sixUnits sixUnits_spec from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis

private theorem finite_units : Finite Integerˣ := by
  let f (i : Fin 6) : Integerˣ := ((sixUnits_spec _).mpr ⟨i, rfl⟩).unit
  apply Finite.of_surjective f
  intro u
  obtain ⟨i, hi⟩ := (sixUnits_spec _).mp u.isUnit
  exact ⟨i, Units.ext (((sixUnits_spec _).mpr ⟨i, rfl⟩).unit_spec.trans hi)⟩

private def bandLength (j : ℕ) : ℝ := (2 : ℝ)^j

def dualBandProfile (M Y : ℝ) (a : DualBandLabel) : ℝ :=
  (3 : ℝ) ^ (-(a.2.1 : ℝ) / 3) / (idealNorm a.2.2.1.val : ℝ) *
    (Real.sqrt (M + bandLength a.2.2.2) /
      (1 + (3 : ℝ) ^ a.2.1 * bandLength a.2.2.2 * (idealNorm a.2.2.1.val : ℝ) ^ 3 / Y)^6)

theorem dualBandProfile_sum (δ : ℝ) (hδ : 0 < δ) (hδ₂ : δ ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ M Y : ℝ, 1 ≤ M → 0 < Y →
      Summable (dualBandProfile M Y) ∧
        (∑' a, dualBandProfile M Y a) ≤ C * M ^ δ * Real.sqrt (M + Y) := by
  letI := finite_units
  letI := Fintype.ofFinite Integerˣ
  obtain ⟨C, hC, hs⟩ := dyadicKernelRowSum δ hδ hδ₂
  let r : ℝ := (3 : ℝ)^(-(1 : ℝ)/3)
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hr (l : ℕ) : r^l = (3 : ℝ)^(-(l : ℝ)/3) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (3 : ℝ))]
    congr 1
    ring
  let bWeight (b : CubeIdeal) : ℝ := (idealNorm b.val : ℝ)^(-1 - 3 * δ)
  have hb : Summable bWeight :=
    (summable_ideal_norm_rpow (by linarith : -1 - 3 * δ < -1)).comp_injective Subtype.val_injective
  let w (a : Integerˣ × ℕ × CubeIdeal) := r^a.2.1 * bWeight a.2.2
  have hw' : Summable (fun a : ℕ × CubeIdeal => r^a.1 * bWeight a.2) :=
    summable_mul_product (summable_geometric_of_lt_one hr₀ hr₁) hb
      (fun _ => by positivity) (fun _ => by dsimp [bWeight]; positivity)
  have hw : Summable w := by
    simpa only [w, one_mul] using
      summable_mul_product ((hasSum_fintype (fun _ : Integerˣ => (1 : ℝ))).summable) hw'
        (fun _ => zero_le_one) (fun _ => by dsimp [bWeight]; positivity)
  let C' := C * (∑' a, w a) + 1
  have hC' : 0 < C' := by
    dsimp [C']
    have hn : 0 ≤ ∑' a, w a := tsum_nonneg (fun _ => by dsimp [w, bWeight]; positivity)
    positivity
  refine ⟨C', hC', ?_⟩
  intro M Y hM hY
  let F (a : Integerˣ × ℕ × CubeIdeal) (j : ℕ) : ℝ :=
    dualBandProfile M Y (a.1, a.2.1, a.2.2, j)
  have hnon (a : Integerˣ × ℕ × CubeIdeal) (j : ℕ) : 0 ≤ F a j := by
    dsimp [F, dualBandProfile]; positivity
  have hinner (a : Integerˣ × ℕ × CubeIdeal) :
      Summable (F a) ∧ (∑' j, F a j) ≤ (C * M^δ * Real.sqrt (M + Y)) * w a := by
    let qb : ℝ := idealNorm a.2.2.val
    have hqb : 1 ≤ qb := by dsimp [qb]; exact_mod_cast Nat.succ_le_of_lt (ZCount.ideal_norm_pos a.2.2.val)
    have hq : 0 < qb := by linarith
    obtain ⟨hFin, hts⟩ := hs M Y qb ((3 : ℝ)^a.2.1) hM hY hqb (one_le_pow₀ (by norm_num))
    have hrw : F a = fun j => (r^a.2.1 / qb) *
        (Real.sqrt (M + (2 : ℝ)^j) / (1 + (3 : ℝ)^a.2.1 * (2 : ℝ)^j * qb^3 / Y)^6) := by
      funext j
      simp only [F, dualBandProfile, bandLength, qb, hr]
    rw [hrw]
    refine ⟨hFin.mul_left _, ?_⟩
    rw [tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left hts (by positivity)).trans_eq ?_
    change r ^ a.2.1 / qb * (C * M ^ δ * Real.sqrt (M + Y) / qb ^ (3 * δ)) =
      C * M ^ δ * Real.sqrt (M + Y) * (r ^ a.2.1 * qb ^ (-1 - 3 * δ))
    rw [Real.rpow_sub hq, Real.rpow_neg_one]
    ring
  let e : (Integerˣ × ℕ × CubeIdeal) × ℕ ≃ DualBandLabel :=
    { toFun := fun a => (a.1.1, a.1.2.1, a.1.2.2, a.2)
      invFun := fun a => ((a.1, a.2.1, a.2.2.1), a.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have htotal : Summable (fun a : (Integerˣ × ℕ × CubeIdeal) × ℕ => F a.1 a.2) := by
    apply (summable_prod_of_nonneg (fun a : (Integerˣ × ℕ × CubeIdeal) × ℕ => hnon a.1 a.2)).2
    exact ⟨fun a => (hinner a).1, Summable.of_nonneg_of_le
      (fun a => tsum_nonneg (hnon a)) (fun a => (hinner a).2) (hw.mul_left _)⟩
  have hcomp : (fun a : (Integerˣ × ℕ × CubeIdeal) × ℕ => F a.1 a.2) =
      dualBandProfile M Y ∘ e := rfl
  refine ⟨e.summable_iff.mp (hcomp ▸ htotal), ?_⟩
  rw [← e.tsum_eq (dualBandProfile M Y)]
  change (∑' a : (Integerˣ × ℕ × CubeIdeal) × ℕ, F a.1 a.2) ≤ _
  rw [htotal.tsum_prod]
  have hbound := (Summable.of_nonneg_of_le (fun a => tsum_nonneg (hnon a))
    (fun a => (hinner a).2) (hw.mul_left _)).tsum_le_tsum
    (fun a => (hinner a).2) (hw.mul_left _)
  refine hbound.trans ?_
  rw [tsum_mul_left]
  dsimp [C']
  have hpos : 0 ≤ M ^ δ * Real.sqrt (M + Y) := by positivity
  nlinarith

private lemma dyadicBand_unique {j k : ℕ} {q : ℝ}
    (hj : InDyadicBand (bandLength j) q) (hk : InDyadicBand (bandLength k) q) : j = k := by
  have h (a b : ℕ) (ha : InDyadicBand (bandLength a) q)
      (hb : InDyadicBand (bandLength b) q) : ¬ a < b := by
    intro hab
    have hpow : (2 : ℝ)^(a + 1) ≤ (2 : ℝ)^b := pow_le_pow_right₀ (by norm_num) hab
    rw [pow_succ, mul_comm] at hpow
    exact (not_le_of_gt ha.2) (hpow.trans hb.1)
  exact le_antisymm (Nat.le_of_not_lt (h k j hk hj)) (Nat.le_of_not_lt (h j k hj hk))

private def dualBandIndex {S : Set (Ideal Integer)} (a : DualBandLabel)
    (n : Band S (bandLength a.2.2.2)) : DualIndex S :=
  ⟨a.1, a.2.1, squarefreeOfBand n, a.2.2.1.val, a.2.2.1.property⟩

private def dualBandEquiv (S : Set (Ideal Integer)) :
    (Σ a : DualBandLabel, Band S (bandLength a.2.2.2)) ≃ DualIndex S := by
  let f (p : Σ a : DualBandLabel, Band S (bandLength a.2.2.2)) :=
    dualBandIndex p.1 p.2
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨⟨u, l, b, j⟩, n⟩ ⟨⟨u', l', b', j'⟩, n'⟩ h
    have hu : u = u' := congrArg DualIndex.unit h
    have hl : l = l' := congrArg DualIndex.ramification h
    have hb : b = b' := Subtype.ext (congrArg DualIndex.b h)
    have hn : n.val = n'.val := congrArg (fun d => d.n.val.val) h
    have hj := dyadicBand_unique n.property.2.2 (hn.symm ▸ n'.property.2.2)
    change j = j' at hj
    subst u' l' b' j'
    have hx : n = n' := Subtype.ext hn
    rw [hx]
  · intro z
    let a : DualBandLabel := (z.unit, z.ramification, ⟨z.b, z.b_primary⟩,
      Nat.log 2 (idealNorm z.n.val.val))
    let n : Band S (bandLength a.2.2.2) :=
      ⟨z.n.val.val, z.n.val.property, z.n.property, norm_dyadic_band z.n.val.val⟩
    exact ⟨⟨a, n⟩, by cases z; rfl⟩

/-- Each bin in the dual expansion is finite in its squarefree variable.
Unconditional complex summability permits regrouping by all such bins. -/
theorem tsum_dualBand {S : Set (Ideal Integer)} {f : DualIndex S → ℂ} (hf : Summable f) :
    (∑' z, f z) = ∑' a : DualBandLabel,
      ∑ᶠ n : Band S (bandLength a.2.2.2), f (dualBandIndex a n) := by
  rw [← (dualBandEquiv S).tsum_eq f]
  change (∑' p, (f ∘ dualBandEquiv S) p) = _
  rw [(hf.comp_injective (dualBandEquiv S).injective).tsum_sigma' (fun a => by
    have := ZSieveNorm.finite_band S (bandLength a.2.2.2)
    letI := Fintype.ofFinite (Band S (bandLength a.2.2.2))
    exact (hasSum_fintype _).summable)]
  congr 1
  ext a
  have := ZSieveNorm.finite_band S (bandLength a.2.2.2)
  letI := Fintype.ofFinite (Band S (bandLength a.2.2.2))
  rw [finsum_eq_sum_of_fintype, tsum_fintype]
  rfl

private def dualSummand {S : Set (Ideal Integer)} {M : ℝ}
    (Y : ℝ) (F : ℝ → ℂ) (c : DualIndex S → ℂ) (m : Band S M) (z : DualIndex S) : ℂ :=
  c z * quadraticSymbol m.val (normalizedGenerator z.n.val.val) *
    quadraticSymbol m.val (normalizedGenerator z.b) *
    F (dualNorm z / (Y * ((idealNorm m.val : ℝ) / M)^2))

/-- The full extracted expansion on a row band. The estimate needs only the
positive scale (Y) itself and bounds its contribution linearly after squaring. -/
theorem extractedExpansion (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer))
    (hS : ValidExclusions moduli S) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M Y A W : ℝ), 1 ≤ M → 0 < Y → 0 ≤ A → 0 ≤ W →
      ∀ (F : ℝ → ℂ) (c : DualIndex S → ℂ) (d : Band S M → ℂ),
        (∀ m, ‖d m‖ ≤ 1) →
        (∀ z, ‖c z‖ ≤ A * dualWeight z) →
        ContDiffOn ℝ 2 F (Set.Ioi 0) →
        (∀ i ≤ 2, ∀ x : ℝ, 0 < x → ‖eulerDerivative^[i] F x‖ ≤ W / (1 + x) ^ 6) →
        (∀ m : Band S M, d m ≠ 0 → Summable (dualSummand Y F c m)) →
        (∑ᶠ m : Band S M, ‖d m * ∑' z, dualSummand Y F c m z‖ ^ 2) ≤
          C * (2 * M) ^ ε * (M + Y) * A ^ 2 * W ^ 2 := by
  let δ := min (ε / 4) (1/2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ₂ : δ ≤ 1 / 2 := min_le_right _ _
  have hδε : 2 * δ ≤ ε / 2 := by
    have := min_le_left (ε / 4) (1/2 : ℝ)
    linarith
  obtain ⟨Cb, hCb, hb⟩ := extractedBand moduli S hS (ε / 2) (by positivity)
  obtain ⟨Cp, hCp, hp⟩ := dualBandProfile_sum δ hδ hδ₂
  refine ⟨Cb * Cp ^ 2, by positivity, ?_⟩
  intro M Y A W hM hY hA hW F c d hd hc hF hderiv hsum
  letI := ZSieveNorm.finite_band S M
  letI := Fintype.ofFinite (Band S M)
  let T (a : DualBandLabel) (m : Band S M) := d m * ∑ᶠ n : Band S (bandLength a.2.2.2),
    dualSummand Y F c m (dualBandIndex a n)
  let P := Real.sqrt (Cb * (2 * M) ^ (ε/2)) * A * W
  have hP : 0 ≤ P := by dsimp [P]; positivity
  obtain ⟨hs, hts⟩ := hp M Y hM hY
  have hband (a : DualBandLabel) :
      Real.sqrt (∑ m, ‖T a m‖ ^ 2) ≤ P * dualBandProfile M Y a := by
    have ha : 1 ≤ bandLength a.2.2.2 := one_le_pow₀ (by norm_num)
    have hq : 0 < (idealNorm a.2.2.1.val : ℝ) := by
      exact_mod_cast ZCount.ideal_norm_pos a.2.2.1.val
    have h := hb M (bandLength a.2.2.2) Y A W hM ha hY hA hW
      a.1 a.2.1 a.2.2.1.val a.2.2.1.property F c d hd hc hF hderiv
    apply (Real.sqrt_le_left (mul_nonneg hP (by dsimp [dualBandProfile]; positivity))).2
    simp only [finsum_eq_sum_of_fintype] at h
    refine h.trans_eq ?_
    dsimp [P, dualBandProfile]
    simp only [mul_pow, div_pow, Real.sq_sqrt (by positivity : 0 ≤ Cb * (2 * M) ^ (ε / 2)),
      Real.sq_sqrt (by dsimp [bandLength]; positivity : 0 ≤ M + bandLength a.2.2.2)]
    ring
  have hn := (finiteRows_tsum_bound (hs.mul_left P) hband).trans
    (show (∑' a, P * dualBandProfile M Y a) ≤ P * (Cp * M ^ δ * Real.sqrt (M + Y)) by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hts hP)
  have he (m : Band S M) : (∑' a, T a m) = d m * ∑' z, dualSummand Y F c m z := by
    by_cases hm : d m = 0
    · simp [T, hm]
    · rw [tsum_dualBand (hsum m hm)]
      exact tsum_mul_left
  simp only [he] at hn
  simp only [finsum_eq_sum_of_fintype]
  apply le_trans ((Real.sqrt_le_left (by positivity)).1 hn)
  have hD : 1 ≤ 2 * M := by linarith
  have hpower : (2 * M) ^ (ε/2) * (M ^ δ)^2 ≤ (2 * M) ^ ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ M)]
    calc
      _ ≤ (2 * M) ^ (ε/2) * (2 * M) ^ (ε/2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)).trans
          (Real.rpow_le_rpow_of_exponent_le hD (by linarith))
      _ = _ := by rw [← Real.rpow_add (by positivity)]; ring_nf
  dsimp [P]
  simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ Cb * (2 * M) ^ (ε / 2)),
    Real.sq_sqrt (by positivity : 0 ≤ M + Y)]
  calc
    _ = (Cb * Cp ^ 2 * (M + Y) * A ^ 2 * W ^ 2) *
        ((2 * M) ^ (ε / 2) * (M ^ δ) ^ 2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hpower (by positivity)).trans_eq (by ring)


private theorem norm_sum_sq {ι : Type} [Fintype ι] (f : ι → ℂ) :
    ‖∑ i, f i‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, ‖f i‖ ^ 2 := by
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ f) 2).trans (by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ))
      (fun i => ‖f i‖))

/-- Mean-square bound on one extraction group, for any finite collection of
distinct original rows in that group. -/
theorem extractionGroupBound
    (hex : extractionStatement)
    (h₀ : Integer) (θ : Coordinates → ℂ) (hθ : ThetaData h₀ θ)
    {moduli S} (D : ResidueData moduli S) (L : Integer) (hL : L ≠ 0)
    (hLS : FixedSpec.Supported S L) (hLd : level ∣ L)
    (hLn : normalizedGenerator (elementIdeal L hL) = L)
    (R : CompactRatios) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ξ : ResidueCharacter D) (f : GoodIdeal S) (u : Integerˣ)
      (v t g I : NonzeroIdeal), I.val = t.val * g.val → g.val = f.val.val * v.val ^ 2 →
      ∀ (H M : ℝ), 1 ≤ M → 0 ≤ H → M ≤ H / ((idealNorm v : ℝ)^2 * idealNorm t) →
        ∀ (V : Test R) (X : PositiveScale) (K : ℝ), 0 ≤ K →
        (∀ j : ℕ, j ≤ 40 → ∀ x : ℝ, ‖iteratedDeriv j V.val x‖ ≤ K) →
        ∀ (ι : Type) [Finite ι]
          (rows : ι → RowIndex (h₀ := h₀) (L := L) ξ f u v t g H M),
          (Function.Injective fun i => (rows i).val.k) →
          (∑ᶠ i, ‖tValue D ξ (rows i).val.k f V X‖ ^ 2) ≤
            C * (2 * M)^ε * (idealDivisorCount I : ℝ)^4 *
              ((H + H^2 * (idealNorm f.val : ℝ) / X.val) / (idealNorm v : ℝ)^2) * K^2 := by
  obtain ⟨Ce, hCe, he⟩ := hex h₀ θ hθ D L hL hLS hLd hLn
  obtain ⟨Ca, hCa, ha⟩ := extractedExpansion moduli S D.valid ε hε
  obtain ⟨Cv, hCv, hv⟩ := sharp_kernel_control R
  refine ⟨Ca * Ce^6 * Cv^2 * max 1 Ce, by positivity, ?_⟩
  intro ξ f u v t g I hI hg H M hM hH hMH V X K hK hderiv ι hι rows hrows
  let Z := (H + H^2 * (idealNorm f.val : ℝ) / X.val) / (idealNorm v : ℝ)^2
  have hX : 0 < X.val := X.property
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  obtain ⟨J, a, Y, c, scalar, hJ, hb, hd, hformula⟩ :=
    he ξ f u v t g I hI H M (by positivity) hMH
  let F := ZGammaSpec.sharp V.val
  let U (i : Fin J) (m : Band S M) := ∑' z, dualSummand (Y i / X.val) F (c i) m z
  obtain ⟨hF, hE⟩ := hv V K hK hderiv
  let E := Ca * Ce^4 * Cv^2 * max 1 Ce * (2*M)^ε * Z * K^2
  have hUn (i : Fin J) : (∑ᶠ j, ‖scalar i (rows j) * U i (bandOfRow (rows j))‖^2) ≤ E := by
    obtain ⟨e, hne, he', heq⟩ :=
      extendBandRows rows hrows (fun j => scalar i (rows j) / (Ce : ℂ)) 1 zero_le_one
        (fun j => by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hCe]
          exact (div_le_iff₀ hCe).2 (by simpa using hd i (rows j)))
    have hsum (m : Band S M) (hm : e m ≠ 0) :
        Summable (dualSummand (Y i / X.val) F (c i) m) := by
      obtain ⟨j, rfl⟩ := he' m hm
      exact (hformula (rows j) R V X).1 i
    have hA : 0 ≤ a i := (hb i).1
    have hY : 0 < Y i / X.val := div_pos (hb i).2.2.1 X.property
    have han := ha M (Y i / X.val) (Ce * a i) (Cv * K) hM hY (by positivity)
      (by positivity) F (c i) e hne (hb i).2.2.2.2 hF hE hsum
    have hcost : a i ^ 2 * (M + Y i / X.val) ≤ max 1 Ce * Z :=
      (mul_le_mul_of_nonneg_left (add_le_add_left hMH (Y i / X.val)) (sq_nonneg _)).trans (by
        simpa only [Z, mul_div_assoc] using
          extractionCost f v t g hg (H := H) (X := X.val) hH hX hA (hb i).2.1 (hb i).2.2.2.1)
    haveI := Fintype.ofFinite ι
    have hqeq (j : ι) : ‖scalar i (rows j) * U i (bandOfRow (rows j))‖^2 =
        Ce^2 * ‖(scalar i (rows j) / (Ce : ℂ)) * U i (bandOfRow (rows j))‖^2 := by
      simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hCe]
      field_simp
    simp_rw [hqeq]
    simp only [finsum_eq_sum_of_fintype, ← Finset.mul_sum]
    rw [← finsum_eq_sum_of_fintype, heq (U i)]
    refine (mul_le_mul_of_nonneg_left han (sq_nonneg Ce)).trans ?_
    calc
      _ = Ca * Ce^4 * Cv^2 * (2*M)^ε * K^2 * (a i ^ 2 * (M + Y i / X.val)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hcost (by positivity)).trans_eq (by dsimp [E]; ring)
  let T (i : Fin J) (j : ι) := scalar i (rows j) * U i (bandOfRow (rows j))
  have hrow (j : ι) : tValue D ξ (rows j).val.k f V X = ∑ i, T i j :=
    (hformula (rows j) R V X).2
  letI := Fintype.ofFinite ι
  simp only [finsum_eq_sum_of_fintype, hrow]
  calc
    _ ≤ ∑ j : ι, (J : ℝ) * ∑ i : Fin J, ‖T i j‖ ^ 2 :=
      Finset.sum_le_sum (fun j _ => by simpa using norm_sum_sq (fun i => T i j))
    _ = (J : ℝ) * ∑ i : Fin J, ∑ j : ι, ‖T i j‖^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (J : ℝ) * ∑ _i : Fin J, E := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum
        (fun i _ => by simpa only [T, finsum_eq_sum_of_fintype] using hUn i)) (by positivity)
    _ = (J : ℝ)^2 * E := by simp [pow_two, mul_assoc]
    _ ≤ (Ce * (idealDivisorCount I : ℝ)^2)^2 * E := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hJ 2) (by dsimp [E]; positivity)
    _ = _ := by dsimp [E, Z]; ring


private theorem finite_supportedSquarefree {moduli S} (hS : ValidExclusions moduli S)
    (g : NonzeroIdeal) : Finite (supportedSquarefree S g) := by
  let G := idealMul (g, exclusionProduct hS)
  letI : Finite {p : NonzeroIdeal × NonzeroIdeal // idealMul p = G} :=
    Finite.of_equiv _ (exponentsEquiv G).symm
  have hd (t : supportedSquarefree S g) : ∃ I : NonzeroIdeal, idealMul (t.val, I) = G := by
    obtain ⟨I, hI⟩ := supportedSquarefree_dvd hS t
    have hI₀ : I ≠ ⊥ := fun hz => G.property (by rw [hI, hz, Ideal.mul_bot])
    exact ⟨⟨I, hI₀⟩, Subtype.ext hI.symm⟩
  exact Finite.of_injective (fun t : supportedSquarefree S g =>
    (⟨(t.val, Classical.choose (hd t)), Classical.choose_spec (hd t)⟩ :
      {p : NonzeroIdeal × NonzeroIdeal // idealMul p = G}))
    (fun _ _ h => Subtype.ext (congrArg (fun x => x.val.1) h))

private theorem sum_dyadic_powers {κ : ℝ} (hκ : 0 < κ) {H : ℝ} (hH : 0 ≤ H)
    (n : ℕ) (hn : bandLength n ≤ 2 * H) :
    (∑ j : Fin n, (2 * bandLength j.val) ^ κ) ≤
      ((4 : ℝ)^κ / ((2 : ℝ)^κ - 1)) * H ^ κ := by
  let r := (2 : ℝ)^κ
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hκ
  have hn₁ : (∑ j ∈ Finset.range n, r^j) ≤ r^n / (r - 1) := by
    have he := geom_sum_mul_add (r - 1) n
    simp only [sub_add_cancel] at he
    exact (le_div_iff₀ (sub_pos.mpr hr)).2 (by linarith)
  have hpow (j : ℕ) : (2 * bandLength j)^κ = r * r^j := by
    dsimp only [r, bandLength]
    rw [Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_natCast ((2 : ℝ)^κ) j,
      ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
      mul_comm (j : ℝ)]
  rw [Fin.sum_univ_eq_sum_range (fun j => (2 * bandLength j)^κ) n]
  simp_rw [hpow]
  rw [← Finset.mul_sum]
  calc
    _ ≤ r * (r^n / (r - 1)) := mul_le_mul_of_nonneg_left hn₁ (by dsimp [r]; positivity)
    _ ≤ r * ((2 * H)^κ / (r - 1)) := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [r]; positivity)
      apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hr.le)
      have he : r^n = (bandLength n)^κ := by
        dsimp only [r, bandLength]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
          ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), mul_comm κ]
      rw [he]
      exact Real.rpow_le_rpow (by dsimp [bandLength]; positivity) hn hκ.le
    _ = _ := by
      dsimp only [r]
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hH,
        show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (by norm_num)]
      ring

/-- L.1 after supplying the theta construction and the fixed masks required to
instantiate the frozen extraction theorem. -/
theorem completedSquare_of_theta_and_masks
    (hsplit : splitStatement) (hex : extractionStatement)
    (htheta : ∃ h₀ θ, ThetaData h₀ θ)
    (hfactor : ZMaskSpec.factorizationStatement) (hmask : ZMaskSpec.maskStatement) :
    CompletedSquareSpec.completedSquareStatement := by
  classical
  intro moduli S D ξ R ε hε
  let κ := ε / 6
  have hκ : 0 < κ := by dsimp [κ]; positivity
  obtain ⟨h₀, θ, hθ⟩ := htheta
  obtain ⟨L, hL, hLS, hLd, hLn, hr⟩ := rows_of_masks hfactor hmask D h₀ hθ.1
  obtain ⟨Cg, hCg, hg⟩ := extractionGroupBound hex h₀ θ hθ D L hL hLS hLd hLn R κ hκ
  obtain ⟨Ci, hCi, hi⟩ := ZCount.divisor_power_bound 4 κ (by norm_num) hκ
  obtain ⟨Ct, hCt, ht⟩ := ZCount.divisor_power_bound 1 κ (by norm_num) hκ
  letI := finite_units
  letI := Fintype.ofFinite Integerˣ
  let S₀ := (∑' v : NonzeroIdeal, ((idealNorm v : ℝ)^2)⁻¹)
  have hS₀ : 0 ≤ S₀ := tsum_nonneg (fun _ => by positivity)
  let Q := (idealNorm (exclusionProduct D.valid) : ℝ) ^ κ
  let B := (4 : ℝ)^κ / ((2 : ℝ)^κ - 1)
  have hB : 0 < B := div_pos (by positivity) (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hκ))
  let C := Cg * Ci * Ct * Q * B * (Fintype.card Integerˣ : ℝ) * S₀ + 1
  have hC : 0 < C := by dsimp [C, Q]; positivity
  refine ⟨C, hC, ?_⟩
  intro f H hH X V K hK hderiv
  let D₀ := 2 + X.val + X.val⁻¹ + H + (idealNorm f.val : ℝ)
  let T₀ := H + H^2 * (idealNorm f.val : ℝ) / X.val
  have hX : 0 < X.val := X.property
  have hH₀ : 0 ≤ H := by linarith
  have hfn : 0 ≤ (idealNorm f.val : ℝ) := by positivity
  have hXn : 0 ≤ X.val⁻¹ := inv_nonneg.mpr hX.le
  have hD₁ : 1 ≤ D₀ := by dsimp [D₀]; linarith
  have hHD : H ≤ D₀ := by dsimp [D₀]; linarith
  have hfD : (idealNorm f.val : ℝ) ≤ D₀ := by dsimp [D₀]; linarith [inv_nonneg.mpr hX.le]
  have hDpos : 0 < D₀ := by linarith
  have hT₀ : 0 ≤ T₀ := by dsimp [T₀]; positivity
  obtain ⟨row, hrow⟩ := hr ξ f
  let A (k : CompletedSquareSpec.Rows H) := row k.val
  have hk (k : CompletedSquareSpec.Rows H) : (A k).k = k.val := (hrow k.val).1
  have hξ (k : CompletedSquareSpec.Rows H) : (A k).ξ = ξ := (hrow k.val).2.2
  have hf (k : CompletedSquareSpec.Rows H) : (A k).f = f := (hrow k.val).2.1
  have hnorm (k : CompletedSquareSpec.Rows H) : normSquared (embedding (A k).k.val) ≤ H := by
    rw [hk]; exact k.property
  have hx (k : CompletedSquareSpec.Rows H) := hsplit D (A k).k (A k).f (A k).hw H (hnorm k)
  let s (k : CompletedSquareSpec.Rows H) := Classical.choose (hx k)
  have hscale (k : CompletedSquareSpec.Rows H) := (Classical.choose_spec (hx k)).1
  let G (v : NonzeroIdeal) := idealMul (f.val, idealMul (v, v))
  have hG (v : NonzeroIdeal) : (G v).val = f.val.val * v.val^2 := by
    simp [G, idealMul, pow_two]
  have hgEq (k : CompletedSquareSpec.Rows H) : (s k).g = G (s k).v :=
    Subtype.ext (by
      rw [(s k).g_eq, hG]
      exact congrArg (fun F : GoodIdeal S => F.val.val * (s k).v.val ^ 2) (hf k))
  have hvH (k : CompletedSquareSpec.Rows H) : (idealNorm (s k).v : ℝ) ≤ H := by
    let u := s k
    have hv : (1 : ℝ) ≤ idealNorm u.v := by exact_mod_cast Nat.succ_le_of_lt (ZCount.ideal_norm_pos u.v)
    have ht : (1 : ℝ) ≤ idealNorm u.t := by exact_mod_cast Nat.succ_le_of_lt (ZCount.ideal_norm_pos u.t)
    have hm : (1 : ℝ) ≤ idealNorm u.m.val.val := by exact_mod_cast Nat.succ_le_of_lt (ZCount.ideal_norm_pos u.m.val.val)
    have hrw := hnorm k
    rw [split_norm u] at hrw
    exact (le_self_pow₀ hv (by decide : 2 ≠ 0)).trans
      ((le_mul_of_one_le_right (by positivity) ht).trans
      ((le_mul_of_one_le_right (by positivity) hm).trans hrw))
  let n := Nat.log 2 ⌊H⌋₊ + 1
  have hn : bandLength n ≤ 2 * H := by
    have hfloor : ⌊H⌋₊ ≠ 0 :=
      Nat.ne_of_gt (Nat.le_floor (n := 1) (by simpa using hH))
    dsimp only [bandLength, n]
    rw [pow_succ, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (show (2 : ℝ) ^ Nat.log 2 ⌊H⌋₊ ≤ (⌊H⌋₊ : ℝ) by
      exact_mod_cast Nat.pow_log_le_self 2 hfloor).trans (Nat.floor_le hH₀)
  have hb (k : CompletedSquareSpec.Rows H) := norm_dyadic_band (s k).m.val.val
  have hj (k : CompletedSquareSpec.Rows H) : Nat.log 2 (idealNorm (s k).m.val.val) < n := by
    apply Nat.lt_succ_of_le
    apply Nat.le_log_of_pow_le (by decide)
    apply Nat.le_floor
    push_cast
    have hdiv : H / ((idealNorm (s k).v : ℝ)^2 * idealNorm (s k).t) ≤ H := by
      apply div_le_self hH₀
      exact one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by exact_mod_cast Nat.succ_le_of_lt (ZCount.ideal_norm_pos (s k).v)))
        (by exact_mod_cast Nat.succ_le_of_lt (ZCount.ideal_norm_pos (s k).t))
    exact (hb k).1.trans ((hscale k).trans hdiv)
  let ι := CompletedSquareSpec.Rows H
  letI : Finite ι := finiteRows H
  letI : Fintype ι := Fintype.ofFinite ι
  letI : Finite (idealsUpTo H) := (ZCount.ideals_up_to_finite H).to_subtype
  letI : Fintype (idealsUpTo H) := Fintype.ofFinite _
  letI (v : idealsUpTo H) : Finite (supportedSquarefree S (G v.val)) :=
    finite_supportedSquarefree D.valid _
  letI (v : idealsUpTo H) : Fintype (supportedSquarefree S (G v.val)) := Fintype.ofFinite _
  let J := Σ v : idealsUpTo H, Integerˣ × supportedSquarefree S (G v.val) × Fin n
  let label (k : ι) : J :=
    ⟨⟨(s k).v, hvH k⟩, (s k).u,
      ⟨(s k).t, (s k).t_squarefree, hgEq k ▸ (s k).t_supported⟩, ⟨_, hj k⟩⟩
  let M (j : J) := bandLength j.2.2.2.val
  let qv (j : J) : ℝ := idealNorm j.1.val
  let W (j : J) : ℝ := (2 * M j)^κ * (qv j ^ 2)⁻¹
  let term (k : ι) := ‖tValue D ξ k.val f V X‖^2
  have hlocal (j : J) :
      (∑ k ∈ Finset.univ.filter (fun k : ι => label k = j), term k) ≤
        Cg * Ci * D₀ ^ (2 * κ) * T₀ * K^2 * W j := by
    let v := j.1.val
    let t := j.2.2.1.val
    let g := G v
    let I := idealMul (t, g)
    let fiber := {k : ι // label k = j}
    by_cases h : Nonempty fiber
    · obtain ⟨k₀⟩ := h
      have he (k : fiber) : (s k.val).v = v ∧ (s k.val).t = t ∧
          (s k.val).u = j.2.1 ∧ Nat.log 2 (idealNorm (s k.val).m.val.val) = j.2.2.2.val :=
        ⟨congrArg (fun j => j.1.val) k.property, congrArg (fun j => j.2.2.1.val) k.property,
          congrArg (fun j => j.2.1) k.property, congrArg (fun j => j.2.2.2.val) k.property⟩
      have hsG (k : fiber) : (s k.val).g = g := (hgEq k.val).trans (congrArg G (he k).1)
      have hb' (k : fiber) : InDyadicBand (M j) (idealNorm (s k.val).m.val.val) := by
        have h := hb k.val
        change InDyadicBand (bandLength (Nat.log 2 (idealNorm (s k.val).m.val.val))) _ at h
        rw [(he k).2.2.2] at h
        exact h
      let AR (k : fiber) : RowIndex (h₀ := h₀) (L := L) ξ f j.2.1 v t g H (M j) :=
        ⟨A k.val, hξ k.val, hf k.val, hnorm k.val,
          s k.val, (he k).2.2.1, (he k).1, (he k).2.1, hsG k, hb' k⟩
      have hM₁ : 1 ≤ M j := one_le_pow₀ (by norm_num)
      have hM₂ : M j ≤ H / ((idealNorm v : ℝ)^2 * idealNorm t) := by
        have hc := hscale k₀.val
        rw [(he k₀).1, (he k₀).2.1] at hc
        exact (hb' k₀).1.trans hc
      have hinj : Function.Injective fun k => (AR k).val.k := by
        intro a b h
        apply Subtype.ext
        apply Subtype.ext
        exact (hk a.val).symm.trans (h.trans (hk b.val))
      have hN : (idealNorm I : ℝ) ≤ H * idealNorm f.val := by
        have heq : I.val = (s k₀.val).t.val * (s k₀.val).g.val := by
          rw [(he k₀).2.1, hsG k₀]; rfl
        simpa only [hf] using group_norm_bound (s k₀.val) I heq (hnorm k₀.val)
      have hτ : (idealDivisorCount I : ℝ)^4 ≤ Ci * D₀^(2*κ) := by
        have hc : (idealNorm I : ℝ) ≤ D₀^2 := hN.trans ((mul_le_mul hHD hfD (by positivity) (by positivity)).trans_eq (by ring))
        have hτ' : (idealDivisorCount I : ℝ) ^ (4 : ℕ) ≤ Ci * (idealNorm I : ℝ)^κ := by
          rw [← Real.rpow_natCast]
          exact hi I
        refine hτ'.trans ((mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hc hκ.le) hCi.le).trans_eq ?_)
        rw [← Real.rpow_natCast D₀ 2, ← Real.rpow_mul hDpos.le]
        norm_num
      letI := Fintype.ofFinite fiber
      rw [Finset.sum_subtype (p := fun k : ι => label k = j) _ (by intro k; simp) term]
      have hc := hg ξ f j.2.1 v t g I rfl (hG v) H (M j) hM₁ hH₀ hM₂ V X K hK hderiv fiber AR hinj
      simp only [finsum_eq_sum_of_fintype, AR, hk] at hc
      refine hc.trans ?_
      dsimp only [W, qv]
      calc
        _ ≤ Cg * (2 * M j)^κ * (Ci * D₀^(2*κ)) * (T₀ / (idealNorm v : ℝ)^2) * K^2 := by gcongr
        _ = _ := by dsimp only [v]; ring
    · rw [Finset.sum_eq_zero (fun k hk => (h ⟨⟨k, (Finset.mem_filter.mp hk).2⟩⟩).elim)]
      dsimp only [W, M, bandLength]
      positivity
  rw [CompletedSquareSpec.mass, finsum_eq_sum_of_fintype]
  change (∑ k : ι, term k) ≤ C * D₀^ε * T₀ * K^2
  rw [← Finset.sum_fiberwise Finset.univ label term]
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset J)) => hlocal j)
  refine hsum.trans ?_
  rw [← Finset.mul_sum]
  have hWs : (∑ j : J, W j) ≤
      (Fintype.card Integerˣ : ℝ) * Ct * Q * D₀ ^ (3*κ) * (B * H^κ) * S₀ := by
    -- For each fixed v use the product of the unit, t and dyadic index sets.
    unfold J W M qv
    simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
    have hDy := sum_dyadic_powers hκ hH₀ n hn
    have hτ (v : idealsUpTo H) :
        (Fintype.card (supportedSquarefree S (G v.val)) : ℝ) ≤ Ct * Q * D₀ ^ (3*κ) := by
      have hgq : (idealNorm (G v.val) : ℝ) ≤ D₀^3 := by
        simp only [G, idealNorm_mul, Nat.cast_mul]
        have hqv : (idealNorm v.val : ℝ) ≤ D₀ := v.property.trans hHD
        exact (mul_le_mul hfD (mul_le_mul hqv hqv (by positivity) (by positivity))
          (by positivity) (by positivity)).trans_eq (by ring)
      have hs := supportedSquarefree_card D.valid (G v.val)
      rw [Nat.card_eq_fintype_card] at hs
      calc
        _ ≤ (idealDivisorCount (idealMul (G v.val, exclusionProduct D.valid)) : ℝ) := by exact_mod_cast hs
        _ ≤ Ct * (idealNorm (idealMul (G v.val, exclusionProduct D.valid)) : ℝ)^κ := by
          simpa only [Real.rpow_one] using ht _
        _ ≤ Ct * ((D₀^3) * (idealNorm (exclusionProduct D.valid) : ℝ))^κ := by
          rw [idealNorm_mul, Nat.cast_mul]
          gcongr
        _ = _ := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul hDpos.le]
          norm_num
          dsimp [Q]
          ring
    have hqv (v : idealsUpTo H) : (0 : ℝ) ≤ ((idealNorm v.val : ℝ)^2)⁻¹ := by positivity
    simp_rw [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    calc
      _ ≤ ∑ v : idealsUpTo H, (Fintype.card Integerˣ : ℝ) *
          (Ct * Q * D₀^(3*κ) * ((B * H^κ) * ((idealNorm v.val : ℝ)^2)⁻¹)) := by
        apply Finset.sum_le_sum
        intro v _
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (mul_le_mul (hτ v)
          (mul_le_mul_of_nonneg_right hDy (hqv v))
          (mul_nonneg (Finset.sum_nonneg (fun _ _ => by dsimp [bandLength]; positivity)) (hqv v))
          (by dsimp [Q]; positivity))
          (show 0 ≤ (Fintype.card Integerˣ : ℝ) by positivity)
      _ = ((Fintype.card Integerˣ : ℝ) * Ct * Q * D₀^(3*κ) * (B * H^κ)) *
          ∑ v : idealsUpTo H, ((idealNorm v.val : ℝ)^2)⁻¹ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun v _ => by ring)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hs := summable_inverse_ideal_norm_sq.sum_le_tsum (ZCount.ideals_up_to_finite H).toFinset
          (fun _ _ => by positivity)
        rwa [Finset.sum_subtype _ (fun _ => Set.Finite.mem_toFinset _)] at hs
  refine (mul_le_mul_of_nonneg_left hWs (by positivity)).trans ?_
  have hp : H^κ ≤ D₀^κ := Real.rpow_le_rpow hH₀ hHD hκ.le
  have hcombined : D₀^(2*κ) * D₀^(3*κ) * D₀^κ = D₀^ε := by
    rw [← Real.rpow_add hDpos, ← Real.rpow_add hDpos]
    dsimp [κ]
    ring_nf
  calc
    _ ≤ Cg * Ci * D₀^(2*κ) * T₀ * K^2 *
        ((Fintype.card Integerˣ : ℝ) * Ct * Q * D₀^(3*κ) * (B * D₀^κ) * S₀) := by gcongr
    _ = (C - 1) * (D₀^(2*κ) * D₀^(3*κ) * D₀^κ) * T₀ * K^2 := by dsimp only [C]; ring
    _ ≤ _ := by rw [hcombined]; gcongr; linarith


/-- The completed mean square from the row split and dual extraction estimates. -/
theorem completedSquare_conditional
    (hsplit : ZExtractSpec.splitStatement) (hex : ZExtractSpec.extractionStatement) :
    CompletedSquareSpec.completedSquareStatement := by
  obtain ⟨π, H, hgeom, hinv, ⟨frame⟩, _⟩ := exists_quotient_with_lower_entry
  exact completedSquare_of_theta_and_masks hsplit hex
    (thetaData_of_construction Theta.construction ZRecursion.coefficient_support π H hgeom hinv frame)
    ZMask.factorization ZMask.mask

end
end LocalUniformity.Eisenstein.CompletedSquare

theorem _root_.«LocalUniformity».«Eisenstein».«CompletedSquare».«completedSquare» : _root_.«LocalUniformity».«Eisenstein».«CompletedSquareSpec».«completedSquareStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«CompletedSquare».«completedSquare_conditional» (@_root_.«LocalUniformity».«Eisenstein».«ZExtract».«split») (@_root_.«LocalUniformity».«Eisenstein».«ZExtract».«extraction»)
