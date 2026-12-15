import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.KernelException
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.KernelTransform
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticAbsolute
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimeCounts
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open scoped ContDiff FourierTransform
open MeasureTheory Set
open OrdinaryV89.KernelTransformSpec OrdinaryV89.KernelExceptionSpec

namespace OrdinaryV89.KernelException

noncomputable section

private def amplitude (Φ h : ℝ → ℂ) (P w t : ℝ) : ℂ :=
  transform Φ P t * h (w + t)

private abbrev band (w : ℝ) : Set ℝ := Icc (-3 - w) (3 - w)

private theorem mem_band {w t : ℝ} : t ∈ band w ↔ w + t ∈ Icc (-3 : ℝ) 3 := by
  simp only [band, mem_Icc]
  constructor <;> rintro ⟨hl, hr⟩ <;> exact ⟨by linarith, by linarith⟩

private theorem amplitude_support {Φ h : ℝ → ℂ} (hh : FrequencyCutoff h) (P w : ℝ) :
    tsupport (amplitude Φ h P w) ⊆ band w := by
  refine closure_minimal (fun t ht => mem_band.mpr (hh.2 (subset_tsupport h ?_))) isClosed_Icc
  intro hz
  exact ht (by simp [amplitude, hz])

private theorem iteratedDeriv_support (f : ℝ → ℂ) (k : ℕ) :
    tsupport (iteratedDeriv k f) ⊆ tsupport f := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih

private theorem integral_norm_bound {f : ℝ → ℂ} {w C : ℝ} (hf : Continuous f)
    (hs : tsupport f ⊆ band w) (hC : ∀ t ∈ band w, ‖f t‖ ≤ C) :
    (∫ t, ‖f t‖) ≤ 6 * C := by
  have hi : Integrable f := hf.integrable_of_hasCompactSupport (isCompact_Icc.of_isClosed_subset isClosed_closure hs)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := band w) (f := fun t => ‖f t‖)
    (fun t ht => norm_eq_zero.mpr (by
      by_contra hn
      exact ht (hs (subset_tsupport _ hn))))]
  calc
    _ ≤ ∫ _t in band w, C := setIntegral_mono_on hi.norm.integrableOn (integrable_const _)
      measurableSet_Icc hC
    _ = 6 * C := by
      rw [setIntegral_const, band, Real.volume_real_Icc_of_le (by linarith)]
      simp only [smul_eq_mul]
      ring

private theorem amplitude_bounds {Φ h : ℝ → ℂ} (hΦ : KernelCutoff Φ) (hh : FrequencyCutoff h)
    (N k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ℝ, Real.exp 4 ≤ P → ∀ w t : ℝ, t ∈ band w →
      ‖iteratedDeriv k (amplitude Φ h P w) t‖ ≤ C / (1 + |w|) ^ N := by
  obtain ⟨hsm, hb⟩ := KernelTransform.transformBounds Φ hΦ
  choose B hB bB using fun j => hb j N
  have hhBound (j : ℕ) :
      ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ Icc (-3 : ℝ) 3, ‖iteratedDeriv j h x‖ ≤ D := by
    obtain ⟨d, hd⟩ := (isCompact_Icc (a := (-3 : ℝ)) (b := 3)).bddAbove_image
      (hh.1.continuous_iteratedDeriv j (by simp)).norm.continuousOn
    exact ⟨max d 0, le_max_right .., fun x hx =>
      (hd (mem_image_of_mem _ hx)).trans (le_max_left ..)⟩
  choose D hD bD using hhBound
  refine ⟨∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (4 ^ N * B j) * D (k-j),
    Finset.sum_nonneg (fun j _ => by have := hD (k-j); have := hB j; positivity), ?_⟩
  intro P hP w t ht
  have ht' := mem_band.mp ht
  have hbase : 1 + |w| ≤ 4 * (1 + |t|) := by
    have hab : |w + t| ≤ 3 := abs_le.mpr ht'
    have htri := abs_sub_le (w + t) 0 t
    rw [add_sub_cancel_right, sub_zero, zero_sub, abs_neg] at htri
    linarith [abs_nonneg t]
  have hb' (j : ℕ) : ‖iteratedDeriv j (transform Φ P) t‖ ≤
      (4 ^ N * B j) / (1 + |w|) ^ N := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ (4 * (1 + |t|)) ^ N * ‖iteratedDeriv j (transform Φ P) t‖ := by
        rw [mul_comm]
        gcongr
      _ ≤ _ := by
        rw [mul_pow, mul_assoc]
        gcongr
        exact bB j P hP t
  have hhsm : ContDiff ℝ ∞ (fun t : ℝ => h (w + t)) :=
    hh.1.comp (by fun_prop)
  unfold amplitude
  change ‖iteratedDeriv k (transform Φ P * (fun t : ℝ => h (w + t))) t‖ ≤ _
  rw [iteratedDeriv_mul ((hsm P hP).contDiffAt.of_le (by simp))
    (hhsm.contDiffAt.of_le (by simp)), Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hshift : iteratedDeriv (k-j) (fun t : ℝ => h (w + t)) t =
      iteratedDeriv (k-j) h (w + t) := by
    simp_rw [add_comm w]
    exact congrFun (iteratedDeriv_comp_add_const (f := h) (n := k-j) (s := w)) t
  rw [hshift, norm_mul, norm_mul, Complex.norm_natCast]
  calc
    _ ≤ (k.choose j : ℝ) * ((4 ^ N * B j) / (1 + |w|) ^ N) * D (k-j) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hb' j) (by positivity))
        (bD _ _ ht') (norm_nonneg _) (by have := hB j; positivity)
    _ = _ := by ring

theorem oscillatoryIntegralBound : oscillatoryIntegralBoundStatement := by
  intro Φ h hΦ hh J hJ
  obtain ⟨N, hN⟩ := exists_nat_ge J
  obtain ⟨C₀, hC₀, hc₀⟩ := amplitude_bounds hΦ hh N 0
  obtain ⟨C₂, hC₂, hc₂⟩ := amplitude_bounds hΦ hh N 2
  obtain ⟨hsm, _⟩ := KernelTransform.transformBounds Φ hΦ
  let K : ℝ := 2 * (1 + (2 * Real.pi) ^ 2) * (6 * C₀ + (4 * Real.pi ^ 2)⁻¹ * (6 * C₂))
  refine ⟨K + 1, by dsimp [K]; positivity, ?_⟩
  intro P hP w u
  let f := amplitude Φ h P w
  have hf : ContDiff ℝ ∞ f := (hsm P hP).mul (hh.1.comp (by fun_prop))
  have hs := amplitude_support (Φ := Φ) hh P w
  have hds (j : ℕ) : tsupport (iteratedDeriv j f) ⊆ band w :=
    (iteratedDeriv_support f j).trans hs
  have hi (j : ℕ) : Integrable (iteratedDeriv j f) :=
    (hf.continuous_iteratedDeriv j (by simp)).integrable_of_hasCompactSupport
      (isCompact_Icc.of_isClosed_subset isClosed_closure (hds j))
  have hInt₀ : (∫ t, ‖f t‖) ≤ 6 * (C₀ / (1 + |w|) ^ N) :=
    integral_norm_bound hf.continuous hs (by simpa [f] using hc₀ P hP w)
  have hInt₂ : (∫ t, ‖iteratedDeriv 2 f t‖) ≤ 6 * (C₂ / (1 + |w|) ^ N) :=
    integral_norm_bound (hf.continuous_iteratedDeriv _ (by simp)) (hds 2) (hc₂ P hP w)
  let v := -u / (2 * Real.pi)
  have hFourier := Real.one_add_sq_mul_norm_fourier_le (f := f)
    (hf.of_le (by simp)) (fun j _ => hi j) v
  have heq : 𝓕 f v = ∫ t : ℝ, f t * Complex.exp (↑(t * u) * Complex.I) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with t
    rw [mul_comm (f t), smul_eq_mul]
    congr 3
    dsimp [v]
    field_simp [Real.pi_ne_zero]
  change ‖_‖ ≤ _
  rw [← show 𝓕 f v = ∫ t : ℝ, transform Φ P t * h (w + t) *
        Complex.exp (↑(t * u) * Complex.I) from heq]
  have huv : u = -(2 * Real.pi) * v := by dsimp [v]; field_simp [Real.pi_ne_zero]
  have hsq : (1 + |u|) ^ 2 ≤ 2 * (1 + (2 * Real.pi) ^ 2) * (1 + v ^ 2) := by
    have h1 : (1 + |u|) ^ 2 ≤ 2 * (1 + u ^ 2) := by
      nlinarith [sq_nonneg (|u| - 1), sq_abs u]
    have h2 : 1 + u ^ 2 ≤ (1 + (2 * Real.pi) ^ 2) * (1 + v ^ 2) := by
      conv_lhs => rw [huv]
      nlinarith [sq_nonneg v, sq_nonneg (2 * Real.pi)]
    linarith
  have hscale : (1 + |w|) ^ J ≤ (1 + |w|) ^ N := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg w]) hN
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (2 * (1 + (2 * Real.pi) ^ 2)) *
        ((1 + |w|) ^ N * ((1 + v ^ 2) * ‖𝓕 f v‖)) := by
      calc
        _ ≤ ‖𝓕 f v‖ * ((1 + |w|) ^ N * (2 * (1 + (2 * Real.pi) ^ 2) * (1 + v ^ 2))) := by gcongr
        _ = _ := by ring
    _ ≤ K := by
      have hbound := hFourier.trans (add_le_add hInt₀
        (mul_le_mul_of_nonneg_left hInt₂ (by positivity)))
      calc
        _ ≤ (2 * (1 + (2 * Real.pi) ^ 2)) *
            ((1 + |w|) ^ N * (6 * (C₀ / (1 + |w|) ^ N) +
              (4 * Real.pi ^ 2)⁻¹ * (6 * (C₂ / (1 + |w|) ^ N)))) := by gcongr
        _ = _ := by
          dsimp [K]
          have hd : (1 + |w|) ^ N ≠ 0 := by positivity
          field_simp
    _ ≤ _ := by linarith

private abbrev PositiveIndex := {n : ℕ // 2 ≤ n}

private def mangoldtWeight (n : PositiveIndex) : ℝ :=
  ArithmeticFunction.vonMangoldt n.1 / (n.1 : ℝ)

private theorem mangoldtWeight_nonneg (n : PositiveIndex) : 0 ≤ mangoldtWeight n :=
  div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)

private theorem logBlockWeight :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset PositiveIndex) (x : ℝ),
      (∀ n ∈ s, x ≤ Real.log (n.1 : ℝ) ∧ Real.log (n.1 : ℝ) ≤ x + 1) →
      ∑ n ∈ s, mangoldtWeight n ≤ C := by
  obtain ⟨C, hC, hψ⟩ := PrimeCounts.psiBound
  have hψ' (z : ℝ) : 0 < z → Chebyshev.psi z ≤ C * z := by
    intro hz
    by_cases h : 2 ≤ z
    · exact hψ z h
    · rw [Chebyshev.psi_eq_zero_of_lt_two (lt_of_not_ge h)]
      positivity
  refine ⟨C * Real.exp 1, by positivity, fun s x hx => ?_⟩
  have hsub : s.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ Finset.Ioc 0 ⌊Real.exp (x+1)⌋₊ := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hn
    have hjpos : 0 < j.val := by have := j.property; omega
    refine Finset.mem_Ioc.mpr ⟨hjpos, ?_⟩
    exact (Nat.le_floor_iff (Real.exp_pos _).le).mpr
      ((Real.log_le_iff_le_exp (by exact_mod_cast hjpos)).mp (hx j hj).2)
  calc
    _ ≤ ∑ n ∈ s, Real.exp (-x) * ArithmeticFunction.vonMangoldt n.1 := by
      apply Finset.sum_le_sum
      intro n hn
      have hnpos : 0 < (n.val : ℝ) := by have := n.property; exact_mod_cast (show 0 < n.val by omega)
      have hexp := (Real.le_log_iff_exp_le hnpos).mp (hx n hn).1
      rw [mangoldtWeight, div_eq_mul_inv, Real.exp_neg, mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (Real.exp_pos _) hexp)
        ArithmeticFunction.vonMangoldt_nonneg
    _ = Real.exp (-x) * ∑ n ∈ s.map ⟨Subtype.val, Subtype.val_injective⟩,
        ArithmeticFunction.vonMangoldt n := by rw [Finset.mul_sum, Finset.sum_map]; rfl
    _ ≤ Real.exp (-x) * Chebyshev.psi (Real.exp (x+1)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ Real.exp (-x) * (C * Real.exp (x+1)) :=
      mul_le_mul_of_nonneg_left (hψ' _ (Real.exp_pos _)) (Real.exp_pos _).le
    _ = _ := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

private theorem summable_logWeight :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ,
      let b := fun n : PositiveIndex => mangoldtWeight n / (1 + |Real.log (n.1 : ℝ) - y|) ^ 2
      Summable b ∧ (∑' n, b n) ≤ C := by
  obtain ⟨D, hD, hd⟩ := logBlockWeight
  let g (k : ℤ) := (4 * D) * (1 / (1 + |(k : ℝ)|) ^ (2 : ℕ))
  have hg : Summable g := by
    have hnat : Summable (fun n : ℕ => 1 / (1 + (n : ℝ)) ^ (2 : ℕ)) := by
      apply ((Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)).congr
      intro n
      rw [Real.rpow_two, abs_of_nonneg (by positivity), add_comm]
    apply Summable.mul_left
    rw [summable_int_iff_summable_nat_and_neg]
    have hcast (n : ℕ) : |(n : ℝ)| = n := abs_of_nonneg (by positivity)
    constructor <;> simpa only [Int.cast_neg, Int.cast_natCast, abs_neg, hcast] using hnat
  have hg₀ (k : ℤ) : 0 ≤ g k := by dsimp [g]; positivity
  refine ⟨1 + ∑' k, g k, lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (tsum_nonneg hg₀)), ?_⟩
  intro y b
  let index (n : PositiveIndex) : ℤ := ⌊Real.log (n.1 : ℝ) - y⌋
  have hb (n : PositiveIndex) : 0 ≤ b n := div_nonneg (mangoldtWeight_nonneg n) (by positivity)
  have hsum (s : Finset PositiveIndex) : ∑ n ∈ s, b n ≤ ∑' k, g k := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := s.image index)
      (fun n hn => Finset.mem_image_of_mem index hn) b]
    refine (Finset.sum_le_sum fun k _ => ?_).trans (hg.sum_le_tsum _ (fun k _ => hg₀ k))
    let r := s.filter (fun n => index n = k)
    have hfiber (n : PositiveIndex) (hn : n ∈ r) :
        (k : ℝ) ≤ Real.log (n.1 : ℝ) - y ∧ Real.log (n.1 : ℝ) - y < (k : ℝ) + 1 := by
      have hk : index n = k := (Finset.mem_filter.mp hn).2
      exact ⟨hk ▸ Int.floor_le _, hk ▸ Int.lt_floor_add_one _⟩
    have hblock := hd r (y + k) (fun n hn => by
      obtain ⟨hlo, hhi⟩ := hfiber n hn
      exact ⟨by linarith, by linarith⟩)
    calc
      ∑ n ∈ r, b n ≤ ∑ n ∈ r, (4 / (1 + |(k : ℝ)|) ^ 2) * mangoldtWeight n := by
        apply Finset.sum_le_sum
        intro n hn
        obtain ⟨hlo, hhi⟩ := hfiber n hn
        have ha : 1 + |(k : ℝ)| ≤ 2 * (1 + |Real.log (n.1 : ℝ) - y|) := by
          have hab : |(k : ℝ)| ≤ 1 + 2 * |Real.log (n.1 : ℝ) - y| := by
            apply abs_le.mpr
            constructor <;> linarith [le_abs_self (Real.log (n.1 : ℝ) - y),
              neg_abs_le (Real.log (n.1 : ℝ) - y), abs_nonneg (Real.log (n.1 : ℝ) - y)]
          linarith
        have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |(k : ℝ)|) ha 2
        dsimp [b]
        rw [div_eq_mul_inv, mul_comm (mangoldtWeight n)]
        apply mul_le_mul_of_nonneg_right _ (mangoldtWeight_nonneg n)
        apply (le_div_iff₀ (by positivity)).mpr
        rw [← div_eq_inv_mul, div_le_iff₀ (by positivity)]
        simpa only [mul_pow, show (2 : ℝ)^2 = 4 by norm_num] using hs
      _ ≤ g k := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left hblock (by positivity)).trans_eq (by dsimp [g]; ring)
  exact ⟨summable_of_sum_le hb hsum, (Real.tsum_le_of_sum_le hb hsum).trans (by linarith)⟩

private theorem term_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
      (w : ℝ) (m : ℕ), 1 ≤ m → ∀ n : PositiveIndex,
      ‖sexticVonMangoldtTerm ψ w m n.1‖ ≤
        (C * (m : ℝ) ^ (-(3 / 2) : ℝ)) * mangoldtWeight n := by
  obtain ⟨C, hC, hc⟩ := StirlingMoments.momentKernelBound
  refine ⟨C, hC, ?_⟩
  intro q _ ψ w m hm n
  have hn' := n.property
  have hn : 0 < (n.1 : ℝ) := by exact_mod_cast (show 0 < n.1 by omega)
  have hl : 0 ≤ Real.log (n.1 : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n.1 by omega))
  have htw : ‖LocalUniformity.archimedeanTwist w n.1‖ = 1 := by
    unfold LocalUniformity.archimedeanTwist
    rw [mul_right_comm, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hχ : ‖characterSequence ψ n.1‖ ≤ 1 := ψ.norm_le_one _
  have hmang : 0 ≤ ArithmeticFunction.vonMangoldt n.1 := ArithmeticFunction.vonMangoldt_nonneg
  unfold sexticVonMangoldtTerm
  simp only [norm_div, norm_mul, norm_pow, htw, mul_one, Complex.norm_real,
    Complex.norm_natCast, Real.norm_of_nonneg hmang, Real.norm_of_nonneg hl]
  calc
    _ ≤ (ArithmeticFunction.vonMangoldt n.1 * Real.log (n.1 : ℝ) ^ (m - 1)) /
          ((m.factorial : ℝ) * (n.1 : ℝ) ^ 2) := by
      gcongr
      exact mul_le_of_le_one_left hmang hχ
    _ = (Real.exp (-Real.log (n.1 : ℝ)) * Real.log (n.1 : ℝ) ^ (m - 1) /
          (m.factorial : ℝ)) * mangoldtWeight n := by
      rw [Real.exp_neg, Real.exp_log hn, mangoldtWeight]
      have hmfac : (m.factorial : ℝ) ≠ 0 := by positivity
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ((hc m hm).1 _ hl) (mangoldtWeight_nonneg n)

private theorem term_shift {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (m n : ℕ) (w t : ℝ) :
    sexticVonMangoldtTerm ψ (w + t) m n =
      sexticVonMangoldtTerm ψ w m n * Complex.exp (↑(t * Real.log (n : ℝ)) * Complex.I) := by
  unfold sexticVonMangoldtTerm LocalUniformity.archimedeanTwist
  rw [show (↑(w+t) : ℂ) * Complex.I * ↑(Real.log (n : ℝ)) =
      (w : ℂ) * Complex.I * ↑(Real.log (n : ℝ)) + ↑(t * Real.log (n : ℝ)) * Complex.I by
    push_cast
    ring, Complex.exp_add, div_eq_mul_inv, div_eq_mul_inv]
  ring

theorem cutoffContributionBound : cutoffContributionBoundStatement := by
  intro Φ h hΦ hh J hJ
  obtain ⟨C, hC, hc⟩ := oscillatoryIntegralBound Φ h hΦ hh J hJ
  obtain ⟨M, hM, hmom⟩ := term_decay
  obtain ⟨B, hB, hlog⟩ := summable_logWeight
  obtain ⟨A, P₁, hA, hP₁, hfac⟩ := KernelTransform.factorBound
  refine ⟨A * M * C * B, max (Real.exp 4) P₁, by positivity, le_max_left .., ?_⟩
  intro P hP q _ ψ w
  have hP₄ := (le_max_left (Real.exp 4) P₁).trans hP
  have hPP₁ := (le_max_right (Real.exp 4) P₁).trans hP
  have hPpos := (Real.exp_pos _).trans_le hP₄
  let y := Real.log P
  let m := ⌊y⌋₊
  have hy : 4 ≤ y := (Real.le_log_iff_exp_le hPpos).mpr hP₄
  have hm : 1 ≤ m := (Nat.le_floor_iff (by linarith : 0 ≤ y)).mpr (by norm_num; linarith)
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hfactor : 0 ≤ factor P := by unfold factor; positivity
  let f := amplitude Φ h P w
  let a := fun n : PositiveIndex => sexticVonMangoldtTerm ψ w m n.1
  let u := fun n : PositiveIndex => Real.log (n.1 : ℝ) - y
  let F := fun (n : PositiveIndex) (t : ℝ) => a n * (f t * Complex.exp (↑(t * u n) * Complex.I))
  let W : ℝ := (1 + |w|) ^ J
  have hW : 0 < W := by dsimp [W]; positivity
  have hf : Continuous f := ((KernelTransform.transformBounds Φ hΦ).1 P hP₄).continuous.mul
    (hh.1.continuous.comp (by fun_prop))
  have hsup := amplitude_support (Φ := Φ) hh P w
  have hcomp : HasCompactSupport f := isCompact_Icc.of_isClosed_subset isClosed_closure hsup
  have hi (n : PositiveIndex) : Integrable (F n) := by
    apply Continuous.integrable_of_hasCompactSupport
    · dsimp [F]
      fun_prop
    · apply hcomp.mono'
      intro t ht
      apply subset_tsupport
      intro hz
      exact ht (by simp [F, hz])
  have ha : Summable (fun n : PositiveIndex => ‖a n‖) :=
    (sexticCoefficient_vonMangoldt ψ w m hm).1.subtype _
  have hsum : Summable (fun n : PositiveIndex => ∫ t, ‖F n t‖) := by
    apply (ha.mul_right (∫ t, ‖f t‖)).congr
    intro n
    simp only [F, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, integral_const_mul]
  have hseries (t : ℝ) : f t * Complex.exp (↑(-(t * y)) * Complex.I) *
      sexticCoefficient ψ (w + t) m = ∑' n, F n t := by
    rw [(sexticCoefficient_vonMangoldt ψ (w+t) m hm).2, ← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [term_shift]
    dsimp [F, a, u]
    rw [show (f t * Complex.exp (↑(-(t * y)) * Complex.I)) *
        (sexticVonMangoldtTerm ψ w m n.1 * Complex.exp (↑(t * Real.log (n.1 : ℝ)) * Complex.I)) =
        sexticVonMangoldtTerm ψ w m n.1 * (f t *
          (Complex.exp (↑(-(t * y)) * Complex.I) *
            Complex.exp (↑(t * Real.log (n.1 : ℝ)) * Complex.I))) by ring,
        ← Complex.exp_add]
    congr 3
    push_cast
    ring
  have hnorm (n : PositiveIndex) :
      ‖∫ t, F n t‖ ≤ ((M * (m : ℝ) ^ (-(3/2) : ℝ)) * C / W) *
        (mangoldtWeight n / (1 + |u n|) ^ 2) := by
    simp only [F, integral_const_mul, norm_mul]
    have h₁ : ‖a n‖ ≤ (M * (m : ℝ) ^ (-(3/2) : ℝ)) * mangoldtWeight n := hmom ψ w m hm n
    have h₂ : ‖∫ t, f t * Complex.exp (↑(t * u n) * Complex.I)‖ ≤ C / (W * (1 + |u n|) ^ 2) :=
      hc P hP₄ w (u n)
    calc
      _ ≤ ((M * (m : ℝ) ^ (-(3/2) : ℝ)) * mangoldtWeight n) *
          (C / (W * (1 + |u n|) ^ 2)) :=
        mul_le_mul h₁ h₂ (norm_nonneg _) (by have := mangoldtWeight_nonneg n; positivity)
      _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
  obtain ⟨hb, hbc⟩ := hlog y
  let E := (M * (m : ℝ) ^ (-(3/2) : ℝ)) * C / W
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hsNorm := (hb.mul_left E).of_nonneg_of_le
    (fun n => norm_nonneg (∫ t, F n t)) hnorm
  change ‖(factor P : ℂ) * ∫ t, f t * Complex.exp (↑(-(t * y)) * Complex.I) *
    sexticCoefficient ψ (w+t) m‖ ≤ _
  simp_rw [hseries]
  rw [← integral_tsum_of_summable_integral_norm hi hsum, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hfactor]
  have hcancel : (m : ℝ) ^ (3/2 : ℝ) * (m : ℝ) ^ (-(3/2) : ℝ) = 1 := by
    rw [← Real.rpow_add hmpos, add_neg_cancel, Real.rpow_zero]
  calc
    _ ≤ factor P * (∑' n, ‖∫ t, F n t‖) :=
      mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsNorm) hfactor
    _ ≤ factor P * (E * B) := by
      apply mul_le_mul_of_nonneg_left _ hfactor
      calc
        _ ≤ ∑' n, E * (mangoldtWeight n / (1 + |u n|) ^ 2) :=
          hsNorm.tsum_le_tsum hnorm (hb.mul_left E)
        _ ≤ _ := by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hbc hE
    _ ≤ (A * P * (m : ℝ) ^ (3/2 : ℝ)) * (E * B) :=
      mul_le_mul_of_nonneg_right (hfac P hPP₁) (mul_nonneg hE hB.le)
    _ = _ := by
      change (A * P * (m : ℝ) ^ (3/2 : ℝ)) * (E * B) = (A * M * C * B) * P / W
      dsimp [E]
      calc
        _ = ((A * M * C * B) * P / W) *
          ((m : ℝ) ^ (3/2 : ℝ) * (m : ℝ) ^ (-(3/2) : ℝ)) := by ring
        _ = _ := by rw [hcancel, mul_one]

end
end OrdinaryV89.KernelException
