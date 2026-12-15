import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SeparateLow
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimeCounts
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Rough
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.MaxKernel
import Batteries.Tactic.OpenPrivate

open Filter Finset MeasureTheory Complex LocalUniformity
open LocalUniformity.MaxKernelSpec (vertical abscissa)
open LocalUniformity.EulerSpec (dirichletSeries)
open scoped BigOperators

open private finite_prime_approximation log_small_eventually archimedean_mul norm_twist from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.Rough

namespace OrdinaryV89.SeparateLow

open SeparateLowSpec

noncomputable section

private theorem sum_Icc_eq_shifted_range (f : ℕ → ℂ) (n : ℕ) :
    (∑ k ∈ Icc 1 n, f k) = ∑ k ∈ range n, f (k + 1) := by
  have he : Icc 1 n = Ico 1 (n + 1) := by ext k; simp
  rw [he, sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

private theorem periodic_prefix_bound {q : ℕ} (hq : 0 < q) (f : ℕ → ℂ)
    (hperiod : ∀ k, f (k + q) = f k) (hzero : (∑ k ∈ range q, f k) = 0)
    {B : ℝ} (hB : ∀ k, ‖f k‖ ≤ B) (n : ℕ) :
    ‖∑ k ∈ range n, f k‖ ≤ B * q := by
  have he (j : ℕ) : (∑ k ∈ range (q + j), f k) = ∑ k ∈ range j, f k := by
    rw [sum_range_add, hzero, zero_add]
    apply sum_congr rfl
    intro i _
    rw [Nat.add_comm, hperiod]
  have hm (j : ℕ) : (∑ k ∈ range (q * (n / q) + j), f k) = ∑ k ∈ range j, f k := by
    generalize n / q = m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, show q * m + q + j = q + (q * m + j) by omega, he, ih]
  have hn := hm (n % q)
  rw [Nat.add_comm, Nat.mod_add_div] at hn
  rw [hn]
  calc
    _ ≤ ∑ k ∈ range (n % q), ‖f k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ range (n % q), B := sum_le_sum fun k _ => hB k
    _ ≤ B * q := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt n hq).le)
        ((norm_nonneg _).trans (hB 0))

private theorem dirichlet_tail_bound (f : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hprefix : ∀ n, ‖∑ k ∈ Icc 1 n, f k‖ ≤ B) {s : ℂ} (hs : 1 < s.re)
    {M : ℕ} (hM : 1 ≤ M) (hf : LSeriesSummable f s) :
    ‖LSeries (fun n => if M < n then f n else 0) s‖ ≤
      ‖s‖ * (2 * B * ((M : ℝ) ^ (-s.re) / s.re)) := by
  let g : ℕ → ℂ := fun n => if M < n then f n else 0
  have hgS : LSeriesSummable g s := by
    apply Summable.of_norm
    refine hf.norm.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    by_cases h : M < n
    · simp [g, h, LSeries.norm_term_eq]
    · simp [g, h, LSeries.term_def]
  have hsum (n : ℕ) : (∑ k ∈ Icc 1 n, g k) =
      if M ≤ n then (∑ k ∈ Icc 1 n, f k) - ∑ k ∈ Icc 1 M, f k else 0 := by
    by_cases h : M ≤ n
    · rw [ite_eq_left h]
      have he : (Icc 1 n).filter (fun k => ¬ M < k) = Icc 1 M := by
        ext k
        simp only [mem_filter, mem_Icc, not_lt]
        omega
      have ht := sum_filter_add_sum_filter_not (s := Icc 1 n) (fun k => M < k) f
      rw [he, sum_filter] at ht
      exact eq_sub_of_add_eq ht
    · rw [ite_eq_right h]
      exact sum_eq_zero fun k hk => ite_eq_right (by have := (mem_Icc.mp hk).2; omega)
  have hsumBound (n : ℕ) : ‖∑ k ∈ Icc 1 n, g k‖ ≤ 2 * B := by
    rw [hsum]
    split
    · exact (norm_sub_le _ _).trans (by linarith [hprefix n, hprefix M])
    · rw [norm_zero]; positivity
  have hO : (fun n => ∑ k ∈ Icc 1 n, g k) =O[atTop] (fun n => (n : ℝ) ^ (0 : ℝ)) := by
    apply Asymptotics.IsBigO.of_bound (2 * B)
    exact Eventually.of_forall fun n => by simpa using hsumBound n
  have hrep := LSeries_eq_mul_integral g (r := 0) le_rfl (by linarith) hgS hO
  let A (x : ℝ) := ∑ k ∈ Icc 1 ⌊x⌋₊, g k
  let K (x : ℝ) := (x : ℂ) ^ (-(s + 1))
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hsint : (-(s + 1)).re < -1 := by simp; linarith
  have hK : IntegrableOn K (Set.Ioi (M : ℝ)) := integrableOn_Ioi_cpow_of_lt hsint hMpos
  have hmeas : Measurable A :=
    (measurable_of_countable (fun n : ℕ => ∑ k ∈ Icc 1 n, g k)).comp Nat.measurable_floor
  have hpoint (x : ℝ) : ‖A x * K x‖ ≤ 2 * B * ‖K x‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hsumBound _) (norm_nonneg _)
  have hmajor := hK.norm.const_mul (2 * B)
  have hAK : IntegrableOn (fun x => A x * K x) (Set.Ioi (M : ℝ)) := by
    refine hmajor.mono' (hmeas.aestronglyMeasurable.mul hK.aestronglyMeasurable) ?_
    exact Eventually.of_forall hpoint
  change LSeries g s = s * ∫ x in Set.Ioi (1 : ℝ), A x * K x at hrep
  have hcut : (∫ x in Set.Ioi (1 : ℝ), A x * K x) =
      ∫ x in Set.Ioi (M : ℝ), A x * K x := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    congr 1
    funext x
    by_cases hx : (M : ℝ) < x
    · have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
      simp [hx, hm.trans_lt hx]
    · have hz : A x = 0 := by
        apply sum_eq_zero
        intro k hk
        exact ite_eq_right (not_lt_of_ge ((mem_Icc.mp hk).2.trans
          (Nat.floor_le_of_le (le_of_not_gt hx))))
      simp [hx, hz]
  change ‖LSeries g s‖ ≤ _
  rw [hrep, hcut, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∫ x in Set.Ioi (M : ℝ), ‖A x * K x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in Set.Ioi (M : ℝ), 2 * B * ‖K x‖ :=
      setIntegral_mono_on hAK.norm hmajor measurableSet_Ioi (fun x _ => hpoint x)
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      rw [setIntegral_congr_fun measurableSet_Ioi (fun x (hx : (M : ℝ) < x) =>
        norm_cpow_eq_rpow_re_of_pos (hMpos.trans hx) (-(s + 1))),
        integral_Ioi_rpow_of_lt hsint hMpos]
      simp [neg_re, add_re]

private theorem dirichlet_prefix_bound (f : ℕ → ℂ) {s : ℂ} (hs : 1 < s.re)
    {B : ℝ} (hB : ∀ n, ‖f n‖ ≤ B) (M : ℕ) :
    ‖∑ n ∈ range (M + 1), LSeries.term f s n‖ ≤ B * (1 + Real.log M) := by
  rw [Nat.range_succ_eq_Icc_zero, ← insert_Icc_add_one_left_eq_Icc (show 0 ≤ M by omega),
    sum_insert (by simp)]
  simp only [zero_add, LSeries.term_zero]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ Icc 1 M, B * (n : ℝ)⁻¹ := by
      apply sum_le_sum
      intro n hn
      have hn₀ : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
      have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
      rw [LSeries.norm_term_eq, ite_eq_right hn₀, div_eq_mul_inv]
      exact mul_le_mul (hB n)
        (inv_anti₀ (by positivity)
          (by simpa using Real.rpow_le_rpow_of_exponent_le hn₁ hs.le))
        (by positivity) ((norm_nonneg _).trans (hB n))
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
          using harmonic_le_one_add_log M) ((norm_nonneg _).trans (hB 0))

/-- Subtract the period mean before estimating the tail by partial summation.
The mean term is a multiple of zeta and vanishes for nonprincipal characters. -/
private theorem periodic_dirichlet_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q]
      (χ : DirichletCharacter ℂ q) {L v : ℝ}, 2 ≤ L →
      (χ ≠ 1 ∨ 1 ≤ |v|) →
      ‖LSeries (characterSequence χ) (vertical (abscissa L) v)‖ ≤
        C * (1 + Real.log ((q : ℝ) * (3 + |v|))) := by
  classical
  obtain ⟨K, hK, hzeta⟩ := LocalUniformity.MaxKernel.zeta_vertical
  refine ⟨8 + K, by positivity, ?_⟩
  intro q _ χ L v hL hv
  let s := vertical (abscissa L) v
  let f := characterSequence χ
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by positivity
  have hLpos : 0 < L := by linarith
  have hrec : 1 / L ≤ 1 := (div_le_one hLpos).2 (by linarith)
  have hsre : s.re = 1 + 1 / L := by simp [s, vertical, abscissa]
  have hs : 1 < s.re := by rw [hsre]; linarith [show 0 < 1 / L by positivity]
  have hsn : ‖s‖ ≤ 3 + |v| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ abscissa L by unfold abscissa; positivity)]
    unfold abscissa
    linarith
  let c : ℂ := (∑ k ∈ range q, f k) / (q : ℂ)
  have hf (n : ℕ) : ‖f n‖ ≤ 1 := χ.norm_le_one _
  have hc : ‖c‖ ≤ 1 := by
    rw [norm_div, norm_natCast, div_le_one hq0]
    exact (norm_sum_le _ _).trans (by simpa using sum_le_sum (s := range q) (fun k _ => hf k))
  have hperiod (n : ℕ) : f (n + q) = f n := by
    change χ ((n + q : ℕ) : ZMod q) = χ (n : ZMod q)
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  have hc_zero (hn : χ ≠ 1) : c = 0 := by
    have he : (∑ k ∈ range q, f k) = ∑ x : ZMod q, χ x := by
      let e : Fin q ≃ ZMod q := (ZMod.finEquiv q).toEquiv
      have he (i : Fin q) : e i = (i.val : ZMod q) := by
        apply ZMod.val_injective q
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
        cases q with
        | zero => omega
        | succ q => rfl
      calc
        _ = ∑ i : Fin q, f i.val := (Fin.sum_univ_eq_sum_range f q).symm
        _ = ∑ i : Fin q, χ (e i) := by
          apply sum_congr rfl
          intro i _
          rw [he]
          rfl
        _ = _ := Equiv.sum_comp e (fun x => χ x)
    dsimp only [c]
    rw [he, MulChar.sum_eq_zero_of_ne_one hn, zero_div]
  let g : ℕ → ℂ := f - c • (1 : ℕ → ℂ)
  have hg (n : ℕ) : ‖g n‖ ≤ 2 := by
    change ‖f n - c * 1‖ ≤ _
    rw [mul_one]
    exact (norm_sub_le _ _).trans (by linarith [hf n])
  have hgp (n : ℕ) : g (n + q) = g n := by
    change f (n + q) - c * 1 = f n - c * 1
    rw [hperiod]
  have hgzero : (∑ k ∈ range q, g k) = 0 := by
    have hconst : (q : ℂ) * c = ∑ k ∈ range q, f k := by
      dsimp [c]
      rw [← mul_div_assoc, mul_comm (q : ℂ), mul_div_cancel_right₀]
      exact Nat.cast_ne_zero.mpr (NeZero.ne q)
    simp only [g, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Finset.sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hconst, sub_self]
  have hgshift : (∑ k ∈ range q, g (k + 1)) = 0 := by
    have hh := hgp 0
    simp only [zero_add] at hh
    have h₁ := sum_range_succ (f := g) q
    have h₂ := sum_range_succ' (f := g) q
    rw [h₁, hh, hgzero, zero_add] at h₂
    exact add_right_cancel (h₂.symm.trans (zero_add _).symm)
  have hgsum (n : ℕ) : ‖∑ k ∈ Icc 1 n, g k‖ ≤ 2 * q := by
    rw [sum_Icc_eq_shifted_range]
    exact periodic_prefix_bound hq (fun k => g (k + 1))
      (fun k => by rw [show k + q + 1 = k + 1 + q by omega, hgp])
      hgshift (fun k => hg (k + 1)) n
  have hgS : LSeriesSummable g s := LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => hg n) hs
  let T := (q : ℝ) * (3 + |v|)
  let M := ⌊2 * T⌋₊
  have hT : 3 ≤ T := by
    exact (show 3 ≤ 3 + |v| by linarith [abs_nonneg v]).trans
      (le_mul_of_one_le_left (by positivity) hq1)
  have hMT : T ≤ (M : ℝ) := by
    have := Nat.lt_floor_add_one (2 * T)
    dsimp [M]
    linarith
  have hMupper : (M : ℝ) ≤ 2 * T := Nat.floor_le (by positivity)
  have hM : 1 ≤ M := by exact_mod_cast (show (1 : ℝ) ≤ M by linarith)
  have hMpos : 0 < (M : ℝ) := by linarith
  have htail := dirichlet_tail_bound g (by positivity) hgsum hs hM hgS
  have hpow : (M : ℝ) ^ (-s.re) / s.re ≤ (M : ℝ)⁻¹ := by
    apply (div_le_iff₀ (by linarith : 0 < s.re)).mpr
    rw [← Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM)
      (by linarith : -s.re ≤ -1)).trans (le_mul_of_one_le_right (by positivity) hs.le)
  have htail4 : ‖LSeries (fun n => if M < n then g n else 0) s‖ ≤ 4 := by
    calc
      _ ≤ ‖s‖ * (2 * (2 * (q : ℝ)) * ((M : ℝ) ^ (-s.re) / s.re)) := htail
      _ ≤ (3 + |v|) * (2 * (2 * (q : ℝ)) * (M : ℝ)⁻¹) := by gcongr
      _ = 4 * (T / M) := by unfold T; ring
      _ ≤ 4 := by have := (div_le_one hMpos).mpr hMT; linarith
  have hg_split : LSeries g s = (∑ n ∈ range (M + 1), LSeries.term g s n) +
      LSeries (fun n => if M < n then g n else 0) s := by
    rw [LSeries, ← hgS.sum_add_tsum_compl (s := range (M + 1))]
    congr 1
    rw [LSeries, _root_.tsum_subtype]
    apply tsum_congr
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · by_cases h : M < n
      · simp [LSeries.term_of_ne_zero hn, Set.indicator_of_mem, h]
      · simp [LSeries.term_of_ne_zero hn, Set.indicator_of_notMem, h]
  have hlogM : Real.log M ≤ 1 + Real.log T := by
    refine (Real.log_le_log hMpos hMupper).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hg_bound : ‖LSeries g s‖ ≤ 8 + 2 * Real.log T := by
    rw [hg_split]
    exact (norm_add_le _ _).trans (by linarith [dirichlet_prefix_bound g hs hg M])
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hmean : ‖c * riemannZeta s‖ ≤ K * (1 + Real.log T) := by
    rcases hv with hn | hv
    · rw [hc_zero hn, zero_mul, norm_zero]
      positivity
    · have hratio : L / (1 + L * |v|) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by nlinarith)
      have hlogV : Real.log (3 + |v|) ≤ Real.log T :=
        Real.log_le_log (by positivity) (le_mul_of_one_le_left (by positivity) hq1)
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) hc).trans ((hzeta L v hL).trans ?_)
      exact mul_le_mul_of_nonneg_left (by linarith) hK.le
  have hfS : LSeriesSummable f s := LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => hf n) hs
  have hfsplit : LSeries f s = LSeries g s + c * riemannZeta s := by
    dsimp only [g]
    rw [LSeries_sub hfS ((LSeriesSummable_one_iff.mpr hs).smul c),
      LSeries_smul, LSeries_one_eq_riemannZeta hs]
    simp only [sub_add_cancel]
  rw [hfsplit]
  exact (norm_add_le _ _).trans (by nlinarith [hg_bound, hmean])

private theorem common_character_apply {d e : ℕ} [NeZero d] [NeZero e]
    (χ : DirichletCharacter ℂ d) (ψ : DirichletCharacter ℂ e) (n : ℕ) :
    let _ : NeZero (d * e) := ⟨Nat.mul_ne_zero (NeZero.ne d) (NeZero.ne e)⟩
    characterSequence (χ.changeLevel (Nat.dvd_mul_right d e) *
      (ψ.changeLevel (Nat.dvd_mul_left e d))⁻¹) n =
      characterSequence χ n * conjugate (characterSequence ψ n) := by
  let _ : NeZero (d * e) := ⟨Nat.mul_ne_zero (NeZero.ne d) (NeZero.ne e)⟩
  let η : DirichletCharacter ℂ (d * e) :=
    χ.changeLevel (Nat.dvd_mul_right d e) * (ψ.changeLevel (Nat.dvd_mul_left e d))⁻¹
  change η (n : ZMod (d * e)) = χ (n : ZMod d) * star (ψ (n : ZMod e))
  by_cases h : n.Coprime (d * e)
  · have h₁ := χ.changeLevel_eq_cast_of_dvd' (Nat.dvd_mul_right d e)
      (Nat.isCoprime_iff_coprime.mpr h)
    have h₂ := ψ.changeLevel_eq_cast_of_dvd' (Nat.dvd_mul_left e d)
      (Nat.isCoprime_iff_coprime.mpr h)
    simp only [Int.cast_natCast] at h₁ h₂
    dsimp only [η]
    rw [MulChar.mul_apply, ← MulChar.star_apply', h₁, h₂]
  · rw [MulChar.map_nonunit _ (fun hu => h ((ZMod.isUnit_iff_coprime _ _).mp hu))]
    by_cases hd : n.Coprime d
    · have he : ¬ n.Coprime e := fun he => h (hd.mul_right he)
      rw [MulChar.map_nonunit ψ (fun hu => he ((ZMod.isUnit_iff_coprime _ _).mp hu)),
        star_zero, mul_zero]
    · rw [MulChar.map_nonunit χ (fun hu => hd ((ZMod.isUnit_iff_coprime _ _).mp hu)),
        zero_mul]

private theorem common_character_principal (a b : ModelCharacter)
    (h : let _ : NeZero ((a.level : ℕ) * (b.level : ℕ)) :=
      ⟨Nat.mul_ne_zero (NeZero.ne (a.level : ℕ)) (NeZero.ne (b.level : ℕ))⟩
      a.character.changeLevel (Nat.dvd_mul_right (a.level : ℕ) (b.level : ℕ)) *
        (b.character.changeLevel (Nat.dvd_mul_left (b.level : ℕ) (a.level : ℕ)))⁻¹ = 1) :
    a = b := by
  obtain ⟨d, χ, hpχ⟩ := a
  obtain ⟨e, ψ, hpψ⟩ := b
  have he := mul_inv_eq_one.mp h
  have hlevel : (d : ℕ) = (e : ℕ) := by
    have hc := congrArg DirichletCharacter.conductor he
    rwa [DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_changeLevel,
      hpχ, hpψ] at hc
  have hde : d = e := Subtype.ext hlevel
  subst e
  have hχψ := DirichletCharacter.changeLevel_injective (Nat.dvd_mul_right (d : ℕ) (d : ℕ)) he
  change χ = ψ at hχψ
  subst ψ
  rfl

private theorem twist_series_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (c v : ℝ) :
    dirichletSeries (characterTwist χ v) (c : ℂ) =
      LSeries (characterSequence χ) (vertical c (-v)) := by
  unfold dirichletSeries LSeries
  apply tsum_congr
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [LSeries.term_of_ne_zero hn, LocalUniformity.characterTwist, archimedeanTwist, vertical]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← Complex.cpow_neg, ← Complex.cpow_neg,
    Complex.cpow_def_of_ne_zero hnC, Complex.cpow_def_of_ne_zero hnC, ← Complex.exp_add,
    ← Complex.natCast_log]
  congr 2
  push_cast
  ring

theorem primeCorrelationBound : primeCorrelationBound := by
  obtain ⟨K, hK, hEuler⟩ := finite_prime_approximation
  obtain ⟨B, hB, hSeries⟩ := periodic_dirichlet_bound
  refine ⟨Real.log (6 * B) + K, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually
      (log_small_eventually 2 (1 / 3) 1 (by norm_num) (by norm_num))] with X hX hL hsmall
  intro a b hab
  obtain ⟨ha, hb, hdiff, hlow⟩ := hab
  let L := modelLog X
  let R := modelCutoff X
  let v := a.tau - b.tau
  let d : ℕ := a.xi.level
  let e : ℕ := b.xi.level
  let q := d * e
  have hd : NeZero d := inferInstanceAs (NeZero (a.xi.level : ℕ))
  have he : NeZero e := inferInstanceAs (NeZero (b.xi.level : ℕ))
  let _ : NeZero q := ⟨Nat.mul_ne_zero (NeZero.ne d) (NeZero.ne e)⟩
  let χ : DirichletCharacter ℂ q := a.xi.character.changeLevel (Nat.dvd_mul_right d e) *
    (b.xi.character.changeLevel (Nat.dvd_mul_left e d))⁻¹
  have hχ : χ ≠ 1 ∨ 1 ≤ |-v| := by
    rw [abs_neg]
    exact hdiff.imp_left (fun h hχ => h (common_character_principal a.xi b.xi hχ))
  have hqR : (q : ℝ) ≤ R := by
    have h₁ : (d : ℝ) ≤ Real.sqrt R := by
      have hh := ha.1
      rw [a.xi.primitive] at hh
      exact hh
    have h₂ : (e : ℝ) ≤ Real.sqrt R := by
      have hh := hb.1
      rw [b.xi.primitive] at hh
      exact hh
    calc
      _ = (d : ℝ) * e := Nat.cast_mul _ _
      _ ≤ Real.sqrt R * Real.sqrt R := mul_le_mul h₁ h₂ (by positivity) (by positivity)
      _ = R := by
        rw [← sq]
        exact Real.sq_sqrt (Real.exp_pos _).le
  let g := characterTwist χ v
  have hg : OneBounded g := by
    intro n _
    change ‖χ (n : ZMod q) * archimedeanTwist v n‖ ≤ _
    rw [norm_mul, norm_twist, mul_one]
    exact χ.norm_le_one _
  have hgm : LocalUniformity.CompletelyMultiplicative g := by
    intro m n hm hn
    change χ ((m * n : ℕ) : ZMod q) * archimedeanTwist v (m * n) =
      (χ (m : ZMod q) * archimedeanTwist v m) * (χ (n : ZMod q) * archimedeanTwist v n)
    rw [Nat.cast_mul, map_mul, archimedean_mul v hm hn]
    ring
  have hg1 : g 1 = 1 := by
    change χ ((1 : ℕ) : ZMod q) * archimedeanTwist v 1 = 1
    simp [archimedeanTwist]
  have hLpos : 0 < L := by change 2 ≤ L at hL; linarith
  let u := 1 / L
  have hu : 0 < u := by positivity
  have hu1 : u ≤ 1 := (div_le_one hLpos).mpr (by change 2 ≤ L at hL; linarith)
  have huL : u * Real.log X = 1 := div_mul_cancel₀ 1 hLpos.ne'
  obtain ⟨hNonzero, hApprox⟩ := hEuler g hg hgm hg1 X u hX hu hu1
    (by rw [huL]; norm_num) (by rw [huL]; norm_num)
  let P := L ^ (1 / 3 : ℝ)
  have hP : 1 ≤ P := Real.one_le_rpow (by change 2 ≤ L at hL; linarith) (by norm_num)
  have hlogq : Real.log (q : ℝ) ≤ P := by
    refine (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)) hqR).trans ?_
    change Real.log (Real.exp (modelLogLog X ^ 2)) ≤ P
    rw [Real.log_exp]
    simpa [P, L, modelLogLog, modelLog] using hsmall
  have hlogv : Real.log (3 + |v|) ≤ 3 + P := by
    have hh : 3 + |v| ≤ 4 * Real.exp P := by
      change |v| ≤ Real.exp P at hlow
      have hE := Real.one_le_exp (by linarith : 0 ≤ P)
      linarith
    refine (Real.log_le_log (by positivity) hh).trans ?_
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hnorm : ‖dirichletSeries g (↑(1 + u) : ℂ)‖ ≤ 6 * B * P := by
    change ‖dirichletSeries (characterTwist χ v) (↑(1 + u) : ℂ)‖ ≤ _
    rw [twist_series_eq]
    refine (hSeries χ (L := L) hL hχ).trans ?_
    rw [abs_neg, Real.log_mul (by positivity) (by positivity)]
    calc
      _ ≤ B * (6 * P) := mul_le_mul_of_nonneg_left (by linarith) hB.le
      _ = _ := by ring
  have hlog := Real.log_le_log (norm_pos_iff.mpr hNonzero) hnorm
  have hPpos : 0 < P := by linarith
  have hlogP : Real.log P = (1 / 3 : ℝ) * Real.log L := Real.log_rpow hLpos _
  rw [Real.log_mul (by positivity) hPpos.ne', hlogP] at hlog
  have hcorr : primeCorrelation X a b = ∑ p ∈ primesUpTo X, (g p).re / (p : ℝ) := by
    unfold primeCorrelation
    apply sum_congr rfl
    intro p _
    change _ = (characterSequence χ p * archimedeanTwist v p).re / (p : ℝ)
    have hχp := common_character_apply a.xi.character b.xi.character p
    change characterSequence χ p = _ at hχp
    rw [hχp]
  rw [hcorr]
  have ha' := (abs_le.mp hApprox).1
  change _ ≤ (1 / 3 : ℝ) * Real.log L + _
  linarith

private def correlationTerm (a b : ModelPair) (n : ℕ) : ℂ :=
  characterSequence a.xi.character n * conjugate (characterSequence b.xi.character n) *
    archimedeanTwist (a.tau - b.tau) n

private theorem correlationTerm_norm (a b : ModelPair) (n : ℕ) :
    ‖correlationTerm a b n‖ ≤ 1 := by
  rw [correlationTerm, norm_mul, norm_mul, norm_twist, mul_one]
  change ‖a.xi.character (n : ZMod (a.xi.level : ℕ))‖ *
    ‖star (b.xi.character (n : ZMod (b.xi.level : ℕ)))‖ ≤ 1
  rw [norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)).trans
    (DirichletCharacter.norm_le_one _ _)

private theorem rough_eq_sum (X R : ℝ) (a b : ModelPair) :
    roughDistanceSq X R (characterTwist a.xi.character a.tau) b.xi.character b.tau =
      ∑ p ∈ (primesUpTo X).filter (fun p : ℕ => R < (p : ℝ)),
        (1 - (correlationTerm a b p).re) / (p : ℝ) := by
  unfold roughDistanceSq
  apply sum_congr rfl
  intro n _
  have he : archimedeanTwist a.tau n * archimedeanTwist (-b.tau) n =
      archimedeanTwist (a.tau - b.tau) n := by
    simp only [archimedeanTwist, ← Complex.exp_add, Complex.ofReal_neg, Complex.ofReal_sub]
    congr 1
    ring
  simp only [LocalUniformity.characterTwist, correlationTerm, OrdinaryV89.characterSequence, ← he]
  congr 2
  ac_rfl

theorem separation : separation := by
  obtain ⟨C, hCorr⟩ := primeCorrelationBound
  obtain ⟨D, E, hE, hMertens⟩ := PrimeCounts.reciprocalMertens
  let F := E / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hMb (x : ℝ) (hx : 2 ≤ x) :
      |(∑ p ∈ primesUpTo x, (p : ℝ)⁻¹) - Real.log (Real.log x) - D| ≤ F :=
    (hMertens x hx).trans (div_le_div_of_nonneg_left hE hlog2
      (Real.log_le_log (by norm_num) hx))
  have hlInf : Tendsto modelLogLog atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hsmall := hlInf.eventually (log_small_eventually 1 1 (1 / 20) (by norm_num) (by norm_num))
  refine ⟨1 / 200, by norm_num, by norm_num, ?_⟩
  filter_upwards [hCorr, eventually_ge_atTop (2 : ℝ), hlInf.eventually_ge_atTop 2,
    hlInf.eventually_ge_atTop (10 * (|D| + |C| + 3 * |F|)), hsmall]
    with X hCorrX hX hl hlarge hsmall
  intro a b hab
  let l := modelLogLog X
  let R := modelCutoff X
  have hlpos : 0 < l := by change 2 ≤ l at hl; linarith
  have hR : 2 ≤ R := by
    change 2 ≤ Real.exp (l ^ 2)
    change 2 ≤ l at hl
    linarith [Real.add_one_le_exp (l ^ 2), sq_nonneg (l - 2)]
  have hlogR : Real.log (Real.log R) = 2 * Real.log l := by
    change Real.log (Real.log (Real.exp (l ^ 2))) = _
    rw [Real.log_exp, Real.log_pow]
    norm_num
  have hMX := (abs_le.mp (hMb X hX)).1
  have hMR := (abs_le.mp (hMb R hR)).2
  rw [hlogR] at hMR
  have hlow := hCorrX a b hab
  let w : ℕ → ℝ := fun p => (1 - (correlationTerm a b p).re) / (p : ℝ)
  have hsum :
      (∑ p ∈ primesUpTo X, w p) =
        (∑ p ∈ primesUpTo X, (p : ℝ)⁻¹) - primeCorrelation X a b := by
    simp only [w, sub_div, Finset.sum_sub_distrib, one_div, primeCorrelation, correlationTerm]
  have hrem : (∑ p ∈ (primesUpTo X).filter (fun p : ℕ => ¬ R < (p : ℝ)), w p) ≤
      2 * ∑ p ∈ primesUpTo R, (p : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ p ∈ (primesUpTo X).filter (fun p : ℕ => ¬ R < (p : ℝ)), 2 * (p : ℝ)⁻¹ := by
        apply sum_le_sum
        intro p hp
        have hp0 : 0 < (p : ℝ) := by
          exact_mod_cast ((mem_primesUpTo X p).mp (mem_filter.mp hp).1).1.pos
        have hRe := (abs_le.mp ((Complex.abs_re_le_norm _).trans
          (correlationTerm_norm a b p))).1
        rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (by linarith : 1 - (correlationTerm a b p).re ≤ 2) hp0.le
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          exact (mem_primesUpTo R p).mpr
            ⟨((mem_primesUpTo X p).mp (mem_filter.mp hp).1).1, le_of_not_gt (mem_filter.mp hp).2⟩
        · intro p _ _
          positivity
  have hsplit := sum_filter_add_sum_filter_not (s := primesUpTo X)
    (fun p : ℕ => R < (p : ℝ)) w
  rw [hsum] at hsplit
  rw [rough_eq_sum]
  change (20 : ℝ) * (1 / 200) * l ≤ ∑ p ∈ (primesUpTo X).filter (fun p : ℕ => R < (p : ℝ)), w p
  change -(F) ≤ (∑ p ∈ primesUpTo X, (p : ℝ)⁻¹) - l - D at hMX
  change primeCorrelation X a b ≤ (1 / 3 : ℝ) * l + C at hlow
  change 10 * (|D| + |C| + 3 * |F|) ≤ l at hlarge
  have hlogl : Real.log l ≤ (1 / 20 : ℝ) * l := by simpa only [Real.rpow_one] using hsmall
  linarith only [hsplit, hrem, hMX, hMR, hlow, hlarge, hlogl, hlpos,
    le_abs_self D, le_abs_self C, le_abs_self F]

end

end OrdinaryV89.SeparateLow
