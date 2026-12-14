import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Lengths
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Base

open Filter MeasureTheory
open scoped Topology ENNReal

namespace LocalUniformity.Lengths

theorem length_sup_eq_Icc : LengthsSpec.lengthSupIccStatement := by
  intro b f M X hM hb
  have hsets : {H | M ≤ H ∧ Admissible b X H} = Set.Icc M X := by
    ext H
    change (M ≤ H ∧ Admissible b X H) ↔ M ≤ H ∧ H ≤ X
    exact ⟨fun h => ⟨h.1, h.2.1.2⟩,
      fun h => ⟨h.1, ⟨hM.trans_le h.1, h.2⟩, hb.trans h.1⟩⟩
  rw [lengthSup, hsets]

theorem uniform_vanishes_on : LengthsSpec.uniformVanishesOnStatement := by
  intro b f hn
  constructor
  · intro h ε hε
    obtain ⟨X₀, H₀, h₀⟩ := h ε hε
    refine ⟨max X₀ H₀, ?_⟩
    rintro ⟨X, H⟩ had hmin
    rw [abs_of_nonneg (hn X H had)]
    exact h₀ X H (le_min_iff.mp ((le_max_left _ _).trans hmin)).1
      (le_min_iff.mp ((le_max_right _ _).trans hmin)).2 had
  · intro h ε hε
    obtain ⟨M, hM⟩ := h ε hε
    refine ⟨M, M, fun X H hX hH had => ?_⟩
    have hh := hM (X, H) had (le_min hX hH)
    simpa only [abs_of_nonneg (hn X H had)] using hh

theorem cofinal_threshold : LengthsSpec.cofinalThresholdStatement := by
  intro b c f
  suffices transfer : ∀ b c : ℝ, UniformVanishes b f → UniformVanishes c f from
    ⟨transfer b c, transfer c b⟩
  intro b c h ε hε
  obtain ⟨X₀, H₀, h₀⟩ := h ε hε
  refine ⟨X₀, max H₀ b, fun X H hX hH h => ?_⟩
  exact h₀ X H hX ((le_max_left _ _).trans hH) ⟨h.1, (le_max_right _ _).trans hH⟩

theorem bad_lengths : LengthsSpec.badLengthsStatement := by
  classical
  intro b f h
  unfold UniformVanishes at h
  push Not at h
  obtain ⟨ε, hε, h⟩ := h
  choose X H hX hH had hbad using h
  -- Increase each threshold by one at each step, so both coordinates diverge.
  let p : ℕ → ℝ × ℝ := Nat.rec (X 0 0, H 0 0) fun _ prev =>
    (X (prev.1 + 1) (prev.2 + 1), H (prev.1 + 1) (prev.2 + 1))
  have hstepX (n : ℕ) : (p n).1 + 1 ≤ (p (n+1)).1 := hX _ _
  have hstepH (n : ℕ) : (p n).2 + 1 ≤ (p (n+1)).2 := hH _ _
  have ht {u : ℕ → ℝ} (hs : ∀ n, u n + 1 ≤ u (n+1)) : Tendsto u atTop atTop := by
    have hlinear (n : ℕ) : u 0 + n ≤ u n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ]
        linarith [hs n]
    exact tendsto_atTop_mono hlinear (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  refine ⟨ε, hε, fun n => (p n).1, fun n => (p n).2,
    strictMono_nat_of_lt_succ (fun n => by linarith [hstepX n]),
    strictMono_nat_of_lt_succ (fun n => by linarith [hstepH n]),
    ht hstepX, ht hstepH, ?_⟩
  rintro (_ | n)
  · exact ⟨had _ _, hbad _ _⟩
  · exact ⟨had _ _, hbad _ _⟩

private theorem tendsto_zero_of_eventually_nonneg {ι : Type*} {l : Filter ι} {u : ι → ℝ}
    (hn : ∀ᶠ i in l, 0 ≤ u i) (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, u i < ε) :
    Tendsto u l (𝓝 0) :=
  tendsto_order.2 ⟨fun _ h => hn.mono fun _ hi => h.trans_le hi, hu⟩

theorem bad_subsequence : LengthsSpec.badSubsequenceStatement := by
  intro u hn hu
  have h : ¬ ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, u j < ε :=
    fun h => hu (tendsto_zero_of_eventually_nonneg hn h)
  push Not at h
  obtain ⟨ε, hε, hfreq⟩ := h
  exact ⟨ε, hε, extraction_of_frequently_atTop hfreq⟩

private theorem admissible_self {b X : ℝ} (h : 0 < X) (hb : b ≤ X) :
    Admissible b X X := ⟨⟨h, le_rfl⟩, hb⟩

private theorem bdd_length_values {b C : ℝ} {f : ℝ → ℝ → ℝ}
    (hb : ∀ X H, Admissible b X H → f X H ≤ C) (M X : ℝ) :
    BddAbove (f X '' {H | M ≤ H ∧ Admissible b X H}) :=
  ⟨C, by rintro _ ⟨H, ⟨_, hH⟩, rfl⟩; exact hb X H hH⟩

private theorem le_lengthSup {b C M X H : ℝ} {f : ℝ → ℝ → ℝ}
    (hb : ∀ X H, Admissible b X H → f X H ≤ C) (hM : M ≤ H) (hH : Admissible b X H) :
    f X H ≤ lengthSup b f M X :=
  le_csSup (bdd_length_values hb M X) ⟨H, ⟨hM, hH⟩, rfl⟩

private theorem lengthSup_le {b M X a : ℝ} {f : ℝ → ℝ → ℝ}
    (hM : M ≤ X) (hX : Admissible b X X)
    (ha : ∀ H, M ≤ H → Admissible b X H → f X H ≤ a) :
    lengthSup b f M X ≤ a := by
  refine csSup_le (s := f X '' {H | M ≤ H ∧ Admissible b X H})
    ⟨f X X, X, ⟨hM, hX⟩, rfl⟩ ?_
  rintro _ ⟨H, ⟨h₁, h₂⟩, rfl⟩
  exact ha H h₁ h₂

theorem length_quantifiers : LengthsSpec.lengthQuantifiersStatement := by
  classical
  intro b f C hn hb
  have window_nonneg {M X : ℝ} (hM : M ≤ X) (hX : Admissible b X X) :
      0 ≤ lengthSup b f M X :=
    (hn X X hX).trans (le_lengthSup hb hM hX)
  have window_bounds (M : ℝ) :
      (∀ᶠ X in atTop, 0 ≤ lengthSup b f M X) ∧
      (∀ᶠ X in atTop, lengthSup b f M X ≤ C) := by
    have h : ∀ᶠ X in atTop, M ≤ X ∧ Admissible b X X := by
      filter_upwards [eventually_ge_atTop M, eventually_gt_atTop (0 : ℝ),
        eventually_ge_atTop b] with X hM hX hbX
      exact ⟨hM, admissible_self hX hbX⟩
    exact ⟨h.mono fun _ hx => window_nonneg hx.1 hx.2,
      h.mono fun X hx => lengthSup_le hx.1 hx.2 (fun H _ hH => hb X H hH)⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h X H hX hH had
    refine tendsto_zero_of_eventually_nonneg (had.mono fun j hj => hn (X j) (H j) hj) ?_
    intro ε hε
    obtain ⟨X₀, H₀, h₀⟩ := h ε hε
    filter_upwards [hX.eventually_ge_atTop X₀, hH.eventually_ge_atTop H₀, had] with j hx hh ha
    exact h₀ (X j) (H j) hx hh ha
  · intro h
    by_contra hfail
    obtain ⟨ε, hε, X, H, _, _, hX, hH, hbad⟩ := bad_lengths b f hfail
    have ht := h X H hX hH (Eventually.of_forall fun j => (hbad j).1)
    obtain ⟨j, hj⟩ := ((tendsto_order.1 ht).2 ε hε).exists
    exact (not_lt_of_ge (hbad j).2) hj
  · intro h L _ hL had
    have hSelf : ∀ᶠ X : ℝ in atTop, Admissible b X X := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop b] with X hX hbX
      exact admissible_self hX hbX
    refine tendsto_zero_of_eventually_nonneg ?_ ?_
    · filter_upwards [had, hSelf] with X hx hs
      exact window_nonneg hx hs
    · intro ε hε
      obtain ⟨X₀, H₀, h₀⟩ := h (ε / 2) (by positivity)
      filter_upwards [eventually_ge_atTop X₀, hL.eventually_ge_atTop H₀, had, hSelf]
        with X hx hLx ha hs
      exact (lengthSup_le ha hs (fun H hH hA =>
        (h₀ X H hx (hLx.trans hH) hA).le)).trans_lt (by linarith)
  · intro h
    by_contra hfail
    obtain ⟨ε, hε, X, H, hXm, _, hX, hH, hbad⟩ := bad_lengths b f hfail
    -- Prescribe the witness lengths on the selected centres and use X elsewhere on the tail.
    let L (x : ℝ) : ℝ := if hx : ∃ j, X j = x then H (Classical.choose hx) else max 1 x
    have hLX (j : ℕ) : L (X j) = H j := by
      have hx : ∃ k, X k = X j := ⟨j, rfl⟩
      simp only [L, dite_eq_left hx, hXm.injective (Classical.choose_spec hx)]
    have hpos (x : ℝ) : 0 < L x := by
      by_cases hx : ∃ j, X j = x
      · simp only [L, dite_eq_left hx]
        exact (hbad _).1.1.1
      · simp only [L, dite_eq_right hx]
        exact zero_lt_one.trans_le (le_max_left _ _)
    have hdiv : Tendsto L atTop atTop := by
      apply tendsto_atTop.2
      intro R
      obtain ⟨n, hn⟩ := eventually_atTop.1 (hH.eventually_ge_atTop R)
      filter_upwards [eventually_ge_atTop (max R (X n))] with x hx
      by_cases he : ∃ j, X j = x
      · obtain ⟨j, rfl⟩ := he
        rw [hLX]
        exact hn j (hXm.le_iff_le.mp ((le_max_right _ _).trans hx))
      · simp only [L, dite_eq_right he]
        exact (le_max_left _ _).trans (hx.trans (le_max_right _ _))
    have had : ∀ᶠ x in atTop, L x ≤ x := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      by_cases he : ∃ j, X j = x
      · obtain ⟨j, rfl⟩ := he
        rw [hLX]
        exact (hbad j).1.1.2
      · simp only [L, dite_eq_right he, max_eq_right hx, le_rfl]
    have ht := (h L hpos hdiv had).comp hX
    obtain ⟨j, hj⟩ := ((tendsto_order.1 ht).2 ε hε).exists
    change lengthSup b f (L (X j)) (X j) < ε at hj
    rw [hLX] at hj
    exact (not_lt_of_ge ((hbad j).2.trans (le_lengthSup hb le_rfl (hbad j).1))) hj
  · intro h
    have hco (M : ℝ) : (atTop : Filter ℝ).IsCoboundedUnder (· ≤ ·) (lengthSup b f M) :=
      .of_frequently_ge (window_bounds M).1.frequently
    have hbd (M : ℝ) : (atTop : Filter ℝ).IsBoundedUnder (· ≤ ·) (lengthSup b f M) :=
      isBoundedUnder_of_eventually_le (window_bounds M).2
    refine tendsto_zero_of_eventually_nonneg (Eventually.of_forall fun M => ?_) ?_
    · refine le_limsup_of_le (hbd M) fun a ha => ?_
      obtain ⟨_, h₁, h₂⟩ := ((window_bounds M).1.and ha).exists
      exact h₁.trans h₂
    · intro ε hε
      obtain ⟨X₀, H₀, h₀⟩ := h (ε / 2) (by positivity)
      filter_upwards [eventually_ge_atTop H₀] with M hM
      refine (limsup_le_of_le (hco M) ?_).trans_lt (show ε / 2 < ε by linarith)
      filter_upwards [eventually_ge_atTop M, eventually_ge_atTop X₀,
        eventually_gt_atTop (0 : ℝ), eventually_ge_atTop b] with X hMX hX₀ hX hbX
      exact lengthSup_le hMX (admissible_self hX hbX) fun H hMH hH =>
        (h₀ X H hX₀ (hM.trans hMH) hH).le
  · intro h ε hε
    obtain ⟨M, hM⟩ := ((tendsto_order.1 h).2 ε hε).exists
    have hbd := isBoundedUnder_of_eventually_le (window_bounds M).2
    obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hM hbd)
    exact ⟨X₀, M, fun X H hx hh ha => (le_lengthSup hb hh ha).trans_lt (hX₀ X hx)⟩

theorem interval_card : LengthsSpec.intervalCardStatement := by
  intro J hJ
  have hf : Int.floor J.v ≤ Int.floor (J.v + J.length) :=
    Int.floor_mono (by linarith)
  have hcard : (J.integers.card : ℝ) =
      (Int.floor (J.v + J.length) : ℝ) - (Int.floor J.v : ℝ) := by
    have h := Int.card_Ioc_of_le _ _ hf
    unfold ShortInterval.integers
    exact_mod_cast h
  rw [hcard, abs_lt]
  constructor <;> linarith [Int.floor_le J.v, Int.floor_le (J.v + J.length),
    Int.lt_floor_add_one J.v, Int.lt_floor_add_one (J.v + J.length)]

theorem normalization : LengthsSpec.normalizationStatement := by
  intro J a C hJ hC ha
  dsimp only
  let N := J.integers.card
  let S := ∑ n ∈ J.integers, a n
  have hS : ‖S‖ ≤ (N : ℝ) * C := calc
    _ ≤ ∑ n ∈ J.integers, ‖a n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ J.integers, C := Finset.sum_le_sum ha
    _ = _ := by simp [N]
  have hfactor : |(N : ℝ) / J.length - 1| ≤ 1 / J.length := by
    have hOne : (1 : ℝ) = J.length / J.length := (div_self hJ.ne').symm
    conv_lhs => rw [hOne]
    rw [← sub_div, abs_div, abs_of_pos hJ]
    exact div_le_div_of_nonneg_right (interval_card J hJ.le).le hJ.le
  have hav : J.average a = S / (J.length : ℂ) := unweighted_average J a
  change _ = (N : ℂ) / _ * (S / (N : ℂ)) ∧
    |(N : ℝ) / J.length - 1| ≤ 1 / J.length ∧ ‖J.average a - S / (N : ℂ)‖ ≤ _
  by_cases hN : N = 0
  · have hS₀ : S = 0 := norm_le_zero_iff.mp (by simpa [hN] using hS)
    refine ⟨by simp [hav, hS₀], hfactor, ?_⟩
    simpa [hav, hS₀] using div_nonneg hC hJ.le
  · have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hmul : J.average a = (N : ℂ) / (J.length : ℂ) * (S / (N : ℂ)) := by
      rw [hav]
      have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      field_simp
    refine ⟨hmul, hfactor, ?_⟩
    have hm : ‖S / (N : ℂ)‖ ≤ C := by
      rw [norm_div, Complex.norm_natCast, div_le_iff₀ hNp, mul_comm]
      exact hS
    have hf : ‖(N : ℂ) / (J.length : ℂ) - 1‖ = |(N : ℝ) / J.length - 1| := by
      simpa only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast,
        Complex.ofReal_one, Real.norm_eq_abs] using
        Complex.norm_real ((N : ℝ) / J.length - 1)
    rw [hmul, ← sub_one_mul, norm_mul, hf]
    exact (mul_le_mul hfactor hm (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem holder : LengthsSpec.holderStatement := by
  intro α _ μ p q hpq f g hf hg
  exact integral_mul_norm_le_Lp_mul_Lq hpq hf hg

theorem cauchy_schwarz : LengthsSpec.cauchySchwarzStatement := by
  intro α _ μ f g hf hg
  have htwo : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hcast : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have h := holder μ 2 2 htwo f g (hcast.symm ▸ hf) (hcast.symm ▸ hg)
  simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using h

theorem lp_triangle : LengthsSpec.lpTriangleStatement := by
  intro α _ μ p f g hp hf _
  exact lpNorm_add_le hf hp

theorem jensen : LengthsSpec.jensenStatement := by
  intro α _ μ _ s φ f hφ hc hs hfs hfi hgi
  exact hφ.map_integral_le hc hs hfs hfi hgi

theorem jensen_supporting_line : LengthsSpec.jensenSupportingLineStatement := by
  intro α _ μ _ φ f slope hf hg hline
  let m := ∫ x, f x ∂μ
  have hd : Integrable (fun x => slope * (f x - m)) μ :=
    (hf.sub (integrable_const m)).const_mul slope
  have ha : Integrable (fun x => φ m + slope * (f x - m)) μ :=
    (integrable_const (φ m)).add hd
  have hi := integral_mono_ae ha hg hline
  calc
    φ m = ∫ x, φ m + slope * (f x - m) ∂μ := by
      rw [integral_add (integrable_const (φ m)) hd, integral_const_mul,
        integral_sub hf (integrable_const m)]
      simp [← show m = ∫ x, f x ∂μ from rfl]
    _ ≤ ∫ x, φ (f x) ∂μ := hi

theorem markov : LengthsSpec.markovStatement := by
  intro α _ μ Y t hY hn ht
  rw [le_div_iff₀ ht, mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg hn hY t

end LocalUniformity.Lengths
