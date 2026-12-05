import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Oscillation.VanDerCorput
import MathGenome.Internal.HarmonicAnalysis01.AN06.Oscillation.NonstationaryBound
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set Filter intervalIntegral
open scoped Interval

namespace AN06.Oscillation

open NonstationaryBound

private theorem iteratedDerivWithin_eq_on_subinterval {n : ℕ} {a b c d : ℝ}
    {f : ℝ → ℝ} (hab : a < b) (hcd : c < d) (hsub : Icc c d ⊆ Icc a b)
    (hf : ContDiffOn ℝ n f (Icc a b)) :
    EqOn (iteratedDerivWithin n f (Icc c d)) (iteratedDerivWithin n f (Icc a b)) (Icc c d) := by
  intro t ht
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hcd) (uniqueDiffOn_Icc hab) hf ht]

/-- The sign of a continuous real function bounded away from zero is constant on an interval. -/
private theorem uniform_sign_of_abs_lower {a b μ : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hμ : 0 < μ) (hf : ContinuousOn f (Icc a b))
    (hbound : ∀ t ∈ Icc a b, μ ≤ |f t|) :
    (∀ t ∈ Icc a b, μ ≤ f t) ∨ (∀ t ∈ Icc a b, f t ≤ -μ) := by
  rcases le_abs.mp (hbound a (left_mem_Icc.mpr hab)) with ha | ha
  · left
    intro t ht
    rcases le_abs.mp (hbound t ht) with htpos | htneg
    · exact htpos
    · have hcont := hf.mono (Icc_subset_Icc_right ht.2)
      obtain ⟨x, hx, hxzero⟩ := intermediate_value_Icc' ht.1 hcont
        (show 0 ∈ Icc (f t) (f a) from ⟨by linarith, by linarith⟩)
      have hxbound := hbound x (Icc_subset_Icc_right ht.2 hx)
      rw [hxzero, abs_zero] at hxbound
      linarith
  · right
    intro t ht
    rcases le_abs.mp (hbound t ht) with htpos | htneg
    · have hcont := hf.mono (Icc_subset_Icc_right ht.2)
      obtain ⟨x, hx, hxzero⟩ := intermediate_value_Icc ht.1 hcont
        (show 0 ∈ Icc (f a) (f t) from ⟨by linarith, by linarith⟩)
      have hxbound := hbound x (Icc_subset_Icc_right ht.2 hx)
      rw [hxzero, abs_zero] at hxbound
      linarith
    · linarith

private theorem lower_slope_of_derivative {a b μ : ℝ} {g dg : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt g (dg t) t)
    (hbound : ∀ t ∈ Ioo a b, μ ≤ dg t) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → μ * (y - x) ≤ g y - g x := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  · have hsub := Ioo_subset_Ioo hx.1 hy.2
    obtain ⟨t, ht, heq⟩ := exists_hasDerivAt_eq_slope g dg hxy
      (hg.mono (Icc_subset_Icc hx.1 hy.2)) (fun z hz => hderiv z (hsub hz))
    exact (le_div_iff₀ (sub_pos.mpr hxy)).mp (heq ▸ hbound t (hsub ht))

/-- Cutting at the two threshold values leaves a short middle interval. When a
threshold lies outside the image, the corresponding cut is at an endpoint. -/
private theorem split_at_thresholds {a b μ η : ℝ} {g : ℝ → ℝ}
    (hab : a ≤ b) (hμ : 0 < μ) (hη : 0 ≤ η) (hg : ContinuousOn g (Icc a b))
    (hslope : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → μ * (y - x) ≤ g y - g x) :
    StrictMonoOn g (Icc a b) ∧
      ∃ c d : ℝ, a ≤ c ∧ c ≤ d ∧ d ≤ b ∧ d - c ≤ 2 * η / μ ∧
        (a < c → ∀ t ∈ Icc a c, η ≤ |g t|) ∧
        (d < b → ∀ t ∈ Icc d b, η ≤ |g t|) := by
  have hmono : StrictMonoOn g (Icc a b) := by
    intro x hx y hy hxy
    have h := hslope x hx y hy hxy.le
    linarith [mul_pos hμ (sub_pos.mpr hxy)]
  have hga : g a ≤ g b :=
    hmono.monotoneOn (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  let clip (v : ℝ) := min (g b) (max (g a) v)
  have hclip (v : ℝ) : clip v ∈ Icc (g a) (g b) :=
    ⟨le_min hga (le_max_left _ _), min_le_left _ _⟩
  obtain ⟨c, hc, hcval⟩ := intermediate_value_Icc hab hg (hclip (-η))
  obtain ⟨d, hd, hdval⟩ := intermediate_value_Icc hab hg (hclip η)
  have hcd : c ≤ d := by
    by_contra! hdc
    have hlt := hmono hd hc hdc
    rw [hdval, hcval] at hlt
    exact (not_lt_of_ge (min_le_min le_rfl (max_le_max le_rfl (by linarith)))) hlt
  refine ⟨hmono, c, d, hc.1, hcd, hd.2, ?_, ?_, ?_⟩
  · apply (le_div_iff₀ hμ).2
    rcases hcd.eq_or_lt with rfl | hlt
    · simp [hη]
    have hvals := hmono hc hd hlt
    have hcl : -η ≤ g c := by
      have hdb : g d ≤ g b := by rw [hdval]; exact (hclip η).2
      have hcb := hvals.trans_le hdb
      rw [hcval] at hcb ⊢
      dsimp only [clip] at hcb ⊢
      rcases min_choice (g b) (max (g a) (-η)) with heq | heq
      · exact False.elim ((ne_of_lt hcb) heq)
      · rw [heq]
        exact le_max_right _ _
    have hdu : g d ≤ η := by
      have hac : g a ≤ g c := by rw [hcval]; exact (hclip (-η)).1
      have had := hac.trans_lt hvals
      rw [hdval] at had ⊢
      dsimp only [clip] at had ⊢
      have haη : g a < η :=
        (lt_max_iff.mp (had.trans_le (min_le_right _ _))).resolve_left (lt_irrefl _)
      rw [max_eq_right haη.le]
      exact min_le_right _ _
    have hs := hslope c hc d hd hlt.le
    linarith
  · intro hac t ht
    have hlt := hmono (left_mem_Icc.mpr hab) hc hac
    rw [hcval] at hlt
    have haη : g a < -η :=
      (lt_max_iff.mp (hlt.trans_le (min_le_right _ _))).resolve_left (lt_irrefl _)
    have hcle : g c ≤ -η := by
      rw [hcval]
      dsimp only [clip]
      rw [max_eq_right haη.le]
      exact min_le_right _ _
    have htc := hmono.monotoneOn (Icc_subset_Icc_right hc.2 ht) hc ht.2
    exact le_abs.mpr (Or.inr (by linarith))
  · intro hdb t ht
    have hlt := hmono hd (right_mem_Icc.mpr hab) hdb
    have hdge : η ≤ g d := by
      rw [hdval] at hlt ⊢
      dsimp only [clip] at hlt ⊢
      rcases min_choice (g b) (max (g a) η) with heq | heq
      · exact False.elim ((ne_of_lt hlt) heq)
      · rw [heq]
        exact le_max_right _ _
    have hdt := hmono.monotoneOn hd (Icc_subset_Icc_left hd.1 ht) ht.1
    exact le_abs.mpr (Or.inl (hdge.trans hdt))

/-- A lower bound on the modulus of the derivative gives a monotone function
and a partition into two outer intervals and one short middle interval. -/
private theorem split_of_derivative {a b μ η : ℝ} {g dg : ℝ → ℝ}
    (hab : a ≤ b) (hμ : 0 < μ) (hη : 0 ≤ η) (hg : ContinuousOn g (Icc a b))
    (hdg : ContinuousOn dg (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt g (dg t) t)
    (hbound : ∀ t ∈ Icc a b, μ ≤ |dg t|) :
    (MonotoneOn g (Icc a b) ∨ AntitoneOn g (Icc a b)) ∧
      ∃ c d : ℝ, a ≤ c ∧ c ≤ d ∧ d ≤ b ∧ d - c ≤ 2 * η / μ ∧
        (a < c → ∀ t ∈ Icc a c, η ≤ |g t|) ∧
        (d < b → ∀ t ∈ Icc d b, η ≤ |g t|) := by
  rcases uniform_sign_of_abs_lower hab hμ hdg hbound with hpos | hneg
  · obtain ⟨hmono, hparts⟩ := split_at_thresholds hab hμ hη hg
      (lower_slope_of_derivative hg hderiv (fun t ht => hpos t (Ioo_subset_Icc_self ht)))
    exact ⟨Or.inl hmono.monotoneOn, hparts⟩
  · have hderiv' (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt (fun x => -g x) (-dg t) t :=
      (hderiv t ht).neg
    obtain ⟨hmono, hparts⟩ := split_at_thresholds hab hμ hη hg.neg
      (lower_slope_of_derivative hg.neg hderiv' (fun t ht => by
        have := hneg t (Ioo_subset_Icc_self ht)
        linarith))
    refine ⟨Or.inr (fun x hx y hy hxy => ?_), ?_⟩
    · exact neg_le_neg_iff.mp (hmono.monotoneOn hx hy hxy)
    · simpa only [Pi.neg_apply, abs_neg] using hparts

private noncomputable def amplitudeSize (u : ℝ → ℂ) (a b : ℝ) : ℝ :=
  intervalSupNorm u a b + (∫ t in a..b, ‖derivWithin u (Icc a b) t‖)

private theorem supNorm_le_amplitudeSize {u : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) :
    intervalSupNorm u a b ≤ amplitudeSize u a b :=
  le_add_of_nonneg_right (integral_nonneg_of_forall hab (fun _ => norm_nonneg _))

private theorem amplitudeSize_nonneg {u : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hu : ContinuousOn u (Icc a b)) : 0 ≤ amplitudeSize u a b :=
  (norm_nonneg _).trans ((hu.norm.le_sSup_image_Icc (left_mem_Icc.mpr hab)).trans
    (supNorm_le_amplitudeSize hab))

private theorem amplitudeSize_mono {u : ℝ → ℂ} {a b c d : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hu : ContDiffOn ℝ 1 u (Icc a b)) :
    amplitudeSize u c d ≤ amplitudeSize u a b := by
  have hsub := Icc_subset_Icc hac hdb
  have hsup : intervalSupNorm u c d ≤ intervalSupNorm u a b := by
    apply csSup_le ((nonempty_Icc.mpr hcd).image _)
    rintro _ ⟨t, ht, rfl⟩
    exact hu.continuousOn.norm.le_sSup_image_Icc (hsub ht)
  refine add_le_add hsup ?_
  rcases hcd.eq_or_lt with rfl | hcd
  · rw [integral_same]
    exact integral_nonneg_of_forall (hac.trans hdb) (fun _ => norm_nonneg _)
  · have hab : a < b := hac.trans_lt (hcd.trans_le hdb)
    have hcont := hu.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
    rw [show (∫ t in c..d, ‖derivWithin u (Icc c d) t‖) =
        (∫ t in c..d, ‖derivWithin u (Icc a b) t‖) by
      apply integral_congr
      rw [uIcc_of_le hcd.le]
      intro t ht
      change ‖derivWithin u (Icc c d) t‖ = ‖derivWithin u (Icc a b) t‖
      rw [derivWithin_subset hsub (uniqueDiffOn_Icc hcd t ht)
        (hu.differentiableOn (by norm_num) t (hsub ht))]
    ]
    exact integral_mono_interval hac hcd.le hdb
      (Eventually.of_forall (fun _ => norm_nonneg _))
      (hcont.norm.intervalIntegrable_of_Icc hab.le)

/-- Induct on the derivative order with the decay length fixed by
`|freq| * μ * r^(n+1) = 1`. Order one uses the monotone estimate. -/
private theorem van_der_corput_scaled (n : ℕ) :
    ∀ (a b : ℝ) (φ : ℝ → ℝ) (u : ℝ → ℂ) (μ freq r : ℝ),
      a ≤ b →
      ContDiffOn ℝ (n + 1 : ℕ) φ (Icc a b) →
      ContDiffOn ℝ 2 φ (Icc a b) →
      ContDiffOn ℝ 1 u (Icc a b) →
      0 < μ → freq ≠ 0 → 0 < r → |freq| * μ * r ^ (n + 1) = 1 →
      (a < b → ∀ t ∈ Icc a b, μ ≤ |iteratedDerivWithin (n + 1) φ (Icc a b) t|) →
      (n = 0 → MonotoneOn (derivWithin φ (Icc a b)) (Icc a b) ∨
        AntitoneOn (derivWithin φ (Icc a b)) (Icc a b)) →
      ‖∫ t in a..b, Complex.exp (Complex.I * (freq : ℂ) * (φ t : ℂ)) * u t‖ ≤
        3 ^ (n + 1) * r * amplitudeSize u a b := by
  induction n with
  | zero =>
    intro a b φ u μ freq r hab hφ hφ₂ hu hμ hfreq hr hscale hbound hmono
    have hbound' : a < b → ∀ t ∈ Icc a b, μ ≤ |derivWithin φ (Icc a b) t| := by
      simpa only [Nat.zero_add, iteratedDerivWithin_one] using hbound
    have hsize : 0 ≤ ∫ t in a..b, ‖derivWithin u (Icc a b) t‖ :=
      integral_nonneg_of_forall hab (fun _ => norm_nonneg _)
    have hr' : (|freq| * μ)⁻¹ = r := by
      have h := (eq_div_iff (mul_ne_zero (abs_ne_zero.mpr hfreq) hμ.ne')).2
        (show r * (|freq| * μ) = 1 by simpa only [Nat.zero_add, pow_one, mul_comm r] using hscale)
      simpa only [one_div] using h.symm
    calc
      _ ≤ (3 * intervalSupNorm u a b + (∫ t in a..b, ‖derivWithin u (Icc a b) t‖)) /
          (|freq| * μ) :=
        nonstationary_bound_of_monotone a b φ u μ freq hab hφ₂ hu hμ hbound' hfreq (hmono rfl)
      _ ≤ (3 * amplitudeSize u a b) / (|freq| * μ) := by
        apply div_le_div_of_nonneg_right _ (mul_nonneg (abs_nonneg _) hμ.le)
        unfold amplitudeSize
        linarith
      _ = _ := by rw [div_eq_mul_inv, hr', Nat.zero_add, pow_one]; ring
  | succ n ih =>
    intro a b φ u μ freq r hab hφ hφ₂ hu hμ hfreq hr hscale hbound _
    have hM := amplitudeSize_nonneg hab hu.continuousOn
    rcases hab.eq_or_lt with rfl | hab
    · simp only [integral_same, norm_zero]
      positivity
    let g := iteratedDerivWithin (n + 1) φ (Icc a b)
    let dg := iteratedDerivWithin (n + 2) φ (Icc a b)
    have hs := uniqueDiffOn_Icc hab
    have hφprev : ContDiffOn ℝ (n + 1 : ℕ) φ (Icc a b) :=
      hφ.of_le (by exact_mod_cast Nat.le_succ (n + 1))
    have hg : ContinuousOn g (Icc a b) := hφprev.continuousOn_iteratedDerivWithin le_rfl hs
    have hdg : ContinuousOn dg (Icc a b) := hφ.continuousOn_iteratedDerivWithin le_rfl hs
    have hderiv (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt g (dg t) t := by
      have hd := hφ.differentiableOn_iteratedDerivWithin
        (Nat.cast_lt.mpr (Nat.lt_succ_self (n + 1)))
        hs t (Ioo_subset_Icc_self ht)
      rw [show dg = derivWithin g (Icc a b) from iteratedDerivWithin_succ]
      exact hd.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    let η := μ * r
    have hη : 0 < η := mul_pos hμ hr
    have hscale' : |freq| * η * r ^ (n + 1) = 1 := by
      calc
        _ = |freq| * μ * r ^ (n + 2) := by dsimp [η]; rw [pow_succ r (n + 1)]; ring
        _ = 1 := hscale
    obtain ⟨hmono, c, d, hac, hcd, hdb, hshort, hleft, hright⟩ :=
      split_of_derivative hab.le hμ hη.le hg hdg hderiv (hbound hab)
    let f : ℝ → ℂ := fun t => Complex.exp (Complex.I * (freq : ℂ) * (φ t : ℂ)) * u t
    have hf : ContinuousOn f (Icc a b) :=
      (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          hφ.continuousOn))).mul hu.continuousOn
    have outer {x y : ℝ} (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b)
        (hlower : x < y → ∀ t ∈ Icc x y, η ≤ |g t|) :
        ‖∫ t in x..y, f t‖ ≤ 3 ^ (n + 1) * r * amplitudeSize u a b := by
      have hsub := Icc_subset_Icc hax hyb
      rcases hxy.eq_or_lt with rfl | hxy
      · simp only [integral_same, norm_zero]
        positivity
      have heq := iteratedDerivWithin_eq_on_subinterval hab hxy hsub hφprev
      have hgrad (_ : x < y) (t : ℝ) (ht : t ∈ Icc x y) :
          η ≤ |iteratedDerivWithin (n + 1) φ (Icc x y) t| := by
        rw [heq ht]
        exact hlower hxy t ht
      have hmon (hn : n = 0) :
          MonotoneOn (derivWithin φ (Icc x y)) (Icc x y) ∨
            AntitoneOn (derivWithin φ (Icc x y)) (Icc x y) := by
        have hgrestr : EqOn (derivWithin φ (Icc x y)) g (Icc x y) := by
          intro t ht
          simpa only [g, hn, Nat.zero_add, iteratedDerivWithin_one] using heq ht
        rcases hmono with hinc | hdec
        · exact Or.inl ((hinc.mono hsub).congr hgrestr.symm)
        · exact Or.inr ((hdec.mono hsub).congr hgrestr.symm)
      exact (ih x y φ u η freq r hxy.le (hφprev.mono hsub) (hφ₂.mono hsub)
        (hu.mono hsub) hη hfreq hr hscale' hgrad hmon).trans
          (mul_le_mul_of_nonneg_left (amplitudeSize_mono hax hxy.le hyb hu) (by positivity))
    have hmiddle : ‖∫ t in c..d, f t‖ ≤ 2 * r * amplitudeSize u a b := by
      have hp (t : ℝ) (ht : t ∈ Ι c d) : ‖f t‖ ≤ amplitudeSize u a b := by
        rw [uIoc_of_le hcd] at ht
        have hexp : ‖Complex.exp (Complex.I * (freq : ℂ) * (φ t : ℂ))‖ = 1 := by
          simpa only [mul_assoc, Complex.ofReal_mul] using Complex.norm_exp_I_mul_ofReal (freq * φ t)
        change ‖Complex.exp (Complex.I * (freq : ℂ) * (φ t : ℂ)) * u t‖ ≤ _
        rw [norm_mul, hexp, one_mul]
        exact (hu.continuousOn.norm.le_sSup_image_Icc
          (Icc_subset_Icc hac hdb (Ioc_subset_Icc_self ht))).trans (supNorm_le_amplitudeSize hab.le)
      have hlen : d - c ≤ 2 * r := hshort.trans_eq (by
        dsimp [η]
        field_simp [hμ.ne'])
      exact (norm_integral_le_of_norm_le_const hp).trans (by
        rw [abs_of_nonneg (sub_nonneg.mpr hcd), mul_comm]
        exact mul_le_mul_of_nonneg_right hlen hM)
    have hint {x y : ℝ} (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
        IntervalIntegrable f MeasureTheory.volume x y :=
      (hf.mono (Icc_subset_Icc hax hyb)).intervalIntegrable_of_Icc hxy
    have hsum : (∫ t in a..c, f t) + (∫ t in c..d, f t) + (∫ t in d..b, f t) =
        ∫ t in a..b, f t := by
      rw [integral_add_adjacent_intervals (hint le_rfl hac (hcd.trans hdb)) (hint hac hcd hdb)]
      exact integral_add_adjacent_intervals (hint le_rfl (hac.trans hcd) hdb)
        (hint (hac.trans hcd) hdb le_rfl)
    have hC : (2 : ℝ) ≤ 3 ^ (n + 1) := by
      rw [pow_succ]
      have h := one_le_pow₀ (show (1 : ℝ) ≤ 3 by norm_num) (n := n)
      linarith
    change ‖∫ t in a..b, f t‖ ≤ _
    rw [← hsum]
    calc
      _ ≤ ‖∫ t in a..c, f t‖ + ‖∫ t in c..d, f t‖ + ‖∫ t in d..b, f t‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 3 ^ (n + 1) * r * amplitudeSize u a b + 2 * r * amplitudeSize u a b +
          3 ^ (n + 1) * r * amplitudeSize u a b :=
        add_le_add (add_le_add (outer le_rfl hac (hcd.trans hdb) hleft) hmiddle)
          (outer (hac.trans hcd) hdb le_rfl hright)
      _ = (2 * 3 ^ (n + 1) + 2) * (r * amplitudeSize u a b) := by ring
      _ ≤ 3 ^ (n + 2) * (r * amplitudeSize u a b) :=
        mul_le_mul_of_nonneg_right (by rw [pow_succ (3 : ℝ) (n + 1)]; linarith) (by positivity)
      _ = _ := by ring

/-- The higher derivative van der Corput estimate on a compact interval. -/
theorem van_der_corput : Specs.AN06.Oscillation.van_der_corput_type := by
  intro k hk
  refine ⟨3 ^ k, by positivity, ?_⟩
  intro a b φ u μ freq hab hφ hu hμ hbound hfreq
  have hbase : 0 < |freq| * μ := mul_pos (abs_pos.mpr hfreq) hμ
  let r : ℝ := (|freq| * μ) ^ (-(1 / (k : ℝ)))
  have hr : 0 < r := Real.rpow_pos_of_pos hbase _
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hscale : |freq| * μ * r ^ k = 1 := by
    dsimp [r]
    rw [← Real.rpow_mul_natCast hbase.le, show -(1 / (k : ℝ)) * (k : ℝ) = -1 by
      field_simp, Real.rpow_neg_one, mul_inv_cancel₀ hbase.ne']
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 2 := ⟨k - 2, by omega⟩
  have hφ₂ : ContDiffOn ℝ 2 φ (Icc a b) := hφ.of_le (by exact_mod_cast hk)
  exact van_der_corput_scaled (n + 1) a b φ u μ freq r hab hφ hφ₂ hu hμ hfreq hr
    hscale hbound (by omega)

end AN06.Oscillation
