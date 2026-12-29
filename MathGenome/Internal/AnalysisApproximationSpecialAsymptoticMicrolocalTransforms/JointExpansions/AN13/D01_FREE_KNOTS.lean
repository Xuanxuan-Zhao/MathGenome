import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.D01_FREE_KNOTS
open Set MeasureTheory
namespace JointExpansions.FreeKnots

private theorem constructSteps {f V : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hv : ContinuousOn V (Icc 0 1))
    (control : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → |f y - f x| ≤ V y - V x)
    (d : ℝ) (hd : 0 ≤ d) (n : ℕ) (hn : 1 ≤ n)
    (a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) (budget : V 1 - V a ≤ n*d) :
    ∃ g, Steps n a 1 g ∧ ∀ x ∈ Icc a 1, |f x - g x| ≤ d/2 := by
  have monoV : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → V x ≤ V y := by
    intro x y hx hxy hy
    exact sub_nonneg.mp ((abs_nonneg _).trans (control x y hx hxy hy))
  have mid : ∀ u v, 0 ≤ u → u < v → v ≤ 1 → V v - V u ≤ d →
      ∃ c, ∀ x ∈ Icc u v, |f x - c| ≤ d/2 := by
    intro u v hu huv hv1 h
    have hc := hf.mono (Icc_subset_Icc hu hv1)
    obtain ⟨p,hp,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr huv.le) hc
    obtain ⟨q,hq,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr huv.le) hc
    have osc : f q - f p ≤ d := by
      rcases le_total p q with hpq | hqp
      · have h₁ := monoV u p hu hp.1 (hp.2.trans hv1)
        have h₂ := monoV q v (hu.trans hq.1) hq.2 hv1
        linarith [(abs_le.mp (control p q (hu.trans hp.1) hpq (hq.2.trans hv1))).2]
      · have h₁ := monoV u q hu hq.1 (hq.2.trans hv1)
        have h₂ := monoV p v (hu.trans hp.1) hp.2 hv1
        linarith [(abs_le.mp (control q p (hu.trans hq.1) hqp (hp.2.trans hv1))).1]
    refine ⟨(f p + f q)/2, fun x hx => ?_⟩
    have lo : f p ≤ f x := hmin hx
    have hi : f x ≤ f q := hmax hx
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    by_cases small : V 1 - V a ≤ d
    · obtain ⟨c,hc⟩ := mid a 1 ha ha1 le_rfl small
      exact ⟨fun _ => c, .single hn ha1 (c := c) (by intros; rfl), hc⟩
    push_cast at budget
    have hnd : 0 < (n : ℝ)*d := by linarith
    have hn' : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hnd)
    have hd' : 0 < d := hd.lt_of_ne (by rintro h; rw [← h] at hnd; simp at hnd)
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc ha1.le
      (hv.mono (Icc_subset_Icc ha le_rfl))
      (show V a + d ∈ Icc (V a) (V 1) from ⟨by linarith, by linarith⟩)
    have hat := ht.1.lt_of_ne (by intro e; rw [← e] at he; linarith)
    have ht1 := ht.2.lt_of_ne (by intro e; rw [e] at he; linarith)
    obtain ⟨c,hc⟩ := mid a t ha hat ht.2 (by linarith)
    obtain ⟨k,hk,err⟩ := ih hn' t (ha.trans ht.1) ht1 (by linarith)
    refine ⟨fun x => if x < t then c else k x,
      .split hat ht1 (c := c) (fun x hx => ite_eq_left hx.2)
        (fun x hx => ite_eq_right (not_lt.mpr hx.1)) hk, ?_⟩
    intro x hx
    dsimp
    split
    · next h => exact hc x ⟨hx.1,h.le⟩
    · next h => exact err x ⟨le_of_not_gt h,hx.2⟩

private theorem length_bound {a b c r : ℝ} (hab : a < b)
    (h : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ico a b → |x - c| ≤ r) :
    b - a ≤ 2*r := by
  have he : (fun x => max |x - c| r) =ᵐ[volume.restrict (Icc a b)] (fun _ => r) := by
    rw [← restrict_Ico_eq_restrict_Icc]
    apply (ae_restrict_iff' measurableSet_Ico).mpr
    filter_upwards [h] with x hx using fun hmem => max_eq_right (hx hmem)
  have H := Measure.eqOn_Icc_of_ae_eq volume hab.ne he
    (by fun_prop) continuousOn_const
  have ha : max |a - c| r = r := H (left_mem_Icc.mpr hab.le)
  have hb : max |b - c| r = r := H (right_mem_Icc.mpr hab.le)
  linarith [(abs_le.mp (max_eq_right_iff.mp ha)).1, (abs_le.mp (max_eq_right_iff.mp hb)).2]

private theorem total_length {a b r : ℝ} {n : ℕ} {g : ℝ → ℝ}
    (hs : Steps n a b g)
    (h : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Icc a b → |x - g x| ≤ r) :
    b - a ≤ n*(2*r) := by
  induction hs with
  | @single n a b c g hn hab hg =>
    have hl : b - a ≤ 2*r := by
      apply length_bound (c := c) hab
      filter_upwards [h] with x hx
      intro hx'
      have hm : x ∈ Icc a b := ⟨hx'.1,hx'.2.le⟩
      rw [← hg x hm]
      exact hx hm
    exact hl.trans (le_mul_of_one_le_left (by linarith) (by exact_mod_cast hn))
  | @split n a t b c g k hat htb left right tail ih =>
    have hl : t - a ≤ 2*r := by
      apply length_bound (c := c) hat
      filter_upwards [h] with x hx
      intro hx'
      rw [← left x hx']
      exact hx ⟨hx'.1,(hx'.2.trans htb).le⟩
    have hr : b - t ≤ n*(2*r) := by
      apply ih
      filter_upwards [h] with x hx
      intro hx'
      rw [← right hx']
      exact hx ⟨hat.le.trans hx'.1,hx'.2⟩
    push_cast
    linarith

private theorem upper (n : ℕ) (hn : 1 ≤ n) (f : ℝ → ℝ)
    (hf : AbsolutelyContinuousOnInterval f 0 1) :
    ∃ g, Steps n 0 1 g ∧ ∀ x ∈ Icc (0 : ℝ) 1,
      |f x - g x| ≤ (∫ t in (0 : ℝ)..1, |deriv f t|) / (2*n) := by
  let V := fun x => ∫ t in (0 : ℝ)..x, |deriv f t|
  have hi := hf.intervalIntegrable_deriv.abs
  have hv : ContinuousOn V (Icc 0 1) := by
    rw [← uIcc_of_le zero_le_one]
    exact (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn
  have ctrl : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → |f y - f x| ≤ V y - V x := by
    intro x y hx hxy hy
    have sub : uIcc x y ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le hxy, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc hx hy
    have sub' : uIcc 0 x ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le hx, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl (hxy.trans hy)
    have eq : V x + (∫ t in x..y, |deriv f t|) = V y :=
      intervalIntegral.integral_add_adjacent_intervals (hi.mono_set sub') (hi.mono_set sub)
    rw [← (hf.mono sub).integral_deriv_eq_sub, ← eq, add_sub_cancel_left]
    exact intervalIntegral.abs_integral_le_integral_abs hxy
  have h0 : V 0 = 0 := by simp [V]
  have h1 : 0 ≤ V 1 := by linarith [ctrl 0 1 le_rfl zero_le_one le_rfl, abs_nonneg (f 1 - f 0)]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hc := hf.continuousOn
  rw [uIcc_of_le zero_le_one] at hc
  have H := constructSteps hc hv ctrl (V 1 / n) (by positivity) n hn 0 le_rfl zero_lt_one
    (by rw [h0, sub_zero, mul_div_cancel₀ _ hn'.ne'])
  rw [show V 1 / n / 2 = V 1 / (2*n) by ring] at H
  exact H

theorem freeKnots : Statement := by
  intro n hn
  refine ⟨upper n hn, ?_, ?_⟩
  · have hi : AbsolutelyContinuousOnInterval (fun x : ℝ => x) 0 1 :=
      LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
    simpa [deriv_id''] using upper n hn _ hi
  · intro g hg r hr
    have hl := total_length hg ((ae_restrict_iff' measurableSet_Icc).mp hr)
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    apply (div_le_iff₀ (by positivity : 0 < 2*(n : ℝ))).mpr
    linarith

end JointExpansions.FreeKnots
