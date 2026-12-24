import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MDisplace
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MHalfInverse
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MLogDeriv
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Function Set
open scoped ENNReal Topology Asymptotics

namespace YeChenExp

open private real_deriv_log_norm from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe

private theorem continuous_expMap (c : ℂ) : Continuous (f c) :=
  continuous_const.mul Complex.continuous_exp

private theorem toReal_b_le {c : ℂ} {j N : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N) :
    (b c N).toReal ≤ ‖a c j‖ := by
  have h : b c N ≤ ENNReal.ofReal ‖a c j‖ :=
    Finset.inf_le (Finset.mem_Icc.mpr ⟨hj, hjN⟩)
  simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top h

theorem small_return_limits : Specs.YeChenExp.MDisplace.small_return_limits_type := by
  intro c μ hc F j N z hj ha
  change Standing c μ ∧ Recurs c at hc
  have hc0 : c ≠ 0 := hc.1.1
  have hMb : ∀ᶠ i in F, (b c (N i)).toReal ≤ ‖c‖ := hj.mono fun i hi => by
    simpa [a, f] using toReal_b_le (c := c) (j := 1) (by omega) (by omega : 1 ≤ N i)
  have hsmall (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in F, max ‖z i‖ ‖(f c)^[j i] (z i)‖ < ε := by
    have hcpos := norm_pos_iff.mpr hc0
    filter_upwards [hMb, ha.def (div_pos (half_pos hε) hcpos)] with i hi hrel
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _ |>.trans (le_max_left _ _)),
      Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] at hrel
    calc
      _ ≤ (ε / 2 / ‖c‖) * (b c (N i)).toReal := hrel
      _ ≤ (ε / 2 / ‖c‖) * ‖c‖ := mul_le_mul_of_nonneg_left hi
        (div_pos (half_pos hε) hcpos).le
      _ = ε / 2 := div_mul_cancel₀ _ hcpos.ne'
      _ < ε := half_lt_self hε
  have hz : Tendsto z F (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hsmall ε hε] with i hi
    rw [dist_zero_right]
    exact (le_max_left _ _).trans_lt hi
  have hN : Tendsto N F atTop := by
    apply tendsto_atTop.mpr
    intro B
    by_cases hB0 : B = 0
    · simp [hB0]
    have hB : 0 < (b c B).toReal :=
      ENNReal.toReal_pos (b_positive hc0 B).ne' (b_finite c (Nat.pos_of_ne_zero hB0)).ne
    let δ := (b c B).toReal / 2
    have hlocal (l : ℕ) (hl : l ∈ Finset.Icc 1 B) :
        ∀ᶠ i in F, δ < ‖(f c)^[l] (z i)‖ := by
      have hlim := (((continuous_expMap c).iterate l).norm.continuousAt.tendsto).comp hz
      apply hlim.eventually_const_lt
      exact (half_lt_self hB).trans_le
        (toReal_b_le (Finset.mem_Icc.mp hl).1 (Finset.mem_Icc.mp hl).2)
    have hout : ∀ᶠ i in F, ‖(f c)^[j i] (z i)‖ < δ :=
      (hsmall δ (half_pos hB)).mono fun i hi => (le_max_right _ _).trans_lt hi
    filter_upwards [hout, (eventually_all_finset _).mpr hlocal, hj] with i hi hnear hij
    by_contra! h
    exact (not_lt_of_ge (hnear (j i) (Finset.mem_Icc.mpr ⟨hij.1, by omega⟩)).le) hi
  have hMb0 : Tendsto (fun i => (b c (N i)).toReal) F (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hc.2.comp hN)
  refine ⟨hN, hMb0, ?_⟩
  filter_upwards [hj, ha.def (show 0 < (1 / 2 : ℝ) by norm_num)] with i hi hsmall
  intro hzi
  have hNpos : 0 < N i := by omega
  have hMpos := ENNReal.toReal_pos (b_positive hc0 (N i)).ne' (b_finite c hNpos).ne
  have hle := toReal_b_le (c := c) hi.1 hi.2
  change ‖max ‖z i‖ ‖(f c)^[j i] (z i)‖‖ ≤ 1 / 2 * ‖(b c (N i)).toReal‖ at hsmall
  rw [hzi, ← show a c (j i) = (f c)^[j i] 0 from rfl, norm_zero,
    max_eq_right (norm_nonneg _), Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    Real.norm_eq_abs, abs_of_pos hMpos] at hsmall
  linarith

private theorem norm_f (c w : ℂ) : ‖f c w‖ = ‖c‖ * Real.exp w.re := by
  rw [f, norm_mul, Complex.norm_exp]

private theorem reaches_radius {c : ℂ} (hc : c ≠ 0) {M s τ : ℝ} (hM : 0 < M)
    (hsM : s < M) {N j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N)
    (hmin : ENNReal.ofReal M ≤ b c N) {z : ℂ}
    (hz : ‖z‖ < τ) (hreturn : ‖(f c)^[j] z‖ ≤ s) :
    ∃ v : ℂ, ‖v‖ = τ ∧ ‖(f c)^[j] v‖ ≤ s := by
  let w := (f c)^[j - 1] z
  have hsuc (x : ℂ) : (f c)^[j] x = f c ((f c)^[j - 1] x) := by
    conv_lhs => rw [← Nat.sub_add_cancel hj]
    exact iterate_succ_apply' _ _ _
  have hw : w ∈ returnHalfPlane c M := by
    apply (mem_returnHalfPlane_iff hc hM).mpr
    change ‖f c ((f c)^[j - 1] z)‖ < M
    rw [← hsuc]
    exact hreturn.trans_lt hsM
  obtain ⟨g, hg, _, _⟩ := exists_halfPlaneInverse hc hM hj
    (hmin.trans (b_antitone c (by omega : j - 1 ≤ N))) hw (rfl : (f c)^[j - 1] z = w)
  let p (t : ℝ) := w + (t : ℂ) * Complex.I
  have hpRe (t : ℝ) : (p t).re = w.re := by simp [p, Complex.mul_re]
  have hp (t : ℝ) : p t ∈ returnHalfPlane c M := by
    change (p t).re < _; rwa [hpRe]
  have hpnorm (t : ℝ) : (p t).im ≤ ‖p t‖ :=
    (le_abs_self _).trans (Complex.abs_im_le_norm _)
  have hlarge : ∃ t : ℝ, 0 ≤ t ∧ τ < ‖g (p t)‖ := by
    by_contra! h
    have hcompact := (isCompact_closedBall (0 : ℂ) τ).image
      ((continuous_expMap c).iterate (j - 1))
    obtain ⟨B, hB⟩ := hcompact.isBounded.exists_norm_le
    let t := max 0 (B - w.im + 1)
    have ht : 0 ≤ t := le_max_left _ _
    have hball : g (p t) ∈ Metric.closedBall (0 : ℂ) τ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using h t ht
    have hbound := hB (p t) ⟨g (p t), hball, hg.2.2.2 (hp t)⟩
    have him : (p t).im = w.im + t := by simp [p, Complex.mul_im]
    have hBt : B - w.im + 1 ≤ t := le_max_right _ _
    linarith [hpnorm t]
  obtain ⟨T, hT, hlarge⟩ := hlarge
  have hcont : ContinuousOn (fun t => ‖g (p t)‖) (Icc 0 T) := by
    have hgc : ContinuousOn g (returnHalfPlane c M) :=
      fun x hx => (hg.2.2.1.1.2 x hx).continuousAt.continuousWithinAt
    exact (hgc.comp (show Continuous p by dsimp [p]; fun_prop).continuousOn
      (fun t _ => hp t)).norm
  have hp0 : p 0 = w := by simp [p]
  have hmem : τ ∈ Icc ‖g (p 0)‖ ‖g (p T)‖ :=
    ⟨by rw [hp0, hg.2.1]; exact hz.le, hlarge.le⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc hT hcont hmem
  refine ⟨g (p t), ht, ?_⟩
  rw [hsuc, show (f c)^[j - 1] (g (p t)) = p t from hg.2.2.2 (hp t),
    norm_f, hpRe, ← norm_f, ← hsuc]
  exact hreturn


/-- The pointwise bound on logarithmic derivatives integrates with the same
constant over the whole leftward segment. -/
private theorem leftward_log_ratio {c w : ℂ} {M G L : ℝ} {g : ℂ → ℂ}
    (hG : 0 < G) (hL : 0 ≤ L) (hgap : G ≤ Real.log (M / ‖c‖) - w.re)
    (hg : UnivalentOn (returnHalfPlane c M) g)
    (ho : ∀ p ∈ returnHalfPlane c M, g p ≠ 0) :
    |Real.log (‖g (w - (L : ℂ))‖ / ‖g w‖)| ≤ 2 / G * L := by
  let H := Real.log (M / ‖c‖)
  let p (t : ℝ) := w - (t : ℂ)
  have hpre (t : ℝ) : (p t).re = w.re - t := by simp [p, Complex.sub_re]
  have hdepth (t : ℝ) (ht : 0 ≤ t) : G ≤ H - (p t).re := by
    rw [hpre]
    dsimp [H] at *
    linarith
  have hp (t : ℝ) (ht : 0 ≤ t) : p t ∈ returnHalfPlane c M := by
    change (p t).re < H
    linarith [hdepth t ht]
  have hs : IsSimplyConnected (returnHalfPlane c M) := by
    let : ContractibleSpace (returnHalfPlane c M) :=
      (convex_halfSpace_re_lt H).contractibleSpace ⟨p 0, hp 0 le_rfl⟩
    change SimplyConnectedSpace (returnHalfPlane c M)
    infer_instance
  have hproper : returnHalfPlane c M ≠ univ := by
    intro he
    have hm : (H : ℂ) ∈ returnHalfPlane c M := he ▸ mem_univ _
    simp [returnHalfPlane, Specs.YeChenExp.MHalfInverse.returnHalfPlane, H] at hm
  have hno : 0 ∉ g '' returnHalfPlane c M := by
    rintro ⟨v, hv, hzero⟩
    exact ho v hv hzero
  let Q (t : ℝ) := Real.log ‖g (p t)‖
  let V (t : ℝ) := (deriv g (p t) * (-1) / g (p t)).re
  have hD (t : ℝ) (ht : 0 ≤ t) : HasDerivAt Q (V t) t := by
    have hpath : HasDerivAt p (-1) t := by
      simpa [p] using (((hasDerivAt_id t).ofReal_comp).const_sub w)
    have hcomp := (((hg.1.2 _ (hp t ht)).hasDerivAt).hasFDerivAt.restrictScalars ℝ)
      |>.comp_hasDerivAt t hpath
    have hlog := real_deriv_log_norm hcomp (ho _ (hp t ht))
    simpa [Q, V, Function.comp_def, mul_comm] using hlog
  have hbound (t : ℝ) (ht : 0 ≤ t) : ‖V t‖ ≤ 2 / G := by
    obtain ⟨hb, he⟩ := logDeriv_bound hs hproper hg hno (hp t ht)
    have hρ : Specs.YeChenExp.Geometry.hyperbolicDensity (returnHalfPlane c M) (p t) = 1 / (H - (p t).re) :=
      (hyperbolicDensity_halfPlane H).1 _ (hp t ht)
    calc
      ‖V t‖ ≤ ‖deriv g (p t) / g (p t)‖ := by
        dsimp [V]
        rw [mul_neg, mul_one, neg_div, Complex.neg_re, abs_neg]
        exact Complex.abs_re_le_norm _
      _ ≤ 2 / (H - (p t).re) := by rw [he, hρ] at hb; simpa [div_eq_mul_inv] using hb
      _ ≤ 2 / G := div_le_div_of_nonneg_left (by norm_num) hG (hdepth t ht)
  have hseg := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t (ht : t ∈ Icc 0 L) => (hD t ht.1).hasDerivWithinAt)
    (fun t (ht : t ∈ Ico 0 L) => hbound t ht.1) L (right_mem_Icc.mpr hL)
  have h0 : p 0 = w := by simp [p]
  have hx : 0 < ‖g w‖ := norm_pos_iff.mpr (ho _ (h0 ▸ hp 0 le_rfl))
  have hy : 0 < ‖g (p L)‖ := norm_pos_iff.mpr (ho _ (hp L hL))
  rw [Real.log_div hy.ne' hx.ne']
  simpa [Q, p, Real.norm_eq_abs] using hseg

/-- Move left at the first small return. Each partial iterate of the inverse
is controlled on the same half-plane. -/
private theorem displace_at_scale {c z : ℂ} (hc : c ≠ 0)
    {N j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N)
    {M s L ε τ : ℝ} (hs : 0 < s) (hsM : s < M)
    (hmin : ENNReal.ofReal M ≤ b c N) (hL : 0 ≤ L)
    (hs₁ : s < 1) (hs₂ : s < ‖c‖ * Real.exp (-1))
    (herr : ∀ r : ℝ, |r| ≤ 2 / Real.log (M / s) * L → |Real.exp r - 1| < ε)
    (hz : ‖z‖ < τ) (hτ : τ < s) (hr : ‖(f c)^[j] z‖ ≤ s) :
    ∃ v' : ℂ, ∃ k : ℕ, 2 ≤ k ∧ k ≤ j ∧
      |‖v'‖ / τ - 1| < ε ∧
      (∀ l : ℕ, 1 ≤ l → l < k → (1 - ε) * s ≤ ‖(f c)^[l] v'‖) ∧
      ‖(f c)^[k] v'‖ ≤ s * Real.exp (-L) := by
  have hM := hs.trans hsM
  obtain ⟨v, hv, hvj⟩ := reaches_radius hc hM hsM hj hjN hmin hz hr
  let P (k : ℕ) := 1 ≤ k ∧ ‖(f c)^[k] v‖ ≤ s
  have hex : ∃ k, P k := ⟨j, hj, hvj⟩
  let k := Nat.find hex
  have hk : P k := Nat.find_spec hex
  have hkj : k ≤ j := Nat.find_min' hex ⟨hj, hvj⟩
  have hbefore (l : ℕ) (hl : 1 ≤ l) (hlk : l < k) : s < ‖(f c)^[l] v‖ :=
    lt_of_not_ge fun h => Nat.find_min hex hlk ⟨hl, h⟩
  have hfv : s < ‖f c v‖ := by
    rw [norm_f]
    have hrev : -1 ≤ v.re := by
      have habs := Complex.abs_re_le_norm v
      rw [hv] at habs
      linarith [(abs_le.mp habs).1]
    exact hs₂.trans_le (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrev) (norm_nonneg _))
  have hk₂ : 2 ≤ k := by
    have hk₁ := hk.1
    by_contra! h
    have he : k = 1 := by omega
    simpa [he, not_le.mpr hfv] using hk.2
  have hsuc (x : ℂ) : (f c)^[k] x = f c ((f c)^[k - 1] x) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk.1]
    exact iterate_succ_apply' _ _ _
  let w := (f c)^[k - 1] v
  have hwNorm : ‖f c w‖ ≤ s := by rw [← hsuc]; exact hk.2
  have hw : w ∈ returnHalfPlane c M :=
    (mem_returnHalfPlane_iff hc hM).mpr (hwNorm.trans_lt hsM)
  have hkc : k ≤ N := hkj.trans hjN
  obtain ⟨g, hg, homit, _⟩ := exists_halfPlaneInverse hc hM hk.1
    (hmin.trans (b_antitone c (by omega : k - 1 ≤ N))) hw rfl
  have hgo := homit (hmin.trans (b_antitone c hkc))
  let w' := w - (L : ℂ)
  have hre : w'.re = w.re - L := by simp [w', Complex.sub_re]
  have hw' : w' ∈ returnHalfPlane c M := by
    change w'.re < _
    rw [hre]
    exact (sub_le_self _ hL).trans_lt hw
  have hcpos := norm_pos_iff.mpr hc
  have hG : 0 < Real.log (M / s) := Real.log_pos ((one_lt_div hs).mpr hsM)
  have hgap : Real.log (M / s) ≤ Real.log (M / ‖c‖) - w.re := by
    have hb : w.re ≤ Real.log (s / ‖c‖) := by
      apply (Real.le_log_iff_exp_le (div_pos hs hcpos)).mpr
      apply (le_div_iff₀ hcpos).mpr
      simpa [norm_f, mul_comm] using hwNorm
    rw [Real.log_div hM.ne' hs.ne', Real.log_div hM.ne' hcpos.ne',
      Real.log_div hs.ne' hcpos.ne'] at *
    linarith
  have hratio (l : ℕ) (hl : l ≤ k - 1) :
      |‖(f c)^[l] (g w')‖ / ‖(f c)^[l] v‖ - 1| < ε := by
    let g₁ := (f c)^[l] ∘ g
    have hdiff : Differentiable ℂ (f c) := by unfold f; fun_prop
    have hg₁ : UnivalentOn (returnHalfPlane c M) g₁ := by
      refine ⟨⟨hg.2.2.1.1.1, fun x hx =>
        ((hdiff.iterate l) _).comp x (hg.2.2.1.1.2 _ hx)⟩, ?_⟩
      intro x hx y hy he
      have hh (p : ℂ) (hp : p ∈ returnHalfPlane c M) : (f c)^[k - 1 - l] (g₁ p) = p := by
        change (f c)^[k - 1 - l] ((f c)^[l] (g p)) = p
        rw [← iterate_add_apply, Nat.sub_add_cancel hl]
        exact hg.2.2.2 hp
      rw [← hh x hx, ← hh y hy, he]
    have hg₁o (x : ℂ) (hx : x ∈ returnHalfPlane c M) : g₁ x ≠ 0 := by
      by_cases hl0 : l = 0
      · simpa [g₁, hl0] using hgo x hx
      · exact iterate_ne_zero hc (Nat.pos_of_ne_zero hl0) _
    have hlog := leftward_log_ratio hG hL hgap hg₁ hg₁o
    have hpos : 0 < ‖g₁ w'‖ / ‖g₁ w‖ :=
      div_pos (norm_pos_iff.mpr (hg₁o w' hw')) (norm_pos_iff.mpr (hg₁o w hw))
    have h := herr _ hlog
    rw [Real.exp_log hpos] at h
    simpa only [g₁, Function.comp_apply, hg.2.1] using h
  refine ⟨g w', k, hk₂, hkj, ?_, ?_, ?_⟩
  · simpa [hv] using hratio 0 (Nat.zero_le _)
  · intro l hl hlk
    have hprev := hbefore l hl hlk
    have hratio' := (abs_lt.mp (hratio l (by omega))).1
    by_cases hε : 1 - ε ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hε hs.le).trans (norm_nonneg _)
    calc
      _ ≤ (1 - ε) * ‖(f c)^[l] v‖ := mul_le_mul_of_nonneg_left hprev.le (le_of_not_ge hε)
      _ ≤ _ := (le_div_iff₀ (hs.trans hprev)).mp (by linarith)
  · rw [hsuc, show (f c)^[k - 1] (g w') = w' from hg.2.2.2 hw', norm_f, hre,
      sub_eq_add_neg, Real.exp_add, ← mul_assoc, ← norm_f]
    exact mul_le_mul_of_nonneg_right hwNorm (Real.exp_nonneg _)

theorem displace_small_return : Specs.YeChenExp.MDisplace.displace_small_return_type := by
  intro c μ hc F j N z s L hj M A ha hs has hsm hL hLG ε hε
  have ⟨_, hM0, _⟩ := small_return_limits hc hj ha
  have hc0 : c ≠ 0 := hc.1.1
  have hss : ∀ᶠ i in F, s i < M i := by
    filter_upwards [hs, hsm.def (show 0 < (1 / 2 : ℝ) by norm_num)] with i hsi hi
    rw [Real.norm_eq_abs, abs_of_pos hsi, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ M i from ENNReal.toReal_nonneg)] at hi
    linarith
  have hsto : Tendsto s F (𝓝 0) :=
    squeeze_zero' (hs.mono fun _ h => h.le) (hss.mono fun _ h => h.le) hM0
  obtain ⟨δ, hδ, hExp⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_exp.continuousAt (x := 0)) ε hε
  filter_upwards [hj, hs, hss, hsto.eventually_lt_const (show (0 : ℝ) < 1 by norm_num),
    hsto.eventually_lt_const (mul_pos (norm_pos_iff.mpr hc0) (Real.exp_pos (-1))),
    tendsto_atTop.mp hL 0, has.def (show (0 : ℝ) < 1 by norm_num), hLG.def (by positivity : 0 < δ / 4)]
    with i hji hsi hsMi hs₁ hs₂ hLi hai hLiG
  have hGi : 0 < Real.log (M i / s i) := Real.log_pos ((one_lt_div hsi).mpr hsMi)
  have herr (r : ℝ) (hr : |r| ≤ 2 / Real.log (M i / s i) * L i) :
      |Real.exp r - 1| < ε := by
    rw [Real.norm_eq_abs, abs_of_nonneg hLi, Real.norm_eq_abs, abs_of_pos hGi] at hLiG
    have hr' : |r| ≤ δ / 2 := by
      calc
        _ ≤ 2 / Real.log (M i / s i) * L i := hr
        _ = 2 * (L i / Real.log (M i / s i)) := by ring
        _ ≤ δ / 2 := by
          have h := (div_le_iff₀ hGi).mpr hLiG
          linarith
    simpa [Real.dist_eq] using hExp (show dist r 0 < δ by
      rw [Real.dist_eq, sub_zero]
      exact hr'.trans_lt (half_lt_self hδ))
  have hreturn : ‖(f c)^[j i] (z i)‖ ≤ s i := by
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ A i from
      (norm_nonneg _).trans (le_max_left _ _)), Real.norm_eq_abs, abs_of_pos hsi, one_mul] at hai
    exact (le_max_right _ _).trans hai
  have hmin : ENNReal.ofReal (M i) ≤ b c (N i) := by
    exact (ENNReal.ofReal_toReal (b_finite c (by omega : 0 < N i)).ne).le
  exact fun τ hz hτ =>
    displace_at_scale hc0 hji.1 hji.2 hsi hsMi hmin hLi hs₁ hs₂ herr hz hτ hreturn

end YeChenExp
