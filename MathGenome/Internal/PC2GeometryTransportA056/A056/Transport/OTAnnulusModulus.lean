import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTAnnulusModulus
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTRadialTransport
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set Filter Topology
noncomputable section
namespace A056.OT.Radial
variable {n : ℕ} {a b R s r : ℝ} {f g θ : ℝ → ℝ}

private lemma bounds_extrema (hab : a < b) (hf : Bounds f a b) :
    0 < essInf f (volume.restrict (Ioo a b)) ∧
    0 < essSup f (volume.restrict (Ioo a b)) ∧
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      essInf f (volume.restrict (Ioo a b)) ≤ f t ∧
      f t ≤ essSup f (volume.restrict (Ioo a b)) := by
  let μ := volume.restrict (Ioo a b)
  have : NeZero μ := ⟨by
    intro h
    have hp : 0 < μ univ := by
      simpa [μ] using isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hab)
    simp [h] at hp⟩
  obtain ⟨_,m,M,hm,h⟩ := hf
  have hu : IsBoundedUnder (· ≤ ·) (ae μ) f := ⟨M, h.mono fun _ ht => ht.2⟩
  have hl : IsBoundedUnder (· ≥ ·) (ae μ) f := ⟨m, h.mono fun _ ht => ht.1⟩
  have hi := hm.trans_le (le_essInf_of_ae_le (μ := μ) (f := f) m
    (h.mono fun _ ht => ht.1) hu.isCoboundedUnder_ge)
  have he := (ae_essInf_le hl).and (ae_le_essSup hu)
  obtain ⟨t,ht⟩ := he.exists
  exact ⟨hi,hi.trans_le (ht.1.trans ht.2),he⟩

private lemma wint (n : ℕ) (ha : 0 ≤ a) (hf : Bounds f a b)
    (hs : a ≤ s) (hsr : s ≤ r) (hr : r ≤ b) :
    IntervalIntegrable (fun t => f t * t^(n-1)) volume s r := by
  obtain ⟨hf,m,M,hm,h⟩ := hf
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hsr]
  have hc : IntegrableOn (fun _ : ℝ => M * b^(n-1)) (Ioo s r) volume :=
    integrableOn_const (by simp [Real.volume_Ioo])
  refine hc.mono' (hf.mul (measurable_id.pow_const _)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hs hr) h] with t ht hb
  have ht0 := (ha.trans hs).trans ht.1.le
  have hf0 := hm.le.trans hb.1
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hf0 (pow_nonneg ht0 _))]
  exact mul_le_mul hb.2 (pow_le_pow_left₀ ht0 (ht.2.le.trans hr) _) (pow_nonneg ht0 _) (hf0.trans hb.2)

private lemma compareInt {u v : ℝ → ℝ} (hsr : s ≤ r)
    (hu : IntervalIntegrable u volume s r) (hv : IntervalIntegrable v volume s r)
    (h : u ≤ᵐ[volume.restrict (Ioo s r)] v) :
    (∫ t in s..r, u t) ≤ ∫ t in s..r, v t := by
  rw [intervalIntegral.integral_of_le hsr, intervalIntegral.integral_of_le hsr,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioo_of_le hsr).mp hu)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hsr).mp hv) h

private lemma monomial (hn : 2 ≤ n) (c s r : ℝ) :
    (∫ t in s..r, c * t^(n-1)) = c * ((r^n - s^n) / (n:ℝ)) := by
  have he : ((n-1:ℕ):ℝ) + 1 = n := by exact_mod_cast (show n-1+1=n by omega)
  rw [intervalIntegral.integral_const_mul, integral_pow, he, Nat.sub_add_cancel (by omega)]

private lemma pow_gap (hn : 2 ≤ n) (hs : 0 ≤ s) (hsr : s ≤ r) :
    (r-s)*r^(n-1) ≤ r^n - s^n := by
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hsr (n-1)) hs
  have he : ∀ t : ℝ, t*t^(n-1) = t^n := fun t => by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [he] at h
  rw [sub_mul, he]
  exact sub_le_sub_left h _

private lemma estimate {M m : ℝ} (hn : 2 ≤ n) (ha : 0 < a)
    (hf : Bounds f a b) (hg : Bounds g 0 R) (h : Matches n f g a b R θ)
    (ht : StrictMonoOn θ (Icc a b))
    (hM : 0 < M) (hm : 0 < m)
    (hu : ∀ᵐ t ∂volume.restrict (Ioo a b), f t ≤ M)
    (hl : ∀ᵐ t ∂volume.restrict (Ioo 0 R), m ≤ g t)
    (hs : a ≤ s) (hsr : s ≤ r) (hr : r ≤ b) :
    (θ r - θ s)^n ≤ (n:ℝ) * M * b^(n-1) * (r-s) / m := by
  have hs' : s ∈ Icc a b := ⟨hs,hsr.trans hr⟩
  have hr' : r ∈ Icc a b := ⟨hs.trans hsr,hr⟩
  have h0 := (h.1 hs').1
  have h1 := ht.monotoneOn hs' hr' hsr
  have h2 := (h.1 hr').2
  have he := congrArg₂ (· - ·) (h.integral ha.le hf hg hr') (h.integral ha.le hf hg hs')
  rw [intervalIntegral.integral_interval_sub_left (wint n le_rfl hg le_rfl (h0.trans h1) h2)
        (wint n le_rfl hg le_rfl h0 (h.1 hs').2),
      intervalIntegral.integral_interval_sub_left (wint n ha.le hf le_rfl hr'.1 hr)
        (wint n ha.le hf le_rfl hs hs'.2)] at he
  have hi : m * ((θ r ^ n - θ s ^ n) / (n:ℝ)) ≤ (r-s) * (M * b^(n-1)) := by
    rw [← monomial hn]
    calc
      _ ≤ ∫ t in θ s..θ r, g t * t^(n-1) := by
        apply compareInt h1 _ (wint n le_rfl hg h0 h1 h2)
        · filter_upwards [ae_restrict_mem measurableSet_Ioo,
            ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo h0 h2) hl] with t ht' hb
          exact mul_le_mul_of_nonneg_right hb (pow_nonneg (h0.trans ht'.1.le) _)
        · exact (by fun_prop : Continuous (fun t : ℝ => m * t^(n-1))).intervalIntegrable _ _
      _ = _ := he
      _ ≤ ∫ _ in s..r, M * b^(n-1) := by
        apply compareInt hsr (wint n ha.le hf hs hsr hr) intervalIntegrable_const
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hs hr) hu] with t ht' hb
        have ht0 := (ha.le.trans hs).trans ht'.1.le
        exact mul_le_mul hb (pow_le_pow_left₀ ht0 (ht'.2.le.trans hr) _) (pow_nonneg ht0 _) hM.le
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]
  have hpow : (θ r - θ s)^n ≤ θ r ^ n - θ s ^ n := by
    refine le_trans ?_ (pow_gap hn h0 h1)
    have hh := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr h1) (sub_le_self (θ r) h0) (n-1)) (sub_nonneg.mpr h1)
    rwa [← pow_succ', Nat.sub_add_cancel (by omega)] at hh
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [← mul_div_assoc, div_le_iff₀ hn'] at hi
  apply (le_div_iff₀ hm).2
  exact (mul_le_mul_of_nonneg_right hpow hm.le).trans (by linarith only [hi])

private lemma root_bound {x K d : ℝ} (hn : 2 ≤ n) (hx : 0 ≤ x) (hk : 0 ≤ K)
    (hd : 0 ≤ d) (h : x^n ≤ K*d) :
    x ≤ K^(1/(n:ℝ)) * d^(1/(n:ℝ)) := by
  have he := Real.rpow_le_rpow (pow_nonneg hx _) h (show 0 ≤ (n:ℝ)⁻¹ by positivity)
  rw [Real.pow_rpow_inv_natCast hx (by omega), Real.mul_rpow hk hd] at he
  simpa only [one_div] using he

private lemma holder {K : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hab : a < b) (hR : 0 < R)
    (hk : 0 < K) (ht : StrictMonoOn θ (Icc a b)) (hm : MapsTo θ (Icc a b) (Icc 0 R))
    (h : ∀ s r, a ≤ s → s ≤ r → r ≤ b → (θ r - θ s)^n ≤ K*(r-s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : E n, ‖x‖ ∈ Icc a b → ‖y‖ ∈ Icc a b →
      ‖transport θ x - transport θ y‖ ≤ C * ‖x - y‖ ^ (1 / (n : ℝ)) := by
  have hb := ha.trans hab
  let p := 1 / (n:ℝ)
  refine ⟨K^p + R * (2/a) * ((2*b)^(n-1))^p, by positivity, ?_⟩
  intro x y hx hy
  let X := ‖x‖⁻¹ • x
  let Y := ‖y‖⁻¹ • y
  have hx0 := ha.trans_le hx.1
  have hy0 := ha.trans_le hy.1
  have nx : ‖X‖ = 1 := by
    simp [X, norm_smul, inv_mul_cancel₀ hx0.ne']
  have ny : ‖Y‖ = 1 := by
    simp [Y, norm_smul, inv_mul_cancel₀ hy0.ne']
  have ang : ‖X - Y‖ ≤ 2/a * ‖x - y‖ := by
    have xx : ‖x‖ • X = x := smul_inv_smul₀ hx0.ne' _
    have yy : ‖y‖ • Y = y := smul_inv_smul₀ hy0.ne' _
    have he : ‖x‖ • (X - Y) = x - y + (‖y‖ - ‖x‖) • Y := by
      rw [smul_sub, xx, sub_smul, yy]
      abel
    rw [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm]
    calc
      _ ≤ ‖x‖ * ‖X - Y‖ := mul_le_mul_of_nonneg_right hx.1 (norm_nonneg _)
      _ = ‖‖x‖ • (X - Y)‖ := by rw [norm_smul, Real.norm_of_nonneg hx0.le]
      _ ≤ ‖x - y‖ + ‖(‖y‖ - ‖x‖) • Y‖ := he ▸ norm_add_le _ _
      _ ≤ _ := by
        rw [norm_smul, Real.norm_eq_abs, ny, mul_one, abs_sub_comm]
        linarith [abs_norm_sub_norm_le x y]
  have rad : |θ ‖x‖ - θ ‖y‖| ≤ K^p * ‖x-y‖^p := by
    apply root_bound hn (abs_nonneg _) hk.le (norm_nonneg _)
    rcases le_total ‖y‖ ‖x‖ with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr (ht.monotoneOn hy hx hle))]
      exact (h _ _ hy.1 hle hx.2).trans (mul_le_mul_of_nonneg_left (norm_sub_norm_le x y) hk.le)
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ht.monotoneOn hx hy hle)), norm_sub_rev x y]
      exact (h _ _ hx.1 hle hy.2).trans (mul_le_mul_of_nonneg_left (norm_sub_norm_le y x) hk.le)
  have hd : ‖x-y‖ ≤ ((2*b)^(n-1))^p * ‖x-y‖^p := by
    apply root_bound hn (norm_nonneg _) (by positivity) (norm_nonneg _)
    have hdiam : ‖x-y‖ ≤ 2*b := by linarith [norm_sub_le x y, hx.2, hy.2]
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hdiam (n-1))
      (norm_nonneg (x-y))
    rwa [← pow_succ, Nat.sub_add_cancel (by omega)] at hh
  have he : transport θ x - transport θ y =
      (θ ‖x‖ - θ ‖y‖) • X + θ ‖y‖ • (X - Y) := by
    rw [sub_smul, smul_sub, sub_add_sub_cancel]
    rfl
  rw [he, add_mul]
  apply (norm_add_le _ _).trans
  rw [norm_smul, nx, mul_one, norm_smul, Real.norm_eq_abs,
    Real.norm_of_nonneg (hm hy).1]
  apply add_le_add rad
  calc
    _ ≤ R * (2/a * ‖x-y‖) := mul_le_mul (hm hy).2 ang (norm_nonneg _) hR.le
    _ ≤ R * (2/a * (((2*b)^(n-1))^p * ‖x-y‖^p)) := by gcongr
    _ = _ := by unfold p; ring

private lemma uniformInt {c : ℝ} (hn : 2 ≤ n)
    (hc : ∀ᵐ t ∂volume.restrict (Ioo a b), f t = c) (hr : r ∈ Icc a b) :
    (∫ t in a..r, f t * t^(n-1)) = c * ((r^n - a^n) / (n:ℝ)) := by
  rw [← monomial hn, intervalIntegral.integral_of_le hr.1,
    intervalIntegral.integral_of_le hr.1, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl hr.2) hc] with t ht
  simp only [ht]

private lemma uniformFormula {c d : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hab : a < b)
    (hR : 0 < R) (hf : Bounds f a b) (hg : Bounds g 0 R)
    (h : Matches n f g a b R θ) (hb : θ b = R)
    (hc : ∀ᵐ t ∂volume.restrict (Ioo a b), f t = c)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo 0 R), g t = d) :
    ∀ r ∈ Icc a b, θ r = R * ((r^n - a^n) / (b^n - a^n)) ^ (1 / (n : ℝ)) := by
  have hn0 : n ≠ 0 := by omega
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn0
  have hd0 : 0 < d := by
    have : NeZero (volume.restrict (Ioo 0 R)) := ⟨by
      intro hz
      have hp : 0 < volume.restrict (Ioo 0 R) univ := by
        simpa using isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hR)
      simp [hz] at hp⟩
    obtain ⟨hi,_,he⟩ := bounds_extrema hR hg
    obtain ⟨t,ht,ht'⟩ := (hd.and he).exists
    exact ht ▸ hi.trans_le ht'.1
  have eq : ∀ r ∈ Icc a b, d * θ r ^ n = c * (r^n - a^n) := by
    intro r hr
    have he := h.integral ha.le hf hg hr
    rw [uniformInt hn hd (h.1 hr), uniformInt hn hc hr, zero_pow hn0, sub_zero,
      ← mul_div_assoc, ← mul_div_assoc] at he
    exact (div_left_inj' hn').mp he
  have eb := eq b (right_mem_Icc.mpr hab.le)
  rw [hb] at eb
  intro r hr
  have hden := sub_pos.mpr (pow_lt_pow_left₀ hab ha.le hn0)
  have hp : θ r ^ n = R ^ n * ((r^n - a^n) / (b^n - a^n)) := by
    rw [← mul_div_assoc, eq_div_iff hden.ne']
    apply mul_left_cancel₀ hd0.ne'
    rw [← mul_assoc, ← mul_assoc d (R^n), eq r hr, eb]
    ring
  have hnum := sub_nonneg.mpr (pow_le_pow_left₀ ha.le hr.1 n)
  have he := congrArg (fun x : ℝ => x ^ (n:ℝ)⁻¹) hp
  rw [Real.pow_rpow_inv_natCast (h.1 hr).1 hn0, Real.mul_rpow (pow_nonneg hR.le _)
    (div_nonneg hnum hden.le), Real.pow_rpow_inv_natCast hR.le hn0] at he
  simpa only [one_div] using he

private lemma sharp (hn : 2 ≤ n) (ha : 0 < a) (hab : a < b) (hR : 0 < R)
    (ht : MapsTo θ (Icc a b) (Icc 0 R)) (hz : θ a = 0)
    (hf : ∀ r ∈ Icc a b, θ r = R * ((r^n - a^n) / (b^n - a^n)) ^ (1 / (n : ℝ)))
    (u : E n) (hu : ‖u‖ = 1) (α : ℝ) (hα : 1 / (n : ℝ) < α)
    (C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ) :
    ∃ r ∈ Ioo a b, r - a < δ ∧
      C * ‖r • u - a • u‖ ^ α < ‖transport θ (r • u) - transport θ (a • u)‖ := by
  let p := 1 / (n:ℝ)
  let D := b^n - a^n
  have hD : 0 < D := sub_pos.mpr (pow_lt_pow_left₀ hab ha.le (by omega))
  let L := R * (a^(n-1) / D)^p
  have hL : 0 < L := by unfold L; positivity
  have hq : 0 < α-p := sub_pos.mpr hα
  have hc := Real.continuousAt_rpow_const 0 (α-p) (Or.inr hq.le)
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, t^(α-p) < L/C := by
    have hz' : (0:ℝ)^(α-p) < L/C := by
      rw [Real.zero_rpow hq.ne']
      exact div_pos hL hC
    exact (hc.tendsto.eventually (eventually_lt_nhds hz')).filter_mono nhdsWithin_le_nhds
  have hall : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < δ ∧ t < b-a ∧ t^(α-p) < L/C := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hab)), he] with t h1 h2 h3 h4
    exact ⟨h1,h2,h3,h4⟩
  obtain ⟨t,ht0,htδ,htb,hsmall⟩ := hall.exists
  have hr : a+t ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hr0 := ha.trans hr.1
  refine ⟨a+t, hr, by linarith, ?_⟩
  have ray : ∀ r : ℝ, 0 < r → transport θ (r • u) = θ r • u := by
    intro r hr'
    rw [transport, norm_smul, hu, mul_one, Real.norm_of_nonneg hr'.le, inv_smul_smul₀ hr'.ne']
  rw [ray _ hr0, ray _ ha, hz, zero_smul, sub_zero, ← sub_smul, add_sub_cancel_left,
    norm_smul, norm_smul, hu, mul_one, mul_one, Real.norm_of_nonneg ht0.le,
    Real.norm_of_nonneg (ht (Ioo_subset_Icc_self hr)).1, hf _ (Ioo_subset_Icc_self hr)]
  calc
    C * t^α = C * t^(α-p) * t^p := by
      rw [mul_assoc, ← Real.rpow_add ht0, sub_add_cancel]
    _ < L * t^p := mul_lt_mul_of_pos_right
      (by rw [mul_comm]; exact (lt_div_iff₀ hC).mp hsmall) (Real.rpow_pos_of_pos ht0 _)
    _ = R * ((a^(n-1) / D) * t)^p := by
      rw [Real.mul_rpow (by positivity : 0 ≤ a^(n-1) / D) ht0.le, ← mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hR.le
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      rw [div_mul_eq_mul_div, mul_comm]
      apply div_le_div_of_nonneg_right _ hD.le
      have hg := pow_gap hn ha.le hr.1.le
      rw [add_sub_cancel_left] at hg
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hr.1.le _) ht0.le).trans hg

theorem annulusModulus : annulusModulusSpec := by
  intro n a b R f g θ hn ha hab hR hf hg hμ hν h
  obtain ⟨ψ,_,hs,hl,hr,_,hu,_⟩ := exists_transport hn ha hab hR hf hg hμ hν
  have he := hu θ h
  have ht : StrictMonoOn θ (Icc a b) := by
    intro x hx y hy hxy
    rw [he hx, he hy]
    exact hs hx hy hxy
  obtain ⟨_,hM,hf'⟩ := bounds_extrema hab hf
  obtain ⟨hm,_,hg'⟩ := bounds_extrema hR hg
  have est := fun (s r : ℝ) => estimate (s := s) (r := r) hn ha hf hg h ht hM hm
    (hf'.mono fun _ ht' => ht'.2) (hg'.mono fun _ ht' => ht'.1)
  refine ⟨est, ?_, ?_⟩
  · have hb := ha.trans hab
    have hn' : 0 < n := by omega
    refine holder (K := (n:ℝ) * essSup f (volume.restrict (Ioo a b)) * b^(n-1) /
      essInf g (volume.restrict (Ioo 0 R))) hn ha hab hR (by positivity) ht h.1 ?_
    intro s r hs' hsr hr'
    rw [div_mul_eq_mul_div]
    exact est s r hs' hsr hr'
  · intro c d hc hd
    have hb := (he (right_mem_Icc.mpr hab.le)).trans (hr b le_rfl)
    have hz := (he (left_mem_Icc.mpr hab.le)).trans (hl a le_rfl)
    have form := uniformFormula hn ha hab hR hf hg h hb hc hd
    exact ⟨form, sharp hn ha hab hR h.1 hz form⟩

end A056.OT.Radial
