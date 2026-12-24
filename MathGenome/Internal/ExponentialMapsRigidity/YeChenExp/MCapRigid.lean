import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MCapRigid
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MAutomorphism
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
import Mathlib.Analysis.SpecificLimits.Basic
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace YeChenExp.MCapRigid

open Set Filter Metric D12Complex Aut
open D12Complex.HalfplaneAutomorphisms (pair_comp pair_symm unitDisk_eq_ball)
open scoped Topology ENNReal

local notation "ℍ" => D12Complex.upperHalfPlane

private theorem zero_in_disk : (0 : ℂ) ∈ 𝔻 := mem_ball_self zero_lt_one

private theorem upper_ne_zero {z : ℂ} (hz : z ∈ ℍ) : z ≠ 0 := by
  rintro rfl
  simp [upperHalfPlane] at hz

private theorem center_distance_tendsto_zero {f : ℕ → Aut 𝔻}
    (h : Tendsto (fun n => toPlaneMap (f n) 0) atTop (𝓝 0)) :
    Tendsto (fun n => hyperbolicDistance 𝔻 (toPlaneMap (f n) 0) 0) atTop (𝓝 0) := by
  have ha : ContinuousAt Real.artanh 0 := by
    unfold Real.artanh
    fun_prop (disch := norm_num)
  have ht : Tendsto (fun n => Real.artanh ‖toPlaneMap (f n) 0‖) atTop (𝓝 0) := by
    have hn : Tendsto (fun n => ‖toPlaneMap (f n) 0‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using h.norm
    change Tendsto (Real.artanh ∘ fun n => ‖toPlaneMap (f n) 0‖) atTop (𝓝 0)
    simpa only [Real.artanh_zero] using ha.tendsto.comp hn
  refine (by simpa only [mul_zero, ENNReal.ofReal_zero] using
    ENNReal.tendsto_ofReal (ht.const_mul 2) :
    Tendsto (fun n => ENNReal.ofReal (2 * Real.artanh ‖toPlaneMap (f n) 0‖))
      atTop (𝓝 0)).congr fun n => ?_
  have hd : hyperbolicDistance 𝔻 (toPlaneMap (f n) 0) 0 =
      ENNReal.ofReal (2 * Real.artanh ‖DiskPhi (toPlaneMap (f n) 0) 0‖) :=
    hyperbolicDistance_unitDisk ((f n).mapsTo zero_in_disk) zero_in_disk
  rw [hd]
  simp [DiskPhi]

/-- To find a displaced cap it suffices to show that any sequence of collisions
converging to its boundary center forces the automorphisms to move zero by
a distance tending to zero. -/
private theorem cap_of_center_limit {S : Set (Aut 𝔻)} {ξ : ℂ} {ε : ℝ≥0∞}
    (hε : 0 < ε)
    (hsep : ∀ f ∈ S, f ≠ 1 → ε ≤ hyperbolicDistance 𝔻 (toPlaneMap f 0) 0)
    (hlim : ∀ (f : ℕ → Aut 𝔻) (x : ℕ → ℂ),
      (∀ n, f n ∈ S) → (∀ n, x n ∈ 𝔻) →
      Tendsto x atTop (𝓝 ξ) → Tendsto (fun n => toPlaneMap (f n) (x n)) atTop (𝓝 ξ) →
      Tendsto (fun n => toPlaneMap (f n) 0) atTop (𝓝 0)) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ f ∈ S, f ≠ 1 →
      Disjoint (toPlaneMap f '' (𝔻 ∩ disk ξ s)) (𝔻 ∩ disk ξ s) := by
  by_contra! hn
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)
  have hbad (n : ℕ) : ∃ f ∈ S, f ≠ 1 ∧ ∃ x ∈ 𝔻 ∩ disk ξ (r n),
      toPlaneMap f x ∈ 𝔻 ∩ disk ξ (r n) := by
    obtain ⟨f, hf, hne, hd⟩ := hn (r n) (by dsimp [r]; positivity)
      (by dsimp [r]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n])
    obtain ⟨_, ⟨x, hx, rfl⟩, hy⟩ := Set.not_disjoint_iff.mp hd
    exact ⟨f, hf, hne, x, hx, hy⟩
  choose f hf hne x hx hy using hbad
  have hr : Tendsto r atTop (𝓝 0) := by
    unfold r
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hl {z : ℕ → ℂ} (hz : ∀ n, z n ∈ disk ξ (r n)) : Tendsto z atTop (𝓝 ξ) :=
    tendsto_iff_dist_tendsto_zero.mpr <|
      squeeze_zero (fun _ => dist_nonneg) (fun n => (mem_ball.mp (hz n)).le) hr
  have h := center_distance_tendsto_zero
    (hlim f x hf (fun n => (hx n).1) (hl fun n => (hx n).2) (hl fun n => (hy n).2))
  have hle : ε ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds h
    (fun n => hsep _ (hf n) (hne n))
  exact (not_le_of_gt hε) hle

private theorem tendsto_center_of_chart {V : Set ℂ} {p q : ℂ → ℂ}
    (hpq : BiholomorphicPair 𝔻 V p q) {f : ℕ → Aut 𝔻}
    (h : Tendsto (fun n => p (toPlaneMap (f n) 0)) atTop (𝓝 (p 0))) :
    Tendsto (fun n => toPlaneMap (f n) 0) atTop (𝓝 0) := by
  have hc := (hpq.2.1.2 _ (hpq.2.2.1 zero_in_disk)).continuousAt
  have hq : Tendsto (fun n => q (p (toPlaneMap (f n) 0))) atTop (𝓝 (q (p 0))) :=
    hc.tendsto.comp h
  have he (n : ℕ) := hpq.2.2.2.2.1 ((f n).mapsTo zero_in_disk)
  simpa only [he, hpq.2.2.2.2.1 zero_in_disk] using hq

private theorem rotation_center_limit {p q : ℂ → ℂ}
    (hpq : BiholomorphicPair 𝔻 𝔻 p q) {f : ℕ → Aut 𝔻} {x : ℕ → ℂ} {w : ℂ}
    (hx : ∀ n, x n ∈ 𝔻) (hw : w ≠ 0)
    (hxlim : Tendsto (fun n => p (x n)) atTop (𝓝 w))
    (hylim : Tendsto (fun n => p (toPlaneMap (f n) (x n))) atTop (𝓝 w))
    (hform : ∀ n, ∃ v : ℂ, ∀ z ∈ 𝔻, p (toPlaneMap (f n) z) = v * p z) :
    Tendsto (fun n => toPlaneMap (f n) 0) atTop (𝓝 0) := by
  apply tendsto_center_of_chart hpq
  -- The quotient of the two colliding points in chart coordinates is the
  -- rotation factor, so it tends to one.
  have hrat := hylim.div hxlim hw
  have h := hrat.mul_const (p 0)
  rw [div_self hw, one_mul] at h
  refine h.congr' ?_
  filter_upwards [hxlim.eventually_ne hw] with n hn
  obtain ⟨v, hv⟩ := hform n
  change p (toPlaneMap (f n) (x n)) / p (x n) * p 0 = _
  rw [hv _ (hx n), hv _ zero_in_disk, mul_div_cancel_right₀ _ hn]

private theorem translation_center_limit {p q : ℂ → ℂ}
    (hpq : BiholomorphicPair 𝔻 ℍ p q) {f : ℕ → Aut 𝔻} {x : ℕ → ℂ} {w : ℂ}
    (hx : ∀ n, x n ∈ 𝔻)
    (hxlim : Tendsto (fun n => p (x n)) atTop (𝓝 w))
    (hylim : Tendsto (fun n => p (toPlaneMap (f n) (x n))) atTop (𝓝 w))
    (hform : ∀ n, ∃ a : ℝ, ∀ z ∈ 𝔻, p (toPlaneMap (f n) z) = p z + (a : ℂ)) :
    Tendsto (fun n => toPlaneMap (f n) 0) atTop (𝓝 0) := by
  apply tendsto_center_of_chart hpq
  -- The difference of the two colliding points is the translation parameter.
  have h := (hylim.sub hxlim).const_add (p 0)
  rw [sub_self, add_zero] at h
  refine h.congr fun n => ?_
  obtain ⟨a, ha⟩ := hform n
  rw [ha _ (hx n), ha _ zero_in_disk, add_sub_cancel_left]

private theorem axis_center_limit {p q : ℂ → ℂ}
    (hpq : BiholomorphicPair 𝔻 ℍ p q) {f : ℕ → Aut 𝔻} {x : ℕ → ℂ} {w : ℂ}
    (hx : ∀ n, x n ∈ 𝔻) (hw : w ≠ 0) (hwi : w.im = 0)
    (hxlim : Tendsto (fun n => p (x n)) atTop (𝓝 w))
    (hylim : Tendsto (fun n => p (toPlaneMap (f n) (x n))) atTop (𝓝 w))
    (hform : ∀ n, (∃ a : ℝ, 0 < a ∧
      ∀ z ∈ 𝔻, p (toPlaneMap (f n) z) = (a : ℂ) * p z) ∨
      (∃ a : ℝ, 0 < a ∧ ∀ z ∈ 𝔻, p (toPlaneMap (f n) z) = -(a : ℂ) / p z)) :
    Tendsto (fun n => toPlaneMap (f n) 0) atTop (𝓝 0) := by
  have hwr : w.re ≠ 0 := by
    intro hr
    exact hw (Complex.ext (by simpa using hr) (by simpa using hwi))
  have hpos : 0 < (w * w).re := by simpa [Complex.mul_re, hwi] using mul_self_pos.mpr hwr
  -- An endpoint swap gives a strictly negative real product. A collision
  -- approaching a nonzero real point gives an eventually positive real part.
  have hp := Complex.continuous_re.continuousAt.tendsto.comp (hylim.mul hxlim)
  have he := hp.eventually (Ioi_mem_nhds hpos)
  apply tendsto_center_of_chart hpq
  -- For the remaining dilations the quotient tends to one.
  have h := (hylim.div hxlim hw).mul_const (p 0)
  rw [div_self hw, one_mul] at h
  refine h.congr' ?_
  filter_upwards [he] with n hn
  have hz := upper_ne_zero (hpq.2.2.1 (hx n))
  rcases hform n with ⟨a, _, ha⟩ | ⟨a, hpa, ha⟩
  · change p (toPlaneMap (f n) (x n)) / p (x n) * p 0 = _
    rw [ha _ (hx n), ha _ zero_in_disk, mul_div_cancel_right₀ _ hz]
  · change 0 < (p (toPlaneMap (f n) (x n)) * p (x n)).re at hn
    rw [ha _ (hx n), div_mul_cancel₀ _ hz, Complex.neg_re, Complex.ofReal_re] at hn
    linarith

open private norm_difference_identity from MathGenome.Internal.ComplexAnalysis.D12Complex.Ch06.DiskAutomorphisms

/-- A disk chart is represented by a fractional linear map that is continuous
on the closed disk and maps the unit circle into itself. -/
private theorem disk_chart_extension {p q : ℂ → ℂ} (hpq : BiholomorphicPair 𝔻 𝔻 p q) :
    ∃ a u : ℂ, ‖a‖ < 1 ∧ ‖u‖ = 1 ∧
      EqOn p (fun z => u * DiskPhi a z) 𝔻 := by
  obtain ⟨⟨a, u⟩, ⟨ha, hu, he⟩, _⟩ :=
    DiskAutomorphisms.classification p ⟨q, hpq⟩
  exact ⟨a, u, mem_ball_zero_iff.mp ha, hu, he⟩

private theorem disk_chart_denominator {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - star a * z ≠ 0 := by
  intro h
  have hm := congrArg norm ((sub_eq_zero.mp h).symm)
  rw [norm_mul, norm_star, norm_one] at hm
  have := mul_le_mul_of_nonneg_left hz (norm_nonneg a)
  linarith

private theorem disk_chart_continuous {a u ξ : ℂ} (ha : ‖a‖ < 1) (hξ : ‖ξ‖ = 1) :
    ContinuousAt (fun z => u * DiskPhi a z) ξ := by
  unfold DiskPhi
  fun_prop (disch := exact disk_chart_denominator ha hξ.le)

private theorem disk_chart_boundary {a u ξ : ℂ}
    (ha : ‖a‖ < 1) (hu : ‖u‖ = 1) (hξ : ‖ξ‖ = 1) : ‖u * DiskPhi a ξ‖ = 1 := by
  have h := norm_difference_identity a ξ
  rw [hξ, one_pow, sub_self, mul_zero, sub_eq_zero] at h
  have he : ‖ξ - a‖ = ‖1 - star a * ξ‖ := by
    nlinarith [norm_nonneg (ξ - a), norm_nonneg (1 - star a * ξ)]
  rw [norm_mul, hu, one_mul, DiskPhi, norm_div, he,
    div_self (norm_ne_zero_iff.mpr (disk_chart_denominator ha hξ.le))]

private theorem disk_chart_preimage {a u ξ t : ℂ}
    (ha : ‖a‖ < 1) (hu : ‖u‖ = 1) (hξ : ‖ξ‖ = 1) (ht : ‖t‖ = 1)
    (h : u * DiskPhi a ξ = t) : ξ = (t + u * a) / (u + t * star a) := by
  have hd : u + t * star a ≠ 0 := by
    intro hz
    have he : u = -(t * star a) := eq_neg_of_add_eq_zero_left hz
    have hn := congrArg norm he
    rw [hu, norm_neg, norm_mul, ht, one_mul, norm_star] at hn
    linarith
  rw [DiskPhi, ← mul_div_assoc,
    div_eq_iff (disk_chart_denominator ha hξ.le)] at h
  apply (eq_div_iff hd).mpr
  linear_combination h

private theorem chart_sequence {p P : ℂ → ℂ} {ξ : ℂ}
    (he : EqOn p P 𝔻) (hc : ContinuousAt P ξ) {s : ℕ → ℂ}
    (hs : ∀ n, s n ∈ 𝔻) (ht : Tendsto s atTop (𝓝 ξ)) :
    Tendsto (fun n => p (s n)) atTop (𝓝 (P ξ)) :=
  (hc.tendsto.comp ht).congr fun n => (he (hs n)).symm

private theorem cayleyInverse_continuous {z : ℂ} (hz : z ≠ 1) :
    ContinuousAt cayleyInverse z := by
  unfold cayleyInverse
  fun_prop (disch := exact sub_ne_zero.mpr (Ne.symm hz))

private theorem cayleyInverse_boundary {z : ℂ} (hz : ‖z‖ = 1) :
    (cayleyInverse z).im = 0 := by
  rw [ElementaryMaps.cayleyInverse_im, Complex.normSq_eq_norm_sq, hz, one_pow,
    sub_self, zero_div]

private theorem cayleyInverse_nonzero {z : ℂ} (hz : z ≠ 1) (hzn : z ≠ -1) :
    cayleyInverse z ≠ 0 := by
  unfold cayleyInverse
  exact div_ne_zero (mul_ne_zero Complex.I_ne_zero (by
    intro h
    exact hzn (eq_neg_of_add_eq_zero_right h))) (sub_ne_zero.mpr (Ne.symm hz))


private theorem halfplane_caps {S : Set (Aut 𝔻)} {p q : ℂ → ℂ}
    (hpq : BiholomorphicPair 𝔻 ℍ p q) {ε : ℝ≥0∞} (hε : 0 < ε)
    (hsep : ∀ f ∈ S, f ≠ 1 → ε ≤ hyperbolicDistance 𝔻 (toPlaneMap f 0) 0)
    (K : Finset ℂ) (hK : K.card ≤ 2) (h1 : 1 ∈ K) (hnorm : ∀ t ∈ K, ‖t‖ = 1)
    (hlim : ∀ t ∉ K, ‖t‖ = 1 → ∀ (f : ℕ → Aut 𝔻) (x : ℕ → ℂ),
      (∀ n, f n ∈ S) → (∀ n, x n ∈ 𝔻) →
      Tendsto (fun n => p (x n)) atTop (𝓝 (cayleyInverse t)) →
      Tendsto (fun n => p (toPlaneMap (f n) (x n))) atTop (𝓝 (cayleyInverse t)) →
      Tendsto (fun n => toPlaneMap (f n) 0) atTop (𝓝 0)) :
    ∃ B : Finset ℂ, B.card ≤ 2 ∧ (↑B : Set ℂ) ⊆ T ∧
      ∀ ξ ∈ T, ξ ∉ B → ∃ s : ℝ, 0 < s ∧ s < 1 ∧
        ∀ f ∈ S, f ≠ 1 → Disjoint (toPlaneMap f '' (𝔻 ∩ disk ξ s)) (𝔻 ∩ disk ξ s) := by
  classical
  have hC : BiholomorphicPair ℍ D12Complex.unitDisk cayley cayleyInverse :=
    ElementaryMaps.cayley_biholomorphicPair
  rw [unitDisk_eq_ball] at hC
  obtain ⟨a, u, ha, hu, he⟩ := disk_chart_extension (pair_comp hpq hC)
  let P (z : ℂ) := u * DiskPhi a z
  let preimage (t : ℂ) := (t + u * a) / (u + t * star a)
  let B : Finset ℂ := (K.image preimage).filter (· ∈ T)
  refine ⟨B, (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans hK),
    fun ξ hξ => (Finset.mem_filter.mp hξ).2, ?_⟩
  intro ξ hξ hξB
  have hξnorm : ‖ξ‖ = 1 := by
    simpa [T, Specs.YeChenExp.Base.T, dist_zero_right] using (mem_sphere.mp hξ)
  have ht : P ξ ∉ K := by
    intro hmem
    have hpre := disk_chart_preimage ha hu hξnorm (hnorm _ hmem) (rfl : P ξ = P ξ)
    exact hξB (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨P ξ, hmem, hpre.symm⟩, hξ⟩)
  have hξ1 : P ξ ≠ 1 := fun h => ht (by simpa only [h] using h1)
  have hc : ContinuousAt (cayleyInverse ∘ P) ξ :=
    (cayleyInverse_continuous hξ1).comp (disk_chart_continuous ha hξnorm)
  have hep : EqOn p (cayleyInverse ∘ P) 𝔻 := by
    intro z hz
    change p z = cayleyInverse (P z)
    exact (ElementaryMaps.cayley_left_inverse (hpq.2.2.1 hz)).symm.trans
      (congrArg cayleyInverse (he hz))
  apply cap_of_center_limit hε hsep
  intro f x hf hx hxl hyl
  exact hlim _ ht (disk_chart_boundary ha hu hξnorm) f x hf hx
    (chart_sequence hep hc hx hxl)
    (chart_sequence hep hc (fun n => (f n).mapsTo (hx n)) hyl)

private theorem endpoint_caps {S : Set (Aut 𝔻)} {p q : ℂ → ℂ}
    (hpq : BiholomorphicPair 𝔻 ℍ p q) {ε : ℝ≥0∞} (hε : 0 < ε)
    (hsep : ∀ f ∈ S, f ≠ 1 → ε ≤ hyperbolicDistance 𝔻 (toPlaneMap f 0) 0)
    (hform : ∀ f ∈ S, (∃ a : ℝ, 0 < a ∧
      ∀ z ∈ 𝔻, p (toPlaneMap f z) = (a : ℂ) * p z) ∨
      (∃ a : ℝ, 0 < a ∧ ∀ z ∈ 𝔻, p (toPlaneMap f z) = -(a : ℂ) / p z)) :
    ∃ B : Finset ℂ, B.card ≤ 2 ∧ (↑B : Set ℂ) ⊆ T ∧
      ∀ ξ ∈ T, ξ ∉ B → ∃ s : ℝ, 0 < s ∧ s < 1 ∧
        ∀ f ∈ S, f ≠ 1 → Disjoint (toPlaneMap f '' (𝔻 ∩ disk ξ s)) (𝔻 ∩ disk ξ s) := by
  classical
  have hcard : ({1, -1} : Finset ℂ).card ≤ 2 := by
    simpa using Finset.card_insert_le (1 : ℂ) ({-1} : Finset ℂ)
  apply halfplane_caps hpq hε hsep {1, -1} hcard (by simp)
  · simp +contextual
  · intro t ht hnorm f x hf hx hxl hyl
    have h1 : t ≠ 1 := fun h => ht (by simp [h])
    have hneg : t ≠ -1 := fun h => ht (by simp [h])
    exact axis_center_limit hpq hx (cayleyInverse_nonzero h1 hneg)
      (cayleyInverse_boundary hnorm) hxl hyl (fun n => hform _ (hf n))

theorem common_displaced_cap : Specs.YeChenExp.MCapRigid.common_displaced_cap_type := by
  classical
  intro S hsep hcases
  obtain ⟨ε, hε, hsep⟩ := hsep
  rcases hcases with htriv | ⟨D, hD, hc⟩ | ⟨p, q, hpq, haxis⟩
  · refine ⟨∅, by simp, by simp, fun ξ _ _ => ⟨1 / 2, by norm_num, by norm_num, ?_⟩⟩
    intro f hf hne
    exact (hne (Set.mem_singleton_iff.mp (htriv hf))).elim
  · rcases MAutomorphism.disk_normal_forms D hD with
      ⟨p, q, u, hpq, hu, hune, hform⟩ | ⟨p, q, b, hpq, hb, hform⟩ |
      ⟨p, q, r, hpq, hr, hrne, hform⟩
    · obtain ⟨E, _, _, hE⟩ := MAutomorphism.chart_conjugacy hpq
      have hED := (hE D (fun z => u * z)).mp hform
      obtain ⟨a, v, ha, hv, he⟩ := disk_chart_extension hpq
      refine ⟨∅, by simp, by simp, fun ξ hξ _ => cap_of_center_limit hε hsep ?_⟩
      intro f x hf hx hxl hyl
      have hξnorm : ‖ξ‖ = 1 := by
        simpa [T, Specs.YeChenExp.Base.T, dist_zero_right] using (mem_sphere.mp hξ)
      have hw : v * DiskPhi a ξ ≠ 0 := by
        have hn := disk_chart_boundary ha hv hξnorm
        exact fun h => by simp [h] at hn
      have hcont := disk_chart_continuous (u := v) ha hξnorm
      refine rotation_center_limit hpq hx hw (chart_sequence he hcont hx hxl)
        (chart_sequence he hcont (fun n => (f n).mapsTo (hx n)) hyl) ?_
      intro n
      obtain ⟨c, _, h⟩ := (MAutomorphism.elliptic_centralizer (E D) (E (f n)) u hu hune hED).mp
        ((hc _ (hf n)).map E)
      exact ⟨c, (hE _ _).mpr h⟩
    · obtain ⟨E, _, _, hE⟩ := MAutomorphism.chart_conjugacy hpq
      have hED := (hE D (fun z => z + (b : ℂ))).mp hform
      apply halfplane_caps hpq hε hsep {1} (by simp) (by simp)
      · simp +contextual
      · intro t ht hn f x hf hx hxl hyl
        refine translation_center_limit hpq hx hxl hyl ?_
        intro n
        obtain ⟨a, h⟩ := (MAutomorphism.parabolic_centralizer (E D) (E (f n)) b hb hED).mp
          ((hc _ (hf n)).map E)
        exact ⟨a, (hE _ _).mpr h⟩
    · obtain ⟨E, _, _, hE⟩ := MAutomorphism.chart_conjugacy hpq
      have hED := (hE D (fun z => (r : ℂ) * z)).mp hform
      apply endpoint_caps hpq hε hsep
      intro f hf
      obtain ⟨a, ha, h⟩ := (MAutomorphism.hyperbolic_centralizer (E D) (E f) r hr hrne hED).mp
        ((hc _ hf).map E)
      exact Or.inl ⟨a, ha, (hE _ _).mpr h⟩
  · apply endpoint_caps hpq hε hsep
    intro f hf
    obtain ⟨g, hg, he⟩ := haxis f hf
    rcases (MAutomorphism.axis_endpoint_stabilizer g).mp hg with ⟨a, ha, h⟩ | ⟨a, ha, h⟩
    · exact Or.inl ⟨a, ha, fun z hz => (he hz).trans (h (hpq.2.2.1 hz))⟩
    · exact Or.inr ⟨a, ha, fun z hz => (he hz).trans (h (hpq.2.2.1 hz))⟩

end YeChenExp.MCapRigid
