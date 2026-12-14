import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Reflect
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ReflectActiveSums
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZGamma
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZMellin
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZLocalReflection
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Complex.PhragmenLindelof

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ReflectActiveSums
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ReflectLiftedCusp
open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

namespace LocalUniformity.Eisenstein.Reflect

open ReflectSpec ZMellinSpec CompletedSpec
open ZMaskSpec (admissibleBase rowElement elementIdeal)
open KubSpec (level)

noncomputable section

open private lambda_im from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZConventions
open private integral_vertical_eq integrable_heightWeight mellinTest_differentiable
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZGamma

private theorem lambda_nonzero : lambda ≠ 0 := by
  intro h
  have he := congrArg Complex.im h
  rw [lambda_im, Complex.zero_im] at he
  exact (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne' he

private theorem embedding_nonzero {h : Integer} (hn : h ≠ 0) : embedding h ≠ 0 :=
  fun he => hn (embedding_injective (he.trans (map_zero embedding).symm))

private theorem infinityNorm_pos {h₀ : Integer} (hn : h₀ ≠ 0) :
    0 < normSquared (infinityFrequency h₀) := by
  unfold normSquared infinityFrequency
  exact pow_pos (norm_pos_iff.mpr (div_ne_zero (embedding_nonzero hn) lambda_nonzero)) _

private theorem angular_nonzero {z : ℂ} (hz : z ≠ 0) : angular z ≠ 0 :=
  div_ne_zero hz (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))

private theorem twoPi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

theorem continuation_differentiable {J : ℂ → ℂ} (hJ : Differentiable ℂ J)
    {h₀ : Integer} (hn : h₀ ≠ 0) : Differentiable ℂ (ReflectSpec.continuation h₀ J) := by
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast twoPi_pos.ne'
  have hq : ((normSquared (infinityFrequency h₀) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (infinityNorm_pos hn).ne'
  unfold ReflectSpec.continuation
  have hd : Differentiable ℂ (fun z : ℂ => (Complex.Gamma z)⁻¹) := by
    simpa [one_div] using Complex.differentiable_one_div_Gamma
  exact (((hJ.mul_const _).mul
    ((differentiable_id.const_mul (2 : ℂ)).const_cpow (.inl hpi))).mul
    (differentiable_id.const_cpow (.inl hq))).mul
      (hd.comp (differentiable_id.add_const _)) |>.mul (hd.comp (differentiable_id.add_const _))

private theorem gamma_nonzero_right {s : ℂ} (hs : 1 < s.re) :
    Complex.Gamma (s + 1 / 3) ≠ 0 ∧ Complex.Gamma (s + 2 / 3) ≠ 0 := by
  constructor <;> apply Complex.Gamma_ne_zero_of_re_pos <;>
    simp only [Complex.add_re] <;>
    norm_num [Complex.div_re] <;> linarith

theorem continuation_eq_t0
    (hright : rightStatement)
    (h₀ : Integer) (θ : Hyperbolic.Coordinates → ℂ) (hθ : ThetaData h₀ θ)
    {moduli S} (D : ResidueData moduli S)
    (L : Integer) (hL : L ≠ 0) (hS : FixedSpec.Supported S L) (hR : level ∣ L)
    (hgen : normalizedGenerator (elementIdeal L hL) = L)
    (A : Row D h₀ L) (s : DirichletHalfPlane) :
    ReflectSpec.continuation h₀ (rowJ A hL θ) s.val = t0Value D A.ξ A.k A.f s := by
  obtain ⟨hbase, hsignal, hdiff, hinf, htrans, _⟩ := hθ
  have hj := (hright h₀ θ hbase hsignal hdiff hinf htrans D A.ξ A.ξ₀ A.k A.f A.hw
    L hL A.φ hS hR hgen A.factorizes A.mask s).2
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast twoPi_pos.ne'
  have hq : (↑(normSquared (infinityFrequency h₀)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (infinityNorm_pos hbase.2).ne'
  have ha : star (angular (infinityFrequency h₀)) ≠ 0 := by
    simpa [infinityFrequency] using angular_nonzero (div_ne_zero (embedding_nonzero hbase.2) lambda_nonzero)
  obtain ⟨hg₁, hg₂⟩ := gamma_nonzero_right s.property
  rw [ReflectSpec.continuation, rowJ, hj, gammaFactor, neg_mul, Complex.cpow_neg, Complex.cpow_neg]
  have hp := (Complex.cpow_ne_zero_iff.mpr (Or.inl hpi) :
    (2 * (Real.pi : ℂ)) ^ (2 * s.val) ≠ 0)
  have hqs := (Complex.cpow_ne_zero_iff.mpr (Or.inl hq) :
    (↑(normSquared (infinityFrequency h₀)) : ℂ) ^ s.val ≠ 0)
  generalize Complex.Gamma (s.val + 1 / 3) = u at hg₁ ⊢
  generalize Complex.Gamma (s.val + 2 / 3) = v at hg₂ ⊢
  field_simp [hp, hqs, ha, hg₁, hg₂, Complex.I_ne_zero]

theorem test_isMellinTest (R : CompactRatios) (V : Test R) : GinvSpec.IsMellinTest V.val := by
  have hs : tsupport V.val ⊆ Icc R.lower R.upper :=
    closure_minimal V.property.2 isClosed_Icc
  exact ⟨V.property.1, isCompact_Icc.of_isClosed_subset isClosed_closure hs,
    hs.trans (fun _ hx => R.lower_pos.trans_le hx.1)⟩

private theorem positive_cpow_differentiable {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (fun s : ℂ => (x : ℂ) ^ s) :=
  differentiable_id.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hx.ne'))

private theorem positive_cpow_bounded {x : ℝ} (hx : 0 < x) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖(x : ℂ) ^ s‖ ≤ C := by
  have hc : Continuous (fun r : ℝ => ‖(x : ℂ) ^ (r : ℂ)‖) :=
    ((positive_cpow_differentiable hx).continuous.comp Complex.continuous_ofReal).norm
  obtain ⟨C, hC⟩ : BddAbove ((fun r : ℝ => ‖(x : ℂ) ^ (r : ℂ)‖) '' Icc a b) :=
    (isCompact_Icc.image hc).bddAbove
  refine ⟨max C 0, le_max_right _ _, fun s ha hb => ?_⟩
  have hs := hC (mem_image_of_mem _ (show s.re ∈ Icc a b from ⟨ha, hb⟩))
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx] at hs ⊢
  simpa only [Complex.ofReal_re] using hs.trans (le_max_left C 0)

theorem shift_test_integral {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hpoly : PolynomialOnClosedStrips F) {V : ℝ → ℂ} (hV : GinvSpec.IsMellinTest V)
    {X a b : ℝ} (hX : 0 < X) (hab : a ≤ b) :
    let f := integrand F V X
    Complex.VerticalIntegrable f a ∧ Complex.VerticalIntegrable f b ∧
      verticalIntegral f a = verticalIntegral f b := by
  let f := integrand F V X
  have hdiff : Differentiable ℂ f :=
    (hF.mul ((mellinTest_differentiable hV).comp (differentiable_id.sub_const _))).mul
      ((positive_cpow_differentiable hX).comp (differentiable_id.sub_const _))
  obtain ⟨C, N, hC, hbF⟩ := hpoly a b hab
  obtain ⟨B, hB, hbV⟩ := Ginv.mellinRapidDecay V hV (a - 1 / 2) (b - 1 / 2) (N + 2)
  obtain ⟨E, hE, hbX⟩ := positive_cpow_bounded hX (a - 1 / 2) (b - 1 / 2)
  have hbox (s : ℂ) (ha : a ≤ s.re) (hb : s.re ≤ b) :
      ‖f s‖ ≤ (C * B * E) / (1 + |s.im|) ^ 2 := by
    have h₁ : a - 1 / 2 ≤ (s - 1 / 2).re := by norm_num [Complex.sub_re, Complex.div_re]; linarith
    have h₂ : (s - 1 / 2).re ≤ b - 1 / 2 := by norm_num [Complex.sub_re, Complex.div_re]; linarith
    have him : (s - 1 / 2).im = s.im := by norm_num [Complex.sub_im, Complex.div_im]
    have hn : 0 < 1 + |s.im| := by positivity
    calc
      ‖f s‖ ≤ (C * (1 + |s.im|) ^ N) * (B / (1 + |s.im|) ^ (N + 2)) * E := by
        simp only [f, integrand, norm_mul]
        gcongr
        · exact hbF s ha hb
        · simpa only [him] using hbV _ h₁ h₂
        · exact hbX _ h₁ h₂
      _ = _ := by rw [pow_add]; field_simp
  have hi (c : ℝ) (ha : a ≤ c) (hb : c ≤ b) : Complex.VerticalIntegrable f c := by
    apply (integrable_heightWeight.const_mul (C * B * E)).mono'
    · exact (hdiff.continuous.comp (by fun_prop)).aestronglyMeasurable
    · filter_upwards with t
      simpa [Complex.mul_re, Complex.mul_im, div_eq_mul_inv] using
        hbox ((c : ℂ) + (t : ℂ) * Complex.I)
          (by simpa [Complex.mul_re] using ha) (by simpa [Complex.mul_re] using hb)
  exact ⟨hi a le_rfl hab, hi b hab le_rfl,
    congrArg ((1 / (2 * Real.pi) : ℝ) • ·)
      (integral_vertical_eq hab (fun s _ _ => hdiff s) hbox (hi a le_rfl hab) (hi b hab le_rfl))⟩

private theorem line_integral_tsum {ι : Type*} [Countable ι] {f : ι → ℝ → ℂ}
    {M : ι → ℝ} {g : ℝ → ℝ} (hM : Summable M) (hg : Integrable g)
    (hf : ∀ i, AEStronglyMeasurable (f i))
    (hbound : ∀ i t, ‖f i t‖ ≤ M i * g t) :
    (∫ t : ℝ, ∑' i, f i t) = ∑' i, ∫ t : ℝ, f i t := by
  have hdom (i : ι) : Integrable (fun t => M i * g t) := hg.const_mul _
  have hint (i : ι) : Integrable (f i) :=
    (hdom i).mono' (hf i) (Eventually.of_forall (hbound i))
  symm
  apply integral_tsum_of_summable_integral_norm hint
  apply (hM.mul_right (∫ t, g t)).of_nonneg_of_le
  · intro i
    exact integral_nonneg (fun _ => norm_nonneg _)
  · intro i
    rw [← integral_const_mul]
    exact integral_mono (hint i).norm (hdom i) (hbound i)

theorem mellin_inversion_series {ι : Type*} [Countable ι] (a : ι → ℂ) (q : ι → ℝ)
    (hq : ∀ i, 0 < q i) {X σ : ℝ} (hX : 0 < X)
    {V : ℝ → ℂ} (hV : GinvSpec.IsMellinTest V)
    (ha : Summable (fun i => ‖a i‖ * q i ^ (-σ))) :
    verticalIntegral
      (integrand (fun s => ∑' i, a i * (q i : ℂ) ^ (-s)) V X) σ =
      ∑' i, (a i * (q i : ℂ) ^ (-(1 / 2 : ℂ))) * V (q i / X) := by
  let c := σ - 1 / 2
  let z (t : ℝ) : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
  let z₀ (t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  let b (i : ι) := a i * (q i : ℂ) ^ (-(1 / 2 : ℂ))
  let f (i : ι) (t : ℝ) : ℂ :=
    b i * ((q i / X : ℝ) : ℂ) ^ (-z t) * GinvSpec.mellinTransform V (z t)
  have hz (t : ℝ) : z t = z₀ t - 1 / 2 := by
    dsimp [z, z₀, c]
    push_cast
    ring
  have hq₀ (i : ι) : (q i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hq i).ne'
  have hnorm (i : ι) (t : ℝ) : ‖f i t‖ =
      (‖a i‖ * q i ^ (-σ) * X ^ c) * ‖GinvSpec.mellinTransform V (z t)‖ := by
    have hzr : (z t).re = c := by simp [z, Complex.mul_re]
    dsimp only [f, b]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hq i),
      Complex.norm_cpow_eq_rpow_re_of_pos (div_pos (hq i) hX)]
    simp only [Complex.neg_re, hzr]
    rw [Real.div_rpow (hq i).le hX.le, Real.rpow_neg hX.le,
      div_inv_eq_mul]
    norm_num [Complex.neg_re, Complex.div_re]
    rw [mul_assoc ‖a i‖, ← mul_assoc (q i ^ (-(1 / 2 : ℝ))), ← Real.rpow_add (hq i)]
    rw [show -(1 / 2 : ℝ) + -c = -σ by dsimp [c]; ring]
    simp [mul_assoc]
  have hf (i : ι) : AEStronglyMeasurable (f i) := by
    apply Continuous.aestronglyMeasurable
    refine (continuous_const.mul
      ((positive_cpow_differentiable (div_pos (hq i) hX)).continuous.comp ?_)).mul
        ((mellinTest_differentiable hV).continuous.comp ?_)
    · dsimp [z]; fun_prop
    · dsimp [z]; fun_prop
  have hsum := line_integral_tsum
    (ha.mul_right (X ^ c)) ((Ginv.mellinInversion V hV c).1.norm)
    hf (fun i t => (hnorm i t).le)
  have hpoint (i : ι) (t : ℝ) :
      a i * (q i : ℂ) ^ (-z₀ t) * GinvSpec.mellinTransform V (z t) *
        (X : ℂ) ^ (z t) = f i t := by
    dsimp only [f, b]
    rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg (hq i).le hX.le, Complex.cpow_neg (X : ℂ),
      div_inv_eq_mul]
    rw [show -z₀ t = -(1 / 2 : ℂ) + -z t by rw [hz]; ring,
      Complex.cpow_add _ _ (hq₀ i)]
    ring
  calc
    _ = (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, ∑' i, f i t := by
      unfold verticalIntegral
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      change integrand _ V X (z₀ t) = _
      rw [integrand, ← hz, ← tsum_mul_right, ← tsum_mul_right]
      exact tsum_congr (fun i => hpoint i t)
    _ = (1 / (2 * Real.pi) : ℝ) • ∑' i, ∫ t : ℝ, f i t := by rw [hsum]
    _ = _ := by
      rw [← tsum_const_smul'']
      apply tsum_congr
      intro i
      change ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t, f i t) = _
      have hinv := (Ginv.mellinInversion V hV c).2 (q i / X) (div_pos (hq i) hX)
      dsimp only [f]
      rw [show (fun t => b i * ((q i / X : ℝ) : ℂ) ^ (-z t) *
          GinvSpec.mellinTransform V (z t)) =
          (fun t => b i * (((q i / X : ℝ) : ℂ) ^ (-z t) *
          GinvSpec.mellinTransform V (z t))) from funext (fun _ => mul_assoc _ _ _),
          integral_const_mul, ← mul_assoc, mul_comm _ (b i), mul_assoc]
      exact congrArg (b i * ·) hinv

/-- The exponential bound supplied by reciprocal Gamma is enough to interpolate
polynomial bounds on the two boundary lines. -/
theorem polynomial_between_lines {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {a b A B C : ℝ} {N : ℕ} (hab : a < b) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (growth : ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖F z‖ ≤ A * Real.exp (B * (1 + |z.im|) ^ 2))
    (boundary : ∀ z : ℂ, z.re = a ∨ z.re = b → ‖F z‖ ≤ C * (1 + |z.im|) ^ N) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖F z‖ ≤ D * (1 + |z.im|) ^ N := by
  let U (z : ℂ) := z + ((1 - a : ℝ) : ℂ)
  let f (z : ℂ) := F z / U z ^ N
  have hUre (z : ℂ) (hz : a ≤ z.re) : 1 ≤ (U z).re := by simp only [U, Complex.add_re, Complex.ofReal_re]; linarith
  have hU₁ (z : ℂ) (hz : a ≤ z.re) : 1 ≤ ‖U z‖ := (hUre z hz).trans (Complex.re_le_norm _)
  have hUnz (z : ℂ) (hz : a ≤ z.re) : U z ≠ 0 :=
    norm_pos_iff.mp (zero_lt_one.trans_le (hU₁ z hz))
  have hUi (z : ℂ) : |z.im| ≤ ‖U z‖ := by simpa [U] using Complex.abs_im_le_norm (U z)
  have hdiff : DiffContOnCl ℂ f (Complex.re ⁻¹' Ioo a b) := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    have hr : a ≤ z.re := closure_minimal
      (show Complex.re ⁻¹' Ioo a b ⊆ Complex.re ⁻¹' Ici a from fun _ hz' => hz'.1.le)
      (isClosed_Ici.preimage Complex.continuous_re) hz
    exact ((hF z).div (((differentiable_id.add_const _) z).pow N)
      (pow_ne_zero _ (hUnz z hr))).differentiableWithinAt
  let δ := Real.pi / (b - a) / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : δ < Real.pi / (b - a) := by dsimp [δ]; linarith [div_pos Real.pi_pos (sub_pos.mpr hab)]
  have hbig : ∀ t : ℝ, 0 ≤ t →
      (1 + t) ^ 2 ≤ (2 + 4 / δ ^ 2) * Real.exp (δ * t) := by
    intro t ht
    have h₁ : 1 ≤ Real.exp (δ * t) := Real.one_le_exp (mul_nonneg hδ.le ht)
    have h₂ := Real.pow_div_factorial_le_exp (δ * t) (mul_nonneg hδ.le ht) 2
    norm_num at h₂
    have hd : t ^ 2 ≤ (2 / δ ^ 2) * Real.exp (δ * t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hδ)]
      nlinarith
    calc
      (1 + t) ^ 2 ≤ 2 + 2 * t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
      _ ≤ 2 * Real.exp (δ * t) + 2 * ((2 / δ ^ 2) * Real.exp (δ * t)) := by gcongr; linarith
      _ = _ := by ring
  have hO : ∃ c < Real.pi / (b - a), ∃ D : ℝ,
      f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Ioo a b)]
        (fun z => Real.exp (D * Real.exp (c * |z.im|))) := by
    refine ⟨δ, hδ', B * (2 + 4 / δ ^ 2), Asymptotics.IsBigO.of_bound A ?_⟩
    filter_upwards [((eventually_principal.mpr (Subset.rfl : Complex.re ⁻¹' Ioo a b ⊆ _))).filter_mono
      (inf_le_right : comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Ioo a b) ≤ _)] with z hz
    have ha : a ≤ z.re := hz.1.le
    have hb : z.re ≤ b := hz.2.le
    have hA : 0 ≤ A := nonneg_of_mul_nonneg_left
      ((norm_nonneg (F z)).trans (growth z ha hb)) (Real.exp_pos _)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      ‖f z‖ ≤ ‖F z‖ := by
        rw [show f z = F z / U z ^ N by rfl, norm_div, norm_pow]
        exact div_le_self (norm_nonneg _) (one_le_pow₀ (hU₁ z ha))
      _ ≤ A * Real.exp (B * (1 + |z.im|) ^ 2) := growth _ ha hb
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hbig _ (abs_nonneg _)) hB)) hA
  have hbound (z : ℂ) (hz : z.re = a ∨ z.re = b) : ‖f z‖ ≤ C * 2 ^ N := by
    have ha : a ≤ z.re := hz.elim (fun h => h.ge) (fun h => h ▸ hab.le)
    have hd : 0 < ‖U z‖ ^ N := pow_pos (norm_pos_iff.mpr (hUnz z ha)) _
    rw [show f z = F z / U z ^ N by rfl, norm_div, norm_pow, div_le_iff₀ hd]
    refine (boundary _ hz).trans ?_
    rw [mul_assoc, ← mul_pow]
    gcongr
    linarith [hU₁ z ha, hUi z]
  refine ⟨C * 2 ^ N * (1 + (b - a)) ^ N, by positivity, fun z ha hb => ?_⟩
  have hz := PhragmenLindelof.vertical_strip hdiff hO
    (fun z h => hbound z (Or.inl h)) (fun z h => hbound z (Or.inr h)) ha hb
  have hd : 0 < ‖U z‖ ^ N := pow_pos (norm_pos_iff.mpr (hUnz z ha)) _
  have hu : ‖U z‖ ≤ (1 + (b - a)) * (1 + |z.im|) := by
    rw [show U z = ((U z).re : ℂ) + ((U z).im : ℂ) * Complex.I from
      (Complex.re_add_im (U z)).symm]
    refine (norm_add_le _ _).trans ?_
    simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one]
    rw [abs_of_nonneg (zero_le_one.trans (hUre z ha))]
    have hr : (U z).re ≤ 1 + (b - a) := by simp only [U, Complex.add_re, Complex.ofReal_re]; linarith
    have hi : (U z).im = z.im := by simp [U]
    rw [hi]
    nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) (abs_nonneg z.im)]
  rw [show f z = F z / U z ^ N by rfl, norm_div, norm_pow, div_le_iff₀ hd] at hz
  refine hz.trans ?_
  rw [mul_assoc (C * 2 ^ N), ← mul_pow]
  gcongr

local instance : Countable Integer :=
  Function.Injective.countable (f := fun z : Integer => (z.re, z.im))
    (fun _ _ h => QuadraticAlgebra.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

local instance : Countable NonzeroIdeal :=
  Function.Injective.countable (f := normalizedGenerator) (by
    intro I J h
    apply Subtype.ext
    rw [← (Eis.normalized_generator_spec I).1.1,
      ← (Eis.normalized_generator_spec J).1.1, h])

private theorem norm_ideal_pos (I : NonzeroIdeal) : (0 : ℝ) < idealNorm I :=
  Nat.cast_pos.mpr (ZCount.ideal_norm_pos I)

private theorem dirichlet_coefficient_scale {n b : ℝ} (hn : 0 < n) (hb : 0 < b) :
    (Real.sqrt b : ℂ) * ((n * b ^ 3 : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) =
      ((Real.sqrt n * b : ℝ) : ℂ)⁻¹ := by
  rw [show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_mul,
    ← Complex.ofReal_inv]
  congr 1
  rw [Real.mul_rpow hn.le (by positivity), ← Real.rpow_natCast_mul hb.le,
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, mul_left_comm, ← Real.rpow_add hb,
    show (1 / 2 : ℝ) + ((3 : ℕ) : ℝ) * -(1 / 2) = -1 by norm_num,
    Real.rpow_neg hn.le, Real.rpow_neg_one]
  field_simp [Real.rpow_pos_of_pos hn (1 / 2 : ℝ) |>.ne', hb.ne']

theorem row_mellin_inversion (hright : rightStatement)
    (h₀ : Integer) (θ : Hyperbolic.Coordinates → ℂ) (hθ : ThetaData h₀ θ)
    {moduli S} (D : ResidueData moduli S)
    (L : Integer) (hL : L ≠ 0) (hS : FixedSpec.Supported S L) (hR : level ∣ L)
    (hgen : normalizedGenerator (elementIdeal L hL) = L)
    (A : Row D h₀ L) (R : CompactRatios) (V : Test R) (X : PositiveScale)
    (σ : ℝ) (hσ : 1 < σ) :
    tValue D A.ξ A.k A.f V X =
      verticalIntegral (integrand (ReflectSpec.continuation h₀ (rowJ A hL θ)) V X) σ := by
  let a (p : SquarefreeGoodIdeal S × GoodIdeal S) :=
    coefficientValue D A.ξ A.k A.f p.1 p.2 * (Real.sqrt (idealNorm p.2.val : ℝ) : ℂ)
  let q (p : SquarefreeGoodIdeal S × GoodIdeal S) :=
    (idealNorm p.1.val.val : ℝ) * (idealNorm p.2.val : ℝ) ^ 3
  have hq (p) : 0 < q p :=
    mul_pos (norm_ideal_pos _) (pow_pos (norm_ideal_pos _) _)
  have ha : Summable (fun p => ‖a p‖ * q p ^ (-σ)) := by
    have hs : (1 : ℝ) < (σ : ℂ).re := by simpa using hσ
    obtain ⟨hbase, hsignal, hdiff, hinf, htrans, _⟩ := hθ
    have H := (hright h₀ θ hbase hsignal hdiff hinf htrans D A.ξ A.ξ₀ A.k A.f A.hw
      L hL A.φ hS hR hgen A.factorizes A.mask ⟨σ, hs⟩).1.norm
    have he (p) : ‖rightTerm D A.ξ A.k A.f (σ : ℂ) p‖ = ‖a p‖ * q p ^ (-σ) := by
      change ‖a p * (q p : ℂ) ^ (-(σ : ℂ))‖ = _
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hq p)]
      simp
    simpa only [he] using H
  have hi := mellin_inversion_series a q hq X.property (test_isMellinTest R V) ha
  have ht : (∑' p, (a p * (q p : ℂ) ^ (-(1 / 2 : ℂ))) * V.val (q p / X)) =
      tValue D A.ξ A.k A.f V X := by
    unfold tValue
    apply tsum_congr
    intro p
    let n : ℝ := idealNorm p.1.val.val
    let b : ℝ := idealNorm p.2.val
    change (coefficientValue D A.ξ A.k A.f p.1 p.2 * (Real.sqrt b : ℂ) *
      ((n * b ^ 3 : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))) * V.val (q p / X) =
      coefficientValue D A.ξ A.k A.f p.1 p.2 * V.val (q p / X) / ((Real.sqrt n * b : ℝ) : ℂ)
    rw [mul_assoc _ (Real.sqrt b : ℂ), dirichlet_coefficient_scale
      (norm_ideal_pos p.1.val.val) (norm_ideal_pos p.2.val), div_eq_mul_inv]
    ring
  rw [← ht, ← hi]
  unfold verticalIntegral
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs : 1 < s.re := by simpa [s, Complex.mul_re] using hσ
  have he := continuation_eq_t0 hright h₀ θ hθ D L hL hS hR hgen A ⟨s, hs⟩
  change integrand (fun w => ∑' i, a i * (q i : ℂ) ^ (-w)) V X s =
    integrand (ReflectSpec.continuation h₀ (rowJ A hL θ)) V X s
  simp only [integrand]
  rw [show ReflectSpec.continuation h₀ (rowJ A hL θ) s = _ from he]
  rfl

private theorem gamma_reciprocal_quadratic_bound (a b : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖(Complex.Gamma z)⁻¹‖ ≤ Real.exp (B * (1 + |z.im|) ^ 2) := by
  obtain ⟨B, hB, h⟩ := ZGamma.reciprocalGammaGrowth a b
  refine ⟨B, hB.le, fun z ha hb => (h z ha hb).trans (Real.exp_le_exp.mpr ?_)⟩
  apply mul_le_mul_of_nonneg_left _ hB.le
  have hl : Real.log (2 + |z.im|) ≤ 1 + |z.im| := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < 2 + |z.im| by positivity)
    linarith
  have hm := mul_le_mul_of_nonneg_left hl (abs_nonneg z.im)
  nlinarith [abs_nonneg z.im]

theorem continuation_growth {J : ℂ → ℂ} (hJ : OnClosedVerticalStrips J)
    {h₀ : Integer} (hn : h₀ ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    ∃ A B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖ReflectSpec.continuation h₀ J z‖ ≤ A * Real.exp (B * (1 + |z.im|) ^ 2) := by
  obtain ⟨CJ, hCJ, hj⟩ := hJ a b hab
  obtain ⟨CP, hCP, hp⟩ := positive_cpow_bounded twoPi_pos (2 * a) (2 * b)
  obtain ⟨CQ, hCQ, hq⟩ := positive_cpow_bounded (infinityNorm_pos hn) a b
  obtain ⟨B₁, hB₁, hg₁⟩ := gamma_reciprocal_quadratic_bound (a + 1 / 3) (b + 1 / 3)
  obtain ⟨B₂, hB₂, hg₂⟩ := gamma_reciprocal_quadratic_bound (a + 2 / 3) (b + 2 / 3)
  let D := ‖((Complex.I / 4) * star (angular (infinityFrequency h₀)))⁻¹‖
  refine ⟨CJ * D * CP * CQ, B₁ + B₂, add_nonneg hB₁ hB₂, fun z ha hb => ?_⟩
  have hp' : ‖(2 * (Real.pi : ℂ)) ^ (2 * z)‖ ≤ CP := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
    apply hp <;> norm_num [Complex.mul_re] <;> linarith
  have hg₁' : ‖(Complex.Gamma (z + 1 / 3))⁻¹‖ ≤
      Real.exp (B₁ * (1 + |z.im|) ^ 2) := by
    apply (hg₁ (z + 1 / 3) ?_ ?_).trans_eq <;>
      norm_num [Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im] <;> linarith
  have hg₂' : ‖(Complex.Gamma (z + 2 / 3))⁻¹‖ ≤
      Real.exp (B₂ * (1 + |z.im|) ^ 2) := by
    apply (hg₂ (z + 2 / 3) ?_ ?_).trans_eq <;>
      norm_num [Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im] <;> linarith
  rw [ReflectSpec.continuation]
  simp only [norm_mul]
  rw [add_mul, Real.exp_add]
  change ‖J z‖ * D * _ * _ * _ * _ ≤ _
  rw [← mul_assoc (CJ * D * CP * CQ)]
  gcongr
  · exact hj z ha hb
  · exact hq z ha hb

private theorem finite_moving (S : Set (Ideal Integer)) {w : Integer} (hw : w ≠ 0) :
    Finite (ZMaskSpec.movingPrimes S w) := ZMask.moving_primes_finite S w hw

private theorem finite_residue (P : NonzeroIdeal) : Finite (Integer ⧸ P.val) :=
  Nat.finite_of_card_ne_zero (ZCount.ideal_norm_pos P).ne'

private theorem generator_nonzero (I : NonzeroIdeal) : normalizedGenerator I ≠ 0 := by
  intro h
  have he := (Eis.normalized_generator_spec I).1.1
  rw [h, principal, Ideal.span_singleton_eq_bot.mpr rfl] at he
  exact I.property he.symm

private def latticeFractions : AddSubgroup ℂ where
  carrier := {z | ∃ a c : Integer, c ≠ 0 ∧ z = embedding a / embedding c}
  zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro z z' ⟨a, c, hc, rfl⟩ ⟨b, d, hd, rfl⟩
    refine ⟨a * d + b * c, c * d, mul_ne_zero hc hd, ?_⟩
    simp only [map_add, map_mul]
    field_simp [embedding_nonzero hc, embedding_nonzero hd]
  neg_mem' := by
    rintro z ⟨a, c, hc, rfl⟩
    exact ⟨-a, c, hc, by simp [neg_div]⟩

private theorem shift_in_fraction {S : Set (Ideal Integer)} {w : Integer}
    (hw : w ≠ 0) {F : NonzeroIdeal} (ℓ : ZMaskSpec.shiftIndices F S w) :
    ZMaskSpec.shift ℓ ∈ latticeFractions := by
  have := finite_moving S hw
  let := Fintype.ofFinite (ZMaskSpec.movingPrimes S w)
  unfold ZMaskSpec.shift
  rw [finsum_eq_sum_of_fintype]
  refine latticeFractions.add_mem ⟨_, _, generator_nonzero F, rfl⟩
    (latticeFractions.sum_mem fun P _ => ⟨_, _, generator_nonzero P.val, rfl⟩)

private theorem matrix_of_fraction (hred : ZLocalReflectionSpec.reduceFractionStatement)
    {z : ℂ} (hz : z ∈ latticeFractions) :
    ∃ g : KubSpec.Group, g.val 1 0 ≠ 0 ∧
      z = embedding (g.val 0 0) / embedding (g.val 1 0) := by
  obtain ⟨a, c, hc, rfl⟩ := hz
  obtain ⟨a₀, c₀, d, hc₀, hd, ⟨u, v, huv⟩, rfl, rfl⟩ := hred c a hc
  let g : KubSpec.Group := ⟨!![a₀, -v; c₀, u], by
    rw [Matrix.det_fin_two_of]
    linear_combination huv⟩
  refine ⟨g, hc₀, ?_⟩
  change embedding (a₀ * d) / embedding (c₀ * d) = embedding a₀ / embedding c₀
  rw [map_mul, map_mul, mul_div_mul_right _ _ (embedding_nonzero hd)]

private theorem cuspNorm_pos {h : Integer} (hn : h ≠ 0) : 0 < normSquared (cuspFrequency h) := by
  have hR : level ≠ 0 := by
    unfold level
    exact pow_ne_zero _ (by decide : ramifiedInteger ≠ 0)
  unfold normSquared cuspFrequency
  exact pow_pos (norm_pos_iff.mpr
    (div_ne_zero (embedding_nonzero hn) (mul_ne_zero lambda_nonzero (embedding_nonzero hR)))) _

private theorem left_sum_norm_bound (hleft : leftStatement)
    {θ : Hyperbolic.Coordinates → ℂ} (hθ : ContDiffOn ℝ ∞ θ Hyperbolic.upper)
    (g : KubSpec.Group) (hg : g.val 1 0 ≠ 0) (d : Integer → ℂ) (hd : CuspExpansion θ g d)
    (a : ℝ) (ha : a < 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, s.re = a → ‖∑' h, leftTerm g d s h‖ ≤ C := by
  have hbase := (hleft θ hθ g hg d hd a (by simpa using ha)).2.1.norm
  refine ⟨∑' h, ‖leftTerm g d a h‖, tsum_nonneg fun _ => norm_nonneg _, fun s hs => ?_⟩
  have hnorm (h : ZTranslatesSpec.NonzeroIndex) :
      ‖leftTerm g d s h‖ = ‖leftTerm g d a h‖ := by
    simp only [leftTerm, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (cuspNorm_pos h.property),
      Complex.sub_re, Complex.one_re, Complex.ofReal_re, hs]
  have hsum : Summable (fun h => ‖leftTerm g d s h‖) := by simpa only [hnorm] using hbase
  simpa only [hnorm] using norm_tsum_le_tsum_norm hsum

private theorem right_boundary (hright : rightStatement)
    (h₀ : Integer) (θ : Hyperbolic.Coordinates → ℂ) (hθ : ThetaData h₀ θ)
    {moduli S} (D : ResidueData moduli S)
    (L : Integer) (hL : L ≠ 0) (hS : FixedSpec.Supported S L) (hR : level ∣ L)
    (hgen : normalizedGenerator (elementIdeal L hL) = L) (A : Row D h₀ L)
    (b : ℝ) (hb : 1 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, s.re = b → ‖ReflectSpec.continuation h₀ (rowJ A hL θ) s‖ ≤ C := by
  have hb' : 1 < (b : ℂ).re := by simpa using hb
  have ⟨hbase, hsignal, hdiff, hinf, htrans, _⟩ := hθ
  have H := (hright h₀ θ hbase hsignal hdiff hinf htrans D A.ξ A.ξ₀ A.k A.f A.hw
    L hL A.φ hS hR hgen A.factorizes A.mask ⟨b, hb'⟩).1.norm
  refine ⟨∑' p, ‖rightTerm D A.ξ A.k A.f (b : ℂ) p‖,
    tsum_nonneg (fun _ => norm_nonneg _), fun s hs => ?_⟩
  have hnorm (p : SquarefreeGoodIdeal S × GoodIdeal S) :
      ‖rightTerm D A.ξ A.k A.f s p‖ = ‖rightTerm D A.ξ A.k A.f (b : ℂ) p‖ := by
    have hp : 0 < (idealNorm p.1.val.val : ℝ) * (idealNorm p.2.val : ℝ) ^ 3 :=
      mul_pos (norm_ideal_pos _) (pow_pos (norm_ideal_pos _) _)
    simp only [rightTerm, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hp,
      Complex.neg_re, Complex.ofReal_re, hs]
  have hsum : Summable (fun p => ‖rightTerm D A.ξ A.k A.f s p‖) := by
    simpa only [hnorm] using H
  rw [show ReflectSpec.continuation h₀ (rowJ A hL θ) s =
      t0Value D A.ξ A.k A.f ⟨s, hs ▸ hb⟩ from
      continuation_eq_t0 hright h₀ θ hθ D L hL hS hR hgen A ⟨s, hs ▸ hb⟩]
  change ‖∑' p, rightTerm D A.ξ A.k A.f s p‖ ≤ _
  simpa only [hnorm] using norm_tsum_le_tsum_norm hsum

private theorem gamma_boundary (a : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, s.re = a → 1 ≤ |s.im| →
      ‖gammaFactor (1 - s) * (Complex.Gamma (s + 1 / 3))⁻¹ *
        (Complex.Gamma (s + 2 / 3))⁻¹‖ ≤ C * (1 + |s.im|) ^ (⌈2 * (1 - 2 * a)⌉₊ : ℕ) := by
  let R := 3 + |a|
  have hR : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨C, hC, h⟩ := ZGamma.gammaRatio R hR
  refine ⟨C ^ 2, sq_nonneg _, fun s hs ht => ?_⟩
  have hratio (k : ℝ) (hk₀ : 0 ≤ k) (hk₁ : k ≤ 1) :
      ‖Complex.Gamma (1 - s + (k : ℂ)) * (Complex.Gamma (s + (k : ℂ)))⁻¹‖ ≤
        C * (1 + |s.im|) ^ (1 - 2 * a) := by
    have h1 : |1 - a + k| ≤ R := by
      apply abs_le.mpr
      have ha := abs_le.mp (le_refl |a|)
      dsimp [R]
      constructor <;> linarith [ha.1, ha.2]
    have h2 : |a + k| ≤ R := by
      apply abs_le.mpr
      have ha := abs_le.mp (le_refl |a|)
      dsimp [R]
      constructor <;> linarith [ha.1, ha.2]
    have hnum : 1 - s + (k : ℂ) =
        star (((1 - a + k : ℝ) : ℂ) + (s.im : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hs]
    have hden : s + (k : ℂ) = ((a + k : ℝ) : ℂ) + (s.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hs]
    have hh := (h (1 - a + k) (a + k) s.im h1 h2 ht).2
    rw [show 1 - a + k - (a + k) = 1 - 2 * a by ring] at hh
    have hcΓ (z : ℂ) : Complex.Gamma (star z) = star (Complex.Gamma z) := Complex.Gamma_conj z
    simpa only [hnum, hden, hcΓ, norm_mul, norm_star, norm_inv, div_eq_mul_inv]
      using hh
  have hA := hratio (1 / 3) (by norm_num) (by norm_num)
  have hB := hratio (2 / 3) (by norm_num) (by norm_num)
  push_cast at hA hB
  rw [gammaFactor, show ∀ x y u v : ℂ, x * y * u * v = (x * u) * (y * v) by intros; ring]
  rw [norm_mul]
  refine (mul_le_mul hA hB (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_mul_mul_comm, ← sq, ← Real.rpow_add (by positivity), ← Real.rpow_natCast (1 + |s.im|)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
  apply Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg s.im])
  convert Nat.le_ceil (2 * (1 - 2 * a)) using 1; ring

private theorem compact_part_of_line {F : ℂ → ℂ} (hF : Continuous F) (a : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, s.re = a → |s.im| ≤ 1 → ‖F s‖ ≤ C := by
  let f (t : ℝ) := ‖F ((a : ℂ) + (t : ℂ) * Complex.I)‖
  have hc : Continuous f := (hF.comp (by fun_prop)).norm
  obtain ⟨C, hC⟩ := (isCompact_Icc.image hc (s := Icc (-1 : ℝ) 1)).bddAbove
  refine ⟨max 0 C, le_max_left _ _, fun s hs ht => ?_⟩
  have h := hC (mem_image_of_mem f (abs_le.mp ht))
  have he : ((a : ℂ) + (s.im : ℂ) * Complex.I) = s := by
    rw [← hs, Complex.re_add_im]
  simpa only [f, he] using (show f s.im ≤ C from h).trans (le_max_right 0 C)

private theorem left_boundary_translate (hleft : leftStatement)
    {θ : Hyperbolic.Coordinates → ℂ} (hθ : ContDiffOn ℝ ∞ θ Hyperbolic.upper)
    {h₀ : Integer} (hn : h₀ ≠ 0)
    (g : KubSpec.Group) (hg : g.val 1 0 ≠ 0) (d : Integer → ℂ) (hd : CuspExpansion θ g d)
    (a : ℝ) (ha : a < 0) :
    let z := embedding (g.val 0 0) / embedding (g.val 1 0)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, s.re = a → 1 ≤ |s.im| →
      ‖ReflectSpec.continuation h₀ (translateIntegral θ z) s‖ ≤
        C * (1 + |s.im|) ^ (⌈2 * (1 - 2 * a)⌉₊ : ℕ) := by
  let c := embedding (g.val 1 0)
  let q := normSquared c
  let qc := normSquared (infinityFrequency h₀)
  have hp : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  have hq : 0 < q := pow_pos (norm_pos_iff.mpr (embedding_nonzero hg)) _
  have hqc : 0 < qc := infinityNorm_pos hn
  let K (s : ℂ) :=
    -(Complex.I / 4) * (2 * (Real.pi : ℂ)) ^ (2 * s - 2) *
      star (angular c) ^ 2 * (q : ℂ) ^ (1 - 2 * s) *
      ((Complex.I / 4) * star (angular (infinityFrequency h₀)))⁻¹ *
      (2 * (Real.pi : ℂ)) ^ (2 * s) * (qc : ℂ) ^ s
  have hK (s : ℂ) (hs : s.re = a) : ‖K s‖ = ‖K a‖ := by
    simp only [K, norm_mul, hp, Complex.norm_cpow_eq_rpow_re_of_pos twoPi_pos,
      Complex.norm_cpow_eq_rpow_re_of_pos hq, Complex.norm_cpow_eq_rpow_re_of_pos hqc,
      Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, hs]
    norm_num
  obtain ⟨S, hS, hsum⟩ := left_sum_norm_bound hleft hθ g hg d hd a ha
  obtain ⟨G, hG, hgamma⟩ := gamma_boundary a
  refine ⟨‖K a‖ * S * G, by positivity, fun s hs ht => ?_⟩
  have hs₀ : s.re < 0 := hs ▸ ha
  have he := (hleft θ hθ g hg d hd s hs₀).2.2
  rw [ReflectSpec.continuation, he]
  have he' :
      -(Complex.I / 4) * (2 * (Real.pi : ℂ)) ^ (2 * s - 2) * gammaFactor (1 - s) *
              star (angular c) ^ 2 * (q : ℂ) ^ (1 - 2 * s) *
              (∑' h, leftTerm g d s h) *
            ((Complex.I / 4) * star (angular (infinityFrequency h₀)))⁻¹ *
          (2 * (Real.pi : ℂ)) ^ (2 * s) * (qc : ℂ) ^ s *
          (Complex.Gamma (s + 1 / 3))⁻¹ * (Complex.Gamma (s + 2 / 3))⁻¹ =
        K s * (∑' h, leftTerm g d s h) *
          (gammaFactor (1 - s) * (Complex.Gamma (s + 1 / 3))⁻¹ *
            (Complex.Gamma (s + 2 / 3))⁻¹) := by dsimp only [K]; ring
  change ‖_‖ ≤ _
  rw [he', norm_mul, norm_mul, hK s hs, mul_assoc (‖K a‖ * S)]
  gcongr
  · exact hsum s hs
  · exact hgamma s hs ht

set_option maxHeartbeats 1400000 in
private theorem left_boundary (hleft : leftStatement)
    (hred : ZLocalReflectionSpec.reduceFractionStatement)
    (h₀ : Integer) (θ : Hyperbolic.Coordinates → ℂ) (hθ : ThetaData h₀ θ)
    {moduli S} {D : ResidueData moduli S} {L : Integer} (hL : L ≠ 0) (A : Row D h₀ L)
    (a : ℝ) (ha : a < 0)
    (hcont : Continuous (ReflectSpec.continuation h₀ (rowJ A hL θ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, s.re = a →
      ‖ReflectSpec.continuation h₀ (rowJ A hL θ) s‖ ≤
        C * (1 + |s.im|) ^ (⌈2 * (1 - 2 * a)⌉₊ : ℕ) := by
  classical
  obtain ⟨hbase, _, hdiff, _, ⟨C, hC, htrans⟩, _⟩ := hθ
  let W := elementIdeal _ A.hw
  let F := elementIdeal L hL
  let Ind := ZMaskSpec.shiftIndices F S (rowElement A.k A.f)
  have hfin (I : NonzeroIdeal) : Finite (Integer ⧸ I.val) :=
    Nat.finite_of_card_ne_zero (ZCount.ideal_norm_pos I).ne'
  have : Finite (ZMaskSpec.movingPrimes S (rowElement A.k A.f)) := finite_moving S A.hw
  let : Fintype (ZMaskSpec.movingPrimes S (rowElement A.k A.f)) := Fintype.ofFinite _
  let (P : ZMaskSpec.movingPrimes S (rowElement A.k A.f)) : Fintype (Integer ⧸ P.val.val) :=
    @Fintype.ofFinite _ (hfin _)
  let : Fintype (Integer ⧸ F.val) := @Fintype.ofFinite _ (hfin F)
  let : Fintype Ind := by
    change Fintype ((Integer ⧸ F.val) × (∀ P : ZMaskSpec.movingPrimes S (rowElement A.k A.f),
      Integer ⧸ P.val.val))
    infer_instance
  have htr (ℓ : Ind) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, s.re = a → 1 ≤ |s.im| →
        ‖ReflectSpec.continuation h₀ (translateIntegral θ (ZMaskSpec.shift ℓ)) s‖ ≤
          B * (1 + |s.im|) ^ (⌈2 * (1 - 2 * a)⌉₊ : ℕ) := by
    obtain ⟨g, hg, he⟩ := matrix_of_fraction hred (shift_in_fraction A.hw ℓ)
    obtain ⟨c, d, hcd, hder, _, hex⟩ := htrans g
    rw [he]
    exact left_boundary_translate hleft hdiff hbase.2 g hg d ⟨C, c, hC, hcd, hder, hex⟩ a ha
  choose B hB hb using htr
  let w (ℓ : Ind) := ZMaskSpec.shiftWeight W A.φ ℓ
  let T := ∑ ℓ : Ind, ‖w ℓ‖ * B ℓ
  have hT : 0 ≤ T := Finset.sum_nonneg (fun ℓ _ => mul_nonneg (norm_nonneg _) (hB ℓ))
  obtain ⟨K, hK, hk⟩ := compact_part_of_line hcont a
  refine ⟨max K T, hK.trans (le_max_left _ _), fun s hs => ?_⟩
  have he : 1 ≤ (1 + |s.im|) ^ (⌈2 * (1 - 2 * a)⌉₊ : ℕ) :=
    one_le_pow₀ (by linarith [abs_nonneg s.im])
  by_cases ht : 1 ≤ |s.im|
  · have hrow :
        ReflectSpec.continuation h₀ (rowJ A hL θ) s =
          ∑ ℓ : Ind, w ℓ * ReflectSpec.continuation h₀
            (translateIntegral θ (ZMaskSpec.shift ℓ)) s := by
      unfold ReflectSpec.continuation rowJ rowIntegral
      rw [finsum_eq_sum_of_fintype]
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ℓ _
      simp only [w, W, mul_assoc]
    rw [hrow]
    refine (norm_sum_le _ _).trans ?_
    have h : (∑ ℓ : Ind, ‖w ℓ * ReflectSpec.continuation h₀
          (translateIntegral θ (ZMaskSpec.shift ℓ)) s‖) ≤
        T * (1 + |s.im|) ^ (⌈2 * (1 - 2 * a)⌉₊ : ℕ) := by
      unfold T
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro ℓ _
      rw [norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb ℓ s hs ht) (norm_nonneg _)
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · exact (hk s hs (le_of_not_ge ht)).trans
      ((le_max_left _ _).trans (le_mul_of_one_le_right (hK.trans (le_max_left _ _)) he))

private theorem prove_continuation (hrow : rowRegularityStatement) (hright : rightStatement)
    (hleft : leftStatement) (hred : ZLocalReflectionSpec.reduceFractionStatement) :
    continuationStatement := by
  intro h₀ θ hθ moduli S D L hL hS hR hgen A
  have ⟨hbase, _, hdiff, hinf, htrans, _⟩ := hθ
  have hj := hrow h₀ θ hdiff hinf htrans (elementIdeal L hL) (elementIdeal _ A.hw)
    (S := S) (w := rowElement A.k A.f) A.hw A.φ
  have hd := continuation_differentiable hj.1 hbase.2
  refine ⟨hd, ?_, fun s => continuation_eq_t0 hright h₀ θ hθ D L hL hS hR hgen A s⟩
  intro a b hab
  let left := min a (-1)
  let right := max b 2
  have hla : left ≤ a := min_le_left _ _
  have hbr : b ≤ right := le_max_left _ _
  have hl : left < 0 := (min_le_right _ _).trans_lt (by norm_num)
  have hr : 1 < right := (by norm_num : (1 : ℝ) < 2).trans_le (le_max_right _ _)
  have hlr : left < right := hl.trans (zero_lt_one.trans hr)
  obtain ⟨A', B, hB, hgrowth⟩ := continuation_growth hj.2 hbase.2 hlr.le
  obtain ⟨C₁, hC₁, hleft'⟩ := left_boundary hleft hred h₀ θ hθ hL A left hl hd.continuous
  obtain ⟨C₂, hC₂, hright'⟩ := right_boundary hright h₀ θ hθ D L hL hS hR hgen A right hr
  let N : ℕ := ⌈2 * (1 - 2 * left)⌉₊
  have hboundary (z : ℂ) (hz : z.re = left ∨ z.re = right) :
      ‖ReflectSpec.continuation h₀ (rowJ A hL θ) z‖ ≤ max C₁ C₂ * (1 + |z.im|) ^ N := by
    rcases hz with hl' | hr'
    · exact (hleft' z hl').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · have hpow : 1 ≤ (1 + |z.im|) ^ N := one_le_pow₀ (by linarith [abs_nonneg z.im])
      exact (hright' z hr').trans ((le_max_right _ _).trans
        (le_mul_of_one_le_right (hC₂.trans (le_max_right _ _)) hpow))
  obtain ⟨K, hK, hpoly⟩ := polynomial_between_lines hd hlr
    (hC₁.trans (le_max_left _ _)) hB hgrowth hboundary
  exact ⟨K, N, hK, fun z ha hb => hpoly z (hla.trans ha) (hb.trans hbr)⟩

private theorem prove_contour (hrow : rowRegularityStatement) (hright : rightStatement)
    (hleft : leftStatement) (hred : ZLocalReflectionSpec.reduceFractionStatement) :
    contourStatement := by
  intro h₀ θ hθ moduli S D L hL hS hR hgen A R V X I σ hσ
  obtain ⟨hd, hpoly, _⟩ := prove_continuation hrow hright hleft hred h₀ θ hθ
    D L hL hS hR hgen A
  have hab : (-1 / 2 : ℝ) ≤ σ := by linarith
  obtain ⟨h₁, h₂, he⟩ := shift_test_integral hd hpoly (test_isMellinTest R V) X.property hab
  exact ⟨h₂, h₁, row_mellin_inversion hright h₀ θ hθ D L hL hS hR hgen A R V X σ hσ,
    he.symm⟩

/-- At the initial reflected line, the majorant is the absolute Dirichlet
series at exponent 3/2 times the integrable Mellin kernel. -/
theorem integrate_reflected_series {ι : Type*} [Countable ι]
    (d : ι → ℂ) (q : ι → ℝ) (hq : ∀ i, 0 < q i) {Y : ℝ} (hY : 0 < Y)
    {V : ℝ → ℂ} (hV : GinvSpec.IsMellinTest V)
    (hsum : Summable (fun i => ‖d i‖ / Real.sqrt (q i) ^ 3)) :
    Complex.VerticalIntegrable
      (fun z => ∑' i, (d i / (Real.sqrt (q i) : ℂ)) *
        ZGammaSpec.sharpIntegrand V (Y * q i) z) 1 ∧
    Summable (fun i => d i * ZGammaSpec.sharp V (Y * q i) / (Real.sqrt (q i) : ℂ)) ∧
    verticalIntegral
      (fun z => ∑' i, (d i / (Real.sqrt (q i) : ℂ)) *
        ZGammaSpec.sharpIntegrand V (Y * q i) z) 1 =
      ∑' i, d i * ZGammaSpec.sharp V (Y * q i) / (Real.sqrt (q i) : ℂ) := by
  let line (t : ℝ) : ℂ := 1 + (t : ℂ) * Complex.I
  let g (t : ℝ) := ‖ZGammaSpec.sharpIntegrand V 1 (line t)‖
  let f (i : ι) (t : ℝ) :=
    (d i / (Real.sqrt (q i) : ℂ)) * ZGammaSpec.sharpIntegrand V (Y * q i) (line t)
  let M (i : ι) := ‖d i‖ / Real.sqrt (q i) ^ 3 / Y
  have hM : Summable M := hsum.div_const Y
  have hg : Integrable g := (ZGamma.sharpConvergent V hV 1 zero_lt_one).norm
  have hfi (i : ι) : Integrable (f i) :=
    (ZGamma.sharpConvergent V hV (Y * q i) (mul_pos hY (hq i))).const_mul _
  have hnorm (i : ι) (t : ℝ) : ‖f i t‖ = M i * g t := by
    have hre : (line t).re = 1 := by simp [line, Complex.mul_re]
    simp only [f, M, g, ZGammaSpec.sharpIntegrand, norm_mul, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_cpow_eq_rpow_re_of_pos
        (mul_pos hY (hq i)), Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_one, Complex.neg_re,
      hre, Real.one_rpow, mul_one, Real.rpow_neg_one]
    rw [pow_succ, Real.sq_sqrt (hq i).le]
    ring
  have hsum_int := line_integral_tsum hM hg (fun i => (hfi i).1) (fun i t => (hnorm i t).le)
  have he (i : ι) :
      (1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ, f i t) =
        d i * ZGammaSpec.sharp V (Y * q i) / (Real.sqrt (q i) : ℂ) := by
    simp only [f, integral_const_mul, ZGammaSpec.sharp, Complex.real_smul]
    change _ * (d i / (Real.sqrt (q i) : ℂ) * _) = _
    ring
  refine ⟨?_, ?_, ?_⟩
  · change Integrable (fun t => ∑' i, f i t)
    refine (hg.const_mul (∑' i, M i)).mono' ?_ (Eventually.of_forall fun t => ?_)
    · exact (AEMeasurable.tsum fun i => (hfi i).aemeasurable).aestronglyMeasurable
    · have hs : Summable fun i => ‖f i t‖ := by
        simpa only [hnorm] using hM.mul_right (g t)
      simpa only [hnorm, tsum_mul_right] using norm_tsum_le_tsum_norm hs
  · have h₁ : Summable fun i => ‖∫ t : ℝ, f i t‖ := by
      apply (hM.mul_right (∫ t, g t)).of_nonneg_of_le (fun _ => norm_nonneg _) _
      intro i
      rw [← integral_const_mul]
      exact (norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (Eventually.of_forall (hnorm i)))
    have h₂ := h₁.of_norm
    simpa only [he] using h₂.const_smul (1 / (2 * Real.pi) : ℝ)
  · change ((1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, ∑' i, f i t) = _
    rw [hsum_int, ← tsum_const_smul'']
    exact tsum_congr he

/-- The moving denominator contributes only to the argument of the reflected test. -/
theorem conductor_powers (P A B C X : ℝ)
    (hP : 0 < P) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hX : 0 < X)
    (t : ℂ) :
    let s := 1 / 2 - t
    (P : ℂ) ^ (4 * s - 2) * (A : ℂ) ^ s * (C : ℂ) ^ (1 - 2 * s) *
      (B : ℂ) ^ (s - 1) * (X : ℂ) ^ (s - 1 / 2) =
        ((Real.sqrt A / Real.sqrt B : ℝ) : ℂ) *
          (((P ^ 4 * A * B * X / C ^ 2 : ℝ)) : ℂ) ^ (-t) := by
  dsimp only
  rw [show 4 * (1 / 2 - t) - 2 = 4 * (-t) by ring,
    show 1 - 2 * (1 / 2 - t) = -(2 * (-t)) by ring,
    show 1 / 2 - t - 1 = -(1 / 2) + -t by ring,
    show 1 / 2 - t - 1 / 2 = -t by ring, sub_eq_add_neg (1 / 2 : ℂ) t]
  rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hA.ne'),
    Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hB.ne')]
  have hp : (P : ℂ) ^ (4 * -t) = ((P ^ 4 : ℝ) : ℂ) ^ (-t) := by
    simpa only [Complex.ofReal_ofNat, show P ^ (4 : ℝ) = P ^ (4 : ℕ) from Real.rpow_natCast P 4]
      using Complex.cpow_mul_ofReal_nonneg hP.le 4 (-t)
  have hc : (C : ℂ) ^ (-(2 * -t)) = (((C ^ 2 : ℝ) : ℂ) ^ (-t))⁻¹ := by
    rw [Complex.cpow_neg]
    congr 1
    simpa only [Complex.ofReal_ofNat, show C ^ (2 : ℝ) = C ^ (2 : ℕ) from Real.rpow_natCast C 2]
      using Complex.cpow_mul_ofReal_nonneg hC.le 2 (-t)
  have hs (y : ℝ) (hy : 0 ≤ y) : (y : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt y : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hy]
    push_cast
    rfl
  have hmul (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      ((u * v : ℝ) : ℂ) ^ (-t) = (u : ℂ) ^ (-t) * (v : ℂ) ^ (-t) := by
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hu hv]
  rw [hp, hc, hs A hA.le, Complex.cpow_neg (B : ℂ) (1 / 2), hs B hB.le,
    Complex.ofReal_div, Complex.ofReal_div,
    Complex.div_cpow_ofReal_nonneg (by positivity) (by positivity),
    hmul (P ^ 4 * A * B) X (by positivity) hX.le,
    hmul (P ^ 4 * A) B (by positivity) hB.le, hmul (P ^ 4) A (by positivity) hA.le]
  ring

/-- The reference matrices can be equipped with one choice of Fourier
coefficients per matrix, uniformly over the reflected rows. -/
theorem reference_expansions
    (href : ZLocalReflectionSpec.finiteReferencesStatement)
    {θ : Hyperbolic.Coordinates → ℂ} (hθ : ThetaSpec.translatedExpansion θ)
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)} (hS : ValidExclusions moduli S)
    (L : Integer) (hL : FixedSpec.Supported S L) (hR : level ∣ L) :
    ∃ G : Finset KubSpec.Group, ∃ B : Finset (Integer → ℂ),
      ∃ d : KubSpec.Group → Integer → ℂ,
        (∀ g : KubSpec.Group, CuspExpansion θ g (d g)) ∧
        ∀ (ℓ₀ : Integer ⧸ principal L), ∃ (aF cF e : Integer),
          cF ≠ 0 ∧ e ≠ 0 ∧ IsCoprime aF cF ∧ L = cF * e ∧ Quotient.out ℓ₀ = aF * e ∧
          ∀ ρ : Integer ⧸ principal (ZLocalReflectionSpec.fixedModulus L ^ 2),
            ∃ g₀ ∈ G, ∃ t : Integer ⧸ principal (level * cF),
              ZLocalReflectionSpec.fixedAdditiveFactor cF (Quotient.out t) ∈ B ∧
              ∀ (w : Integer) (s : Finset NonzeroIdeal) (ℓ : NonzeroIdeal → Integer),
                ZLocalReflectionSpec.ActiveFamily S w s ℓ →
                (∀ P ∈ s, ZLocalReflectionSpec.fixedModulus L ^ 2 ∣ ℓ P) →
                Ideal.Quotient.mk _ (ZLocalReflectionSpec.activeProduct s) = ρ →
                ∃ g : KubSpec.Group, g.val 0 0 = ZLocalReflectionSpec.numerator aF cF s ℓ ∧
                  g.val 1 0 = ZLocalReflectionSpec.denominator cF s ∧
                  Matrix.SpecialLinearGroup.map KubSpec.reduce g =
                    Matrix.SpecialLinearGroup.map KubSpec.reduce g₀ ∧
                  Ideal.Quotient.mk (principal (level * cF))
                    (ZLocalReflectionSpec.activeProduct s * Quotient.out t) =
                      Ideal.Quotient.mk _ (g.val 1 1) := by
  classical
  obtain ⟨G, B, h⟩ := href moduli S hS L hL hR
  obtain ⟨C, hC, hθ⟩ := hθ
  have h' (g : KubSpec.Group) : ∃ d : Integer → ℂ, CuspExpansion θ g d := by
    obtain ⟨b, d, hcoeff, hderiv, _, hexp⟩ := hθ g
    exact ⟨d, C, b, hC, hcoeff, hderiv, hexp⟩
  choose d hd using h'
  exact ⟨G, B, d, hd, h⟩

open ZMaskSpec (localFourier exponent shift shiftWeight shiftIndices movingPrimes)
open ZLocalReflectionSpec (activeProduct denominator fixedAdditiveFactor fixedModulus localFactor)
open KubSpec (Group reduce)
open ZTranslatesSpec (NonzeroIndex)
open ReflectLiftedCuspSpec (ReferenceMatrices activePrimes cuspWeight cuspNumerator cuspPhase
  fixedUnit levelUnit residueUnit localMultiplier)
open ReflectActiveSumsSpec (MovingResidues FrequencyFiber frequencySupport fiberSum)

/-- The scalar for one cusp, before including the finite Fourier weight. -/
def cuspScalar (h₀ c : Integer) : ℂ :=
  -(Complex.I / 4) * star (angular (embedding c)) ^ 2 *
    ((Complex.I / 4) * star (angular (infinityFrequency h₀)))⁻¹ *
      (Real.sqrt (normSquared (infinityFrequency h₀)) : ℂ)

theorem norm_cuspScalar {h₀ c : Integer} (hh : h₀ ≠ 0) (hc : c ≠ 0) :
    ‖cuspScalar h₀ c‖ = Real.sqrt (normSquared (infinityFrequency h₀)) := by
  have hang (z : ℂ) (hz : z ≠ 0) : ‖angular z‖ = 1 := by
    unfold angular
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]
  have hc₁ := hang _ (embedding_nonzero hc)
  have hh₁ := hang _ (div_ne_zero (embedding_nonzero hh) lambda_nonzero)
  change ‖angular (infinityFrequency h₀)‖ = 1 at hh₁
  simp [cuspScalar, norm_pow, hc₁, hh₁, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- The summand before the finite Fourier weights have been grouped. -/
private def ungroupedCoefficient (g : KubSpec.Group) (d : Integer → ℂ)
    (h : ZTranslatesSpec.NonzeroIndex) : ℂ :=
  d h.val * angular (cuspFrequency h.val) * cuspPhase g h.val

private theorem summable_ungrouped (hleft : leftStatement)
    {θ : Hyperbolic.Coordinates → ℂ} (hθ : ContDiffOn ℝ ∞ θ Hyperbolic.upper)
    (g : Group) (hg : g.val 1 0 ≠ 0) {d : Integer → ℂ} (hd : CuspExpansion θ g d) :
    Summable (fun h : NonzeroIndex => ‖ungroupedCoefficient g d h‖ /
      Real.sqrt (normSquared (cuspFrequency h.val)) ^ 3) := by
  have hs₀ : (-1 / 2 : ℂ).re < 0 := by norm_num [Complex.div_re]
  have hs := (hleft θ hθ g hg d hd (-1 / 2) hs₀).2.1.norm
  convert hs using 1
  ext h
  let B := normSquared (cuspFrequency h.val)
  change _ = ‖ungroupedCoefficient g d h * (B : ℂ) ^ (-1 / 2 - 1 : ℂ)‖
  have hb : 0 < B := cuspNorm_pos h.property
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hb, Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast hb.le]
  norm_num [Complex.sub_re, Complex.neg_re, Complex.div_re]
  rw [Real.rpow_neg hb.le]
  rfl

private theorem reflection_gamma_identity (t : ℂ) :
    gammaFactor (1 - (1 / 2 - t)) *
        (Complex.Gamma ((1 / 2 - t) + 1 / 3))⁻¹ *
        (Complex.Gamma ((1 / 2 - t) + 2 / 3))⁻¹ =
      ZGammaSpec.reflectionFactor t := by
  unfold gammaFactor ZGammaSpec.reflectionFactor
  rw [show 1 - (1 / 2 - t) + 1 / 3 = 5 / 6 + t by ring,
    show 1 - (1 / 2 - t) + 2 / 3 = 7 / 6 + t by ring,
    show 1 / 2 - t + 1 / 3 = 5 / 6 - t by ring,
    show 1 / 2 - t + 2 / 3 = 7 / 6 - t by ring]

theorem reflected_translate (hleft : leftStatement)
    {θ : Hyperbolic.Coordinates → ℂ} (hθ : ContDiffOn ℝ ∞ θ Hyperbolic.upper)
    {h₀ : Integer} (hn : h₀ ≠ 0)
    (g : KubSpec.Group) (hg : g.val 1 0 ≠ 0) (d : Integer → ℂ) (hd : CuspExpansion θ g d)
    {X : ℝ} (hX : 0 < X) {V : ℝ → ℂ} (hV : GinvSpec.IsMellinTest V) :
    let z := embedding (g.val 0 0) / embedding (g.val 1 0)
    let sc := cuspScalar h₀ (g.val 1 0)
    let f := fun h : ZTranslatesSpec.NonzeroIndex =>
      ungroupedCoefficient g d h *
        ZGammaSpec.sharp V (ReflectSpec.testArgument h₀ (g.val 1 0) h.val X) /
          (Real.sqrt (normSquared (cuspFrequency h.val)) : ℂ)
    Complex.VerticalIntegrable (integrand (ReflectSpec.continuation h₀
      (translateIntegral θ z)) V X) (-1 / 2) ∧
    Summable f ∧
      verticalIntegral (integrand (ReflectSpec.continuation h₀ (translateIntegral θ z)) V X)
        (-1 / 2) = sc * ∑' h, f h := by
  let z := embedding (g.val 0 0) / embedding (g.val 1 0)
  let sc₀ := -(Complex.I / 4) * star (angular (embedding (g.val 1 0))) ^ 2 *
    ((Complex.I / 4) * star (angular (infinityFrequency h₀)))⁻¹
  let A := normSquared (infinityFrequency h₀)
  let C := normSquared (embedding (g.val 1 0))
  let B (h : ZTranslatesSpec.NonzeroIndex) := normSquared (cuspFrequency h.val)
  let Y := (2 * Real.pi) ^ 4 * A * X / C ^ 2
  have hA : 0 < A := infinityNorm_pos hn
  have hC : 0 < C := pow_pos (norm_pos_iff.mpr (embedding_nonzero hg)) _
  have hB (h) : 0 < B h := cuspNorm_pos h.property
  have hY : 0 < Y := by dsimp [Y]; positivity
  have harg (h : ZTranslatesSpec.NonzeroIndex) :
      Y * B h = ReflectSpec.testArgument h₀ (g.val 1 0) h.val X := by
    unfold testArgument
    dsimp only [Y, B, A, C]
    ring
  have hs₀ : (-1 / 2 : ℂ).re < 0 := by norm_num [Complex.div_re]
  have hsum : Summable (fun h => ‖ungroupedCoefficient g d h‖ / Real.sqrt (B h) ^ 3) :=
    summable_ungrouped hleft hθ g hg hd
  obtain ⟨hIntegrable, hSummable, hIntegral⟩ :=
    integrate_reflected_series (ungroupedCoefficient g d) B hB hY hV hsum
  let line (u : ℝ) : ℂ := 1 + (u : ℂ) * Complex.I
  let line₀ (u : ℝ) : ℂ := ((-1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I
  let k (t : ℂ) :=
    ∑' h : ZTranslatesSpec.NonzeroIndex, (ungroupedCoefficient g d h / (Real.sqrt (B h) : ℂ)) *
      ZGammaSpec.sharpIntegrand V (Y * B h) t
  have he (u : ℝ) : integrand (ReflectSpec.continuation h₀ (translateIntegral θ z)) V X
        (line₀ u) = (sc₀ * (Real.sqrt A : ℂ)) * k (line (-u)) := by
    let t := line (-u)
    let s := line₀ u
    have hst : s = 1 / 2 - t := by dsimp [s, t, line, line₀]; push_cast; ring
    have hs : s.re < 0 := by simp [s, line₀, Complex.mul_re]; norm_num
    have hl := (hleft θ hθ g hg d hd s hs).2.2
    change integrand (ReflectSpec.continuation h₀ (translateIntegral θ z)) V X s =
      (sc₀ * (Real.sqrt A : ℂ)) * k t
    rw [integrand, ReflectSpec.continuation, show translateIntegral θ z s = _ from hl]
    simp only [k, leftTerm, ungroupedCoefficient, cuspPhase]
    simp only [← tsum_mul_left, ← tsum_mul_right]
    apply tsum_congr
    intro h
    have hpow := conductor_powers (2 * Real.pi) A (B h) C X twoPi_pos hA (hB h) hC hX t
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_div] at hpow
    have hP : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast twoPi_pos.ne'
    have hP' : (2 * (Real.pi : ℂ)) ^ (2 * s - 2) * (2 * (Real.pi : ℂ)) ^ (2 * s) =
        (2 * (Real.pi : ℂ)) ^ (4 * s - 2) := by
      rw [← Complex.cpow_add _ _ hP]
      congr 1
      ring
    have hV' : s - 1 / 2 = -t := by rw [hst]; ring
    have hnorm := reflection_gamma_identity t
    rw [← hst] at hnorm
    rw [ZGammaSpec.sharpIntegrand, ← hnorm, ← hV']
    have hYeq : (2 * Real.pi) ^ 4 * A * B h * X / C ^ 2 = Y * B h := by
      dsimp only [Y]
      ring
    rw [← hst, hYeq, ← hV'] at hpow
    dsimp only at hpow
    rw [show normSquared (infinityFrequency h₀) = A from rfl,
      show normSquared (embedding (g.val 1 0)) = C from rfl,
      show normSquared (cuspFrequency h.val) = B h from rfl]
    generalize hg₁ : Complex.Gamma (s + 1 / 3) = G₁
    generalize hg₂ : Complex.Gamma (s + 2 / 3) = G₂
    dsimp only [sc₀]
    calc
      _ = sc₀ * (gammaFactor (1 - s) * G₁⁻¹ * G₂⁻¹) *
            ungroupedCoefficient g d h * GinvSpec.mellinTransform V (s - 1 / 2) *
            (((2 * (Real.pi : ℂ)) ^ (2 * s - 2) * (2 * (Real.pi : ℂ)) ^ (2 * s)) *
              (A : ℂ) ^ s * (C : ℂ) ^ (1 - 2 * s) * (B h : ℂ) ^ (s - 1) *
              (X : ℂ) ^ (s - 1 / 2)) := by
        dsimp only [sc₀, ungroupedCoefficient, cuspPhase]
        ring
      _ = _ := by
        rw [hP', hpow]
        dsimp only [sc₀, ungroupedCoefficient, cuspPhase]
        ring
  refine ⟨?_, by simpa only [harg] using hSummable, ?_⟩
  · change Integrable (fun u => integrand (ReflectSpec.continuation h₀
        (translateIntegral θ z)) V X (line₀ u))
    simp only [he]
    have hInt : Integrable (fun u => k (line u)) := hIntegrable
    have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (g := fun u => k (line u))
    exact (hneg.mpr hInt).const_mul _
  · calc
      _ = (sc₀ * (Real.sqrt A : ℂ)) * verticalIntegral k 1 := by
        unfold verticalIntegral
        simp only [Complex.real_smul]
        have hInt := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
          (MeasurableEquiv.neg ℝ).measurableEmbedding (fun u => k (line u))
        rw [show (∫ u : ℝ, _) = ∫ u : ℝ, (sc₀ * (Real.sqrt A : ℂ)) * k (line (-u)) from
          integral_congr_ae (Eventually.of_forall he), integral_const_mul, hInt]
        simp only [line, Complex.ofReal_one]
        ring
      _ = _ := by
        rw [hIntegral]
        simp only [harg, B, sc₀, A, cuspScalar]

private theorem theta_periodic {h₀ : Integer} {θ : Hyperbolic.Coordinates → ℂ}
    (hex : InfinityExpansion h₀ θ) (b : Integer) (z : ℂ) {y : ℝ} (hy : 0 < y) :
    θ (CuspSpec.coordinatesAt (z + embedding b) y) = θ (CuspSpec.coordinatesAt z y) := by
  obtain ⟨_, c, _, _, h⟩ := hex
  exact ZLocalReflection.theta_lift_period θ c (ThetaSpec.coefficient h₀)
    (fun p hp => (h p hp).2) z b y hy

theorem translateIntegral_periodic {h₀ : Integer} {θ : Hyperbolic.Coordinates → ℂ}
    (hex : InfinityExpansion h₀ θ) (b : Integer) (z : ℂ) (s : ℂ) :
    translateIntegral θ (z + embedding b) s = translateIntegral θ z s := by
  unfold translateIntegral mellin
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have hθ : (fun u : ℂ => θ (CuspSpec.coordinatesAt (u + embedding b) y)) =
      (fun u => θ (CuspSpec.coordinatesAt u y)) :=
    funext (fun u => theta_periodic hex b u hy)
  have hd := fderiv_comp_add_right (𝕜 := ℝ)
    (f := fun u => θ (CuspSpec.coordinatesAt u y)) (x := z) (embedding b)
  rw [hθ] at hd
  simp only [dzBar, ← hd]

private def reflectedTerm (h₀ c : Integer) (V : ℝ → ℂ) (X : ℝ) (h : NonzeroIndex) : ℂ :=
  ZGammaSpec.sharp V (testArgument h₀ c h.val X) /
    (Real.sqrt (normSquared (cuspFrequency h.val)) : ℂ)

private theorem summable_reflectedTerm {h₀ c : Integer} (hh : h₀ ≠ 0) (hc : c ≠ 0)
    (f : NonzeroIndex → ℂ) {V : ℝ → ℂ} (hV : GinvSpec.IsMellinTest V)
    {X : ℝ} (hX : 0 < X)
    (h : Summable (fun h : NonzeroIndex => ‖f h‖ / Real.sqrt (normSquared (cuspFrequency h.val)) ^ 3)) :
    Summable (fun h => f h * reflectedTerm h₀ c V X h) := by
  let Y := (2 * Real.pi) ^ 4 * normSquared (infinityFrequency h₀) * X /
    normSquared (embedding c) ^ 2
  have hY : 0 < Y := by
    have hA := infinityNorm_pos hh
    have hC : 0 < normSquared (embedding c) := pow_pos (norm_pos_iff.mpr (embedding_nonzero hc)) _
    dsimp [Y]
    positivity
  have he (h : NonzeroIndex) :
      Y * normSquared (cuspFrequency h.val) = testArgument h₀ c h.val X := by
    unfold testArgument Y
    ring
  have H := (integrate_reflected_series f _ (fun h => cuspNorm_pos h.property) hY hV h).2.1
  simpa only [he, reflectedTerm, ← mul_div_assoc] using H

private theorem local_products_bounded (s : Finset NonzeroIdeal) (j : NonzeroIdeal → Fin 6) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ h : Integer,
      ‖∏ P ∈ s, localFactor P (j P) (Ideal.Quotient.mk P.val h)‖ ≤ N := by
  classical
  have hb (P : NonzeroIdeal) : ∃ B : ℝ, 0 ≤ B ∧ ∀ v : Integer ⧸ P.val,
      ‖localFactor P (j P) v‖ ≤ B := by
    have := finite_residue P
    obtain ⟨B, hB⟩ := (Set.finite_range (fun v : Integer ⧸ P.val =>
      ‖localFactor P (j P) v‖)).bddAbove
    exact ⟨max 0 B, le_max_left _ _, fun v => (hB ⟨v, rfl⟩).trans (le_max_right _ _)⟩
  choose B hB h using hb
  refine ⟨∏ P ∈ s, B P, Finset.prod_nonneg (fun P _ => hB P), fun a => ?_⟩
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (f := fun P => ‖localFactor P (j P) (Ideal.Quotient.mk P.val a)‖)
    (g := B) (fun P _ => norm_nonneg _) (fun P _ => h P _)

private theorem summable_weighted {f k : NonzeroIndex → ℂ} {N : ℝ}
    (hk : ∀ h, ‖k h‖ ≤ N)
    (hf : Summable fun h => ‖f h‖ / Real.sqrt (normSquared (cuspFrequency h.val)) ^ 3) :
    Summable fun h => ‖f h * k h‖ / Real.sqrt (normSquared (cuspFrequency h.val)) ^ 3 := by
  apply (hf.mul_right N).of_nonneg_of_le (fun _ => by positivity)
  intro h
  rw [norm_mul, mul_comm ‖f h‖, mul_div_assoc, mul_comm]
  exact mul_le_mul_of_nonneg_left (hk h) (by positivity)

private def reflectedShiftValue {S w F} (h₀ : Integer) (θ : Hyperbolic.Coordinates → ℂ)
    (V : ℝ → ℂ) (X : ℝ) (ℓ : shiftIndices F S w) : ℂ :=
  verticalIntegral (integrand (ReflectSpec.continuation h₀ (translateIntegral θ (shift ℓ))) V X)
    (-1 / 2)

private theorem sum_weighted_series {ι κ : Type*} [Fintype ι]
    (w : ι → ℂ) (m : ι → κ → ℂ) (f : κ → ℂ) (k : ℂ)
    (g : κ → ℂ) (h : ∀ i, Summable (fun x => m i x * f x))
    (he : ∀ x, (∑ i, w i * m i x) * f x = g x) :
    (∑ i, w i * (k * ∑' x, m i x * f x)) = k * ∑' x, g x := by
  calc
    _ = ∑ i, ∑' x, w i * (k * (m i x * f x)) := by
      simp only [tsum_mul_left]
    _ = ∑' x, ∑ i, w i * (k * (m i x * f x)) :=
      (Summable.tsum_finsetSum fun i _ => ((h i).mul_left k).mul_left (w i)).symm
    _ = _ := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro x
      rw [← he, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- Analytic continuation and polynomial strip growth for the fixed row. -/
theorem continuation_conditional : continuationStatement :=
  prove_continuation ZMellin.row_regularity ZMellin.right ZMellin.left
    ZLocalReflection.reduce_fraction

/-- Mellin inversion followed by the shift to the initial reflected line. -/
theorem contour_conditional : contourStatement :=
  prove_contour ZMellin.row_regularity ZMellin.right ZMellin.left
    ZLocalReflection.reduce_fraction

open Classical

private abbrev RowFiber {S w} [Fintype (movingPrimes S w)] (s : Finset (movingPrimes S w)) :=
  FrequencyFiber (Q := fun P : movingPrimes S w => Integer ⧸ P.val.val) s

private def movingFourier {S w} [Fintype (movingPrimes S w)]
    (j : NonzeroIdeal → Fin 6) (x : MovingResidues S w) : ℂ :=
  ∏ P : movingPrimes S w, localFourier P.val (j P.val) (x P)

private def referenceCoefficient (d : Integer → ℂ) (cF t : Integer) (h : NonzeroIndex) : ℂ :=
  d h.val * angular (cuspFrequency h.val) * fixedAdditiveFactor cF t h.val

/-- Each support occurs, with residue one at the active primes. -/
private theorem fiber_nonempty {S w} [Fintype (movingPrimes S w)]
    (s : Finset (movingPrimes S w)) : Nonempty (RowFiber s) := by
  classical
  refine ⟨⟨fun P => if P ∈ s then 1 else 0, ?_⟩⟩
  ext P
  have hone : (1 : Integer ⧸ P.val.val) ≠ 0 := by
    let : P.val.val.IsMaximal := (Residue.prime_residue P.val P.property.1).1
    exact one_ne_zero
  simp only [frequencySupport, ReflectLiftedCuspSpec.frequencySupport,
    Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hp : P ∈ s <;> simp [hp, hone]

/-- The lifted translates for one support share a reference coefficient and
conductor. The finite fiber is summed inside the absolutely convergent series. -/
private theorem shifted_fiber
    (hlift : ReflectLiftedCuspSpec.lifted_fourier_cuspStatement)
    (hscale : ReflectLiftedCuspSpec.scale_cuspExpansionStatement)
    (hnorm : ReflectLiftedCuspSpec.norm_localMultiplierStatement)
    (hweight : ReflectLiftedCuspSpec.cuspWeight_ne_zeroStatement)
    {h₀ : Integer} {θ : Hyperbolic.Coordinates → ℂ} (hθ : ThetaData h₀ θ)
    {moduli S} (hS : ValidExclusions moduli S) {w aF cF t e : Integer}
    (F : NonzeroIdeal) (ℓ₀ : Integer ⧸ F.val)
    (hL : FixedSpec.Supported S (normalizedGenerator F)) (hR : level ∣ normalizedGenerator F)
    (hcF : cF ≠ 0) (he : e ≠ 0) (hac : IsCoprime aF cF)
    (hden : normalizedGenerator F = cF * e) (hnum : Quotient.out ℓ₀ = aF * e)
    [Fintype (movingPrimes S w)] [∀ P : movingPrimes S w, Fintype (Integer ⧸ P.val.val)]
    (s : Finset (movingPrimes S w)) (j : NonzeroIdeal → Fin 6)
    (g₀ : Group) (d : Integer → ℂ) (hd : CuspExpansion θ g₀ d)
    (hmat : ReferenceMatrices S w (normalizedGenerator F) aF cF t
      (ReflectActiveSumsSpec.activeIdeals s) g₀) :
    let c := denominator cF (ReflectActiveSumsSpec.activeIdeals s)
    c ≠ 0 ∧
    Summable (fun h : NonzeroIndex => ‖referenceCoefficient d cF t h‖ /
      Real.sqrt (normSquared (cuspFrequency h.val)) ^ 3) ∧
    ∃ K : ℂ, ‖K‖ = ‖cuspWeight g₀‖⁻¹ ∧
      ∀ {V X}, GinvSpec.IsMellinTest V → 0 < X →
        (∑ x : RowFiber s, movingFourier j x.val *
          reflectedShiftValue (F := F) h₀ θ V X (ℓ₀, x.val)) =
          (cuspScalar h₀ c * K) * ∑' h : NonzeroIndex,
            fiberSum s j cF h.val * (referenceCoefficient d cF t h * reflectedTerm h₀ c V X h) := by
  classical
  let a := ReflectActiveSumsSpec.activeIdeals s
  let c := denominator cF a
  let base := referenceCoefficient d cF t
  let μ (x : RowFiber s) (h : NonzeroIndex) :=
    ∏ P ∈ s, localMultiplier P.val (fixedUnit cF a P.val) (levelUnit P.val)
      (residueUnit (x.val P)) h.val
  have hb : h₀ ≠ 0 := hθ.1.2
  have hcd := hθ.2.2.1
  have hex := hθ.2.2.2.1
  have hlaw := hθ.2.2.2.2.2
  obtain ⟨K, hK, hchoose⟩ := hlift hS (w := w) (F := F) ℓ₀ hL hR hcF he hac hden hnum a g₀ hmat
  have hKne : ‖K‖ ≠ 0 := by
    rw [hK]
    exact inv_ne_zero (norm_ne_zero_iff.mpr (hweight g₀))
  have hlifted (x : RowFiber s) :
      ∃ (g : Group) (b : Integer), g.val 1 0 = c ∧ g.val 1 0 ≠ 0 ∧
        shift (F := F) (ℓ₀, x.val) = cuspNumerator g + embedding b ∧
        Matrix.SpecialLinearGroup.map reduce g = Matrix.SpecialLinearGroup.map reduce g₀ ∧
        ∀ h : NonzeroIndex,
          ungroupedCoefficient g (fun y => star (cuspWeight g / cuspWeight g₀) * d y) h =
            K * (base h * μ x h) := by
    have hs : activePrimes x.val = a := by
      change (frequencySupport x.val).map _ = s.map _
      rw [x.property]
    obtain ⟨_, g, b, _, _, hg, hgn, hshift, hreduce, hphase⟩ := hchoose x.val hs
    refine ⟨g, b, hg, hgn, hshift, hreduce, fun h => ?_⟩
    have hphase' := hphase h.val
    rw [show ReflectLiftedCuspSpec.frequencySupport x.val = s from x.property] at hphase'
    change star (cuspWeight g / cuspWeight g₀) * cuspPhase g h.val =
      K * fixedAdditiveFactor cF t h.val * μ x h at hphase'
    change (star (cuspWeight g / cuspWeight g₀) * d h.val) * angular (cuspFrequency h.val) *
      cuspPhase g h.val = _
    rw [show ∀ A d b p : ℂ, (A * d) * b * p = (d * b) * (A * p) by intros; ring, hphase']
    unfold base referenceCoefficient
    ring
  choose g b hg hgn hz hreduce hcoeff using hlifted
  let d' (x : RowFiber s) (h : Integer) := star (cuspWeight (g x) / cuspWeight g₀) * d h
  have hd' (x : RowFiber s) : CuspExpansion θ (g x) (d' x) := hscale hlaw (hreduce x) hd
  have hμ (x : RowFiber s) (h : NonzeroIndex) : ‖μ x h‖ = 1 := by
    dsimp only [μ]
    rw [norm_prod]
    exact Finset.prod_eq_one fun P _ => hnorm hS P.property.1 P.property.2.1 _ _ _ _
  let x₀ : RowFiber s := (fiber_nonempty s).some
  have hc : c ≠ 0 := (hg x₀).symm.trans_ne (hgn x₀)
  have hbase : Summable (fun h : NonzeroIndex => ‖base h‖ /
      Real.sqrt (normSquared (cuspFrequency h.val)) ^ 3) := by
    have H := summable_ungrouped ZMellin.left hcd (g x₀) (hgn x₀) (hd' x₀)
    simp only [d', hcoeff, norm_mul, hμ, mul_one, mul_div_assoc] at H
    simpa only [← mul_assoc, inv_mul_cancel₀ hKne, one_mul] using H.mul_left (‖K‖⁻¹)
  refine ⟨hc, hbase, K, hK, fun {V X} hV hX => ?_⟩
  let f (h : NonzeroIndex) := base h * reflectedTerm h₀ c V X h
  have ht (x : RowFiber s) :
      reflectedShiftValue (F := F) h₀ θ V X (ℓ₀, x.val) =
        (cuspScalar h₀ c * K) * ∑' h : NonzeroIndex, μ x h * f h := by
    have hper : translateIntegral θ (shift (F := F) (ℓ₀, x.val)) =
        translateIntegral θ (cuspNumerator (g x)) := by
      funext z
      rw [hz x, translateIntegral_periodic hex (b x)]
    have H := (reflected_translate ZMellin.left hcd hb (g x) (hgn x) (d' x) (hd' x) hX hV).2.2
    dsimp only at H
    rw [reflectedShiftValue, hper, cuspNumerator, H, hg x, mul_assoc (cuspScalar h₀ c)]
    congr 1
    rw [← tsum_mul_left]
    apply tsum_congr
    intro h
    dsimp only [d', f]
    rw [hcoeff]
    unfold reflectedTerm
    ring
  have hf (x : RowFiber s) : Summable (fun h => μ x h * f h) := by
    have hm := summable_weighted (f := base) (k := μ x) (N := 1) (fun h => (hμ x h).le) hbase
    have H := summable_reflectedTerm hb hc _ hV hX hm
    convert H using 1
    ext h
    dsimp only [f]
    ring
  simp_rw [ht]
  exact sum_weighted_series (fun x : RowFiber s => movingFourier j x.val) μ f
    (cuspScalar h₀ c * K) (fun h => fiberSum s j cF h.val * f h) hf (fun _ => rfl)

private theorem verticalIntegral_finset_sum {ι : Type*} [Fintype ι]
    (I : ι → ℂ → ℂ) (weight : ι → ℂ) (σ : ℝ)
    (hI : ∀ i, Complex.VerticalIntegrable (I i) σ) :
    verticalIntegral (fun z => ∑ i, weight i * I i z) σ =
      ∑ i, weight i * verticalIntegral (I i) σ := by
  unfold verticalIntegral
  rw [integral_finsetSum Finset.univ (fun i _ => (hI i).const_mul (weight i)), Finset.smul_sum]
  simp only [integral_const_mul]
  exact Finset.sum_congr rfl (fun i _ => smul_comm _ (weight i) _)

/-- Expand the shifted row integral into the individual shifted translates. -/
private theorem shifted_row_sum
    {h₀ : Integer} {θ : Hyperbolic.Coordinates → ℂ} (hθ : ThetaData h₀ θ)
    {moduli S} (D : ResidueData moduli S) (L : Integer) (hL : L ≠ 0)
    (hS : FixedSpec.Supported S L) (hR : level ∣ L)
    (hgen : normalizedGenerator (elementIdeal L hL) = L)
    (A : Row D h₀ L) (R : CompactRatios) (V : Test R) (X : PositiveScale)
    [Fintype (Integer ⧸ principal L)] [Fintype (Moving A)]
    [∀ P : Moving A, Fintype (Integer ⧸ P.val.val)] :
    tValue D A.ξ A.k A.f V X =
      ∑ ℓ : (Integer ⧸ principal L) × MovingResidues S (rowElement A.k A.f),
        ZMaskSpec.fourier (elementIdeal L hL) A.φ ℓ.1 *
        (movingFourier (fun P => exponent P (elementIdeal _ A.hw)) ℓ.2 *
          reflectedShiftValue (F := elementIdeal L hL) h₀ θ V.val X.val ℓ) := by
  classical
  let F := elementIdeal L hL
  let w := rowElement A.k A.f
  let J := elementIdeal w A.hw
  let Ind := (Integer ⧸ principal L) × MovingResidues S w
  let : Fintype Ind := inferInstanceAs (Fintype ((Integer ⧸ principal L) × MovingResidues S w))
  let I (ℓ : Ind) := integrand (ReflectSpec.continuation h₀
    (translateIntegral θ (shift (F := F) ℓ))) V.val X.val
  let weight (ℓ : Ind) := shiftWeight (F := F) J A.φ ℓ
  have hI (ℓ : Ind) : Complex.VerticalIntegrable (I ℓ) (-1 / 2) := by
    obtain ⟨g, hg, hz⟩ := matrix_of_fraction ZLocalReflection.reduce_fraction
      (shift_in_fraction (F := F) A.hw ℓ)
    obtain ⟨C, hC, hh⟩ := hθ.2.2.2.2.1
    obtain ⟨b, d, hcoeff, hderiv, _, hexp⟩ := hh g
    unfold I
    rw [hz]
    exact (reflected_translate ZMellin.left hθ.2.2.1 hθ.1.2 g hg d
      ⟨C, b, hC, hcoeff, hderiv, hexp⟩ X.property (test_isMellinTest R V)).1
  have hJ (z : ℂ) : rowJ A hL θ z =
      ∑ ℓ : Ind, weight ℓ * translateIntegral θ (shift (F := F) ℓ) z := by
    change (∑ᶠ ℓ : Ind, weight ℓ * translateIntegral θ (shift (F := F) ℓ) z) = _
    rw [finsum_eq_sum_of_fintype]
  have hpt : integrand (ReflectSpec.continuation h₀ (rowJ A hL θ)) V.val X.val =
      fun z => ∑ ℓ : Ind, weight ℓ * I ℓ z := by
    funext z
    dsimp only [I, integrand, ReflectSpec.continuation]
    rw [hJ]
    simp only [Finset.sum_mul, mul_assoc]
  have h := contour_conditional h₀ θ hθ D L hL hS hR hgen A R V X 2 (by norm_num)
  calc
    tValue D A.ξ A.k A.f V X =
        verticalIntegral (integrand (ReflectSpec.continuation h₀ (rowJ A hL θ)) V.val X.val)
          (-1 / 2) := h.2.2.1.trans h.2.2.2
    _ = ∑ ℓ : Ind, weight ℓ * verticalIntegral (I ℓ) (-1 / 2) := by
      rw [hpt, verticalIntegral_finset_sum I weight _ hI]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro ℓ _
      simp only [weight, I, reflectedShiftValue, shiftWeight, finprod_eq_prod_of_fintype,
        movingFourier, mul_assoc, J, F, w]

private theorem sum_allowed_supports {moduli S} {D : ResidueData moduli S} {h₀ L}
    (A : Row D h₀ L) [Fintype (Moving A)] [Fintype (AllowedSubset A)]
    (f : Finset (Moving A) → ℂ)
    (hf : ∀ s, (∃ P : Moving A, P ∉ s ∧ exponent P.val (elementIdeal _ A.hw) ≠ 0) → f s = 0) :
    ∑ s, f s = ∑ s : AllowedSubset A, f s.val := by
  classical
  let p (s : Finset (Moving A)) :=
    ∀ P : Moving A, P ∉ s → exponent P.val (elementIdeal _ A.hw) = 0
  let T := (Finset.univ : Finset (Finset (Moving A))).filter p
  have hT (s : Finset (Moving A)) : s ∈ T ↔ p s := Finset.mem_filter_univ _
  calc
    ∑ s, f s = ∑ s ∈ T, f s := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro s _ hs
      have hn : ¬p s := (hT s).not.mp hs
      apply hf s
      by_contra! h
      exact hn (fun P hp => h P hp)
    _ = ∑ s : AllowedSubset A, f s.val := Finset.sum_subtype T hT f

/-- The reflected row with its fixed reference data and its uniformly bounded
scalar on each allowed support. -/
theorem transform_conditional
    (hlift : ReflectLiftedCuspSpec.lifted_fourier_cuspStatement)
    (hscale : ReflectLiftedCuspSpec.scale_cuspExpansionStatement)
    (hnorm : ReflectLiftedCuspSpec.norm_localMultiplierStatement)
    (hweight : ReflectLiftedCuspSpec.cuspWeight_ne_zeroStatement)
    (hpartition : ReflectActiveSumsSpec.sum_frequencySupportStatement.{0, 0})
    (hvanish : ReflectActiveSumsSpec.vanishing_fiberStatement)
    (heval : ReflectActiveSumsSpec.evaluated_fiberStatement) :
    transformStatement := by
  classical
  intro h₀ θ hθ moduli S D L hL hS hR hgen
  let F := elementIdeal L hL
  obtain ⟨G, B, d, hd, hRef⟩ := reference_expansions ZLocalReflection.finite_references
    hθ.2.2.2.2.1 D.valid L hS hR
  choose aF cF e hcF he hac hLe hℓ₀ hρ using hRef
  choose g₀ hg₀ t ht hm using fun ℓ₀ ρ => hρ ℓ₀ ρ
  let M : ℝ := ∑ g ∈ G, ‖cuspWeight g‖⁻¹
  have hM : 0 ≤ M := Finset.sum_nonneg (fun g _ => inv_nonneg.mpr (norm_nonneg _))
  have hbound (g : Group) (hg : g ∈ G) : ‖cuspWeight g‖⁻¹ ≤ M :=
    Finset.single_le_sum (fun g _ => inv_nonneg.mpr (norm_nonneg (cuspWeight g))) hg
  let C₀ := Real.sqrt (normSquared (infinityFrequency h₀))
  refine ⟨C₀ * M, G, B, aF, cF, g₀, fun ℓ₀ ρ => Quotient.out (t ℓ₀ ρ), d,
    mul_nonneg (Real.sqrt_nonneg _) hM,
    fun ℓ₀ => ⟨hcF ℓ₀, hac ℓ₀, e ℓ₀, he ℓ₀, hLe ℓ₀, hℓ₀ ℓ₀⟩,
    fun ℓ₀ ρ => ⟨hg₀ ℓ₀ ρ, ht ℓ₀ ρ, hd _⟩, ?_⟩
  intro A
  let w := rowElement A.k A.f
  let J := elementIdeal w A.hw
  let j (P : NonzeroIdeal) := exponent P J
  let : Finite (Moving A) := finite_moving S A.hw
  let : Fintype (Moving A) := Fintype.ofFinite _
  let (P : Moving A) : Fintype (Integer ⧸ P.val.val) :=
    @Fintype.ofFinite _ (finite_residue P.val)
  let : Fintype (Integer ⧸ principal L) := @Fintype.ofFinite _ (finite_residue F)
  let : Fintype (AllowedSubset A) := Fintype.ofFinite _
  let a (s : Finset (Moving A)) := ReflectActiveSumsSpec.activeIdeals s
  let ρ (s : Finset (Moving A)) :=
    Ideal.Quotient.mk (principal (fixedModulus L ^ 2)) (activeProduct (a s))
  let c (ℓ₀ : Integer ⧸ principal L) (s : Finset (Moving A)) := denominator (cF ℓ₀) (a s)
  let base (ℓ₀ : Integer ⧸ principal L) (s : Finset (Moving A)) :=
    referenceCoefficient (d (g₀ ℓ₀ (ρ s))) (cF ℓ₀) (Quotient.out (t ℓ₀ (ρ s)))
  have hmat (ℓ₀ : Integer ⧸ principal L) (s : Finset (Moving A)) :
      ReferenceMatrices S w (normalizedGenerator F) (aF ℓ₀) (cF ℓ₀)
        (Quotient.out (t ℓ₀ (ρ s))) (a s) (g₀ ℓ₀ (ρ s)) := by
    rw [show normalizedGenerator F = L from hgen]
    intro r hr hl
    exact hm ℓ₀ (ρ s) w (a s) r hr hl rfl
  have hBlock (ℓ₀ : Integer ⧸ principal L) (s : Finset (Moving A)) :=
    shifted_fiber hlift hscale hnorm hweight hθ D.valid F ℓ₀
      (hgen.symm ▸ hS) (hgen.symm ▸ hR) (hcF ℓ₀) (he ℓ₀) (hac ℓ₀)
      (hgen.trans (hLe ℓ₀)) (hℓ₀ ℓ₀) s j (g₀ ℓ₀ (ρ s)) (d (g₀ ℓ₀ (ρ s)))
      (hd _) (hmat ℓ₀ s)
  have hc (ℓ₀ : Integer ⧸ principal L) (s : Finset (Moving A)) : c ℓ₀ s ≠ 0 := (hBlock ℓ₀ s).1
  choose K hK hformula using fun ℓ₀ s => (hBlock ℓ₀ s).2.2
  have hEval (ℓ₀ : Integer ⧸ principal L) (s : AllowedSubset A) :=
    heval D.valid s.val j (cF ℓ₀) s.property
  choose κ hκ hκeq using hEval
  let scalar (ℓ₀ : Integer ⧸ principal L) (s : AllowedSubset A) :=
    ZMaskSpec.fourier F A.φ ℓ₀ * ((cuspScalar h₀ (c ℓ₀ s.val) * K ℓ₀ s.val) * κ ℓ₀ s)
  let coeff (ℓ₀ : Integer ⧸ principal L) (s : AllowedSubset A) :=
    dualCoefficient s (d (g₀ ℓ₀ (ρ s.val)))
      (fixedAdditiveFactor (cF ℓ₀) (Quotient.out (t ℓ₀ (ρ s.val))))
  have hcoeff (ℓ₀ : Integer ⧸ principal L) (s : AllowedSubset A) (h : NonzeroIndex) :
      coeff ℓ₀ s h.val = base ℓ₀ s.val h *
        ∏ P ∈ a s.val, localFactor P (j P) (Ideal.Quotient.mk P.val h.val) := by
    unfold coeff dualCoefficient base referenceCoefficient
    exact congrArg (_ * ·) (Finset.prod_map s.val ⟨Subtype.val, Subtype.val_injective⟩
      (fun P : NonzeroIdeal => localFactor P (j P) (Ideal.Quotient.mk P.val h.val))).symm
  have hsum (ℓ₀ : Integer ⧸ principal L) (s : AllowedSubset A) :
      Summable (fun h : NonzeroIndex => ‖coeff ℓ₀ s h.val‖ /
        Real.sqrt (normSquared (cuspFrequency h.val)) ^ 3) := by
    obtain ⟨N, _, hN⟩ := local_products_bounded (a s.val) j
    simp_rw [hcoeff ℓ₀ s]
    exact summable_weighted (fun h => hN h.val) (hBlock ℓ₀ s.val).2.1
  refine ⟨scalar, ?_, fun ℓ₀ s => ⟨hc ℓ₀ s.val, hsum ℓ₀ s⟩, ?_⟩
  · intro ℓ₀ s
    have hφ := ZMask.fourier_bound F A.φ A.mask.2.2 ℓ₀
    dsimp only [scalar]
    simp only [norm_mul, norm_cuspScalar hθ.1.2 (hc ℓ₀ s.val), hK]
    calc
      _ ≤ (1 : ℝ) * ((C₀ * ‖cuspWeight (g₀ ℓ₀ (ρ s.val))‖⁻¹) * 1) := by
        gcongr
        exact hκ ℓ₀ s
      _ = C₀ * ‖cuspWeight (g₀ ℓ₀ (ρ s.val))‖⁻¹ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbound _ (hg₀ ℓ₀ (ρ s.val))) (Real.sqrt_nonneg _)
  dsimp only
  intro R V X
  have hsm := test_isMellinTest R V
  have hX := X.property
  let term (ℓ₀ : Integer ⧸ principal L) (s : AllowedSubset A) (h : NonzeroIndex) :=
    coeff ℓ₀ s h.val * reflectedTerm h₀ (c ℓ₀ s.val) V.val X.val h
  simp only [mul_div_assoc]
  change (∀ ℓ₀ s, Summable (term ℓ₀ s)) ∧
    tValue D A.ξ A.k A.f V X =
      ∑ᶠ ℓ₀ : Integer ⧸ principal L, ∑ᶠ s : AllowedSubset A,
        scalar ℓ₀ s * ∑' h, term ℓ₀ s h
  refine ⟨fun ℓ₀ s => summable_reflectedTerm hθ.1.2 (hc ℓ₀ s.val) _ hsm hX (hsum ℓ₀ s), ?_⟩
  let u (ℓ₀ : Integer ⧸ principal L) (x : MovingResidues S w) :=
    movingFourier j x * reflectedShiftValue (F := F) h₀ θ V.val X.val (ℓ₀, x)
  rw [shifted_row_sum hθ D L hL hS hR hgen A R V X, Fintype.sum_prod_type]
  simp only [finsum_eq_sum_of_fintype]
  apply Finset.sum_congr rfl
  intro ℓ₀ _
  change (∑ x : MovingResidues S w, ZMaskSpec.fourier F A.φ ℓ₀ * u ℓ₀ x) = _
  rw [← Finset.mul_sum, hpartition (u ℓ₀)]
  let contribution (s : Finset (Moving A)) := ∑ x : RowFiber s, u ℓ₀ x.val
  change ZMaskSpec.fourier F A.φ ℓ₀ * (∑ s, contribution s) = _
  have hzero (s : Finset (Moving A)) (hs : ∃ P : Moving A, P ∉ s ∧ j P.val ≠ 0) :
      contribution s = 0 := by
    unfold contribution u
    rw [hformula ℓ₀ s hsm hX]
    simp only [hvanish D.valid s j (cF ℓ₀) hs, zero_mul, tsum_zero, mul_zero]
  rw [sum_allowed_supports A contribution hzero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  unfold contribution u
  rw [hformula ℓ₀ s.val hsm hX]
  have hpoint (h : NonzeroIndex) :
      fiberSum s.val j (cF ℓ₀) h.val *
        (base ℓ₀ s.val h * reflectedTerm h₀ (c ℓ₀ s.val) V.val X.val h) =
          κ ℓ₀ s * term ℓ₀ s h := by
    rw [hκeq ℓ₀ s h.val]
    unfold term
    rw [hcoeff]
    ring
  change ZMaskSpec.fourier F A.φ ℓ₀ * ((cuspScalar h₀ (c ℓ₀ s.val) * K ℓ₀ s.val) *
    ∑' h : NonzeroIndex, fiberSum s.val j (cF ℓ₀) h.val *
      (base ℓ₀ s.val h * reflectedTerm h₀ (c ℓ₀ s.val) V.val X.val h)) = _
  simp_rw [hpoint]
  rw [tsum_mul_left]
  simp only [scalar, mul_assoc]

end
end LocalUniformity.Eisenstein.Reflect

theorem _root_.«LocalUniformity».«Eisenstein».«Reflect».«continuation» : _root_.«LocalUniformity».«Eisenstein».«ReflectSpec».«continuationStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«Reflect».«continuation_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«Reflect».«contour» : _root_.«LocalUniformity».«Eisenstein».«ReflectSpec».«contourStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«Reflect».«contour_conditional»
theorem _root_.«LocalUniformity».«Eisenstein».«Reflect».«transform» : _root_.«LocalUniformity».«Eisenstein».«ReflectSpec».«transformStatement» :=
  @_root_.«LocalUniformity».«Eisenstein».«Reflect».«transform_conditional» (@_root_.«LocalUniformity».«Eisenstein».«ReflectLiftedCusp».«lifted_fourier_cusp») (@_root_.«LocalUniformity».«Eisenstein».«ReflectLiftedCusp».«scale_cuspExpansion») (@_root_.«LocalUniformity».«Eisenstein».«ReflectLiftedCusp».«norm_localMultiplier») (@_root_.«LocalUniformity».«Eisenstein».«ReflectLiftedCusp».«cuspWeight_ne_zero») (@_root_.«LocalUniformity».«Eisenstein».«ReflectActiveSums».«sum_frequencySupport».{0, 0}) (@_root_.«LocalUniformity».«Eisenstein».«ReflectActiveSums».«vanishing_fiber») (@_root_.«LocalUniformity».«Eisenstein».«ReflectActiveSums».«evaluated_fiber»)
