import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZFirstPoisson
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Pair
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZPoisson
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCoeff
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeparate
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFixed
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFirstPoissonGrouped
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.Eisenstein.FirstPoisson

open FirstPoissonSpec Set Classical
open FirstPoissonGroupedSpec (columnPoint supportedColumns dualImage rowParameter poissonKernel
  frequencyCutoff nonzeroFrequencies pairedIndices pairedColumn firstFourierSummand poissonPrefactor
  nonzeroPoissonBlock independentColumnSum)
open scoped BigOperators ContDiff
open private norm_of_generator factor_pairs_card idealMul idealNorm_mul exponentsEquiv elementsInDisk elementsInDisk_finite
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount
open private principal_mul principal_mem from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open private valuation_eq_count from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open private val_pos_iff from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols
open private sextic_power_mul sextic_pow_six good_prime_six good_of_le quotient_unit sextic_one
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCoeff
open private cutoff derivBound cutoffMul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeparate

noncomputable section

def columnFactor : columnFactorType := columnFactorValue

def quadraticForm : quadraticFormType := quadraticFormValue

private theorem idealNorm_ge_one (I : NonzeroIdeal) : (1 : ℝ) ≤ idealNorm I := by
  exact_mod_cast ZCount.ideal_norm_pos I

private theorem generator_ne_zero (I : NonzeroIdeal) : normalizedGenerator I ≠ 0 := by
  intro h
  have hgen := (Eis.normalized_generator_spec I).1.1
  rw [h] at hgen
  exact I.property (hgen.symm.trans (by simp [principal]))

private def elementIdeal (y : Integer) (hy : y ≠ 0) : NonzeroIdeal :=
  ⟨principal y, fun h => hy (Ideal.span_singleton_eq_bot.mp h)⟩

private theorem integralNorm_mul (a b : Integer) :
    PairSpec.integralNorm (a * b) = PairSpec.integralNorm a * PairSpec.integralNorm b := by
  simp [PairSpec.integralNorm, normSquared, mul_pow]

private theorem integralNorm_generator (I : NonzeroIdeal) :
    PairSpec.integralNorm (normalizedGenerator I) = (idealNorm I : ℝ) :=
  (norm_of_generator I (Eis.normalized_generator_spec I).1.1).symm

private theorem integralNorm_nonneg (a : Integer) : 0 ≤ PairSpec.integralNorm a :=
  sq_nonneg _

private theorem integralNorm_pos {a : Integer} (ha : a ≠ 0) :
    0 < PairSpec.integralNorm a := by
  have he : embedding a ≠ 0 :=
    fun he => ha (embedding_injective (he.trans embedding.map_zero.symm))
  exact pow_pos (norm_pos_iff.mpr he) _

private theorem dualImage_norm_le {I : CompactRatios} {CΦ cI totalScale H L F : ℝ}
    {C d f : NonzeroIdeal} {h : Integer}
    (hΦ : 0 < CΦ) (hc : max 1 (4 * CΦ * I.upper ^ 2) ≤ cI)
    (hH : 0 < H) (hL : 0 < L) (hF : 0 < F) (hTotal : L * F ≤ totalScale)
    (hf : InDyadicBand F (idealNorm f : ℝ))
    (hh : PairSpec.integralNorm h ≤
      CΦ * I.upper ^ 2 * L ^ 2 * idealNorm d / (H * (idealNorm C : ℝ) ^ 2)) :
    PairSpec.integralNorm (h * normalizedGenerator f ^ 2) ≤
      dualScale cI totalScale H L F C d := by
  rw [integralNorm_mul, pow_two, integralNorm_mul, integralNorm_generator, ← pow_two]
  have hqC : 0 < (idealNorm C : ℝ) := by exact_mod_cast ZCount.ideal_norm_pos C
  have hqd : 0 < (idealNorm d : ℝ) := by exact_mod_cast ZCount.ideal_norm_pos d
  let den : ℝ := H * (idealNorm C : ℝ) ^ 2
  have hden : 0 < den := by dsimp [den]; positivity
  have hf2 : (idealNorm f : ℝ) ^ 2 ≤ (2 * F) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hf.2.le 2
  have hQ : 0 ≤ CΦ * I.upper ^ 2 * L ^ 2 * idealNorm d / den := by positivity
  have hc' := (le_max_right 1 (4 * CΦ * I.upper ^ 2)).trans hc
  have hcpos : 0 < cI := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hc)
  calc
    _ ≤ (CΦ * I.upper ^ 2 * L ^ 2 * idealNorm d / den) * (2 * F) ^ 2 :=
      mul_le_mul hh hf2 (by positivity) hQ
    _ = (4 * CΦ * I.upper ^ 2) * (L * F) * (L * F) * idealNorm d / den := by ring
    _ ≤ (cI * totalScale * (L * F) * idealNorm d) / den := by
      gcongr
    _ = _ := by simp only [dualScale, den]; ring

private theorem dualImage_fiber_card {y : Integer} (hy : y ≠ 0) :
    Finite {p : NonzeroIdeal × Integer // p.2 * normalizedGenerator p.1 ^ 2 = y} ∧
      Nat.card {p : NonzeroIdeal × Integer // p.2 * normalizedGenerator p.1 ^ 2 = y}
        ≤ idealDivisorCount (elementIdeal y hy) := by
  let β := {p : NonzeroIdeal × Integer // p.2 * normalizedGenerator p.1 ^ 2 = y}
  have hnonzero (p : β) : p.val.2 * normalizedGenerator p.val.1 ≠ 0 := by
    intro he
    apply hy
    rw [← p.property, pow_two, ← mul_assoc, he, zero_mul]
  let q (p : β) := elementIdeal (p.val.2 * normalizedGenerator p.val.1) (hnonzero p)
  let f (p : β) : {ij : NonzeroIdeal × NonzeroIdeal // idealMul ij = elementIdeal y hy} :=
    ⟨(p.val.1, q p), by
      apply Subtype.ext
      change p.val.1.val * principal (p.val.2 * normalizedGenerator p.val.1) = principal y
      rw [← (Eis.normalized_generator_spec p.val.1).1.1, ← principal_mul]
      congr 1
      calc
        _ = p.val.2 * normalizedGenerator p.val.1 ^ 2 := by ring
        _ = y := p.property⟩
  let : Finite {ij : NonzeroIdeal × NonzeroIdeal // idealMul ij = elementIdeal y hy} :=
    Finite.of_equiv _ (exponentsEquiv (elementIdeal y hy)).symm
  have hf : Function.Injective f := by
    intro a b hab
    have hI : a.val.1 = b.val.1 := congrArg (fun ij => ij.val.1) hab
    apply Subtype.ext
    apply Prod.ext hI
    have h := a.property.trans b.property.symm
    rw [hI] at h
    exact mul_right_cancel₀ (pow_ne_zero 2 (generator_ne_zero _)) h
  exact ⟨Finite.of_injective f hf, (Nat.card_le_card_of_injective f hf).trans_eq
    (factor_pairs_card _)⟩

private theorem majorant_summable {Φ : ℝ → ℝ} {g : SchwartzMap ℂ ℂ} {CΦ Y : ℝ}
    (hΦ : BandlimitedMajorant Φ g CΦ) (hY : 0 < Y) :
    Summable (fun z : Integer => Φ (PairSpec.integralNorm z / Y)) := by
  let b : ℂ := ((Real.sqrt Y)⁻¹ : ℝ)
  have hb : b ≠ 0 := by
    dsimp [b]
    exact_mod_cast inv_ne_zero (Real.sqrt_ne_zero'.mpr hY)
  have hg := (Poisson.scaledTranslated b hb g 0).1
  convert hg using 1
  ext z
  simp only [zero_add, hΦ.2.2.2.2.1, Complex.norm_real, Real.norm_eq_abs]
  rw [show normSquared (b * embedding z) = PairSpec.integralNorm z / Y by
    simp only [b, normSquared, PairSpec.integralNorm, norm_mul, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_inv, inv_pow, sq_abs,
      Real.sq_sqrt hY.le, div_eq_mul_inv]
    ring]
  exact (abs_of_nonneg (hΦ.2.2.1 _ (div_nonneg (integralNorm_nonneg _) hY.le))).symm

private theorem sum_rows_le_majorant {ι α : Type} [DecidableEq α]
    (rows : Finset ι) (image : ι → α) (P : α → ℂ) (weight : α → ℝ) (T : ℝ)
    (hweight : ∀ a, 0 ≤ weight a)
    (hs : Summable fun a => weight a * ‖P a‖ ^ 2)
    (hmajorize : ∀ a ∈ rows.image image, 1 ≤ weight a)
    (hcount : ∀ a ∈ rows.image image, ((rows.filter fun r => image r = a).card : ℝ) ≤ T)
    (hT : 0 ≤ T) :
    (∑ r ∈ rows, ‖P (image r)‖ ^ 2) ≤ T * ∑' a, weight a * ‖P a‖ ^ 2 := by
  classical
  calc
    _ = ∑ a ∈ rows.image image, ((rows.filter fun r => image r = a).card : ℝ) *
        ‖P a‖ ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := rows.image image)
        (fun r hr => Finset.mem_image_of_mem image hr)]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_congr rfl (g := fun _ => ‖P a‖ ^ 2), Finset.sum_const, nsmul_eq_mul]
      intro r hr
      rw [(Finset.mem_filter.mp hr).2]
    _ ≤ ∑ a ∈ rows.image image, T * (weight a * ‖P a‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro a ha
      calc
        _ ≤ T * ‖P a‖ ^ 2 := mul_le_mul_of_nonneg_right (hcount a ha) (sq_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left (sq_nonneg _) (hmajorize a ha)) hT
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (hs.sum_le_tsum _ fun a _ => mul_nonneg (hweight a) (sq_nonneg _)) hT

private def separationWindow (I : CompactRatios) : SeparationSpec.Window ℝ where
  core := Icc I.lower I.upper
  outer := Ioo (I.lower / 2) (2 * I.upper)
  compact_core := isCompact_Icc
  open_outer := isOpen_Ioo
  core_subset := fun _ hx => ⟨by linarith [I.lower_pos, hx.1],
    by linarith [I.lower_pos, I.lower_le_upper, hx.2]⟩

/-- Uniform derivative bounds for the Fourier kernel. The row parameter enters
through its square root, so no derivatives at the half-line endpoint are needed. -/
private theorem poissonKernel_bound (I : CompactRatios) (n : ℕ)
    (g : SchwartzMap ℂ ℂ) (T : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ a ∈ Icc 0 T,
      HasCjBound n (SeparationSpec.jointOuter (separationWindow I) (separationWindow I))
        (fun z => ((Real.sqrt (z.fst * z.snd))⁻¹ : ℝ) •
          g ((Real.sqrt (a / (z.fst * z.snd)) : ℝ) : ℂ)) K := by
  let E := SeparationSpec.Joint ℝ ℝ
  let V : Set E := {z | 0 < z.fst ∧ 0 < z.snd}
  let O : Set E := SeparationSpec.jointOuter (separationWindow I) (separationWindow I)
  let J := Icc (I.lower / 2) (2 * I.upper)
  let P : Set E := WithLp.ofLp ⁻¹' (J ×ˢ J)
  have hV : IsOpen V :=
    (isOpen_lt continuous_const (WithLp.fstL 2 ℝ ℝ ℝ).continuous).inter
      (isOpen_lt continuous_const (WithLp.sndL 2 ℝ ℝ ℝ).continuous)
  have hP : IsCompact P := by
    change IsCompact ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toHomeomorph ⁻¹' (J ×ˢ J))
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toHomeomorph.isCompact_preimage.mpr
      (isCompact_Icc.prod isCompact_Icc)
  have hPV : P ⊆ V := fun _ hz =>
    ⟨(half_pos I.lower_pos).trans_le hz.1.1, (half_pos I.lower_pos).trans_le hz.2.1⟩
  have hOP : O ⊆ P := fun _ hz => ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  let R : E → ℝ := fun z => (Real.sqrt (z.fst * z.snd))⁻¹
  have hR : ContDiffOn ℝ ∞ R V := by
    have hmul : ContDiff ℝ ∞ (fun z : E => z.fst * z.snd) :=
      (WithLp.fstL 2 ℝ ℝ ℝ).contDiff.mul (WithLp.sndL 2 ℝ ℝ ℝ).contDiff
    have hs := hmul.contDiffOn.sqrt (s := V) fun z hz => (mul_pos hz.1 hz.2).ne'
    exact hs.inv fun z hz => (Real.sqrt_pos.2 (mul_pos hz.1 hz.2)).ne'
  let r : E → ℂ := fun z => R z
  have hr : ContDiffOn ℝ ∞ r V := Complex.ofRealCLM.contDiff.comp_contDiffOn hR
  have hbound : ∃ A : ℝ, 1 ≤ A ∧ ∀ k ≤ n, ∀ z ∈ P, ‖iteratedFDeriv ℝ k r z‖ ≤ A := by
    have hex (k : ℕ) : ∃ A : ℝ, ∀ z ∈ P, ‖iteratedFDerivWithin ℝ k r V z‖ ≤ A := by
      obtain ⟨A, hA⟩ := hP.bddAbove_image ((hr.continuousOn_iteratedFDerivWithin
        (m := k) (by simp) hV.uniqueDiffOn).norm.mono hPV)
      exact ⟨A, fun z hz => hA (mem_image_of_mem _ hz)⟩
    choose A hA using hex
    refine ⟨1 + ∑ k ∈ Finset.range (n + 1), max 0 (A k), le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => le_max_left 0 (A k)), ?_⟩
    intro k hk z hz
    rw [← iteratedFDerivWithin_of_isOpen _ hV (hPV hz)]
    refine (hA k z hz).trans ((le_max_right 0 _).trans ?_)
    have hterm : max 0 (A k) ≤ ∑ i ∈ Finset.range (n + 1), max 0 (A i) :=
      Finset.single_le_sum (fun i _ => le_max_left 0 (A i))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    linarith
  obtain ⟨A, hA, hAb⟩ := hbound
  let C : ℝ := 1 + ∑ k ∈ Finset.range (n + 1), (SchwartzMap.seminorm ℝ 0 k) g
  have hC : 0 < C := by
    apply lt_add_of_pos_of_le zero_lt_one
    exact Finset.sum_nonneg fun k _ => apply_nonneg _ _
  have hCb (k : ℕ) (hk : k ≤ n) (x : ℂ) : ‖iteratedFDeriv ℝ k g x‖ ≤ C := by
    refine (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ g k x).trans ?_
    exact (Finset.single_le_sum (fun i _ => apply_nonneg (SchwartzMap.seminorm ℝ 0 i) g)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (by dsimp [C]; linarith)
  let D := max 1 (Real.sqrt T * A)
  have hD : 1 ≤ D := le_max_left _ _
  let Q := (n.factorial : ℝ) * C * D ^ n
  have hQ : 0 < Q := by dsimp [Q]; positivity
  refine ⟨2 ^ n * A * Q, by positivity, ?_⟩
  intro a ha
  let s : E → ℂ := fun z => Real.sqrt a • r z
  have hs : ContDiffOn ℝ ∞ s V := hr.const_smul _
  let f : E → ℂ := fun z => g (s z)
  have hf : ContDiffOn ℝ ∞ f V := (g.smooth ⊤).comp_contDiffOn hs
  have hfb (k : ℕ) (hk : k ≤ n) (z : E) (hz : z ∈ P) :
      ‖iteratedFDeriv ℝ k f z‖ ≤ Q := by
    have hderiv (i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) :
        ‖iteratedFDerivWithin ℝ i s V z‖ ≤ D ^ i := by
      rw [iteratedFDerivWithin_of_isOpen _ hV (hPV hz)]
      have hri : ContDiffAt ℝ i r z :=
        ((hr z (hPV hz)).contDiffAt (hV.mem_nhds (hPV hz))).of_le (by simp)
      change ‖iteratedFDeriv ℝ i (Real.sqrt a • r) z‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply hri, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      calc
        _ ≤ Real.sqrt T * A :=
          mul_le_mul (Real.sqrt_le_sqrt ha.2) (hAb i (hik.trans hk) z hz) (norm_nonneg _) (Real.sqrt_nonneg _)
        _ ≤ D := le_max_right _ _
        _ ≤ D ^ i := by simpa using pow_le_pow_right₀ hD hi
    have hcomp := norm_iteratedFDerivWithin_comp_le (g.smooth ⊤).contDiffOn hs
      (by simp : (k : ℕ∞ω) ≤ ∞) uniqueDiffOn_univ hV.uniqueDiffOn
      (mapsTo_univ _ _) (hPV hz)
      (fun i hi => by rw [iteratedFDerivWithin_univ]; exact hCb i (hi.trans hk) (s z))
      hderiv
    rw [iteratedFDerivWithin_of_isOpen _ hV (hPV hz)] at hcomp
    refine hcomp.trans ?_
    dsimp [Q]
    gcongr
  have hprod : HasCjBound n O (fun z => r z * f z) (2 ^ n * A * Q) := by
    intro z hz
    have hzP := hOP hz
    have hzV := hPV hzP
    have hnb := hV.mem_nhds hzV
    refine ⟨((hr.mul hf z hzV).contDiffAt hnb).of_le (by simp), ?_⟩
    intro k hk
    have hb := norm_iteratedFDerivWithin_mul_le hr hf hV.uniqueDiffOn hzV (n := k) (by simp)
    simp only [iteratedFDerivWithin_of_isOpen _ hV hzV] at hb
    refine hb.trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A * Q := by
        gcongr with i hi
        · exact hAb i (by have := Finset.mem_range.mp hi; omega) z hzP
        · exact hfb _ (by omega) z hzP
      _ = 2 ^ k * A * Q := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        norm_num
      _ ≤ _ := by gcongr; norm_num
  intro z hz
  have he : (fun z : E => r z * f z) =ᶠ[nhds z]
      (fun z => ((Real.sqrt (z.fst * z.snd))⁻¹ : ℝ) •
        g ((Real.sqrt (a / (z.fst * z.snd)) : ℝ) : ℂ)) := by
    filter_upwards [hV.mem_nhds (hPV (hOP hz))] with y hy
    rw [Real.sqrt_div ha.1]
    simp only [r, f, s, R, div_eq_mul_inv, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_mul]
  exact ⟨(hprod z hz).1.congr_of_eventuallyEq he.symm, fun k hk =>
    (he.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds ▸ (hprod z hz).2 k hk⟩

private theorem smoothRows_star {A : SeparationSpec.Window ℝ} {j : ℕ} {ι β : Type}
    {rows : Finset ι} {cols : Finset β}
    {a : ι → β → ℂ} {x : β → ℝ} {L : ℝ}
    (h : SeparationSpec.SmoothRows A j rows cols a x L) :
    SeparationSpec.SmoothRows A j rows cols (fun r k => star (a r k)) x L := by
  refine ⟨h.1, ?_⟩
  intro U hU hUs hUb
  let V : ℝ → ℂ := fun z => star (U z)
  have hV : ContDiff ℝ ∞ V :=
    Complex.conjCLE.contDiff.comp hU
  have hs : tsupport V ⊆ A.outer := by
    apply (closure_mono _).trans hUs
    intro z hz hzero
    exact hz (show star (U z) = 0 by rw [hzero, star_zero])
  have hb : HasCjBound j univ V 1 := by
    intro z hz
    refine ⟨Complex.conjCLE.contDiff.contDiffAt.comp _ (hUb z hz).1, ?_⟩
    intro k hk
    exact (Complex.conjLIE.norm_iteratedFDeriv_comp_left U z k).le.trans ((hUb z hz).2 k hk)
  have heq (r : ι) :
      SeparationSpec.columnSum cols (fun r k => star (a r k)) x U r =
        star (SeparationSpec.columnSum cols a x V r) := by
    simp only [SeparationSpec.columnSum, V]
    rw [star_sum]
    simp [star_mul, mul_comm]
  simpa only [SeparationSpec.rowNorm, heq, norm_star] using h.2 V hV hs hb

private theorem separateSquares (I : CompactRatios) (j : ℕ) (A : SeparationSpec.Window ℝ)
    (hA : A.outer ⊆ Icc (I.lower / 2) (2 * I.upper)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι β : Type} (rows : Finset ι) (cols : Finset β)
      (a : ι → β → ℂ) (x : β → ℝ) (K : ι → SeparationSpec.Joint ℝ ℝ → ℂ)
      (B T : ℝ), 0 ≤ B → 0 ≤ T →
      (∀ i ∈ cols, x i ∈ A.core) →
      (∀ r ∈ rows, HasCjBound (2*j+4) (SeparationSpec.jointOuter A A) (K r) (B ^ 2)) →
      (∀ U : ℝ → ℂ, ContDiff ℝ ∞ U → Function.support U ⊆ Icc (I.lower / 2) (2 * I.upper) →
        HasCjBound j univ U 1 →
        (∑ r ∈ rows, ‖SeparationSpec.columnSum cols a x U r‖ ^ 2) ≤ T) →
      (∑ r ∈ rows, ‖∑ i ∈ cols, ∑ k ∈ cols,
        a r i * star (a r k) * K r (SeparationSpec.join (x i) (x k))‖) ≤ C * B ^ 2 * T := by
  have hd : Module.finrank ℝ ℝ + Module.finrank ℝ ℝ + 2*j < 2*j+4 := by simp; omega
  obtain ⟨C, hC, hsep⟩ := Separation.bilinear ℝ ℝ A A j (2*j+4) hd
  refine ⟨C, hC, ?_⟩
  intro ι β rows cols a x K B T hB hT hx hK hQ
  have hRows : SeparationSpec.SmoothRows A j rows cols a x (Real.sqrt T) := by
    refine ⟨Real.sqrt_nonneg _, fun U hU hUs hUb => Real.sqrt_le_sqrt (hQ U hU ?_ hUb)⟩
    exact subset_closure.trans (hUs.trans hA)
  have hh := hsep rows cols cols a (fun r k => star (a r k)) x x K
    (B ^ 2) (Real.sqrt T) (Real.sqrt T) (sq_nonneg _) hx hx hK hRows (smoothRows_star hRows)
  rwa [mul_assoc (C * B ^ 2), ← pow_two, Real.sq_sqrt hT] at hh

/-- Apply separation once across all outer blocks, keeping a common one-variable
test. The column labels in distinct blocks are disjoint. -/
private theorem separateBlocks (I : CompactRatios) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type} [Fintype ι] {R X : ι → Type}
        [∀ i, Fintype (R i)] [∀ i, Fintype (X i)]
        (a : ∀ i, R i → X i → ℂ) (x : ∀ i, X i → ℝ)
        (K : ∀ i, R i → SeparationSpec.Joint ℝ ℝ → ℂ) (V T : ℝ),
        0 ≤ V → 0 ≤ T →
        (∀ i z, x i z ∈ Icc I.lower I.upper) →
        (∀ (i) (r : R i), HasCjBound (2 * j + 4)
          (SeparationSpec.jointOuter (separationWindow I) (separationWindow I)) (K i r) V) →
        (∀ U : ℝ → ℂ, ContDiff ℝ ∞ U → Function.support U ⊆ Icc (I.lower / 2) (2 * I.upper) →
          HasCjBound j univ U 1 →
          (∑ i, ∑ r, ‖∑ z, a i r z * U (x i z)‖ ^ 2) ≤ T) →
        (∑ i, ∑ r, ‖∑ z, ∑ w,
          a i r z * star (a i r w) * K i r (SeparationSpec.join (x i z) (x i w))‖) ≤ C * V * T := by
  classical
  obtain ⟨C, hC, hsep⟩ := separateSquares I j (separationWindow I) Ioo_subset_Icc_self
  refine ⟨C, hC, ?_⟩
  intro ι _ R X _ _ a x K V T hV hT hx hK hQ
  let b (r : Σ i, R i) (z : Σ i, X i) : ℂ :=
    if h : z.1 = r.1 then a r.1 r.2 (h ▸ z.2) else 0
  have hcol (r : Σ i, R i) (U : ℝ → ℂ) :
      SeparationSpec.columnSum Finset.univ b (fun z => x z.1 z.2) U r =
        ∑ z, a r.1 r.2 z * U (x r.1 z) := by
    rw [SeparationSpec.columnSum, Fintype.sum_sigma]
    simp only [b]
    rw [Finset.sum_eq_single r.1]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  have hquad (r : Σ i, R i) :
      (∑ z : Σ i, X i, ∑ w : Σ i, X i, b r z * star (b r w) *
        K r.1 r.2 (SeparationSpec.join (x z.1 z.2) (x w.1 w.2))) =
      ∑ z, ∑ w, a r.1 r.2 z * star (a r.1 r.2 w) *
        K r.1 r.2 (SeparationSpec.join (x r.1 z) (x r.1 w)) := by
    rw [Fintype.sum_sigma, Finset.sum_eq_single r.1]
    · apply Finset.sum_congr rfl
      intro z _
      rw [Fintype.sum_sigma, Finset.sum_eq_single r.1]
      · simp [b]
      · intro i _ hi
        simp [b, hi]
      · simp
    · intro i _ hi
      simp [b, hi]
    · simp
  have hh := hsep (Finset.univ : Finset (Σ i, R i)) Finset.univ b
    (fun z => x z.1 z.2) (fun r => K r.1 r.2) (Real.sqrt V) T
    (Real.sqrt_nonneg _) hT (fun z _ => hx z.1 z.2)
    (fun r _ => by simpa only [Real.sq_sqrt hV] using hK r.1 r.2)
    (fun U hU hUs hUb => by
      simp only [hcol]
      rw [Fintype.sum_sigma]
      exact hQ U hU hUs hUb)
  simp only [hquad, Real.sq_sqrt hV] at hh
  rwa [Fintype.sum_sigma] at hh

private theorem rowIndices_finite (H : ℝ) : (RowsSpec.rowIndices H).Finite :=
  (elementsInDisk_finite (Real.sqrt H)).subset fun _ hk =>
    Real.le_sqrt_of_sq_le hk.2

private theorem outerIndices_finite (S : Set (Ideal Integer)) (F : ℝ) :
    (RowsSpec.outerIndices S F).Finite :=
  (ZCount.ideals_up_to_finite (2 * F)).subset fun _ hf => hf.2.2.le

private theorem columnIndices_finite (S : Set (Ideal Integer)) (T : ℝ)
    (test : NonzeroIdeal → Prop) : (RowsSpec.columnIndices S T test).Finite :=
  (ZCount.ideals_up_to_finite T).subset fun _ hi => hi.2.1

private theorem majorizeEnergy {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {Φ : ℝ → ℝ} {g : SchwartzMap ℂ ℂ} {CΦ : ℝ}
    (hΦ : BandlimitedMajorant Φ g CΦ) (S : Set (Ideal Integer))
    (ξ : FixedSpec.Character M hm) (W : ℝ → ℂ) (v H L F : ℝ)
    (hH : 0 < H) (hL : 0 < L) (hF : 0 < F)
    (hs : ∀ f : RowsSpec.outerIndices S F, Summable (fun k : Integer =>
      Φ (PairSpec.integralNorm k / H) *
        ‖RowsSpec.rowSum S ξ W v L (fun _ => True) f.val k‖ ^ 2)) :
    RowsSpec.energyValue S ξ W v H L F ≤
      (L * F)⁻¹ * ∑ᶠ f : RowsSpec.outerIndices S F, ∑' k : Integer,
        Φ (PairSpec.integralNorm k / H) *
          ‖RowsSpec.rowSum S ξ W v L (fun _ => True) f.val k‖ ^ 2 := by
  classical
  let : Fintype (RowsSpec.outerIndices S F) := (outerIndices_finite S F).fintype
  let : Fintype (RowsSpec.rowIndices H) := (rowIndices_finite H).fintype
  unfold RowsSpec.energyValue RowsSpec.energyWithColumns
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  apply Finset.sum_le_sum
  intro f _
  rw [finsum_eq_sum_of_fintype]
  let s := Finset.univ.map (Function.Embedding.subtype (· ∈ RowsSpec.rowIndices H))
  let r := fun k => ‖RowsSpec.rowSum S ξ W v L (fun _ => True) f.val k‖ ^ 2
  have he : (∑ k : RowsSpec.rowIndices H, r k.val) = ∑ k ∈ s, r k := by
    rw [Finset.sum_map]
    rfl
  rw [he]
  calc
    _ ≤ ∑ k ∈ s, Φ (PairSpec.integralNorm k / H) * r k := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hk
      exact le_mul_of_one_le_left (sq_nonneg _) (hΦ.2.2.2.1 _
        ⟨div_nonneg (integralNorm_nonneg _) hH.le, (div_le_one hH).mpr x.property.2⟩)
    _ ≤ _ := (hs f).sum_le_tsum _ fun k _ =>
      mul_nonneg (hΦ.2.2.1 _ (div_nonneg (integralNorm_nonneg _) hH.le)) (sq_nonneg _)

private theorem norm_sextic_le {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {I : NonzeroIdeal} (hI : CoeffSpec.Good moduli S I) (z : Integer) :
    ‖sexticSymbol I z‖ ≤ 1 := by
  by_cases h : IsUnit (Ideal.Quotient.mk I.val z)
  · exact (Complex.norm_eq_one_of_pow_eq_one (sextic_pow_six hI z h) (by decide)).le
  · have hd (P : NonzeroIdeal) (hP : P.val.IsPrime) (hle : I.val ≤ P.val) :
        (6 : Integer) ∉ P.val := good_prime_six (good_of_le hI hle) hP
    rw [sexticSymbol, (Symbols.symbol_nonunit 6 I 1 z (Or.inr (Or.inr rfl)) hd).2 h, norm_zero]
    exact zero_le_one

private theorem norm_idealMobius_le (I : NonzeroIdeal) : ‖(idealMobius I : ℂ)‖ ≤ 1 := by
  unfold idealMobius
  split <;> simp

private theorem norm_columnFactor_le {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hvalid : ValidExclusions moduli S) (hM : FixedSpec.AdmissibleModulus moduli S M)
    (ξ : FixedSpec.Character M hm) (C t d x : NonzeroIdeal) (y : Integer)
    (hx : IsGood S x.val) : ‖columnFactorValue ξ C t d y x‖ ≤ 1 := by
  have := (ZFixed.representatives moduli S M hm hvalid hM).1
  unfold columnFactorValue FirstPoissonGroupedSpec.columnFactorValue
  split
  · simp only [norm_mul, norm_pow, norm_star, RowsSpec.fixedValue, AddChar.norm_apply, mul_one]
    calc
      _ ≤ (1 : ℝ) * 1 * 1 ^ 4 * 1 := by
        have hχ := norm_sextic_le (I := x) (⟨hvalid, hx⟩ : CoeffSpec.Good moduli S x)
        have hμ := norm_idealMobius_le x
        gcongr <;> apply hχ
      _ ≤ 1 := by norm_num
  · simp

private theorem majorant_sq_summable {weight : Integer → ℝ} {P : Integer → ℂ}
    (hw : Summable weight) (hn : ∀ y, 0 ≤ weight y) {R : ℝ}
    (hP : ∀ y, ‖P y‖ ≤ R) : Summable (fun y => weight y * ‖P y‖ ^ 2) := by
  apply (hw.mul_right (R ^ 2)).of_norm_bounded
  intro y
  rw [Real.norm_of_nonneg (mul_nonneg (hn y) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hP y) 2) (hn y)

private def columnTestSum {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (S : Set (Ideal Integer)) (ξ : FixedSpec.Character M hm)
    (U : ℝ → ℂ) (v L : ℝ) (C t d : NonzeroIdeal) (y : Integer) : ℂ :=
  ∑ᶠ x : RowsSpec.columnIndices S (2 * v * columnScale L C t) (fun _ => True),
    columnFactorValue ξ C t d y x.val * U ((idealNorm x.val : ℝ) / columnScale L C t)

private theorem columnTestSum_bounded {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hvalid : ValidExclusions moduli S) (hM : FixedSpec.AdmissibleModulus moduli S M)
    (ξ : FixedSpec.Character M hm) (U : ℝ → ℂ) (v L : ℝ) (C t d : NonzeroIdeal) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ y, ‖columnTestSum S ξ U v L C t d y‖ ≤ R := by
  classical
  let X := RowsSpec.columnIndices S (2 * v * columnScale L C t) (fun _ => True)
  let : Fintype X := (columnIndices_finite S _ _).fintype
  let w (x : X) := U ((idealNorm x.val : ℝ) / columnScale L C t)
  refine ⟨∑ x : X, ‖w x‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, ?_⟩
  intro y
  unfold columnTestSum
  rw [finsum_eq_sum_of_fintype]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [norm_mul]
  change ‖columnFactorValue ξ C t d y x.val‖ * ‖w x‖ ≤ ‖w x‖
  exact mul_le_of_le_one_left (norm_nonneg (w x))
    (norm_columnFactor_le hvalid hM ξ C t d x.val y x.property.1.1)

private theorem weightedColumnTestSummable {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hvalid : ValidExclusions moduli S) (hM : FixedSpec.AdmissibleModulus moduli S M)
    (ξ : FixedSpec.Character M hm) (U : ℝ → ℂ) (v L : ℝ) (C t d : NonzeroIdeal)
    {Φ : ℝ → ℝ} {g : SchwartzMap ℂ ℂ} {CΦ Y : ℝ}
    (hΦ : BandlimitedMajorant Φ g CΦ) (hY : 0 < Y) :
    Summable (fun y : Integer =>
      Φ (PairSpec.integralNorm y / Y) * ‖columnTestSum S ξ U v L C t d y‖ ^ 2) := by
  obtain ⟨R, _, hb⟩ := columnTestSum_bounded hvalid hM ξ U v L C t d
  exact majorant_sq_summable (majorant_summable hΦ hY)
    (fun y => hΦ.2.2.1 _ (div_nonneg (integralNorm_nonneg y) hY.le)) hb

private theorem divisor_norm_le {I J : NonzeroIdeal} (h : I.val ≤ J.val) :
    (idealNorm J : ℝ) ≤ idealNorm I := by
  obtain ⟨a, ha⟩ := Ideal.dvd_iff_le.mpr h
  have ha₀ : a ≠ 0 := by
    rintro rfl
    exact I.property (ha.trans (mul_zero _))
  let K : NonzeroIdeal := ⟨a, ha₀⟩
  have he : I = idealMul (J, K) := Subtype.ext ha
  rw [he, idealNorm_mul, Nat.cast_mul]
  exact le_mul_of_one_le_right (by positivity) (idealNorm_ge_one K)

private theorem dualScale_pos {cI totalScale H L F : ℝ} {C d : NonzeroIdeal}
    (hc : 0 < cI) (hTotal : 0 < totalScale) (hH : 0 < H) (hL : 0 < L) (hF : 0 < F) :
    0 < dualScale cI totalScale H L F C d := by
  have hC : 0 < (idealNorm C : ℝ) := lt_of_lt_of_le zero_lt_one (idealNorm_ge_one C)
  have hd : 0 < (idealNorm d : ℝ) := lt_of_lt_of_le zero_lt_one (idealNorm_ge_one d)
  unfold dualScale
  positivity

private theorem dualScale_le {cI totalScale H L F : ℝ} {C d : NonzeroIdeal}
    (hc : 0 ≤ cI) (hTotal : 0 ≤ totalScale) (hH : 1 ≤ H)
    (hLF : L * F ≤ totalScale) (hd : C.val ≤ d.val) :
    dualScale cI totalScale H L F C d ≤ cI * totalScale ^ 2 := by
  have hC := idealNorm_ge_one C
  have hC0 : 0 < (idealNorm C : ℝ) := zero_lt_one.trans_le hC
  unfold dualScale
  apply (div_le_iff₀ (by positivity)).mpr
  have hq : (idealNorm d : ℝ) ≤ H * (idealNorm C : ℝ) ^ 2 := by
    refine (divisor_norm_le hd).trans ?_
    calc
      _ = (1 : ℝ) * idealNorm C * 1 := by ring
      _ ≤ H * idealNorm C * idealNorm C := by gcongr
      _ = _ := by ring
  calc
    _ = (cI * totalScale * (L * F)) * idealNorm d := by ring
    _ ≤ (cI * totalScale * totalScale) * (H * (idealNorm C : ℝ) ^ 2) := by gcongr
    _ = _ := by ring

private theorem dualImage_fiber_le_pow {C₀ cI ε : ℝ}
    (hC₀ : 1 ≤ C₀) (hc : 0 < cI) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (D : ℝ), 2 ≤ D →
      ∀ (rows : Finset (NonzeroIdeal × Integer)) (y : Integer) (_hy : y ≠ 0),
      PairSpec.integralNorm y ≤ cI * (D ^ C₀) ^ 2 →
        ((rows.filter fun p => dualImage p = y).card : ℝ) ≤ K * D ^ ε := by
  classical
  let δ : ℝ := ε / (2 * C₀)
  have hC : 0 < C₀ := zero_lt_one.trans_le hC₀
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K₀, hK₀, hK⟩ := ZCount.divisor_power_bound 1 δ zero_le_one hδ
  refine ⟨K₀ * cI ^ δ, by positivity, ?_⟩
  intro D hD rows y hy hyD
  have hD0 : 0 ≤ D := by linarith
  let s : Finset (NonzeroIdeal × Integer) := rows.filter fun p => dualImage p = y
  let f : s → {p : NonzeroIdeal × Integer // p.2 * normalizedGenerator p.1 ^ 2 = y} :=
    fun p => ⟨p.val, (Finset.mem_filter.mp p.property).2⟩
  have hfinite := (dualImage_fiber_card hy).1
  have hcount := (Nat.card_le_card_of_injective f (by
    intro a b h
    exact Subtype.ext (congrArg (fun p : {p : NonzeroIdeal × Integer // dualImage p = y} => p.val) h))).trans (dualImage_fiber_card hy).2
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hcount
  have hnorm : (idealNorm (elementIdeal y hy) : ℝ) = PairSpec.integralNorm y :=
    norm_of_generator _ rfl
  calc
    _ ≤ (idealDivisorCount (elementIdeal y hy) : ℝ) := by exact_mod_cast hcount
    _ ≤ K₀ * (idealNorm (elementIdeal y hy) : ℝ) ^ δ := by
      simpa using hK (elementIdeal y hy)
    _ ≤ K₀ * (cI * (D ^ C₀) ^ 2) ^ δ := by
      rw [hnorm]
      gcongr
      exact integralNorm_nonneg _
    _ = _ := by
      rw [Real.mul_rpow hc.le (sq_nonneg _), ← Real.rpow_natCast (D ^ C₀),
        ← Real.rpow_mul (Real.rpow_nonneg hD0 _), ← Real.rpow_mul hD0]
      have hδ' : C₀ * ((2 : ℕ) * δ) = ε := by
        dsimp [δ]
        field_simp
      rw [hδ', mul_assoc]

private theorem dualBlock_bound {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hvalid : ValidExclusions moduli S) (hM : FixedSpec.AdmissibleModulus moduli S M)
    (ξ : FixedSpec.Character M hm) (U : ℝ → ℂ) (v L : ℝ) (C t d : NonzeroIdeal)
    {Φ : ℝ → ℝ} {g : SchwartzMap ℂ ℂ} {CΦ Y T : ℝ} (hT : 0 ≤ T)
    (hΦ : BandlimitedMajorant Φ g CΦ) (hY : 0 < Y)
    (rows : Finset (NonzeroIdeal × Integer))
    (hRange : ∀ p ∈ rows, PairSpec.integralNorm (dualImage p) ≤ Y)
    (hcount : ∀ y ∈ rows.image dualImage, ((rows.filter fun r => dualImage r = y).card : ℝ) ≤ T) :
    (∑ p ∈ rows, ‖columnTestSum S ξ U v L C t d (dualImage p)‖ ^ 2) ≤
      T * (∑' y : Integer, Φ (PairSpec.integralNorm y / Y) *
        ‖columnTestSum S ξ U v L C t d y‖ ^ 2) := by
  apply sum_rows_le_majorant
  · exact fun y => hΦ.2.2.1 _ (div_nonneg (integralNorm_nonneg y) hY.le)
  · exact weightedColumnTestSummable hvalid hM ξ U v L C t d hΦ hY
  · intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    exact hΦ.2.2.2.1 _ ⟨div_nonneg (integralNorm_nonneg _) hY.le, (div_le_one hY).mpr (hRange p hp)⟩
  · exact hcount
  · exact hT

private theorem outerPairs_finite (S : Set (Ideal Integer)) (v L : ℝ) :
    (outerPairs S v L).Finite := by
  apply ((ZCount.ideals_up_to_finite (2 * v * L)).prod
    (ZCount.ideals_up_to_finite (2 * v * L))).subset
  intro Ct hCt
  have he : (idealNorm Ct.1 : ℝ) * idealNorm Ct.2 ≤ 2 * v * L := hCt.2.2.2
  exact ⟨(le_mul_of_one_le_right (by positivity) (idealNorm_ge_one Ct.2)).trans he,
    (le_mul_of_one_le_left (by positivity) (idealNorm_ge_one Ct.1)).trans he⟩

private theorem inclusionDivisors_finite (C : NonzeroIdeal) :
    (inclusionDivisors C).Finite :=
  (ZCount.ideals_up_to_finite (idealNorm C : ℝ)).subset (fun _ h => divisor_norm_le h)

private theorem poissonFactor_nonneg {H L F : ℝ} (hH : 0 ≤ H) (hF : 0 ≤ F)
    (C d : NonzeroIdeal) : 0 ≤ poissonFactor H L F C d := by
  unfold poissonFactor FirstPoissonGroupedSpec.poissonFactor
  positivity

private theorem quadraticForm_bound_rows {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hvalid : ValidExclusions moduli S) (hM : FixedSpec.AdmissibleModulus moduli S M)
    (I : CompactRatios)
    {Φ : ℝ → ℝ} {g : SchwartzMap ℂ ℂ} {CΦ cI C₀ ε : ℝ}
    (hΦ : BandlimitedMajorant Φ g CΦ) (hc : max 1 (4 * CΦ * I.upper ^ 2) ≤ cI)
    (hC₀ : 1 ≤ C₀) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {D H L F totalScale : ℝ}, 2 ≤ D → 1 ≤ H → 0 < L → 0 < F →
        L * F ≤ totalScale → totalScale ≤ D ^ C₀ →
      ∀ (ξ : FixedSpec.Character M hm) (U : ℝ → ℂ),
      ∀ rows : (Ct : outerPairs S I.upper L) → inclusionDivisors Ct.val.1 →
          Finset (NonzeroIdeal × Integer),
      (∀ Ct d p, p ∈ rows Ct d →
        InDyadicBand F (idealNorm p.1 : ℝ) ∧ p.2 ≠ 0 ∧
          PairSpec.integralNorm p.2 ≤ CΦ * I.upper ^ 2 * L ^ 2 * idealNorm d.val /
            (H * (idealNorm Ct.val.1 : ℝ) ^ 2)) →
      (∑ᶠ Ct : outerPairs S I.upper L, ∑ᶠ d : inclusionDivisors Ct.val.1,
        poissonFactor H L F Ct.val.1 d.val *
        ∑ p ∈ rows Ct d, ‖columnTestSum S ξ U I.upper L Ct.val.1 Ct.val.2 d.val (dualImage p)‖ ^ 2)
      ≤ K * D ^ ε * quadraticFormValue S ξ Φ U I.upper cI totalScale H L F := by
  classical
  have hc0 : 0 < cI := zero_lt_one.trans_le ((le_max_left _ _).trans hc)
  obtain ⟨K, hK, hKall⟩ := dualImage_fiber_le_pow hC₀ hc0 hε
  refine ⟨K, hK, ?_⟩
  intro D H L F totalScale hD hH hL hF hLF hTotal ξ U rows hrows
  let T := K * D ^ ε
  have hT : 0 ≤ T := by dsimp [T]; positivity
  let : Fintype (outerPairs S I.upper L) := (outerPairs_finite _ _ _).fintype
  let divFintype (Ct : outerPairs S I.upper L) : Fintype (inclusionDivisors Ct.val.1) :=
    (inclusionDivisors_finite _).fintype
  change _ ≤ T * _
  unfold quadraticFormValue
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro Ct _
  let := divFintype Ct
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d _
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have hTotal0 : 0 < totalScale := (mul_pos hL hF).trans_le hLF
  have hY := dualScale_pos (C := Ct.val.1) (d := d.val) hc0 hTotal0 hH0 hL hF
  have hRange (p : NonzeroIdeal × Integer) (hp : p ∈ rows Ct d) :
      PairSpec.integralNorm (dualImage p) ≤ dualScale cI totalScale H L F Ct.val.1 d.val :=
    dualImage_norm_le hΦ.1 hc hH0 hL hF hLF (hrows _ _ _ hp).1 (hrows _ _ _ hp).2.2
  have hcount (y : Integer) (hy : y ∈ (rows Ct d).image dualImage) :
      (((rows Ct d).filter fun r => dualImage r = y).card : ℝ) ≤ T := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    exact hKall D hD _ _ (mul_ne_zero (hrows _ _ _ hp).2.1 (pow_ne_zero _ (generator_ne_zero _)))
      ((hRange p hp).trans ((dualScale_le hc0.le hTotal0.le hH hLF d.property).trans (by gcongr)))
  have hb := dualBlock_bound hvalid hM ξ U I.upper L Ct.val.1 Ct.val.2 d.val hT hΦ hY
    (rows Ct d) hRange hcount
  rw [← mul_assoc, mul_comm T, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (poissonFactor_nonneg hH0.le hF.le _ _)

private theorem normalizeWeightedTest (I : CompactRatios) (j : ℕ)
    {W U : ℝ → ℂ} {B : ℝ} (hB : 0 < B)
    (hW : ContDiff ℝ ∞ W) (hWs : Function.support W ⊆ Icc I.lower I.upper)
    (hWb : HasCjBound (2 * j + 4) univ W B)
    (hU : ContDiff ℝ ∞ U) (hUb : HasCjBound j univ U 1) :
    ∃ V : ℝ → ℂ, ContDiff ℝ ∞ V ∧
      Function.support V ⊆ Icc (I.lower / 2) (2 * I.upper) ∧ HasCjBound j univ V 1 ∧
      ∀ x, W x * U x = (((2 : ℝ) ^ j * B : ℝ) : ℂ) * V x := by
  let R : ℝ := 2 ^ j * B
  have hR : 0 < R := by positivity
  let g : ℝ → ℂ := fun x => W x * U x
  let V : ℝ → ℂ := ((R⁻¹ : ℝ) : ℂ) • g
  have hderiv (i : ℕ) (hi : i ≤ j) (x : ℝ) : ‖iteratedFDeriv ℝ i W x‖ ≤ B :=
    (hWb x (mem_univ x)).2 i (by omega)
  obtain ⟨hgc, hgb⟩ := cutoffMul isOpen_univ hW (subset_univ _) hUb zero_le_one hB.le hderiv
  refine ⟨V, (hW.mul hU).const_smul (((R⁻¹ : ℝ) : ℂ)), ?_, ?_, ?_⟩
  · intro x hx
    have hWx : x ∈ Function.support W := fun he => hx (by simp [V, g, he])
    have hh := hWs hWx
    exact ⟨by linarith [I.lower_pos, hh.1], by linarith [I.lower_pos, I.lower_le_upper, hh.2]⟩
  · intro x _
    refine ⟨(hgc.const_smul (((R⁻¹ : ℝ) : ℂ))).contDiffAt, fun k hk => ?_⟩
    have hgk : ContDiffAt ℝ k g x := (hgc.of_le (by exact_mod_cast hk)).contDiffAt
    rw [show V = ((R⁻¹ : ℝ) : ℂ) • g from rfl, iteratedFDeriv_const_smul_apply hgk,
      norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    have he : ‖iteratedFDeriv ℝ k g x‖ ≤ R := by simpa [g, R] using hgb k hk x
    exact (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hR.le)).trans
      (inv_mul_cancel₀ hR.ne').le
  · intro x
    change g x = (R : ℂ) * (((R⁻¹ : ℝ) : ℂ) * g x)
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hR.ne', Complex.ofReal_one, one_mul]

private theorem supportedColumns_subset {S : Set (Ideal Integer)} {I : CompactRatios}
    {L : ℝ} (hL : 0 < L) (Ct : NonzeroIdeal × NonzeroIdeal) :
    supportedColumns S I L Ct ⊆ RowsSpec.columnIndices S
      (2 * I.upper * columnScale L Ct.1 Ct.2) (fun _ => True) := by
  have hscale : 0 < columnScale L Ct.1 Ct.2 := by
    unfold columnScale FirstPoissonGroupedSpec.columnScale
    have h₁ := idealNorm_ge_one Ct.1
    have h₂ := idealNorm_ge_one Ct.2
    positivity
  intro x hx
  refine ⟨hx.1, ?_, trivial⟩
  have hupper : 0 < I.upper := I.lower_pos.trans_le I.lower_le_upper
  exact ((div_le_iff₀ hscale).mp hx.2.2).trans
    (mul_le_mul_of_nonneg_right (by linarith) hscale.le)

private theorem offDiagonal_bound {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hvalid : ValidExclusions moduli S) (hM : FixedSpec.AdmissibleModulus moduli S M)
    (I : CompactRatios) (j : ℕ) {Φ : ℝ → ℝ} {g : SchwartzMap ℂ ℂ} {CΦ cI C₀ ε : ℝ}
    (hΦ : BandlimitedMajorant Φ g CΦ) (hc : max 1 (4 * CΦ * I.upper ^ 2) ≤ cI)
    (hC₀ : 1 ≤ C₀) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {D H L F totalScale : ℝ}, 2 ≤ D → 1 ≤ H → 0 < L → 0 < F →
        L * F ≤ totalScale → totalScale ≤ D ^ C₀ →
      ∀ (ξ : FixedSpec.Character M hm) (W : ℝ → ℂ) (B M₁ : ℝ),
        ContDiff ℝ ∞ W → Function.support W ⊆ Icc I.lower I.upper → 0 < B → 0 ≤ M₁ →
        HasCjBound (2 * j + 4) univ W B →
        (∀ U : ℝ → ℂ, ContDiff ℝ ∞ U →
          Function.support U ⊆ Icc (I.lower / 2) (2 * I.upper) →
          HasCjBound j univ U 1 → quadraticFormValue S ξ Φ U I.upper cI totalScale H L F ≤ M₁) →
      ∀ rows : (Ct : outerPairs S I.upper L) → inclusionDivisors Ct.val.1 →
          Finset (NonzeroIdeal × Integer),
      (∀ Ct d p, p ∈ rows Ct d →
        InDyadicBand F (idealNorm p.1 : ℝ) ∧ p.2 ≠ 0 ∧
          PairSpec.integralNorm p.2 ≤ CΦ * I.upper ^ 2 * L ^ 2 * idealNorm d.val /
            (H * (idealNorm Ct.val.1 : ℝ) ^ 2)) →
      (∑ᶠ Ct : outerPairs S I.upper L, ∑ᶠ d : inclusionDivisors Ct.val.1,
        poissonFactor H L F Ct.val.1 d.val *
          ∑ p ∈ rows Ct d, ‖∑ᶠ x₁ : supportedColumns S I L Ct.val,
            ∑ᶠ x₂ : supportedColumns S I L Ct.val,
            (columnFactorValue ξ Ct.val.1 Ct.val.2 d.val (dualImage p) x₁.val *
              W (columnPoint L Ct.val x₁.val)) *
            star (columnFactorValue ξ Ct.val.1 Ct.val.2 d.val (dualImage p) x₂.val *
              W (columnPoint L Ct.val x₂.val)) *
            poissonKernel g (rowParameter H L Ct.val.1 d.val p.2)
              (SeparationSpec.join (columnPoint L Ct.val x₁.val) (columnPoint L Ct.val x₂.val))‖)
      ≤ K * D ^ ε * M₁ * B ^ 2 := by
  classical
  obtain ⟨C, hC, hsep⟩ := separateBlocks I j
  obtain ⟨g', hg', _, _⟩ := Radial.transform (fun x => (Φ x : ℂ)) g hΦ.2.2.2.2.1
  obtain ⟨J, hJ, hK⟩ := poissonKernel_bound I (2 * j + 4) g' (CΦ * I.upper ^ 2)
  have hK' {a : ℝ} (ha : a ∈ Icc 0 (CΦ * I.upper ^ 2)) :
      HasCjBound (2 * j + 4) (SeparationSpec.jointOuter (separationWindow I) (separationWindow I))
        (poissonKernel g a) J := by
    rw [show poissonKernel g a = (fun z => ((Real.sqrt (z.fst * z.snd))⁻¹ : ℝ) •
      g' ((Real.sqrt (a / (z.fst * z.snd)) : ℝ) : ℂ)) by
        funext z
        rw [hg']
        rfl]
    exact hK a ha
  obtain ⟨Q, hQ, hQall⟩ := quadraticForm_bound_rows hvalid hM I hΦ hc hC₀ hε
  refine ⟨C * J * Q * (2 ^ j : ℝ) ^ 2, by positivity, ?_⟩
  intro D H L F totalScale hD hH hL hF hLF htotal ξ W B M₁ hW hWs hB hM₁ hWb hform rows hrows
  let O := outerPairs S I.upper L
  let E := fun Ct : O => inclusionDivisors Ct.val.1
  let : Fintype O := (outerPairs_finite _ _ _).fintype
  let : ∀ Ct : O, Fintype (E Ct) := fun Ct => (inclusionDivisors_finite Ct.val.1).fintype
  let ι := Σ Ct : O, E Ct
  let R : ι → Type := fun i => ↥(rows i.1 i.2)
  let X : ι → Type := fun i => ↥(supportedColumns S I L i.1.val)
  let : ∀ i : ι, Fintype (R i) := fun i => inferInstanceAs (Fintype ↥(rows i.1 i.2))
  let : ∀ i : ι, Fintype (X i) := fun i =>
    ((columnIndices_finite S _ _).subset (supportedColumns_subset hL i.1.val)).fintype
  let A (i : ι) := poissonFactor H L F i.1.val.1 i.2.val
  let x (i : ι) (k : X i) := columnPoint L i.1.val k.val
  let b (i : ι) (r : R i) (k : X i) :=
    columnFactorValue ξ i.1.val.1 i.1.val.2 i.2.val (dualImage r.val) k.val
  let a (i : ι) (r : R i) (k : X i) := ((Real.sqrt (A i) : ℝ) : ℂ) * (b i r k * W (x i k))
  let K (i : ι) (r : R i) := poissonKernel g (rowParameter H L i.1.val.1 i.2.val r.val.2)
  have hA (i : ι) : 0 ≤ A i := poissonFactor_nonneg (by linarith) hF.le _ _
  let Z := 2 ^ j * B
  have hrow (i : ι) (r : R i) :
      rowParameter H L i.1.val.1 i.2.val r.val.2 ∈ Icc 0 (CΦ * I.upper ^ 2) := by
    have hnorm := (hrows i.1 i.2 r.val r.property).2.2
    have hC0 : 0 < (idealNorm i.1.val.1 : ℝ) := zero_lt_one.trans_le (idealNorm_ge_one _)
    have hd0 : 0 < (idealNorm i.2.val : ℝ) := zero_lt_one.trans_le (idealNorm_ge_one _)
    have hH0 : 0 < H := by linarith
    have hh := integralNorm_nonneg r.val.2
    refine ⟨by unfold rowParameter; positivity, ?_⟩
    have he := (le_div_iff₀ (show 0 < H * (idealNorm i.1.val.1 : ℝ) ^ 2 by positivity)).mp hnorm
    apply (div_le_iff₀ (by positivity)).mpr
    convert he using 1 <;> ring
  have htest (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U)
      (_ : Function.support U ⊆ Icc (I.lower / 2) (2 * I.upper))
      (hUb : HasCjBound j univ U 1) :
      (∑ i, ∑ r, ‖∑ k, a i r k * U (x i k)‖ ^ 2) ≤ Z ^ 2 * (Q * D ^ ε * M₁) := by
    obtain ⟨V, hV, hVs, hVb, hVU⟩ := normalizeWeightedTest I j hB hW hWs hWb hU hUb
    have hz (z : ℝ) (hz : z ∉ Icc I.lower I.upper) : V z = 0 := by
      have hWz : W z = 0 := by
        by_contra h
        exact hz (hWs h)
      have hZ0 : 0 < Z := by dsimp [Z]; positivity
      have hprod : (Z : ℂ) * V z = 0 := by rw [← hVU z, hWz, zero_mul]
      exact (mul_eq_zero.mp hprod).resolve_left (by exact_mod_cast hZ0.ne')
    have hcol (i : ι) (r : R i) :
        (∑ k, a i r k * U (x i k)) =
          (((Real.sqrt (A i) * Z : ℝ) : ℂ)) *
            columnTestSum S ξ V I.upper L i.1.val.1 i.1.val.2 i.2.val (dualImage r.val) := by
      let small := supportedColumns S I L i.1.val
      let large := RowsSpec.columnIndices S (2 * I.upper * columnScale L i.1.val.1 i.1.val.2)
        (fun _ => True)
      have hsmall : small ⊆ large := supportedColumns_subset hL i.1.val
      have hlarge : large.Finite := columnIndices_finite S _ _
      have hs := hlarge.subset hsmall
      let P (k : NonzeroIdeal) :=
        columnFactorValue ξ i.1.val.1 i.1.val.2 i.2.val (dualImage r.val) k *
          V (columnPoint L i.1.val k)
      have hP : (∑ k : X i, P k.val) = columnTestSum S ξ V I.upper L
          i.1.val.1 i.1.val.2 i.2.val (dualImage r.val) := by
        let := hlarge.fintype
        change _ = ∑ᶠ k : large, P k.val
        rw [finsum_eq_sum_of_fintype, ← Finset.sum_subtype hs.toFinset (fun k => hs.mem_toFinset),
          ← Finset.sum_subtype hlarge.toFinset (fun k => hlarge.mem_toFinset)]
        refine Finset.sum_subset (fun k hk => hlarge.mem_toFinset.mpr (hsmall (hs.mem_toFinset.mp hk))) ?_
        intro k hk hks
        have hk' := hlarge.mem_toFinset.mp hk
        have hks' : k ∉ small := fun h => hks (hs.mem_toFinset.mpr h)
        have hv : V (columnPoint L i.1.val k) = 0 :=
          hz _ (fun h => hks' ⟨hk'.1,h⟩)
        simp [P, hv]
      rw [← hP, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      have he := hVU (x i k)
      dsimp [a, P, b, x] at he ⊢
      rw [mul_assoc ((Real.sqrt (A i) : ℝ) : ℂ), mul_assoc, he, Complex.ofReal_mul]
      dsimp [Z]
      push_cast
      ring
    have hsquare (i : ι) (r : R i) :
        ‖∑ k, a i r k * U (x i k)‖ ^ 2 =
          Z ^ 2 * (A i * ‖columnTestSum S ξ V I.upper L i.1.val.1 i.1.val.2 i.2.val
            (dualImage r.val)‖ ^ 2) := by
      rw [hcol, norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg (Real.sqrt_nonneg _) (by dsimp [Z]; positivity)), mul_pow, mul_pow,
        Real.sq_sqrt (hA i)]
      ring
    simp_rw [hsquare, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [Fintype.sum_sigma]
    have hq := hQall hD hH hL hF hLF htotal ξ V rows hrows
    simp only [finsum_eq_sum_of_fintype] at hq
    refine le_trans ?_ (le_trans hq (mul_le_mul_of_nonneg_left
      (hform V hV hVs hVb) (by positivity)))
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro Ct _
    apply Finset.sum_congr rfl
    intro d _
    change _ = A ⟨Ct,d⟩ * _
    congr 1
    exact Finset.sum_coe_sort (rows Ct d) (fun p => ‖columnTestSum S ξ V I.upper L
      Ct.val.1 Ct.val.2 d.val (dualImage p)‖ ^ 2)
  have hT : 0 ≤ Z ^ 2 * (Q * D ^ ε * M₁) := by positivity
  have hh := hsep a x K J _ hJ.le hT (fun _ z => z.property.2)
    (fun i r => hK' (hrow i r)) htest
  have hquad (i : ι) (r : R i) :
      (∑ k₁, ∑ k₂, a i r k₁ * star (a i r k₂) * K i r (SeparationSpec.join (x i k₁) (x i k₂))) =
        (A i : ℂ) * ∑ k₁, ∑ k₂,
          (b i r k₁ * W (x i k₁)) * star (b i r k₂ * W (x i k₂)) *
            K i r (SeparationSpec.join (x i k₁) (x i k₂)) := by
    simp only [Finset.mul_sum, a, star_mul, Complex.star_def, Complex.conj_ofReal]
    apply Finset.sum_congr rfl
    intro k₁ _
    apply Finset.sum_congr rfl
    intro k₂ _
    have he : ((Real.sqrt (A i) : ℝ) : ℂ) ^ 2 = (A i : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (hA i)]
    linear_combination (b i r k₁ * W (x i k₁) * (starRingEnd ℂ) (W (x i k₂)) *
      (starRingEnd ℂ) (b i r k₂) * K i r (SeparationSpec.join (x i k₁) (x i k₂))) * he
  simp_rw [hquad, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hA _),
    ← Finset.mul_sum] at hh
  rw [Fintype.sum_sigma] at hh
  refine le_trans ?_ (le_trans hh (le_of_eq ?_))
  · apply le_of_eq
    simp only [finsum_eq_sum_of_fintype]
    apply Finset.sum_congr rfl
    intro Ct _
    apply Finset.sum_congr rfl
    intro d _
    let : Fintype (supportedColumns S I L Ct.val) := inferInstanceAs (Fintype (X ⟨Ct,d⟩))
    simp only [finsum_eq_sum_of_fintype]
    congr 1
    exact (Finset.sum_coe_sort _ _).symm
  · dsimp [Z]
    ring

private theorem represents_unique {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {I : NonzeroIdeal} {v u : FixedSpec.PrimaryResidues M hm}
    (hv : FixedSpec.Represents I v) (hu : FixedSpec.Represents I u) : v = u := by
  apply Subtype.ext
  apply Units.ext
  exact hv.symm.trans hu

private theorem fixedValue_eq {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (ξ : FixedSpec.Character M hm) {I : NonzeroIdeal} {v : FixedSpec.PrimaryResidues M hm}
    (hv : FixedSpec.Represents I v) :
    RowsSpec.fixedValue ξ I = ξ (Additive.ofMul v) := by
  unfold RowsSpec.fixedValue
  rw [represents_unique (Classical.epsilon_spec ⟨v, hv⟩) hv]

private theorem represents_mul {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {I J K : NonzeroIdeal} (hK : K.val = I.val * J.val)
    {v u : FixedSpec.PrimaryResidues M hm}
    (hv : FixedSpec.Represents I v) (hu : FixedSpec.Represents J u) :
    FixedSpec.Represents K (v * u) := by
  unfold FixedSpec.Represents at *
  rw [Eis.normalized_generator_mul I J K hK, map_mul, hv, hu]
  rfl

private theorem quotient_unit_iff (I : NonzeroIdeal) (a : Integer) :
    IsUnit (Ideal.Quotient.mk I.val a) ↔ I.val ⊔ principal a = ⊤ := by
  refine ⟨?_, quotient_unit I a⟩
  intro hu
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
  rw [← map_mul, ← map_one (Ideal.Quotient.mk I.val)] at hv
  have h1 : 1 - a * b ∈ I.val :=
    Ideal.Quotient.eq.mp hv.symm
  have h2 : a * b ∈ principal a := (principal_mem _ _).mpr ⟨b, rfl⟩
  apply (Ideal.eq_top_iff_one _).mpr
  exact Submodule.mem_sup.mpr ⟨_, h1, _, h2, sub_add_cancel _ _⟩

private theorem sextic_sq_indicator {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {I : NonzeroIdeal} (hI : CoeffSpec.Good moduli S I) (z : Integer) :
    sexticSymbol I z * star (sexticSymbol I z) =
      if I.val ⊔ principal z = ⊤ then 1 else 0 := by
  classical
  simp only [← quotient_unit_iff]
  split
  · rename_i hu
    have h := Complex.norm_eq_one_of_pow_eq_one (sextic_pow_six hI z hu) (by decide)
    change sexticSymbol I z * (starRingEnd ℂ) (sexticSymbol I z) = 1
    rw [Complex.mul_conj', h]
    norm_num
  · rename_i hu
    have hd (P : NonzeroIdeal) (hP : P.val.IsPrime) (hle : I.val ≤ P.val) :
        (6 : Integer) ∉ P.val := good_prime_six (good_of_le hI hle) hP
    simp [sexticSymbol, (Symbols.symbol_nonunit 6 I 1 z (Or.inr (Or.inr rfl)) hd).2 hu]

private theorem fixedValue_mul {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hvalid : ValidExclusions moduli S) (hM : FixedSpec.AdmissibleModulus moduli S M)
    (ξ : FixedSpec.Character M hm) {I J K : NonzeroIdeal}
    (hI : IsGood S I.val) (hJ : IsGood S J.val) (hK : K.val = I.val * J.val) :
    RowsSpec.fixedValue ξ K = RowsSpec.fixedValue ξ I * RowsSpec.fixedValue ξ J := by
  have hex := (ZFixed.representatives moduli S M hm hvalid hM).2.1
  obtain ⟨v, hv⟩ := hex I hI
  obtain ⟨u, hu⟩ := hex J hJ
  rw [fixedValue_eq ξ (represents_mul hK hv hu), fixedValue_eq ξ hv, fixedValue_eq ξ hu]
  exact ξ.map_add_eq_mul (Additive.ofMul v) (Additive.ofMul u)

private def energyTerm {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (ξ : FixedSpec.Character M hm) (W : ℝ → ℂ) (L : ℝ)
    (n f : NonzeroIdeal) (k : Integer) : ℂ :=
  CoeffSpec.aValue n * RowsSpec.fixedValue ξ n *
    sexticSymbol n (k * normalizedGenerator f ^ 4) * W ((idealNorm n : ℝ) / L)

private theorem energyTerm_factor {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hvalid : ValidExclusions moduli S) (hM : FixedSpec.AdmissibleModulus moduli S M)
    (ξ : FixedSpec.Character M hm) (W : ℝ → ℂ) (L : ℝ)
    (C b f : NonzeroIdeal) (k : Integer)
    (hC : RowsSpec.GoodSquarefree S C) (hb : RowsSpec.GoodSquarefree S b)
    (hCb : CoeffSpec.Coprime C b) :
    energyTerm ξ W L (idealMul (C,b)) f k =
      (CoeffSpec.aValue C * RowsSpec.fixedValue ξ C *
        sexticSymbol C k * sexticSymbol C (normalizedGenerator f) ^ 4) *
      CoeffSpec.aValue b * pairedColumn ξ W L C b f * sexticSymbol b k := by
  have hχ (I : NonzeroIdeal) (hI : CoeffSpec.Good moduli S I) :
      sexticSymbol I (k * normalizedGenerator f ^ 4) =
        sexticSymbol I k * sexticSymbol I (normalizedGenerator f) ^ 4 := by
    simp only [sexticSymbol, pow_succ, pow_zero, sextic_power_mul I hI]
    simp [sextic_one I hI]
  unfold energyTerm pairedColumn
  rw [ZCoeff.a_mul moduli S C b _ ⟨hvalid, hC.1⟩ ⟨hvalid, hb.1⟩ hC.2 hb.2 hCb rfl,
    fixedValue_mul hvalid hM ξ hC.1 hb.1 rfl, idealNorm_mul, Nat.cast_mul]
  rw [show sexticSymbol (idealMul (C,b)) (k * normalizedGenerator f ^ 4) =
      sexticSymbol C (k * normalizedGenerator f ^ 4) *
        sexticSymbol b (k * normalizedGenerator f ^ 4) from
    Symbols.symbol_mul_denominator 6 1 C b _ _ rfl]
  rw [hχ C ⟨hvalid,hC.1⟩, hχ b ⟨hvalid,hb.1⟩]
  ring

private theorem energyTerm_pair {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hvalid : ValidExclusions moduli S) (hM : FixedSpec.AdmissibleModulus moduli S M)
    (ξ : FixedSpec.Character M hm) (W : ℝ → ℂ) (L : ℝ)
    (C b c f : NonzeroIdeal) (k : Integer)
    (hC : RowsSpec.GoodSquarefree S C) (hb : RowsSpec.GoodSquarefree S b)
    (hc : RowsSpec.GoodSquarefree S c) (hCb : CoeffSpec.Coprime C b) (hCc : CoeffSpec.Coprime C c) :
    energyTerm ξ W L (idealMul (C,b)) f k * star (energyTerm ξ W L (idealMul (C,c)) f k) =
      if CoeffSpec.Coprime C f ∧ principal k ⊔ C.val = ⊤ then
        pairedColumn ξ W L C b f * star (pairedColumn ξ W L C c f) *
        (CoeffSpec.aValue b * star (CoeffSpec.aValue c) *
          PairSpec.pairing b c (PairSpec.exponent true) k)
      else 0 := by
  have := (ZFixed.representatives moduli S M hm hvalid hM).1
  rw [energyTerm_factor hvalid hM ξ W L C b f k hC hb hCb,
    energyTerm_factor hvalid hM ξ W L C c f k hC hc hCc]
  let a := CoeffSpec.aValue C * RowsSpec.fixedValue ξ C
  let m := a * sexticSymbol C k * sexticSymbol C (normalizedGenerator f) ^ 4
  have ha : ‖a‖ = 1 := by
    simp [a, ZCoeff.a_norm moduli S C ⟨hvalid, hC.1⟩ hC.2,
      RowsSpec.fixedValue, AddChar.norm_apply]
  have ha' : a * star a = 1 := by
    change a * (starRingEnd ℂ) a = 1
    rw [Complex.mul_conj', ha]
    norm_num
  have hmf : m * star m =
      (if principal k ⊔ C.val = ⊤ then 1 else 0 : ℂ) *
        (if CoeffSpec.Coprime C f then 1 else 0 : ℂ) ^ 4 := by
    calc
      _ = a * star a * (sexticSymbol C k * star (sexticSymbol C k)) *
          (sexticSymbol C (normalizedGenerator f) * star (sexticSymbol C (normalizedGenerator f))) ^ 4 := by
        simp only [m, star_mul, star_pow, mul_pow]
        ring
      _ = _ := by
        rw [ha', one_mul, sextic_sq_indicator ⟨hvalid,hC.1⟩ k,
          sextic_sq_indicator ⟨hvalid,hC.1⟩ (normalizedGenerator f),
          (Eis.normalized_generator_spec f).1.1]
        rw [sup_comm C.val (principal k)]
  rw [show
    m * CoeffSpec.aValue b * pairedColumn ξ W L C b f * sexticSymbol b k *
      star (m * CoeffSpec.aValue c * pairedColumn ξ W L C c f * sexticSymbol c k) =
    (m * star m) * (pairedColumn ξ W L C b f * star (pairedColumn ξ W L C c f) *
      (CoeffSpec.aValue b * star (CoeffSpec.aValue c) * PairSpec.pairing b c (PairSpec.exponent true) k)) by
    simp only [PairSpec.pairing, PairSpec.exponent, ite_true, sexticSymbol, star_mul]
    ring, hmf]
  by_cases hf : CoeffSpec.Coprime C f <;> by_cases hk : principal k ⊔ C.val = ⊤ <;>
    simp [hf, hk]

private theorem forwardBlockPoisson
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hvalid : ValidExclusions moduli S) (hM : FixedSpec.AdmissibleModulus moduli S M)
    (ξ : FixedSpec.Character M hm) (W : ℝ → ℂ) (H L : ℝ) (hH : 0 < H)
    (C b c f : NonzeroIdeal) (hC : RowsSpec.GoodSquarefree S C)
    (hb : RowsSpec.GoodSquarefree S b) (hc : RowsSpec.GoodSquarefree S c)
    (hCb : CoeffSpec.Coprime C b) (hCc : CoeffSpec.Coprime C c)
    (hbc : CoeffSpec.Coprime b c) (hf : CoeffSpec.Coprime C f)
    (v u : FixedSpec.PrimaryResidues M hm) (hv : FixedSpec.Represents b v)
    (hu : FixedSpec.Represents c u)
    (Φ : ℝ → ℂ) (g : SchwartzMap ℂ ℂ) (hg : ∀ z, g z = Φ (normSquared z)) :
    let B : ℝ := (idealNorm b : ℝ) * idealNorm c
    (∑' k : Integer, energyTerm ξ W L (idealMul (C,b)) f k *
      star (energyTerm ξ W L (idealMul (C,c)) f k) * Φ (PairSpec.integralNorm k / H)) =
      pairedColumn ξ W L C b f * star (pairedColumn ξ W L C c f) *
      ((H / Real.sqrt B : ℝ) : ℂ) *
      (idealMobius b : ℂ) * star (idealMobius c : ℂ) * PairSpec.phaseAt S (v / u) *
      (∑ᶠ d : NonzeroIdeal, if C.val ≤ d.val then
        ((idealMobius d : ℂ) / (idealNorm d : ℂ)) *
          PairSpec.pairing b c 1 (normalizedGenerator d) *
          (∑' h : Integer, PairSpec.pairing b c (-1) h *
            RadialSpec.profile (fourier g) (H * PairSpec.integralNorm h / (B * idealNorm d)))
        else 0) := by
  dsimp only
  let w := pairedColumn ξ W L C b f * star (pairedColumn ξ W L C c f)
  have hpoint (k : Integer) :
      energyTerm ξ W L (idealMul (C,b)) f k *
        star (energyTerm ξ W L (idealMul (C,c)) f k) * Φ (PairSpec.integralNorm k / H) =
      (w * (CoeffSpec.aValue b * star (CoeffSpec.aValue c))) *
        (if principal k ⊔ C.val = ⊤ then
          PairSpec.pairing b c (PairSpec.exponent true) k * Φ (PairSpec.integralNorm k / H)
        else 0) := by
    rw [energyTerm_pair hvalid hM ξ W L C b c f k hC hb hc hCb hCc]
    by_cases hk : principal k ⊔ C.val = ⊤
    · rw [ite_eq_left ⟨hf, hk⟩, ite_eq_left hk]
      dsimp [w]
      ring
    · rw [ite_eq_right (fun hh => hk hh.2), ite_eq_right hk, mul_zero, zero_mul]
  simp_rw [hpoint]
  rw [tsum_mul_left, mul_assoc w]
  have hp := Pair.interchange moduli S b c C ⟨hvalid,hb.1⟩ ⟨hvalid,hc.1⟩ ⟨hvalid,hC.1⟩
    hb.2 hc.2 hbc ((sup_comm b.val C.val).trans hCb) ((sup_comm c.val C.val).trans hCc)
    M hm hM v u hv hu true H hH Φ g hg
  simpa [PairSpec.exponent, PairSpec.coefficient, mul_assoc, w] using congrArg (w * ·) hp

private theorem valuation_mul (I J : NonzeroIdeal) (P : Ideal Integer) :
    idealValuation P (idealMul (I,J)) = idealValuation P I + idealValuation P J := by
  change Eis.idealValuation P (idealMul (I,J)) = Eis.idealValuation P I + Eis.idealValuation P J
  rw [valuation_eq_count, show (idealMul (I,J)).val = I.val * J.val from rfl,
    UniqueFactorizationMonoid.normalizedFactors_mul I.property J.property, Multiset.count_add,
    valuation_eq_count P I, valuation_eq_count P J]

private theorem goodSquarefree_factors {S : Set (Ideal Integer)} {I J : NonzeroIdeal}
    (h : RowsSpec.GoodSquarefree S (idealMul (I,J))) :
    RowsSpec.GoodSquarefree S I ∧ RowsSpec.GoodSquarefree S J ∧ CoeffSpec.Coprime I J := by
  have hI : (idealMul (I,J)).val ≤ I.val := Ideal.mul_le_left
  have hJ : (idealMul (I,J)).val ≤ J.val := Ideal.mul_le_right
  have hv (P : Ideal Integer) := h.2 P
  simp only [valuation_mul] at hv
  refine ⟨⟨fun P hP hh => h.1 P hP (hI.trans hh), fun P => by have := hv P; omega⟩,
    ⟨fun P hP hh => h.1 P hP (hJ.trans hh), fun P => by have := hv P; omega⟩, ?_⟩
  by_contra hne
  obtain ⟨P, hp, hP⟩ := Ideal.exists_le_maximal _ hne
  have hP0 : P ≠ ⊥ := fun he => I.property (le_bot_iff.mp (le_sup_left.trans (he ▸ hP)))
  let p : NonzeroIdeal := ⟨P, hP0⟩
  have hi := (val_pos_iff p I hp.isPrime).2 (le_sup_left.trans hP)
  have hj := (val_pos_iff p J hp.isPrime).2 (le_sup_right.trans hP)
  have := hv P
  change 0 < idealValuation P I at hi
  change 0 < idealValuation P J at hj
  omega

private theorem factorIdeal {I C : NonzeroIdeal} (h : I.val ≤ C.val) :
    ∃! b : NonzeroIdeal, idealMul (C,b) = I := by
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr h
  have hJ0 : J ≠ ⊥ := fun he => I.property (by simp [hJ, he])
  refine ⟨⟨J,hJ0⟩, Subtype.ext hJ.symm, fun b hb => Subtype.ext ?_⟩
  apply mul_left_cancel₀ C.property
  exact (congrArg Subtype.val hb).trans hJ

private theorem gcd_factorization {S : Set (Ideal Integer)} {I J : NonzeroIdeal}
    (hI : RowsSpec.GoodSquarefree S I) (hJ : RowsSpec.GoodSquarefree S J) :
    ∃ C b c : NonzeroIdeal,
      C.val = I.val ⊔ J.val ∧ idealMul (C,b) = I ∧ idealMul (C,c) = J ∧
      RowsSpec.GoodSquarefree S C ∧ RowsSpec.GoodSquarefree S b ∧ RowsSpec.GoodSquarefree S c ∧
      CoeffSpec.Coprime C b ∧ CoeffSpec.Coprime C c ∧ CoeffSpec.Coprime b c := by
  let C : NonzeroIdeal := ⟨I.val ⊔ J.val, fun e => I.property (le_bot_iff.mp (le_sup_left.trans_eq e))⟩
  obtain ⟨b, hb, _⟩ := factorIdeal (I := I) (C := C) le_sup_left
  obtain ⟨c, hc, _⟩ := factorIdeal (I := J) (C := C) le_sup_right
  obtain ⟨hC, hbG, hCb⟩ := goodSquarefree_factors (hb ▸ hI : RowsSpec.GoodSquarefree S (idealMul (C,b)))
  obtain ⟨_, hcG, hCc⟩ := goodSquarefree_factors (hc ▸ hJ : RowsSpec.GoodSquarefree S (idealMul (C,c)))
  refine ⟨C,b,c,rfl,hb,hc,hC,hbG,hcG,hCb,hCc,?_⟩
  apply mul_left_cancel₀ C.property
  rw [Ideal.mul_sup, Ideal.mul_top]
  exact congrArg₂ (· ⊔ ·) (congrArg Subtype.val hb) (congrArg Subtype.val hc)

private theorem kernel_support_bound {Φ : ℝ → ℝ} {g : SchwartzMap ℂ ℂ} {CΦ : ℝ}
    (hΦ : BandlimitedMajorant Φ g CΦ)
    {I : CompactRatios} {H L : ℝ} (hH : 0 < H) (hL : 0 < L)
    (C d : NonzeroIdeal) (h : Integer) {z₁ z₂ : ℝ}
    (hz₁ : z₁ ∈ Icc I.lower I.upper) (hz₂ : z₂ ∈ Icc I.lower I.upper)
    (hne : RadialSpec.profile (fourier g)
      (H * PairSpec.integralNorm h * (idealNorm C : ℝ) ^ 2 /
        (L ^ 2 * idealNorm d * z₁ * z₂)) ≠ 0) :
    PairSpec.integralNorm h ≤ CΦ * I.upper ^ 2 * L ^ 2 * idealNorm d /
      (H * (idealNorm C : ℝ) ^ 2) := by
  have hC0 := zero_lt_one.trans_le (idealNorm_ge_one C)
  have hd0 := zero_lt_one.trans_le (idealNorm_ge_one d)
  have hz₁0 := I.lower_pos.trans_le hz₁.1
  have hz₂0 := I.lower_pos.trans_le hz₂.1
  have hv0 := I.lower_pos.trans_le I.lower_le_upper
  have hN := integralNorm_nonneg h
  have hT : 0 ≤ H * PairSpec.integralNorm h * (idealNorm C : ℝ) ^ 2 /
      (L ^ 2 * idealNorm d * z₁ * z₂) := by positivity
  have hband := (hΦ.2.2.2.2.2 ⟨hT, subset_closure hne⟩).2
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = H * PairSpec.integralNorm h * (idealNorm C : ℝ) ^ 2 := by ring
    _ ≤ CΦ * (L ^ 2 * idealNorm d * z₁ * z₂) :=
      (div_le_iff₀ (by positivity)).mp hband
    _ ≤ CΦ * (L ^ 2 * idealNorm d * I.upper * I.upper) := by
      have := hΦ.1
      gcongr
      · exact hz₁.2
      · exact hz₂.2
    _ = _ := by ring

private theorem inclusionDivisors_card (I : NonzeroIdeal) :
    Nat.card (inclusionDivisors I) ≤ idealDivisorCount I := by
  classical
  let K (d : inclusionDivisors I) := Classical.choose (factorIdeal d.property).exists
  let f (d : inclusionDivisors I) :
      {ij : NonzeroIdeal × NonzeroIdeal // idealMul ij = I} :=
    ⟨(d.val, K d), Classical.choose_spec (factorIdeal d.property).exists⟩
  have hfinite : Finite {ij : NonzeroIdeal × NonzeroIdeal // idealMul ij = I} :=
    Finite.of_equiv _ (exponentsEquiv I).symm
  exact (Nat.card_le_card_of_injective f (fun a b h =>
    Subtype.ext (congrArg (fun q => q.val.1) h))).trans_eq (factor_pairs_card I)

private theorem divisor_coefficient_bound (I : NonzeroIdeal) :
    ‖∑ᶠ d : inclusionDivisors I, (idealMobius d.val : ℂ) / (idealNorm d.val : ℂ)‖ ≤
      (idealDivisorCount I : ℝ) := by
  classical
  let : Fintype (inclusionDivisors I) := (inclusionDivisors_finite I).fintype
  rw [finsum_eq_sum_of_fintype]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _d : inclusionDivisors I, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro d _
      rw [norm_div, div_le_one (by exact_mod_cast ZCount.ideal_norm_pos d.val)]
      exact (norm_idealMobius_le _).trans (by simpa using idealNorm_ge_one d.val)
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card]
      exact_mod_cast inclusionDivisors_card I

private theorem idealCount_linear :
    ∃ A : ℝ, 0 < A ∧ ∀ X : ℝ, 1 ≤ X → (Nat.card (idealsUpTo X) : ℝ) ≤ A * X := by
  obtain ⟨C, hC, hbound⟩ := ZCount.ideal_count
  let K := Real.pi / (3 * Real.sqrt 3)
  refine ⟨K + 2 * C, by dsimp [K]; positivity, fun X hX => ?_⟩
  have hb := (abs_le.mp (hbound X hX)).2
  have hs : Real.sqrt X ≤ X := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  have hC' := mul_le_mul_of_nonneg_left (show 1 + Real.sqrt X ≤ 2 * X by linarith) hC.le
  change (Nat.card (idealsUpTo X) : ℝ) - K * X ≤ C * (1 + Real.sqrt X) at hb
  linarith

/-- The finite zero-frequency sum after the two columns have collapsed to the
common ideal. Extra restrictions on the original outer row may be retained. -/
private theorem diagonal_bound (I : CompactRatios) {C₀ ε : ℝ}
    (hC₀ : 1 ≤ C₀) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (D H L F B : ℝ), 2 ≤ D → 0 ≤ H → 1 ≤ L → 1 ≤ F →
        L ≤ D ^ C₀ → 0 ≤ B →
      ∀ (fs Cs : Finset NonzeroIdeal) (keep : NonzeroIdeal → NonzeroIdeal → Prop)
        [DecidableRel keep] (W : ℝ → ℂ) (G : ℂ),
        (∀ f ∈ fs, (idealNorm f : ℝ) ≤ 2 * F) →
        (∀ C ∈ Cs, (idealNorm C : ℝ) ≤ I.upper * L) →
        (∀ x, ‖W x‖ ≤ B) →
        ‖((H / (L * F) : ℝ) : ℂ) * G *
          (∑ f ∈ fs, ∑ C ∈ Cs,
            if keep f C then
              (‖W ((idealNorm C : ℝ) / L)‖ ^ 2 : ℝ) *
                (∑ᶠ d : inclusionDivisors C, (idealMobius d.val : ℂ) / (idealNorm d.val : ℂ))
            else 0)‖ ≤ K * ‖G‖ * D ^ ε * H * B ^ 2 := by
  classical
  let δ := ε / C₀
  have hδ : 0 < δ := div_pos hε (zero_lt_one.trans_le hC₀)
  obtain ⟨A, hA, hcount⟩ := idealCount_linear
  obtain ⟨R, hR, hdiv⟩ := ZCount.divisor_power_bound 1 δ zero_le_one hδ
  let v := max 1 I.upper
  have hv : 1 ≤ v := le_max_left _ _
  have hvpos : 0 < v := zero_lt_one.trans_le hv
  refine ⟨2 * A ^ 2 * v * R * v ^ δ, by positivity, ?_⟩
  intro D H L F B hD hH hL hF hLD hB fs Cs keep hkeep W G hfs hCs hW
  have hreal (s : Finset NonzeroIdeal) (X : ℝ) (hX : 1 ≤ X)
      (hs : ∀ x ∈ s, (idealNorm x : ℝ) ≤ X) : (s.card : ℝ) ≤ A * X := by
    let e : s → idealsUpTo X := fun x => ⟨x.val, hs x.val x.property⟩
    letI : Finite (idealsUpTo X) := ZCount.ideals_up_to_finite X
    have he := Nat.card_le_card_of_injective e fun a b h =>
      Subtype.ext (congrArg (fun x : idealsUpTo X => x.val) h)
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at he
    exact (show (s.card : ℝ) ≤ Nat.card (idealsUpTo X) by exact_mod_cast he).trans (hcount X hX)
  have hFcount := hreal fs (2 * F) (by linarith) hfs
  have hLcount := hreal Cs (v * L) (by simpa using one_le_mul_of_one_le_of_one_le hv hL)
    (fun C hC => (hCs C hC).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)))
  let N := R * v ^ δ * D ^ ε
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hDb (C : NonzeroIdeal) (hC : C ∈ Cs) : (idealDivisorCount C : ℝ) ≤ N := by
    calc
      _ ≤ R * (idealNorm C : ℝ) ^ δ := by simpa using hdiv C
      _ ≤ R * (v * D ^ C₀) ^ δ := by
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
          ((hCs C hC).trans (mul_le_mul (le_max_right _ _) hLD (by linarith) hvpos.le)) hδ.le) hR.le
      _ = N := by
        rw [Real.mul_rpow hvpos.le (Real.rpow_nonneg (by linarith) _), ← Real.rpow_mul (by linarith)]
        have he : C₀ * δ = ε := by dsimp [δ]; field_simp
        rw [he, ← mul_assoc]
  have hterm (f C : NonzeroIdeal) (hC : C ∈ Cs) :
      ‖if keep f C then
          ((‖W ((idealNorm C : ℝ) / L)‖ ^ 2 : ℝ) : ℂ) *
            (∑ᶠ d : inclusionDivisors C, (idealMobius d.val : ℂ) / (idealNorm d.val : ℂ))
        else 0‖ ≤ B ^ 2 * N := by
    split
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hW _) 2)
        ((divisor_coefficient_bound C).trans (hDb C hC)) (norm_nonneg _) (sq_nonneg _)
    · rw [norm_zero]
      positivity
  have hHLF : 0 ≤ H / (L * F) := div_nonneg hH (by positivity)
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hHLF]
  calc
    _ ≤ H / (L * F) * ‖G‖ * ((fs.card : ℝ) * (Cs.card : ℝ) * (B ^ 2 * N)) := by
      gcongr
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ f ∈ fs, ∑ C ∈ Cs, B ^ 2 * N :=
          Finset.sum_le_sum fun f _ => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun C hC => hterm f C hC)
        _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ H / (L * F) * ‖G‖ * ((A * (2 * F)) * (A * (v * L)) * (B ^ 2 * N)) := by
      gcongr
    _ = _ := by
      dsimp [N]
      have hL0 : L ≠ 0 := by linarith
      have hF0 : F ≠ 0 := by linarith
      field_simp
      <;> ring

private theorem fourier_at_zero
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {b c : NonzeroIdeal} (hb : CoeffSpec.Good moduli S b)
    (hc : CoeffSpec.Good moduli S c) (G : ℝ → ℂ) (s : ℝ) :
    PairSpec.pairing b c (-1) 0 * G (s * PairSpec.integralNorm 0) =
      if b.val = ⊤ ∧ c.val = ⊤ then G 0 else 0 := by
  have hz := Pair.zero_frequency moduli S b c hb hc false
  simp only [PairSpec.exponent, Bool.false_eq_true, ite_false] at hz
  rw [hz]
  simp only [PairSpec.integralNorm, map_zero, normSquared, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
  split <;> simp

/-- Converting the two norm quotients into normalized column variables leaves a
factor of (q_C/L) outside the kernel. -/
private theorem nonzeroFrequencies_finite (Y : ℝ) : (nonzeroFrequencies Y).Finite :=
  (elementsInDisk_finite (Real.sqrt Y)).subset fun _ hh => Real.le_sqrt_of_sq_le hh.2

private theorem splitFourierFrequencies {Φ : ℝ → ℝ} {g : SchwartzMap ℂ ℂ} {CΦ : ℝ}
    (hΦ : BandlimitedMajorant Φ g CΦ) {I : CompactRatios} {H L : ℝ} (hH : 0 < H) (hL : 0 < L)
    (C d : NonzeroIdeal) {z₁ z₂ : ℝ} (hz₁ : z₁ ∈ Icc I.lower I.upper)
    (hz₂ : z₂ ∈ Icc I.lower I.upper) (P : Integer → ℂ) :
    let Y := CΦ * I.upper ^ 2 * L ^ 2 * idealNorm d / (H * (idealNorm C : ℝ) ^ 2)
    let a (h : Integer) := P h * RadialSpec.profile (fourier g) (rowParameter H L C d h / (z₁ * z₂))
    (∑' h, a h) = P 0 * RadialSpec.profile (fourier g) 0 +
      ∑ᶠ h : nonzeroFrequencies Y, a h.val := by
  classical
  dsimp only
  let Y := CΦ * I.upper ^ 2 * L ^ 2 * idealNorm d / (H * (idealNorm C : ℝ) ^ 2)
  let a (h : Integer) := P h * RadialSpec.profile (fourier g) (rowParameter H L C d h / (z₁ * z₂))
  have hs := nonzeroFrequencies_finite Y
  let : Fintype (nonzeroFrequencies Y) := hs.fintype
  have h0 : 0 ∉ hs.toFinset := fun hz => (hs.mem_toFinset.mp hz).1 rfl
  have hzero (h : Integer) (hh : h ∉ insert 0 hs.toFinset) : a h = 0 := by
    have hh0 : h ≠ 0 := fun he => hh (he ▸ Finset.mem_insert_self _ _)
    have hbound : ¬ PairSpec.integralNorm h ≤ Y :=
      fun hle => hh (Finset.mem_insert_of_mem (hs.mem_toFinset.mpr ⟨hh0, hle⟩))
    have he : RadialSpec.profile (fourier g) (rowParameter H L C d h / (z₁ * z₂)) = 0 := by
      by_contra hne
      apply hbound
      apply kernel_support_bound hΦ hH hL C d h hz₁ hz₂
      convert hne using 2
      unfold rowParameter
      ring
    simp [a, he]
  change (∑' h, a h) = _ + ∑ᶠ h : nonzeroFrequencies Y, a h.val
  rw [tsum_eq_sum hzero, Finset.sum_insert h0, finsum_eq_sum_of_fintype,
    Finset.sum_subtype (F := hs.fintype) hs.toFinset (fun _ => hs.mem_toFinset)]
  have hz : PairSpec.integralNorm 0 = 0 := by simp [PairSpec.integralNorm, normSquared]
  simp [a, rowParameter, hz]

private theorem goodSquarefree_mul {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {I J : NonzeroIdeal} (hvalid : ValidExclusions moduli S) (hI : RowsSpec.GoodSquarefree S I) (hJ : RowsSpec.GoodSquarefree S J)
    (hIJ : CoeffSpec.Coprime I J) : RowsSpec.GoodSquarefree S (idealMul (I,J)) := by
  constructor
  · intro P hp hle
    rcases (hvalid.2.2.1 P hp).2.mul_le.mp hle with hi | hj
    · exact hI.1 P hp hi
    · exact hJ.1 P hp hj
  · intro P
    rw [valuation_mul]
    by_cases hP : P.IsPrime
    · by_cases hP0 : P = ⊥
      · subst P
        simp [idealValuation]
      · let p : NonzeroIdeal := ⟨P,hP0⟩
        by_cases hPI : I.val ≤ P
        · have hj : ¬ J.val ≤ P := fun hj => hP.ne_top (top_le_iff.mp (hIJ ▸ sup_le hPI hj))
          have hz : idealValuation P J = 0 := by
            apply Nat.eq_zero_of_not_pos
            exact fun hp => hj ((val_pos_iff p J hP).mp hp)
          simp [hz, hI.2 P]
        · have hz : idealValuation P I = 0 := by
            apply Nat.eq_zero_of_not_pos
            exact fun hp => hPI ((val_pos_iff p I hP).mp hp)
          simp [hz, hJ.2 P]
    · simp [idealValuation, hP]

private def pairedIndices_equiv {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hvalid : ValidExclusions moduli S) (T : ℝ) :
    pairedIndices S T ≃
      (RowsSpec.columnIndices S T (fun _ => True) × RowsSpec.columnIndices S T (fun _ => True)) := by
  classical
  let e (p : pairedIndices S T) : RowsSpec.columnIndices S T (fun _ => True) ×
      RowsSpec.columnIndices S T (fun _ => True) :=
    ⟨⟨idealMul (p.val.1,p.val.2.1),
        goodSquarefree_mul hvalid p.property.1 p.property.2.1 p.property.2.2.2.1,
        p.property.2.2.2.2.2.2.1, trivial⟩,
      ⟨idealMul (p.val.1,p.val.2.2),
        goodSquarefree_mul hvalid p.property.1 p.property.2.2.1 p.property.2.2.2.2.1,
        p.property.2.2.2.2.2.2.2, trivial⟩⟩
  have hgcd (p : pairedIndices S T) : (e p).1.val.val ⊔ (e p).2.val.val = p.val.1.val := by
    have hc : p.val.2.1.val ⊔ p.val.2.2.val = ⊤ := p.property.2.2.2.2.2.1
    change p.val.1.val * p.val.2.1.val ⊔ p.val.1.val * p.val.2.2.val = _
    rw [← Ideal.mul_sup, hc, Ideal.mul_top]
  refine Equiv.ofBijective e ⟨?_, ?_⟩
  · intro a b he
    have hC : a.val.1 = b.val.1 := Subtype.ext ((hgcd a).symm.trans (he ▸ hgcd b))
    have h₁ : a.val.2.1 = b.val.2.1 := by
      apply Subtype.ext
      have hh := congrArg (fun ab => ab.1.val.val) he
      change a.val.1.val * a.val.2.1.val = b.val.1.val * b.val.2.1.val at hh
      rw [hC] at hh
      exact mul_left_cancel₀ b.val.1.property hh
    have h₂ : a.val.2.2 = b.val.2.2 := by
      apply Subtype.ext
      have hh := congrArg (fun ab => ab.2.val.val) he
      change a.val.1.val * a.val.2.2.val = b.val.1.val * b.val.2.2.val at hh
      rw [hC] at hh
      exact mul_left_cancel₀ b.val.1.property hh
    exact Subtype.ext (Prod.ext hC (Prod.ext h₁ h₂))
  · intro ⟨n₁,n₂⟩
    obtain ⟨C,b,c,_,hb,hc,hC,hb',hc',hCb,hCc,hbc⟩ :=
      gcd_factorization n₁.property.1 n₂.property.1
    have hbT : (idealNorm (idealMul (C,b)) : ℝ) ≤ T := by
      rw [hb]
      exact n₁.property.2.1
    have hcT : (idealNorm (idealMul (C,c)) : ℝ) ≤ T := by
      rw [hc]
      exact n₂.property.2.1
    exact ⟨⟨(C,b,c), hC,hb',hc',hCb,hCc,hbc,hbT,hcT⟩,
      Prod.ext (Subtype.ext hb) (Subtype.ext hc)⟩

private theorem energyTerm_norm {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hvalid : ValidExclusions moduli S) (hM : FixedSpec.AdmissibleModulus moduli S M)
    (ξ : FixedSpec.Character M hm) (W : ℝ → ℂ) (L : ℝ) {n : NonzeroIdeal}
    (hn : RowsSpec.GoodSquarefree S n) (f : NonzeroIdeal) (k : Integer) :
    ‖energyTerm ξ W L n f k‖ ≤ ‖W ((idealNorm n : ℝ) / L)‖ := by
  have := (ZFixed.representatives moduli S M hm hvalid hM).1
  simp only [energyTerm, norm_mul, RowsSpec.fixedValue, AddChar.norm_apply, mul_one,
    ZCoeff.a_norm moduli S n ⟨hvalid, hn.1⟩ hn.2, one_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_sextic_le ⟨hvalid, hn.1⟩ _)

private theorem majorizedRow_expand {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hvalid : ValidExclusions moduli S) (hM : FixedSpec.AdmissibleModulus moduli S M)
    (ξ : FixedSpec.Character M hm) (W : ℝ → ℂ) (v H L : ℝ)
    {Φ : ℝ → ℝ} {g : SchwartzMap ℂ ℂ} {CΦ : ℝ}
    (hΦ : BandlimitedMajorant Φ g CΦ) (hH : 0 < H) (f : NonzeroIdeal) :
    (∑' k : Integer, (Φ (PairSpec.integralNorm k / H) : ℂ) *
      (‖RowsSpec.rowSum S ξ W v L (fun _ => True) f k‖ ^ 2 : ℝ)) =
      ∑ᶠ p : pairedIndices S (v * L), ∑' k : Integer,
        energyTerm ξ W L (idealMul (p.val.1,p.val.2.1)) f k *
          star (energyTerm ξ W L (idealMul (p.val.1,p.val.2.2)) f k) *
          (Φ (PairSpec.integralNorm k / H) : ℂ) := by
  classical
  let X := RowsSpec.columnIndices S (v * L) (fun _ => True)
  let : Fintype X := (columnIndices_finite S _ _).fintype
  let p := pairedIndices_equiv hvalid (v * L)
  let : Fintype (pairedIndices S (v * L)) := Fintype.ofEquiv (X × X) p.symm
  let u (x : X) (k : Integer) := energyTerm ξ W L x.val f k
  let w (k : Integer) : ℂ := Φ (PairSpec.integralNorm k / H)
  let b (x : X × X) (k : Integer) := u x.1 k * star (u x.2 k) * w k
  have hsw : Summable w := Complex.ofRealCLM.summable (majorant_summable hΦ hH)
  have hs (x : X × X) : Summable (b x) := by
    apply hsw.norm.mul_right (‖W ((idealNorm x.1.val : ℝ) / L)‖ *
      ‖W ((idealNorm x.2.val : ℝ) / L)‖) |>.of_norm_bounded
    intro k
    simp only [b, norm_mul, norm_star, u]
    calc
      _ ≤ (‖W ((idealNorm x.1.val : ℝ) / L)‖ * ‖W ((idealNorm x.2.val : ℝ) / L)‖) * ‖w k‖ := by
        gcongr
        · exact energyTerm_norm hvalid hM ξ W L x.1.property.1 f k
        · exact energyTerm_norm hvalid hM ξ W L x.2.property.1 f k
      _ = _ := mul_comm _ _
  have hpoint (k : Integer) :
      w k * (‖RowsSpec.rowSum S ξ W v L (fun _ => True) f k‖ ^ 2 : ℝ) =
        ∑ x, b x k := by
    have hsum : RowsSpec.rowSum S ξ W v L (fun _ => True) f k = ∑ x : X, u x k := by
      unfold RowsSpec.rowSum
      rw [finsum_eq_sum_of_fintype]
      rfl
    rw [hsum, Complex.ofReal_pow, ← Complex.mul_conj', Fintype.sum_prod_type]
    change w k * ((∑ x : X, u x k) * star (∑ x : X, u x k)) = _
    rw [star_sum, Finset.sum_mul, Finset.mul_sum]
    simp only [Finset.mul_sum, b]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  change (∑' k : Integer, w k * ((‖RowsSpec.rowSum S ξ W v L (fun _ => True) f k‖ ^ 2 : ℝ) : ℂ)) = _
  simp_rw [hpoint]
  rw [Summable.tsum_finsetSum (fun x _ => hs x), finsum_eq_sum_of_fintype]
  exact (Fintype.sum_equiv p _ _ (fun _ => rfl)).symm


private def firstPoissonBlock {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (S : Set (Ideal Integer)) (ξ : FixedSpec.Character M hm) (W : ℝ → ℂ)
    (g : SchwartzMap ℂ ℂ) (H L : ℝ) (C b c f : NonzeroIdeal) : ℂ :=
  if CoeffSpec.Coprime C f then
    pairedColumn ξ W L C b f * star (pairedColumn ξ W L C c f) *
      ((H / Real.sqrt ((idealNorm b : ℝ) * idealNorm c) : ℝ) : ℂ) *
      (idealMobius b : ℂ) * star (idealMobius c : ℂ) *
      PairSpec.phaseAt S
        ((Classical.epsilon (FixedSpec.Represents b) : FixedSpec.PrimaryResidues M hm) /
         Classical.epsilon (FixedSpec.Represents c)) *
      (∑ᶠ d : NonzeroIdeal, if C.val ≤ d.val then
        ((idealMobius d : ℂ) / (idealNorm d : ℂ)) *
          PairSpec.pairing b c 1 (normalizedGenerator d) *
          (∑' h : Integer, PairSpec.pairing b c (-1) h *
            RadialSpec.profile (fourier g) (H * PairSpec.integralNorm h /
              ((idealNorm b : ℝ) * idealNorm c * idealNorm d)))
        else 0)
  else 0

private theorem energy_le_poisson {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hvalid : ValidExclusions moduli S) (hM : FixedSpec.AdmissibleModulus moduli S M)
    (ξ : FixedSpec.Character M hm) (W : ℝ → ℂ) (v H L F : ℝ)
    {Φ : ℝ → ℝ} {g : SchwartzMap ℂ ℂ} {CΦ : ℝ}
    (hΦ : BandlimitedMajorant Φ g CΦ) (hH : 0 < H) (hL : 0 < L) (hF : 0 < F) :
    RowsSpec.energyValue S ξ W v H L F ≤ (L * F)⁻¹ *
      ‖∑ᶠ f : RowsSpec.outerIndices S F, ∑ᶠ p : pairedIndices S (v * L),
        firstPoissonBlock S ξ W g H L p.val.1 p.val.2.1 p.val.2.2 f.val‖ := by
  classical
  let X := RowsSpec.columnIndices S (v * L) (fun _ => True)
  let : Fintype X := (columnIndices_finite S _ _).fintype
  let : Fintype (RowsSpec.outerIndices S F) := (outerIndices_finite S F).fintype
  have hs (f : RowsSpec.outerIndices S F) : Summable (fun k : Integer =>
      Φ (PairSpec.integralNorm k / H) *
        ‖RowsSpec.rowSum S ξ W v L (fun _ => True) f.val k‖ ^ 2) := by
    apply majorant_sq_summable (majorant_summable hΦ hH)
      (fun k => hΦ.2.2.1 _ (div_nonneg (integralNorm_nonneg _) hH.le))
      (R := ∑ x : X, ‖W ((idealNorm x.val : ℝ) / L)‖)
    intro k
    unfold RowsSpec.rowSum
    rw [finsum_eq_sum_of_fintype]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    exact energyTerm_norm hvalid hM ξ W L x.property.1 f.val k
  refine (majorizeEnergy hΦ S ξ W v H L F hH hL hF hs).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have hrow (f : RowsSpec.outerIndices S F) :
      ((∑' k : Integer, Φ (PairSpec.integralNorm k / H) *
        ‖RowsSpec.rowSum S ξ W v L (fun _ => True) f.val k‖ ^ 2 : ℝ) : ℂ) =
        ∑ᶠ p : pairedIndices S (v * L),
          firstPoissonBlock S ξ W g H L p.val.1 p.val.2.1 p.val.2.2 f.val := by
    rw [Complex.ofReal_tsum]
    simp only [Complex.ofReal_mul]
    rw [majorizedRow_expand hvalid hM ξ W v H L hΦ hH]
    apply finsum_congr
    intro p
    let C := p.val.1
    let b := p.val.2.1
    let c := p.val.2.2
    obtain ⟨hC,hb,hc,hCb,hCc,hbc,_,_⟩ := p.property
    unfold firstPoissonBlock
    by_cases hf : CoeffSpec.Coprime C f.val
    · rw [ite_eq_left hf]
      have hex := (ZFixed.representatives moduli S M hm hvalid hM).2.1
      exact forwardBlockPoisson hvalid hM ξ W H L hH C b c f.val hC hb hc hCb hCc hbc hf
        _ _ (Classical.epsilon_spec (hex b hb.1)) (Classical.epsilon_spec (hex c hc.1))
        (fun x => (Φ x : ℂ)) g hΦ.2.2.2.2.1
    · rw [ite_eq_right hf]
      have hz (k : Integer) :
          energyTerm ξ W L (idealMul (C,b)) f.val k *
            star (energyTerm ξ W L (idealMul (C,c)) f.val k) = 0 := by
        rw [energyTerm_pair hvalid hM ξ W L C b c f.val k hC hb hc hCb hCc,
          ite_eq_right (fun hh => hf hh.1)]
      change (∑' k : Integer, energyTerm ξ W L (idealMul (C,b)) f.val k *
        star (energyTerm ξ W L (idealMul (C,c)) f.val k) * (Φ (PairSpec.integralNorm k / H) : ℂ)) = 0
      simp only [hz, zero_mul, tsum_zero]
  simp_rw [← hrow]
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
  exact le_abs_self _


private theorem firstFourier_split {Φ : ℝ → ℝ} {g : SchwartzMap ℂ ℂ} {CΦ : ℝ}
    (hΦ : BandlimitedMajorant Φ g CΦ) {I : CompactRatios} {H L : ℝ} (hH : 0 < H) (hL : 0 < L)
    (C b c d : NonzeroIdeal)
    (hb : (idealNorm C : ℝ) * idealNorm b / L ∈ Icc I.lower I.upper)
    (hc : (idealNorm C : ℝ) * idealNorm c / L ∈ Icc I.lower I.upper) :
    (∑' h, firstFourierSummand g H b c d h) = firstFourierSummand g H b c d 0 +
      ∑ᶠ h : nonzeroFrequencies
        (CΦ * I.upper ^ 2 * L ^ 2 * idealNorm d / (H * (idealNorm C : ℝ) ^ 2)),
        firstFourierSummand g H b c d h.val := by
  have hC : 0 < (idealNorm C : ℝ) := zero_lt_one.trans_le (idealNorm_ge_one C)
  have hb0 : 0 < (idealNorm b : ℝ) := zero_lt_one.trans_le (idealNorm_ge_one b)
  have hc0 : 0 < (idealNorm c : ℝ) := zero_lt_one.trans_le (idealNorm_ge_one c)
  have hd : 0 < (idealNorm d : ℝ) := zero_lt_one.trans_le (idealNorm_ge_one d)
  have hscale (h : Integer) :
      rowParameter H L C d h / (((idealNorm C : ℝ) * idealNorm b / L) *
        ((idealNorm C : ℝ) * idealNorm c / L)) =
      H * PairSpec.integralNorm h / ((idealNorm b : ℝ) * idealNorm c * idealNorm d) := by
    unfold rowParameter
    field_simp [hC.ne', hb0.ne', hc0.ne', hd.ne', hL.ne']
  have hzero : PairSpec.integralNorm 0 = 0 := by simp [PairSpec.integralNorm, normSquared]
  simpa only [firstFourierSummand, hscale, hzero, mul_zero, zero_div] using
    splitFourierFrequencies hΦ hH hL C d hb hc (PairSpec.pairing b c (-1))

private theorem firstPoissonBlock_split {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {S : Set (Ideal Integer)} (ξ : FixedSpec.Character M hm) (W : ℝ → ℂ)
    {Φ : ℝ → ℝ} {g : SchwartzMap ℂ ℂ} {CΦ : ℝ}
    (hΦ : BandlimitedMajorant Φ g CΦ) (I : CompactRatios) {H L : ℝ}
    (hH : 0 < H) (hL : 0 < L) (hWs : Function.support W ⊆ Icc I.lower I.upper)
    (C b c f : NonzeroIdeal) :
    firstPoissonBlock S ξ W g H L C b c f =
      if CoeffSpec.Coprime C f then
        pairedColumn ξ W L C b f * star (pairedColumn ξ W L C c f) *
          ((H / Real.sqrt ((idealNorm b : ℝ) * idealNorm c) : ℝ) : ℂ) *
          (idealMobius b : ℂ) * star (idealMobius c : ℂ) *
          PairSpec.phaseAt S
            ((Classical.epsilon (FixedSpec.Represents b) : FixedSpec.PrimaryResidues M hm) /
             Classical.epsilon (FixedSpec.Represents c)) *
          (∑ᶠ d : NonzeroIdeal, if C.val ≤ d.val then
            ((idealMobius d : ℂ) / (idealNorm d : ℂ)) *
              PairSpec.pairing b c 1 (normalizedGenerator d) *
              (firstFourierSummand g H b c d 0 +
                ∑ᶠ h : nonzeroFrequencies
                  (CΦ * I.upper ^ 2 * L ^ 2 * idealNorm d / (H * (idealNorm C : ℝ) ^ 2)),
                  firstFourierSummand g H b c d h.val)
          else 0)
      else 0 := by
  unfold firstPoissonBlock
  split_ifs with hf
  · by_cases hb : W ((idealNorm C : ℝ) * idealNorm b / L) = 0
    · simp [pairedColumn, hb]
    by_cases hc : W ((idealNorm C : ℝ) * idealNorm c / L) = 0
    · simp [pairedColumn, hc]
    congr 1
    apply finsum_congr
    intro d
    split_ifs with hd
    · exact congrArg (((idealMobius d : ℂ) / (idealNorm d : ℂ) *
        PairSpec.pairing b c 1 (normalizedGenerator d)) * ·)
          (firstFourier_split hΦ hH hL C b c d (hWs hb) (hWs hc))
    · rfl
  · rfl


/-- The zero-frequency scalar on the diagonal. -/
private theorem zeroPoissonSummand {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (ξ : FixedSpec.Character M hm) (W : ℝ → ℂ) (g : SchwartzMap ℂ ℂ)
    (H L : ℝ) (C b c d f : NonzeroIdeal)
    (hM : FixedSpec.AdmissibleModulus moduli S M)
    (hb : CoeffSpec.Good moduli S b) (hc : CoeffSpec.Good moduli S c) :
    pairedColumn ξ W L C b f * star (pairedColumn ξ W L C c f) *
      ((H / Real.sqrt ((idealNorm b : ℝ) * idealNorm c) : ℝ) : ℂ) *
      (idealMobius b : ℂ) * star (idealMobius c : ℂ) *
      PairSpec.phaseAt S
        ((Classical.epsilon (FixedSpec.Represents b) : FixedSpec.PrimaryResidues M hm) /
         Classical.epsilon (FixedSpec.Represents c)) *
      (((idealMobius d : ℂ) / (idealNorm d : ℂ)) *
        PairSpec.pairing b c 1 (normalizedGenerator d) * firstFourierSummand g H b c d 0) =
      if b.val = ⊤ ∧ c.val = ⊤ then
        (H : ℂ) * (PairSpec.phaseAt S (1 : FixedSpec.PrimaryResidues M hm) *
          RadialSpec.profile (fourier g) 0) *
          ((‖W ((idealNorm C : ℝ) / L)‖ ^ 2 : ℝ) : ℂ) *
          ((idealMobius d : ℂ) / (idealNorm d : ℂ))
      else 0 := by
  classical
  let B := (idealNorm b : ℝ) * idealNorm c
  have hz : firstFourierSummand g H b c d 0 =
      if b.val = ⊤ ∧ c.val = ⊤ then RadialSpec.profile (fourier g) 0 else 0 := by
    have hnorm : PairSpec.integralNorm 0 = 0 := by simp [PairSpec.integralNorm, normSquared]
    simpa only [firstFourierSummand, hnorm, mul_zero, zero_div] using
      fourier_at_zero hb hc (RadialSpec.profile (fourier g)) (H / (B * idealNorm d))
  rw [hz]
  split_ifs with h
  · have hcb : c = b := Subtype.ext (h.2.trans h.1.symm)
    rcases h with ⟨hbtop, _⟩
    subst c
    have hnorm : (idealNorm b : ℝ) = 1 := by
      rw [norm_of_generator _ (show principal 1 = b.val by
        rw [hbtop, principal, Ideal.span_singleton_one])]
      simp [PairSpec.integralNorm, normSquared]
    have hval (P : Ideal Integer) : idealValuation P b = 0 := by
      change Eis.idealValuation P b = 0
      rw [valuation_eq_count, hbtop, ← Ideal.one_eq_top,
        UniqueFactorizationMonoid.normalizedFactors_one, Multiset.count_zero]
    have hmu : idealMobius b = 1 := by simp [idealMobius, hval]
    have hs (z : Integer) : sexticSymbol b z = 1 :=
      Symbols.symbol_unit_denominator 6 b 1 z hbtop
    have hpair : PairSpec.pairing b b 1 (normalizedGenerator d) = 1 := by
      change sexticSymbol b (normalizedGenerator d) * star (sexticSymbol b (normalizedGenerator d)) = 1
      rw [hs, star_one, mul_one]
    have := (ZFixed.representatives moduli S M hm hb.1 hM).1
    have hξ : RowsSpec.fixedValue ξ b * star (RowsSpec.fixedValue ξ b) = 1 := by
      rw [show star (RowsSpec.fixedValue ξ b) = (starRingEnd ℂ) (RowsSpec.fixedValue ξ b) from rfl,
        Complex.mul_conj']
      simp [RowsSpec.fixedValue, AddChar.norm_apply]
    simp only [pairedColumn, hs, one_pow, mul_one, hnorm, Real.sqrt_one, div_one,
      hmu, Int.cast_one, star_one, div_self', hpair, star_mul]
    have hW (z : ℝ) : W z * star (W z) = ((‖W z‖ ^ 2 : ℝ) : ℂ) := by
      change W z * (starRingEnd ℂ) (W z) = _
      simpa only [Complex.ofReal_pow] using Complex.mul_conj' (W z)
    linear_combination
      ((H : ℂ) * (PairSpec.phaseAt S (1 : FixedSpec.PrimaryResidues M hm) *
        RadialSpec.profile (fourier g) 0) * ((idealMobius d : ℂ) / (idealNorm d : ℂ))) *
      (star (W ((idealNorm C : ℝ) / L)) * W ((idealNorm C : ℝ) / L) * hξ +
        hW ((idealNorm C : ℝ) / L))
  · simp


private def unitIdeal : NonzeroIdeal := ⟨⊤, top_ne_bot⟩

private theorem unitIdeal_goodSquarefree {moduli : Finset (Ideal Integer)}
    {S : Set (Ideal Integer)} (hvalid : ValidExclusions moduli S) :
    RowsSpec.GoodSquarefree S unitIdeal := by
  constructor
  · intro P hP htop
    exact (hvalid.2.2.1 P hP).2.ne_top (top_le_iff.mp htop)
  · intro P
    change Eis.idealValuation P unitIdeal ≤ 1
    rw [valuation_eq_count, show unitIdeal.val = 1 from Ideal.one_eq_top.symm,
      UniqueFactorizationMonoid.normalizedFactors_one, Multiset.count_zero]
    omega

/-- Every diagonal column pair has a unique common ideal and no quotient
indices other than the unit ideal. -/
private theorem sum_paired_diagonal {moduli : Finset (Ideal Integer)}
    {S : Set (Ideal Integer)} (hvalid : ValidExclusions moduli S) (T : ℝ)
    (G : NonzeroIdeal → ℂ) :
    (∑ᶠ p : pairedIndices S T,
      if p.val.2.1.val = ⊤ ∧ p.val.2.2.val = ⊤ then G p.val.1 else 0) =
      ∑ᶠ C : RowsSpec.columnIndices S T (fun _ => True), G C.val := by
  classical
  let X := RowsSpec.columnIndices S T (fun _ => True)
  let : Fintype X := (columnIndices_finite S _ _).fintype
  let : Fintype (pairedIndices S T) :=
    Fintype.ofEquiv (X × X) (pairedIndices_equiv hvalid T).symm
  have hone (C : NonzeroIdeal) : idealMul (C,unitIdeal) = C :=
    Subtype.ext (by change C.val * ⊤ = C.val; rw [Ideal.mul_top])
  have hcut (C : X) : (idealNorm (idealMul (C.val,unitIdeal)) : ℝ) ≤ T := by
    rw [hone]
    exact C.property.2.1
  let e (C : X) : pairedIndices S T :=
    ⟨(C.val,unitIdeal,unitIdeal), C.property.1, unitIdeal_goodSquarefree hvalid,
      unitIdeal_goodSquarefree hvalid, sup_top_eq _, sup_top_eq _, sup_top_eq _, hcut C, hcut C⟩
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  symm
  apply Fintype.sum_of_injective e
  · intro C C' h
    exact Subtype.ext (congrArg (fun p : pairedIndices S T => p.val.1) h)
  · intro p hp
    split_ifs with he
    · exfalso
      apply hp
      have hb : p.val.2.1 = unitIdeal := Subtype.ext he.1
      have hc : p.val.2.2 = unitIdeal := Subtype.ext he.2
      have hC : (idealNorm (idealMul (p.val.1,p.val.2.1)) : ℝ) ≤ T :=
        p.property.2.2.2.2.2.2.1
      rw [hb, hone] at hC
      exact ⟨⟨p.val.1,p.property.1,hC,trivial⟩, Subtype.ext (Prod.ext rfl
        (Prod.ext hb.symm hc.symm))⟩
    · rfl
  · intro C
    simp [e, unitIdeal]


private def diagonalPoissonBlock (G : ℂ) (W : ℝ → ℂ) (H L : ℝ) (C f : NonzeroIdeal) : ℂ :=
  if CoeffSpec.Coprime C f then
    (H : ℂ) * G * ((‖W ((idealNorm C : ℝ) / L)‖ ^ 2 : ℝ) : ℂ) *
      ∑ᶠ d : inclusionDivisors C, (idealMobius d.val : ℂ) / (idealNorm d.val : ℂ)
  else 0

private theorem firstPoissonBlock_eq_add {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (ξ : FixedSpec.Character M hm) (W : ℝ → ℂ)
    {Φ : ℝ → ℝ} {g : SchwartzMap ℂ ℂ} {CΦ : ℝ}
    (hΦ : BandlimitedMajorant Φ g CΦ) (I : CompactRatios) {H L : ℝ}
    (hH : 0 < H) (hL : 0 < L) (hWs : Function.support W ⊆ Icc I.lower I.upper)
    (C b c f : NonzeroIdeal) (hM : FixedSpec.AdmissibleModulus moduli S M)
    (hb : CoeffSpec.Good moduli S b) (hc : CoeffSpec.Good moduli S c) :
    firstPoissonBlock S ξ W g H L C b c f =
      (if b.val = ⊤ ∧ c.val = ⊤ then
        diagonalPoissonBlock
          (PairSpec.phaseAt S (1 : FixedSpec.PrimaryResidues M hm) *
            RadialSpec.profile (fourier g) 0) W H L C f
      else 0) + nonzeroPoissonBlock S ξ W g CΦ I.upper H L C b c f := by
  let : Fintype (inclusionDivisors C) := (inclusionDivisors_finite C).fintype
  let F := poissonPrefactor S ξ W H L C b c f
  let m (d : NonzeroIdeal) :=
    (idealMobius d : ℂ) / (idealNorm d : ℂ) * PairSpec.pairing b c 1 (normalizedGenerator d)
  let z (d : NonzeroIdeal) := firstFourierSummand g H b c d 0
  let y (d : NonzeroIdeal) := ∑ᶠ h : nonzeroFrequencies
    (CΦ * I.upper ^ 2 * L ^ 2 * idealNorm d / (H * (idealNorm C : ℝ) ^ 2)),
    firstFourierSummand g H b c d h.val
  let G := PairSpec.phaseAt S (1 : FixedSpec.PrimaryResidues M hm) * RadialSpec.profile (fourier g) 0
  rw [firstPoissonBlock_split ξ W hΦ I hH hL hWs C b c f]
  change (if CoeffSpec.Coprime C f then F * (∑ᶠ d : NonzeroIdeal,
    if C.val ≤ d.val then m d * (z d + y d) else 0) else 0) = _
  by_cases hf : CoeffSpec.Coprime C f
  · rw [ite_eq_left hf]
    unfold nonzeroPoissonBlock
    rw [ite_eq_left hf]
    have hs : (∑ᶠ d : inclusionDivisors C, m d.val * (z d.val + y d.val)) =
        ∑ᶠ d : NonzeroIdeal, if C.val ≤ d.val then m d * (z d + y d) else 0 := by
      rw [finsum_set_coe_eq_finsum_mem (f := fun d => m d * (z d + y d)) (inclusionDivisors C), finsum_mem_def]
      apply finsum_congr
      intro d
      by_cases h : C.val ≤ d.val
      · rw [Set.indicator_of_mem (show d ∈ inclusionDivisors C from h), ite_eq_left h]
      · rw [Set.indicator_of_notMem (show d ∉ inclusionDivisors C from h), ite_eq_right h]
    rw [← hs]
    simp only [finsum_eq_sum_of_fintype, mul_add, Finset.sum_add_distrib, add_left_inj]
    rw [Finset.mul_sum]
    have hzero (d : inclusionDivisors C) :
        F * (m d.val * z d.val) = if b.val = ⊤ ∧ c.val = ⊤ then
          (H : ℂ) * G * ((‖W ((idealNorm C : ℝ) / L)‖ ^ 2 : ℝ) : ℂ) *
             ((idealMobius d.val : ℂ) / (idealNorm d.val : ℂ))
        else 0 := zeroPoissonSummand ξ W g H L C b c d.val f hM hb hc
    simp_rw [hzero]
    by_cases hbc : b.val = ⊤ ∧ c.val = ⊤
    · rw [ite_eq_left hbc]
      unfold diagonalPoissonBlock
      rw [ite_eq_left hf]
      simp [hbc, finsum_eq_sum_of_fintype, Finset.mul_sum, G, F, m, y, frequencyCutoff]
    · simp [hbc, F, m, y, frequencyCutoff]
  · rw [ite_eq_right hf]
    unfold nonzeroPoissonBlock diagonalPoissonBlock
    rw [ite_eq_right hf, ite_eq_right hf]
    split_ifs <;> simp


private theorem energy_le_nonzeroPoisson {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hvalid : ValidExclusions moduli S) (hM : FixedSpec.AdmissibleModulus moduli S M)
    (I : CompactRatios) {Φ : ℝ → ℝ} {g : SchwartzMap ℂ ℂ} {CΦ C₀ ε : ℝ}
    (hΦ : BandlimitedMajorant Φ g CΦ) (hC₀ : 1 ≤ C₀) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (D H L F B : ℝ), 2 ≤ D → 0 < H → 1 ≤ L → 1 ≤ F →
      L ≤ D ^ C₀ → 0 ≤ B →
      ∀ (ξ : FixedSpec.Character M hm) (W : ℝ → ℂ),
      Function.support W ⊆ Icc I.lower I.upper → (∀ x, ‖W x‖ ≤ B) →
      RowsSpec.energyValue S ξ W I.upper H L F ≤ K * D ^ ε * H * B ^ 2 +
        (L * F)⁻¹ * ‖∑ᶠ f : RowsSpec.outerIndices S F, ∑ᶠ p : pairedIndices S (I.upper * L),
          nonzeroPoissonBlock S ξ W g CΦ I.upper H L p.val.1 p.val.2.1 p.val.2.2 f.val‖ := by
  classical
  let G := PairSpec.phaseAt S (1 : FixedSpec.PrimaryResidues M hm) * RadialSpec.profile (fourier g) 0
  obtain ⟨K,hK,hd⟩ := diagonal_bound I hC₀ hε
  refine ⟨K * (1 + ‖G‖), by positivity, ?_⟩
  intro D H L F B hD hH hL hF hDL hB ξ W hWs hW
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hF0 : 0 < F := zero_lt_one.trans_le hF
  let X := RowsSpec.columnIndices S (I.upper * L) (fun _ => True)
  let P := pairedIndices S (I.upper * L)
  let O := RowsSpec.outerIndices S F
  let hX : X.Finite := columnIndices_finite S _ _
  let hO : O.Finite := outerIndices_finite S _
  let : Fintype X := hX.fintype
  let : Fintype O := hO.fintype
  let : Fintype P := Fintype.ofEquiv (X × X) (pairedIndices_equiv hvalid _).symm
  let a (f : O) (p : P) := firstPoissonBlock S ξ W g H L p.val.1 p.val.2.1 p.val.2.2 f.val
  let a₀ (f : O) (C : X) := diagonalPoissonBlock G W H L C.val f.val
  let a₁ (f : O) (p : P) := nonzeroPoissonBlock S ξ W g CΦ I.upper H L
    p.val.1 p.val.2.1 p.val.2.2 f.val
  have hsum (f : O) : (∑ᶠ p, a f p) = (∑ᶠ C, a₀ f C) + ∑ᶠ p, a₁ f p := by
    have he (p : P) : a f p =
        (if p.val.2.1.val = ⊤ ∧ p.val.2.2.val = ⊤ then
          diagonalPoissonBlock G W H L p.val.1 f.val else 0) + a₁ f p :=
      firstPoissonBlock_eq_add ξ W hΦ I hH hL0 hWs p.val.1 p.val.2.1 p.val.2.2 f.val hM
        ⟨hvalid, p.property.2.1.1⟩ ⟨hvalid, p.property.2.2.1.1⟩
    simp_rw [he]
    simp only [finsum_eq_sum_of_fintype, Finset.sum_add_distrib, add_left_inj]
    simpa only [finsum_eq_sum_of_fintype, a₀] using
      sum_paired_diagonal hvalid (I.upper * L) (fun C => diagonalPoissonBlock G W H L C f.val)
  calc
    _ ≤ (L * F)⁻¹ * ‖∑ᶠ f : O, ∑ᶠ p : P, a f p‖ :=
      energy_le_poisson hvalid hM ξ W I.upper H L F hΦ hH hL0 hF0
    _ ≤ (L * F)⁻¹ * ‖∑ᶠ f : O, ∑ᶠ C : X, a₀ f C‖ +
          (L * F)⁻¹ * ‖∑ᶠ f : O, ∑ᶠ p : P, a₁ f p‖ := by
      simp_rw [hsum, finsum_eq_sum_of_fintype (α := O), Finset.sum_add_distrib, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ _ := by
      apply add_le_add_left
      have he (f : O) (C : X) :
          a₀ f C = (H : ℂ) * G *
            (if CoeffSpec.Coprime C.val f.val then
              ((‖W ((idealNorm C.val : ℝ) / L)‖ ^ 2 : ℝ) : ℂ) *
                ∑ᶠ d : inclusionDivisors C.val, (idealMobius d.val : ℂ) / (idealNorm d.val : ℂ)
            else 0) := by
        by_cases hh : CoeffSpec.Coprime C.val f.val <;> simp [a₀, diagonalPoissonBlock, hh, mul_assoc]
      simp_rw [finsum_eq_sum_of_fintype (α := O), finsum_eq_sum_of_fintype (α := X), he,
        ← Finset.mul_sum]
      have hsumC (f : NonzeroIdeal) :
          (∑ C : X, if CoeffSpec.Coprime C.val f then
            ((‖W ((idealNorm C.val : ℝ) / L)‖ ^ 2 : ℝ) : ℂ) *
              ∑ᶠ d : inclusionDivisors C.val, (idealMobius d.val : ℂ) / (idealNorm d.val : ℂ)
          else 0) =
          ∑ C ∈ hX.toFinset, if CoeffSpec.Coprime C f then
            ((‖W ((idealNorm C : ℝ) / L)‖ ^ 2 : ℝ) : ℂ) *
              ∑ᶠ d : inclusionDivisors C, (idealMobius d.val : ℂ) / (idealNorm d.val : ℂ)
          else 0 := (Finset.sum_subtype (F := hX.fintype) hX.toFinset
            (fun _ => hX.mem_toFinset) (fun C =>
              if CoeffSpec.Coprime C f then
                ((‖W ((idealNorm C : ℝ) / L)‖ ^ 2 : ℝ) : ℂ) *
                  ∑ᶠ d : inclusionDivisors C, (idealMobius d.val : ℂ) / (idealNorm d.val : ℂ)
              else 0)).symm
      simp_rw [hsumC]
      let A (f : NonzeroIdeal) : ℂ :=
        ∑ C ∈ hX.toFinset, if CoeffSpec.Coprime C f then
          ((‖W ((idealNorm C : ℝ) / L)‖ ^ 2 : ℝ) : ℂ) *
            ∑ᶠ d : inclusionDivisors C, (idealMobius d.val : ℂ) / (idealNorm d.val : ℂ)
        else 0
      change (L * F)⁻¹ * ‖(H : ℂ) * G * ∑ f : O, A f.val‖ ≤ _
      rw [← Finset.sum_subtype (F := hO.fintype) hO.toFinset (fun _ => hO.mem_toFinset) A]
      have hh := hd D H L F B hD hH.le hL hF hDL hB hO.toFinset hX.toFinset
        (fun f C => CoeffSpec.Coprime C f) W G
        (fun f hf => (hO.mem_toFinset.mp hf).2.2.le) (fun C hC => (hX.mem_toFinset.mp hC).2.1) hW
      refine le_trans ?_ (le_trans hh ?_)
      · have hn : ‖(((L * F)⁻¹ : ℝ) : ℂ)‖ = (L * F)⁻¹ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [← hn, ← norm_mul]
        apply le_of_eq
        congr 1
        dsimp [A]
        push_cast
        ring
      · gcongr
        linarith [norm_nonneg G]


private theorem sum_product_toFinset {α β : Type*} {s : Set α} {t : Set β}
    (hs : s.Finite) (ht : t.Finite) (J : α × β → ℝ) :
    (∑ᶠ a : s, ∑ᶠ b : t, J (a.val,b.val)) = ∑ p ∈ hs.toFinset ×ˢ ht.toFinset, J p := by
  classical
  let : Fintype s := hs.fintype
  let : Fintype t := ht.fintype
  simp only [finsum_eq_sum_of_fintype, Finset.sum_product]
  calc
    _ = ∑ a : s, ∑ b ∈ ht.toFinset, J (a.val,b) :=
      Finset.sum_congr rfl fun a _ => (Finset.sum_subtype ht.toFinset
        (fun b => ht.mem_toFinset) (fun b => J (a.val,b))).symm
    _ = _ := (Finset.sum_subtype hs.toFinset (fun a => hs.mem_toFinset)
      (fun a => ∑ b ∈ ht.toFinset, J (a,b))).symm

/-- The first Poisson transfer, with the nonzero rows estimated through the
common-test quadratic form. -/
theorem transfer : transferStatement := by
  classical
  intro I moduli S M hm hvalid hM Φ g CΦ cI C₀ hΦ hc hC₀ j ε hε
  let : Finite (FixedSpec.PrimaryResidues M hm) :=
    (ZFixed.representatives moduli S M hm hvalid hM).1
  let : Finite (FixedSpec.Character M hm) :=
    (AddChar.linearIndependent (Additive (FixedSpec.PrimaryResidues M hm)) ℂ).finite
  let : Fintype (FixedSpec.Character M hm) := Fintype.ofFinite _
  let N : ℝ := Fintype.card (FixedSpec.Character M hm)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  obtain ⟨K₀, hK₀, hdiag⟩ := energy_le_nonzeroPoisson hvalid hM I hΦ hC₀ hε
  obtain ⟨K₁, hK₁, hoff⟩ := offDiagonal_bound hvalid hM I j hΦ hc hC₀ hε
  refine ⟨K₀ + N * K₁, add_pos_of_pos_of_nonneg hK₀ (mul_nonneg hN hK₁.le), ?_⟩
  intro D H L F totalScale hD hH hL hF _ hLF hTotal M₁ hform ξ W B hW hWs hB hWb
  have hW₀ (x : ℝ) : ‖W x‖ ≤ B := by
    simpa only [norm_iteratedFDeriv_zero] using (hWb x (mem_univ x)).2 0 (Nat.zero_le _)
  by_cases hBzero : B = 0
  · subst B
    have hzero : W = 0 := funext fun x =>
      norm_eq_zero.mp (le_antisymm (hW₀ x) (norm_nonneg _))
    subst W
    simp [RowsSpec.energyValue, RowsSpec.energyWithColumns, RowsSpec.rowSum]
  have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hBzero)
  have hM₁ : 0 ≤ M₁ := by
    have hz : HasCjBound j univ (0 : ℝ → ℂ) 1 := by
      intro x _
      exact ⟨contDiff_zero_fun.contDiffAt, fun k _ => by simp⟩
    simpa [quadraticFormValue] using hform (1 : FixedSpec.Character M hm) 0
      contDiff_zero_fun (by simp) hz
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hF₀ : 0 < F := zero_lt_one.trans_le hF
  have hDL : L ≤ D ^ C₀ :=
    ((le_mul_of_one_le_right hL₀.le hF).trans hLF).trans hTotal
  let O := outerPairs S I.upper L
  let R := RowsSpec.outerIndices S F
  let cutoff (C d : NonzeroIdeal) := frequencyCutoff CΦ I.upper H L C d
  let rows (Ct : O) (d : inclusionDivisors Ct.val.1) : Finset (NonzeroIdeal × Integer) :=
    (outerIndices_finite S F).toFinset ×ˢ
      (nonzeroFrequencies_finite (cutoff Ct.val.1 d.val)).toFinset
  have hrows (Ct : O) (d : inclusionDivisors Ct.val.1) (p : NonzeroIdeal × Integer)
      (hp : p ∈ rows Ct d) :
      InDyadicBand F (idealNorm p.1 : ℝ) ∧ p.2 ≠ 0 ∧
        PairSpec.integralNorm p.2 ≤ cutoff Ct.val.1 d.val := by
    obtain ⟨hf, hh⟩ := Finset.mem_product.mp hp
    exact ⟨((outerIndices_finite S F).mem_toFinset.mp hf).2,
      (nonzeroFrequencies_finite _).mem_toFinset.mp hh⟩
  let contribution (χ : FixedSpec.Character M hm) : ℝ :=
    ∑ᶠ Ct : O, ∑ᶠ d : inclusionDivisors Ct.val.1, ∑ᶠ f : R,
      ∑ᶠ h : nonzeroFrequencies (cutoff Ct.val.1 d.val),
        poissonFactor H L F Ct.val.1 d.val *
          ‖independentColumnSum S I χ W g H L Ct.val.1 Ct.val.2 d.val f.val h.val‖
  have hcontribution (χ : FixedSpec.Character M hm) :
      contribution χ ≤ K₁ * D ^ ε * M₁ * B ^ 2 := by
    refine le_trans (le_of_eq ?_) (hoff hD hH hL₀ hF₀ hLF hTotal χ W B M₁ hW hWs hBpos hM₁
      hWb (hform χ) rows hrows)
    apply finsum_congr
    intro Ct
    apply finsum_congr
    intro d
    simp_rw [← mul_finsum]
    congr 1
    exact sum_product_toFinset (outerIndices_finite S F)
      (nonzeroFrequencies_finite (cutoff Ct.val.1 d.val))
      (fun p => ‖independentColumnSum S I χ W g H L Ct.val.1 Ct.val.2 d.val p.1 p.2‖)
  have hsum : (∑ᶠ χ, contribution χ) ≤ N * (K₁ * D ^ ε * M₁ * B ^ 2) := by
    rw [finsum_eq_sum_of_fintype]
    exact (Finset.sum_le_sum fun χ _ => hcontribution χ).trans_eq (by simp [N])
  calc
    _ ≤ K₀ * D ^ ε * H * B ^ 2 + (L * F)⁻¹ *
          ‖∑ᶠ f : R, ∑ᶠ p : pairedIndices S (I.upper * L),
            nonzeroPoissonBlock S ξ W g CΦ I.upper H L p.val.1 p.val.2.1 p.val.2.2 f.val‖ :=
      hdiag D H L F B hD hH₀ hL hF hDL hB ξ W hWs hW₀
    _ ≤ K₀ * D ^ ε * H * B ^ 2 + ∑ᶠ χ, contribution χ :=
      add_le_add (le_refl _) (FirstPoissonGrouped.norm_nonzeroPoisson_le I moduli S M hm
        hvalid hM ξ W hWs g CΦ H L F hH₀ hL₀ hF₀)
    _ ≤ K₀ * D ^ ε * H * B ^ 2 + N * (K₁ * D ^ ε * M₁ * B ^ 2) :=
      add_le_add (le_refl _) hsum
    _ ≤ _ := by
      have hDε : 0 ≤ D ^ ε := Real.rpow_nonneg (by linarith) _
      have hcross : 0 ≤ K₀ * D ^ ε * M₁ * B ^ 2 + N * K₁ * D ^ ε * H * B ^ 2 := by
        positivity
      rw [show (K₀ + N * K₁) * D ^ ε * (H + M₁) * B ^ 2 =
        (K₀ * D ^ ε * H * B ^ 2 + N * (K₁ * D ^ ε * M₁ * B ^ 2)) +
          (K₀ * D ^ ε * M₁ * B ^ 2 + N * K₁ * D ^ ε * H * B ^ 2) by ring]
      exact le_add_of_nonneg_right hcross

end
end LocalUniformity.Eisenstein.FirstPoisson
