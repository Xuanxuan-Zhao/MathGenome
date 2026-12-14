import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Theta
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeries
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCoeff
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZQuotient
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyFoundation
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFourier
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZRecursion
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZTranslates
namespace LocalUniformity.Eisenstein.Theta

open Filter Set MeasureTheory
open ZHeightTestSpec
open scoped ComplexConjugate ContDiff Topology ENNReal
open ZSeriesSpec ZFourierSpec ZRecursionSpec
open Hyperbolic Matrix UniqueFactorizationMonoid ZQuotientSpec ZEnergySpec
open CuspSpec (elementNorm representative)
open KubSpec (Group W reduce)
open private associate_primary primary_not_lambda primary_iff primary_associated_eq lambda_prime
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open private move moveEquiv move_mul move_one rowHeight_action embedded_det
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeries
open private W_ne_zero swap from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Kub
open private cubic_neg cubic_mul cubic_pow_three from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Kub
open private normalizedGaussNormPrime good_sup good_of_le squarefree_step
  normalizedGaussUnit from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCoeff
open private nonzeroIdeals_induction from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Recip
open private generator_spec from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols
open private phase_add phase_integral norm_phase from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols

noncomputable section

def normalizedResidue : ThetaSpec.normalizedResidueType :=
  ThetaSpec.normalizedResidue

def coefficient : ThetaSpec.coefficientType :=
  ThetaSpec.coefficient

private theorem representative_mk (m : Integer) (x : Integer ⧸ principal m) :
    Ideal.Quotient.mk (principal m) (representative m x) = x :=
  Function.rightInverse_surjInv Ideal.Quotient.mk_surjective x

private theorem additive_factor_congr (h : Integer) {c x y : Integer}
    (hc : c ≠ 0) (he : Ideal.Quotient.mk (principal c) x = Ideal.Quotient.mk (principal c) y) :
    phase (embedding (h * x) / embedding c) = phase (embedding (h * y) / embedding c) := by
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp
    ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp he)
  have hx : x = y + c * k := by
    calc
      x = y + (x - y) := by ring
      _ = y + c * k := by rw [hk]
  have hec : embedding c ≠ 0 := fun hz => hc (embedding_injective (hz.trans (map_zero _).symm))
  rw [hx, mul_add, map_add, add_div, phase_add]
  have hcancel : embedding (h * (c * k)) / embedding c = embedding (h * k) := by
    rw [show h * (c * k) = (h * k) * c by ring, map_mul, mul_div_cancel_right₀ _ hec]
  rw [hcancel, phase_integral, mul_one]

private theorem gauss_neg (h : Integer) (c : PrimaryModulus) :
    ZFourierSpec.gaussSum (-h) c = ZFourierSpec.gaussSum h c := by
  unfold ZFourierSpec.gaussSum
  let e : (Integer ⧸ principal c.val) ≃ (Integer ⧸ principal c.val) := Equiv.neg _
  rw [← e.tsum_eq (fun x => cubicSymbol (modulusIdeal c) (representative c.val x) *
    phase (embedding (h * representative c.val x) / embedding c.val))]
  refine tsum_congr fun x => ?_
  have he : Ideal.Quotient.mk (principal c.val) (representative c.val (e x)) =
      Ideal.Quotient.mk (principal c.val) (-representative c.val x) := by
    rw [representative_mk, map_neg, representative_mk]
    rfl
  have hs : cubicSymbol (modulusIdeal c) (representative c.val (e x)) =
      cubicSymbol (modulusIdeal c) (-representative c.val x) :=
    Symbols.symbol_mk_eq 3 (modulusIdeal c) 1 _ _ he
  rw [hs, cubic_neg _ c.property.1 rfl, additive_factor_congr h c.property.2 he]
  rw [mul_neg, neg_mul]

theorem coefficient_even_conditional (hres : residueStatement) : ThetaSpec.evenStatement := by
  intro h hh
  have he : dirichletSeries ThetaSpec.trivial (-h) = dirichletSeries ThetaSpec.trivial h := by
    funext s
    unfold dirichletSeries
    exact tsum_congr fun c => by simp only [dirichletTerm, gauss_neg]
  have ha := (hres.1 ThetaSpec.trivial h hh _).mpr rfl
  rw [← he] at ha
  have hA := (hres.1 ThetaSpec.trivial (-h) (neg_ne_zero.mpr hh) _).mp ha
  rw [d, d, hA]
  simp [elementNorm, normSquared]

/-- A lower-left entry different from zero obstructs invariance of a pure
nonzero constant Fourier term. -/
private theorem not_pure_constant (g : Group) (hg : g.val 1 0 ≠ 0)
    (r : Coordinates → ℂ) (a : ℂ) (ha : a ≠ 0)
    (hinv : ∀ p ∈ upper, r (integralAction g p) = r p)
    (hr : ∀ p ∈ upper, r p = a * (p 2 : ℂ) ^ (2 - criticalParameter)) : False := by
  let c := embedding (g.val 1 0)
  let d := embedding (g.val 1 1)
  have hc : c ≠ 0 := fun he => hg (embedding_injective (he.trans (map_zero _).symm))
  let z := -d / c
  let y : ℝ := 2 / ‖c‖
  have hy : 0 < y := div_pos two_pos (norm_pos_iff.mpr hc)
  let p := CuspSpec.coordinatesAt z y
  have hp : p ∈ upper := hy
  have hgp : integralAction g p ∈ upper :=
    (Hyperbolic.Implementation.actionFormula _ p (embedded_det g) hp).1
  have hheight := Hyperbolic.Implementation.heightFormula _ p (embedded_det g) hp
  change integralAction g p 2 = rowHeight c d p at hheight
  have hz : horizontal p = z := by simp [p, CuspSpec.coordinatesAt, horizontal]
  have hcancel : c * z + d = 0 := by
    dsimp [z]
    field_simp; ring
  have hn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  have hdenom : ‖c‖ ^ 2 * y ^ 2 = 4 := by
    dsimp [y]
    field_simp; norm_num
  rw [rowHeight, hz, hcancel, normSquared, normSquared, norm_zero, zero_pow (by decide),
    zero_add] at hheight
  change _ = y / (‖c‖ ^ 2 * y ^ 2) at hheight
  rw [hdenom] at hheight
  have hh := hinv p hp
  rw [hr _ hgp, hr _ hp, hheight] at hh
  change a * (↑(y / 4) : ℂ) ^ (2 - criticalParameter) =
    a * (↑y : ℂ) ^ (2 - criticalParameter) at hh
  have he := mul_left_cancel₀ ha hh
  have hexp : 2 - criticalParameter = ((2 / 3 : ℝ) : ℂ) := by
    norm_num [criticalParameter]
  rw [hexp, ← Complex.ofReal_cpow (by positivity : 0 ≤ y / 4),
    ← Complex.ofReal_cpow hy.le, Complex.ofReal_inj] at he
  exact (ne_of_lt (Real.rpow_lt_rpow (by positivity : 0 ≤ y / 4)
    (by linarith : y / 4 < y) (by norm_num : (0 : ℝ) < 2 / 3))) he

/-- The scalar law prior to continuation follows by reindexing primitive rows. -/
private theorem series_congruence (ν : Character) (g g₀ : Group)
    (hg : SpecialLinearGroup.map reduce g = SpecialLinearGroup.map reduce g₀)
    {p : Coordinates} (hp : p ∈ upper) (s : ℂ) :
    E ν (integralAction g p) s =
      (W ![-g.val 1 0, g.val 0 0] / W ![-g₀.val 1 0, g₀.val 0 0]) *
        E ν (integralAction g₀ p) s := by
  unfold E series
  rw [← (moveEquiv g⁻¹).tsum_eq (f := fun v =>
    summand (eWeight ν) s v (integralAction g p))]
  rw [← (moveEquiv g₀⁻¹).tsum_eq (f := fun v =>
    summand (eWeight ν) s v (integralAction g₀ p))]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro v
  change summand _ _ (move v g⁻¹) _ = _ * summand _ _ (move v g₀⁻¹) _
  unfold summand kernelTerm
  rw [rowHeight_action _ _ hp, rowHeight_action _ _ hp, move_mul, move_mul,
    inv_mul_cancel, inv_mul_cancel, move_one]
  have hw := Kub.kubota_ratio g g₀ hg v.val v.property
  have hne := W_ne_zero (move v g₀⁻¹).property
  have hW : W (move v g⁻¹).val =
      (W ![-g.val 1 0, g.val 0 0] / W ![-g₀.val 1 0, g₀.val 0 0]) * W (move v g₀⁻¹).val :=
    (div_eq_iff hne).mp hw
  have hv : reduce ((move v g⁻¹).val 0) = reduce ((move v g₀⁻¹).val 0) := by
    have hginv := congrArg Inv.inv hg
    rw [← map_inv, ← map_inv] at hginv
    change reduce (KubSpec.rowMul v.val g⁻¹ 0) = reduce (KubSpec.rowMul v.val g₀⁻¹ 0)
    simp only [KubSpec.rowMul, Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_add, map_mul]
    have he (i : Fin 2) : reduce ((g⁻¹).val i 0) = reduce ((g₀⁻¹).val i 0) :=
      congrArg (fun A : SpecialLinearGroup (Fin 2) KubSpec.Residue => A.val i 0) hginv
    rw [he 0, he 1]
  have hchar : characterValue ν ((move v g⁻¹).val 0) =
      characterValue ν ((move v g₀⁻¹).val 0) := by
    unfold characterValue
    have hprim : IsPrimary ((move v g⁻¹).val 0) ↔ IsPrimary ((move v g₀⁻¹).val 0) := by
      rw [primary_iff, primary_iff]
      change reduceThree (reduce _) = 1 ↔ reduceThree (reduce _) = 1
      rw [hv]
    split_ifs with h₁ h₂ h₂
    · rw [show primaryClass _ h₁ = primaryClass _ h₂ from Subtype.ext hv]
    · exact (h₂ (hprim.mp h₁)).elim
    · exact (h₁ (hprim.mpr h₂)).elim
    · rfl
  rw [eWeight, eWeight, hchar, hW]
  ring

private theorem besselConstant_ne_zero : BesselSpec.B criticalParameter ≠ 0 := by
  have hgam : Complex.Gamma criticalParameter ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by norm_num [criticalParameter, Complex.div_re])
  unfold BesselSpec.B
  refine mul_ne_zero (div_ne_zero ?_ (mul_ne_zero ?_ hgam)) ?_
  · exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  · exact Complex.ofReal_ne_zero.mpr (by positivity)
  · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (by positivity)))

private theorem primary_factor_step {b : Integer} (hb : IsPrimary b) (hu : ¬ IsUnit b) :
    ∃ (q : PrimaryPrime) (a : Integer), IsPrimary a ∧ b = q.val * a ∧ DvdNotUnit a b := by
  have hb₀ : b ≠ 0 := fun hz => primary_not_lambda hb (hz ▸ dvd_zero _)
  obtain ⟨i, hi, hib⟩ := WfDvdMonoid.exists_irreducible_factor hu hb₀
  obtain ⟨q, hq, hqi⟩ := associate_primary i
    (fun hd => primary_not_lambda hb (hd.trans hib))
  have hAssoc := Ideal.span_singleton_eq_span_singleton.mp hqi
  have hqp : Prime q := hAssoc.symm.prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hi)
  obtain ⟨a, ha⟩ := hAssoc.dvd.trans hib
  have ha₀ : a ≠ 0 := fun hz => hb₀ (by simp [ha, hz])
  have hap : IsPrimary a := by
    rw [primary_iff] at hb hq ⊢
    rw [ha, map_mul, hq, one_mul] at hb
    exact hb
  exact ⟨⟨q, hq, hqp⟩, a, hap, ha, ⟨ha₀, q, hqp.not_isUnit, ha.trans (mul_comm _ _)⟩⟩

/-- Apply the cube recursion to an arbitrary primary cube, including cubes
with prime factors already present in the original frequency. -/
private theorem coefficient_primary_cube (hrec : recursionStatement) (ν : Character)
    (b : Integer) (hb : IsPrimary b) {h : Integer} (hh : h ≠ 0) :
    d ν (h * b ^ 3) = (‖embedding b‖ : ℂ) * d ν h := by
  revert hb
  refine wellFounded_dvdNotUnit.induction (C := fun b : Integer => IsPrimary b →
    d ν (h * b ^ 3) = (‖embedding b‖ : ℂ) * d ν h) b ?_
  intro b ih hb
  by_cases hu : IsUnit b
  · have hb₁ : b = 1 := primary_associated_eq hb ZCuspScaleSpec.primaryElements.one_mem
      (associated_one_iff_isUnit.mpr hu)
    simp [hb₁]
  obtain ⟨q, a, ha, hba, hsmaller⟩ := primary_factor_step hb hu
  have hfirst := (hrec ν q (h * a ^ 3)
    (mul_ne_zero hh (pow_ne_zero _ hsmaller.1))).1
  rw [hba, mul_pow, show h * (q.val ^ 3 * a ^ 3) = q.val ^ 3 * (h * a ^ 3) by ring,
    hfirst, ih a hsmaller ha, map_mul, norm_mul, Complex.ofReal_mul]
  ring

private theorem coefficient_of_squarefree_nonzero (hrec : recursionStatement) (ν : Character)
    (h : Integer) (hh : h ≠ 0) (hcop : ∀ q : PrimaryPrime, ¬ q.val ∣ h)
    (n : Integer) (hn : IsPrimary n) (hsq : Squarefree n)
    (hd : d ν (h * n) ≠ 0) : d ν h ≠ 0 := by
  revert hn hsq hd
  refine wellFounded_dvdNotUnit.induction (C := fun n : Integer => IsPrimary n →
    Squarefree n → d ν (h * n) ≠ 0 → d ν h ≠ 0) n ?_
  intro n ih hn hsq hd
  by_cases hu : IsUnit n
  · have he : n = 1 := primary_associated_eq hn ZCuspScaleSpec.primaryElements.one_mem
      (associated_one_iff_isUnit.mpr hu)
    simpa [he] using hd
  obtain ⟨q, a, ha, hna, hsmaller⟩ := primary_factor_step hn hu
  have hqa : ¬ q.val ∣ a := by
    intro hqa
    exact q.property.2.not_isUnit (hsq q.val (by
      rw [hna]
      exact mul_dvd_mul_left q.val hqa))
  have hqh : ¬ q.val ∣ h * a :=
    fun hdiv => ((q.property.2.dvd_mul.mp hdiv).elim (hcop q) hqa)
  have hstep := ((hrec ν q (h * a) (mul_ne_zero hh hsmaller.1)).2 hqh).1
  have hda : d ν (h * a) ≠ 0 := by
    intro hz
    apply hd
    rw [hna, show h * (q.val * a) = q.val * (h * a) by ring, hstep, hz, mul_zero]
  exact ih a hsmaller ha (hsq.squarefree_of_dvd ⟨q.val, hna.trans (mul_comm _ _)⟩) hda

private theorem coprime_primary_ramified_index (u : Integerˣ) (m : ℕ) (q : PrimaryPrime) :
    ¬ q.val ∣ (u : Integer) * ramifiedInteger ^ m := by
  intro hq
  rcases q.property.2.dvd_mul.mp hq with hu | hp
  · exact q.property.2.not_isUnit (isUnit_of_dvd_unit hu u.isUnit)
  · have hram : q.val ∣ ramifiedInteger := q.property.2.dvd_of_dvd_pow hp
    exact primary_not_lambda q.property.1 ((q.property.2.dvd_prime_iff_associated lambda_prime).mp hram).dvd'

private theorem existence_at_ramified_index (hrec : recursionStatement) (hsupp : supportStatement)
    (ν : Character) (hex : ∃ h : Integer, h ≠ 0 ∧ d ν h ≠ 0) :
    ∃ (u : Integerˣ) (m : ℕ), d ν ((u : Integer) * ramifiedInteger ^ m) ≠ 0 := by
  obtain ⟨h, hh, hd⟩ := hex
  have hs : IsSupportedIndex h := by
    by_contra hs
    exact hd (hsupp.1 ν h hh hs)
  obtain ⟨u, m, n, b, hn, hsq, hb, he⟩ := hs
  let a : Integer := (u : Integer) * ramifiedInteger ^ m
  have ha : a ≠ 0 := mul_ne_zero u.ne_zero (pow_ne_zero _ (by decide))
  have hn₀ : n ≠ 0 := fun hz => primary_not_lambda hn (hz ▸ dvd_zero _)
  have hpre : d ν (a * n) ≠ 0 := by
    intro hz
    apply hd
    rw [he, coefficient_primary_cube hrec ν b hb (mul_ne_zero ha hn₀), hz, mul_zero]
  exact ⟨u, m, coefficient_of_squarefree_nonzero hrec ν a ha (coprime_primary_ramified_index u m) n hn hsq hpre⟩


private theorem conj_phase (z : ℂ) : conj (phase z) = phase (-z) := by
  unfold phase trace additivePhase
  rw [neg_div, star_neg, ← neg_add, Complex.neg_re, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf

private theorem conj_bessel (x : ℝ) : conj (BesselSpec.K (1 / 3) x) = BesselSpec.K (1 / 3) x := by
  unfold BesselSpec.K
  rw [map_mul, map_div₀, map_one, map_ofNat, ← integral_conj]
  congr 1
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht₀ : 0 ≤ t := le_of_lt ht
  dsimp only
  rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow ht₀]
  simp only [map_div₀, map_mul, Complex.conj_ofReal]

private theorem conj_mode (h : Integer) (p : Coordinates) :
    conj (ZTranslatesSpec.mode h p) = ZTranslatesSpec.mode (-h) p := by
  unfold ZTranslatesSpec.mode ZTranslatesSpec.frequency
  simp only [map_neg, neg_div, norm_neg, neg_mul, map_mul, Complex.conj_ofReal,
    conj_bessel, conj_phase]

private theorem conj_heightPower {p : Coordinates} (hp : p ∈ upper) :
    conj ((p 2 : ℂ) ^ (2 - criticalParameter)) = (p 2 : ℂ) ^ (2 - criticalParameter) := by
  have hp₀ : 0 ≤ p 2 := le_of_lt hp
  rw [show 2 - criticalParameter = ((2 / 3 : ℝ) : ℂ) by norm_num [criticalParameter],
    ← Complex.ofReal_cpow hp₀, Complex.conj_ofReal]

private def negIndex : ZTranslatesSpec.NonzeroIndex ≃ ZTranslatesSpec.NonzeroIndex where
  toFun h := ⟨-h.val, neg_ne_zero.mpr h.property⟩
  invFun h := ⟨-h.val, neg_ne_zero.mpr h.property⟩
  left_inv h := Subtype.ext (neg_neg h.val)
  right_inv h := Subtype.ext (neg_neg h.val)

private theorem supported_neg {h : Integer} (hh : IsSupportedIndex h) :
    IsSupportedIndex (-h) := by
  obtain ⟨u, m, n, b, hn, hsq, hb, he⟩ := hh
  exact ⟨-u, m, n, b, hn, hsq, hb, by rw [he]; simp⟩

private theorem normalized_translates (r : Coordinates → ℂ) (h₀ : Integer)
    (hnorm : ThetaSpec.normalizingFactor h₀ ≠ 0)
    (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ g : Group, ∃ (c : ℂ) (a : Integer → ℂ),
      ZTranslatesSpec.CoefficientBound C a ∧ ZTranslatesSpec.DerivativesSummable a ∧
      (∀ p ∈ upper, ∀ t : Integer,
        r (integralAction g (translate (KubSpec.level * t) p)) = r (integralAction g p)) ∧
      ∀ p ∈ upper, r (integralAction g p) =
        c * (p 2 : ℂ) ^ (2 - criticalParameter) +
          ∑' h : ZTranslatesSpec.NonzeroIndex, a h.val * ZTranslatesSpec.mode h.val p) :
    ThetaSpec.translatedExpansion (ThetaSpec.normalizedResidue h₀ r) := by
  let w := ThetaSpec.normalizingFactor h₀
  let e : ℂ ≃L[ℝ] ℂ :=
    (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℂ)
      (Units.mk0 w⁻¹ (inv_ne_zero hnorm))).trans Complex.conjCLE
  have he (z : ℂ) : e z = conj (z / w) := by
    change conj (w⁻¹ * z) = _
    rw [div_eq_mul_inv, mul_comm]
  refine ⟨C / ‖w‖, div_nonneg hC (norm_nonneg _), ?_⟩
  intro g
  obtain ⟨c, a, hb, hd, hp, hr⟩ := h g
  let a' : Integer → ℂ := fun h => e (a (-h))
  have ha (h : Integer) (p : Coordinates) :
      a' h * ZTranslatesSpec.mode h p = e (a (-h) * ZTranslatesSpec.mode (-h) p) := by
    rw [show a' h = e (a (-h)) from rfl, he, he, mul_div_right_comm, map_mul, conj_mode, neg_neg]
  refine ⟨e c, a', ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro h hh hs
    change e (a (-h)) = 0
    rw [hb.1 (-h) (neg_ne_zero.mpr hh) (fun hn => hs (by simpa using supported_neg hn)), map_zero]
  · intro u m n b hn hsq hb'
    change ‖e (a (-_))‖ ≤ _
    rw [he, Complex.norm_conj, norm_div]
    have hneg : -((u : Integer) * ramifiedInteger ^ m * n * b ^ 3) =
        ((-u : Integerˣ) : Integer) * ramifiedInteger ^ m * n * b ^ 3 := by simp
    rw [hneg]
    have hle := div_le_div_of_nonneg_right (hb.2 (-u) m n b hn hsq hb') (norm_nonneg w)
    convert hle using 1; ring
  · intro ε hε n
    obtain ⟨M, hM, hder⟩ := hd ε hε n
    let L : ℂ →L[ℝ] ℂ := e.toContinuousLinearMap
    refine ⟨fun h => ‖L‖ * M (negIndex h), (negIndex.summable_iff.mpr hM).mul_left _, ?_⟩
    intro h p hp
    have hcomp : (fun q => a' h.val * ZTranslatesSpec.mode h.val q) =
        e ∘ (fun q => a (negIndex h).val * ZTranslatesSpec.mode (negIndex h).val q) :=
      funext (ha h.val)
    rw [hcomp, e.iteratedFDeriv_comp_left]
    exact (L.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul_of_nonneg_left (hder (negIndex h) p hp) (norm_nonneg L))
  · intro p hp' t
    unfold ThetaSpec.normalizedResidue
    rw [hp p hp' t]
  · intro p hp'
    change conj (r (integralAction g p) / w) = _
    rw [← he, hr p hp', map_add]
    congr 1
    · rw [he, he, mul_div_right_comm, map_mul, conj_heightPower hp']
    · rw [he, ← tsum_div_const, Complex.conj_tsum]
      rw [← negIndex.tsum_eq (f := fun h =>
        conj ((a h.val * ZTranslatesSpec.mode h.val p) / w))]
      apply tsum_congr
      intro h
      exact (he _).symm.trans (ha h.val p).symm

/-- The identity theorem makes the cusp mean numerator independent of the
particular analytic representative. -/
private theorem mean_numerator_unique {F N₁ N₂ : ℂ → ℂ}
    (h₁ : CuspSpec.IsMeanNumerator F N₁) (h₂ : CuspSpec.IsMeanNumerator F N₂) :
    N₁ criticalParameter = N₂ criticalParameter := by
  have hconv : Convex ℝ CuspSpec.continuationDomain :=
    convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear  _
  have hthree : (3 : ℂ) ∈ CuspSpec.continuationDomain := by
    change (7 / 6 : ℝ) < (3 : ℂ).re
    norm_num
  have hcrit : criticalParameter ∈ CuspSpec.continuationDomain := by
    change (7 / 6 : ℝ) < criticalParameter.re
    norm_num [criticalParameter, Complex.div_re]
  apply h₁.1.eqOn_of_preconnected_of_eventuallyEq h₂.1 hconv.isPreconnected hthree _ hcrit
  have hmem : {s : ℂ | 2 < s.re} ∈ 𝓝 (3 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [hmem] with s hs
  exact (h₁.2 s hs).trans (h₂.2 s hs).symm

private theorem nonzero_fourier_coefficient (g : Group) (hg : g.val 1 0 ≠ 0)
    (r : Coordinates → ℂ) (a : ℂ) (ha : a ≠ 0)
    (hinv : ∀ p ∈ upper, r (integralAction g p) = r p)
    (v : Integer → ℂ) (mode : Integer → Coordinates → ℂ)
    (hr : ∀ p ∈ upper, r p = a * (p 2 : ℂ) ^ (2 - criticalParameter) +
      ∑' h : ZTranslatesSpec.NonzeroIndex, v h.val * mode h.val p) :
    ∃ h : Integer, h ≠ 0 ∧ v h ≠ 0 := by
  by_contra hzero
  push Not at hzero
  apply not_pure_constant g hg r a ha hinv
  intro p hp
  have ht : (∑' h : ZTranslatesSpec.NonzeroIndex, v h.val * mode h.val p) = 0 := by
    rw [show (fun h : ZTranslatesSpec.NonzeroIndex => v h.val * mode h.val p) =
      fun _ => 0 from funext fun h => by rw [hzero h.val h.property, zero_mul], tsum_zero]
  rw [hr p hp, ht, add_zero]

private theorem gauss_mul_frequency (π : PrimaryPrime) (h : Integer) (hh : ¬ π.val ∣ h) :
    let c : PrimaryModulus := ⟨π.val, π.property.1, π.property.2.ne_zero⟩
    ZFourierSpec.gaussSum 1 c =
      cubicSymbol (primeIdeal π) h * ZFourierSpec.gaussSum h c := by
  classical
  intro c
  let I := primeIdeal π
  have hI : I.val.IsPrime := Ideal.isPrime_of_prime (Ideal.prime_span_singleton_iff.mpr π.property.2)
  let : (principal π.val).IsMaximal := (Residue.prime_residue I hI).1
  let := Ideal.Quotient.field (principal π.val)
  let f := Ideal.Quotient.mk (principal π.val)
  have hh' : f h ≠ 0 := by
    intro hz
    exact hh (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz))
  let e : (Integer ⧸ principal π.val) ≃ (Integer ⧸ principal π.val) := Equiv.mulLeft₀ (f h) hh'
  unfold ZFourierSpec.gaussSum
  change (∑' x : Integer ⧸ principal π.val, _) = _
  rw [← tsum_mul_left]
  rw [← e.tsum_eq (f := fun x => cubicSymbol (modulusIdeal c) (representative c.val x) *
    phase (embedding ((1 : Integer) * representative c.val x) / embedding c.val))]
  apply tsum_congr
  intro x
  have hrep : f (representative c.val (e x)) = f (h * representative c.val x) := by
    change Ideal.Quotient.mk (principal c.val) (representative c.val (e x)) =
      Ideal.Quotient.mk (principal c.val) (h * representative c.val x)
    rw [representative_mk, map_mul, representative_mk]
    rfl
  have hphase := additive_factor_congr (1 : Integer) c.property.2 hrep
  simp only [one_mul] at hphase ⊢
  rw [hphase]
  have hsym : cubicSymbol (modulusIdeal c) (representative c.val (e x)) =
      cubicSymbol (modulusIdeal c) (h * representative c.val x) :=
    Symbols.symbol_mk_eq 3 (modulusIdeal c) 1 _ _ hrep
  rw [hsym, cubic_mul (modulusIdeal c) c.property.1 rfl]
  change (_ * _) * _ = _ * (_ * _)
  exact mul_assoc _ _ _

private theorem gauss_at_one (π : PrimaryPrime) (M : Finset (Ideal Integer))
    (S : Set (Ideal Integer)) (hgood : CoeffSpec.Good M S (primeIdeal π)) :
    let c : PrimaryModulus := ⟨π.val, π.property.1, π.property.2.ne_zero⟩
    normalizedGaussSum (primeIdeal π) 2 =
      (Real.sqrt (primeNorm π) : ℂ)⁻¹ * ZFourierSpec.gaussSum 1 c := by
  classical
  intro c
  have hgen : normalizedGenerator (primeIdeal π) = π.val := by
    have hprime := primary_associated_eq
      (Eis.normalized_generator_primary (primeIdeal π)
        (good_sup hgood 3 (Or.inr rfl))) π.property.1
    apply hprime
    apply Ideal.span_singleton_eq_span_singleton.mp
    exact (Eis.normalized_generator_spec (primeIdeal π)).1.1
  have : Finite (Integer ⧸ principal π.val) := Symbols.finite_residue (primeIdeal π)
  let fint := Fintype.ofFinite (Integer ⧸ principal π.val)
  rw [@Symbols.normalized_gauss_eq_sum (primeIdeal π) fint 2 (representative π.val)
    (representative_mk π.val), hgen]
  congr 1
  unfold ZFourierSpec.gaussSum
  change (∑ x : Integer ⧸ principal π.val, _) = ∑' x : Integer ⧸ principal π.val, _
  rw [tsum_fintype]
  apply Finset.sum_congr rfl
  intro x _
  rw [(Symbols.symbol_good_powers M S _ hgood.1 hgood.2 _).1, one_mul]
  rfl

private theorem conjugated_prime_step (hrec : recursionStatement)
    (M : Finset (Ideal Integer)) (S : Set (Ideal Integer))
    (π : PrimaryPrime) (hgood : CoeffSpec.Good M S (primeIdeal π))
    (h₀ h : Integer) (hh : h ≠ 0) (hdvd : ¬ π.val ∣ h) :
    ThetaSpec.coefficient h₀ (π.val * h) =
      (cubicSymbol (primeIdeal π) h)⁻¹ * normalizedGaussSum (primeIdeal π) 2 *
        ThetaSpec.coefficient h₀ h := by
  let c : PrimaryModulus := ⟨π.val, π.property.1, π.property.2.ne_zero⟩
  let P := primeIdeal π
  let Q : ℂ := Real.sqrt (primeNorm π)
  let z := ZFourierSpec.gaussSum h c / Q
  let χ := cubicSymbol P h
  have hχ : χ ^ 3 = 1 :=
    cubic_pow_three P π.property.1 rfl (π.property.2.coprime_iff_not_dvd.mpr hdvd).symm
  have hχ₀ : χ ≠ 0 := by
    intro hz
    rw [hz] at hχ
    norm_num at hχ
  have hmul : normalizedGaussSum P 2 = χ * z := by
    rw [gauss_at_one π M S hgood]
    change Q⁻¹ * ZFourierSpec.gaussSum 1 c = _
    rw [gauss_mul_frequency π h hdvd]
    dsimp [z, χ]
    ring
  have hnorm : ‖z‖ = 1 := by
    have hgoodnorm := normalizedGaussNormPrime P
      (Ideal.isPrime_of_prime (Ideal.prime_span_singleton_iff.mpr π.property.2)) hgood
    rw [hmul, norm_mul, Complex.norm_eq_one_of_pow_eq_one hχ (by decide), one_mul] at hgoodnorm
    exact hgoodnorm
  have hconj : conj (z⁻¹) = z := by
    rw [map_inv₀]
    exact inv_eq_of_mul_eq_one_left (by
      rw [RCLike.mul_conj, hnorm]
      simp)
  unfold ThetaSpec.coefficient
  have htriv : characterValue ThetaSpec.trivial π.val = 1 := by
    simp [characterValue, π.property.1, ThetaSpec.trivial]
  rw [((hrec ThetaSpec.trivial π h hh).2 hdvd).1, htriv, inv_one, one_mul]
  change conj ((Q / ZFourierSpec.gaussSum h c * d ThetaSpec.trivial h) /
    d ThetaSpec.trivial h₀) = χ⁻¹ * normalizedGaussSum P 2 *
      conj (d ThetaSpec.trivial h / d ThetaSpec.trivial h₀)
  rw [mul_div_assoc, map_mul, ← inv_div, hconj, hmul, ← mul_assoc, inv_mul_cancel₀ hχ₀, one_mul]

private theorem squarefree_signal (hrec : recursionStatement)
    (M : Finset (Ideal Integer)) (S : Set (Ideal Integer))
    (h₀ h : Integer) (hh : h ≠ 0) (hcop : ∀ q : PrimaryPrime, ¬ q.val ∣ h)
    (N : NonzeroIdeal) (hgood : CoeffSpec.Good M S N) (hsq : CoeffSpec.Squarefree N) :
    ThetaSpec.coefficient h₀ (h * normalizedGenerator N) =
      (cubicSymbol N h)⁻¹ * normalizedGaussSum N 2 * ThetaSpec.coefficient h₀ h := by
  revert hgood hsq
  refine nonzeroIdeals_induction (fun N => CoeffSpec.Good M S N → CoeffSpec.Squarefree N →
    ThetaSpec.coefficient h₀ (h * normalizedGenerator N) =
      (cubicSymbol N h)⁻¹ * normalizedGaussSum N 2 * ThetaSpec.coefficient h₀ h) N ?_ ?_
  · intro I hI hIg _
    have hg : normalizedGenerator I = 1 := by
      refine primary_associated_eq
        (Eis.normalized_generator_primary I (good_sup hIg _ (Or.inr rfl)))
        ZCuspScaleSpec.primaryElements.one_mem (Ideal.span_singleton_eq_span_singleton.mp ?_)
      change principal (normalizedGenerator I) = Ideal.span {(1 : Integer)}
      rw [generator_spec, hI, Ideal.span_singleton_one]
    have hsym : cubicSymbol I h = 1 := Symbols.symbol_unit_denominator 3 I 1 h hI
    rw [hg, mul_one, normalizedGaussUnit I hI, hsym, inv_one, one_mul, one_mul]
  · intro P J K hp hK ih hKg hKsq
    have hPg := good_of_le hKg (hK.symm ▸ Ideal.mul_le_left)
    have hJg := good_of_le hKg (hK.symm ▸ Ideal.mul_le_right)
    obtain ⟨hPsq, hJsq, hPJ⟩ := squarefree_step hp hK hKsq
    let p := normalizedGenerator P
    let j := normalizedGenerator J
    have hp' : IsPrimary p := Eis.normalized_generator_primary P (good_sup hPg _ (Or.inr rfl))
    have hj' : IsPrimary j := Eis.normalized_generator_primary J (good_sup hJg _ (Or.inr rfl))
    have hp₀ : p ≠ 0 := fun hz => primary_not_lambda hp' (hz ▸ dvd_zero _)
    have hj₀ : j ≠ 0 := fun hz => primary_not_lambda hj' (hz ▸ dvd_zero _)
    have hpP : principal p = P.val := generator_spec P
    have hjJ : principal j = J.val := generator_spec J
    have hprime : Prime p := by
      apply Ideal.prime_span_singleton_iff.mp
      apply Ideal.prime_of_isPrime _ _
      · change principal p ≠ ⊥
        rw [hpP]
        exact P.property
      · change (principal p).IsPrime
        rwa [hpP]
    let π : PrimaryPrime := ⟨p, hp', hprime⟩
    have hπP : primeIdeal π = P := Subtype.ext hpP
    have hpj : IsCoprime p j := by
      apply (Ideal.isCoprime_span_singleton_iff p j).mp
      apply Ideal.isCoprime_iff_sup_eq.mpr
      change principal p ⊔ principal j = ⊤
      rwa [hpP, hjJ]
    have hn : ¬ p ∣ h * j := fun hd =>
      (hprime.dvd_mul.mp hd).elim (hcop π) (hprime.coprime_iff_not_dvd.mp hpj)
    have hπgood : CoeffSpec.Good M S (primeIdeal π) := by rwa [hπP]
    have hstep := conjugated_prime_step hrec M S π hπgood
      h₀ (h * j) (mul_ne_zero hh hj₀) hn
    rw [hπP] at hstep
    change ThetaSpec.coefficient h₀ (p * (h * j)) = _ at hstep
    have hN : normalizedGenerator K = p * j := Eis.normalized_generator_mul P J K hK
    have hsym : cubicSymbol K h = cubicSymbol P h * cubicSymbol J h :=
      Symbols.symbol_mul_denominator 3 1 P J K h hK
    rw [hN, show h * (p * j) = p * (h * j) by ring, hstep, ih hJg hJsq,
      cubic_mul P hp' hpP, hsym,
      ZCoeff.gauss_mul M S P J K hPg hJg hPsq hJsq hPJ hK 2,
      (Symbols.symbol_good_powers M S P hPg.1 hPg.2 j).1,
      (Symbols.symbol_good_powers M S J hJg.1 hJg.2 p).1,
      Recip.cubic_reciprocity P J p j hpP hjJ hp' hj' hPJ]
    have hc : cubicSymbol P j ^ 3 = 1 := cubic_pow_three P hp' hpP hpj.symm
    have hinv : (cubicSymbol P j)⁻¹ = cubicSymbol P j * cubicSymbol P j := by
      apply inv_eq_of_mul_eq_one_left
      simpa only [pow_succ, pow_zero, one_mul] using hc
    simp only [_root_.mul_inv_rev]
    rw [hinv]
    ring

private theorem signal_at_ramified_index (hrec : recursionStatement)
    (u : Integerˣ) (m : ℕ) (hnonzero : d ThetaSpec.trivial ((u : Integer) * ramifiedInteger ^ m) ≠ 0) :
    ThetaSpec.signalAt ((u : Integer) * ramifiedInteger ^ m) := by
  intro M S N B hN hsq hB
  let h₀ : Integer := (u : Integer) * ramifiedInteger ^ m
  have hh₀ : h₀ ≠ 0 := mul_ne_zero u.ne_zero (pow_ne_zero _ (by decide))
  have hBN := Eis.normalized_generator_primary B (good_sup hB _ (Or.inr rfl))
  have hNN := Eis.normalized_generator_primary N (good_sup hN _ (Or.inr rfl))
  have hn₀ : normalizedGenerator N ≠ 0 := fun hz => primary_not_lambda hNN (hz ▸ dvd_zero _)
  have hbase : ThetaSpec.coefficient h₀ h₀ = 1 := by
    unfold ThetaSpec.coefficient
    rw [div_self hnonzero, star_one]
  have hcube := coefficient_primary_cube hrec ThetaSpec.trivial _ hBN (mul_ne_zero hh₀ hn₀)
  have hn := squarefree_signal hrec M S h₀ h₀ hh₀ (coprime_primary_ramified_index u m) N hN hsq
  change ThetaSpec.coefficient h₀ (h₀ * normalizedGenerator N * normalizedGenerator B ^ 3) = _
  calc
    _ = (‖embedding (normalizedGenerator B)‖ : ℂ) *
        ThetaSpec.coefficient h₀ (h₀ * normalizedGenerator N) := by
      unfold ThetaSpec.coefficient
      rw [hcube, mul_div_assoc, star_mul,
        show star (‖embedding (normalizedGenerator B)‖ : ℂ) = _ from Complex.conj_ofReal _]
      ring
    _ = _ := by rw [hn, hbase, mul_one, mul_comm]

private theorem conj_infinityMode (h : Integer) (p : Coordinates) :
    conj (ThetaSpec.infinityMode h p) = ThetaSpec.infinityMode (-h) p := by
  unfold ThetaSpec.infinityMode characterAt
  simp only [map_neg, neg_div, norm_neg, neg_mul, map_mul, Complex.conj_ofReal,
    conj_bessel, conj_phase]

private theorem normalized_infinity (heven : ThetaSpec.evenStatement)
    (r : Coordinates → ℂ) (h₀ : Integer) (_hnonzero : d ThetaSpec.trivial h₀ ≠ 0)
    (c : ℂ)
    (hr : ∀ p ∈ upper,
      Summable (fun h : ZTranslatesSpec.NonzeroIndex =>
        (BesselSpec.B criticalParameter * d ThetaSpec.trivial h.val) *
          ThetaSpec.infinityMode h.val p) ∧
      r p = c * (p 2 : ℂ) ^ (2 - criticalParameter) +
        ∑' h : ZTranslatesSpec.NonzeroIndex,
          (BesselSpec.B criticalParameter * d ThetaSpec.trivial h.val) *
            ThetaSpec.infinityMode h.val p) :
    ∀ p ∈ upper,
      Summable (fun h : ZTranslatesSpec.NonzeroIndex =>
        ThetaSpec.coefficient h₀ h.val * ThetaSpec.infinityMode h.val p) ∧
      ThetaSpec.normalizedResidue h₀ r p =
        conj (c / ThetaSpec.normalizingFactor h₀) * (p 2 : ℂ) ^ (2 - criticalParameter) +
          ∑' h : ZTranslatesSpec.NonzeroIndex,
            ThetaSpec.coefficient h₀ h.val * ThetaSpec.infinityMode h.val p := by
  intro p hp
  obtain ⟨hs, hr⟩ := hr p hp
  let w := ThetaSpec.normalizingFactor h₀
  let v := fun h : ZTranslatesSpec.NonzeroIndex =>
    (BesselSpec.B criticalParameter * d ThetaSpec.trivial h.val) * ThetaSpec.infinityMode h.val p
  have ht (h : ZTranslatesSpec.NonzeroIndex) :
      conj (v (negIndex h) / w) = ThetaSpec.coefficient h₀ h.val * ThetaSpec.infinityMode h.val p := by
    change conj ((BesselSpec.B criticalParameter * d ThetaSpec.trivial (-h.val) *
      ThetaSpec.infinityMode (-h.val) p) / w) = _
    rw [heven h.val h.property, mul_div_right_comm, map_mul, conj_infinityMode, neg_neg]
    congr 2
    dsimp [w, ThetaSpec.normalizingFactor, ThetaSpec.coefficient]
    field_simp [besselConstant_ne_zero, _hnonzero]
  have hfun : (fun h => conj (v (negIndex h) / w)) =
      fun h : ZTranslatesSpec.NonzeroIndex =>
        ThetaSpec.coefficient h₀ h.val * ThetaSpec.infinityMode h.val p := funext ht
  refine ⟨?_, ?_⟩
  · rw [← hfun]
    exact negIndex.summable_iff.mpr (Complex.summable_conj.mpr (hs.div_const w))
  · change conj (r p / w) = _
    rw [hr, add_div, map_add]
    congr 1
    · rw [mul_div_right_comm, map_mul, conj_heightPower hp]
    · rw [← hfun, negIndex.tsum_eq (f := fun h => conj (v h / w)), ← Complex.conj_tsum, tsum_div_const]

private theorem normalized_congruence (h₀ : Integer) (r : Coordinates → ℂ)
    (hr : ∀ (g g₀ : Group), SpecialLinearGroup.map reduce g =
        SpecialLinearGroup.map reduce g₀ →
      ∀ p ∈ upper, r (integralAction g p) =
        (W ![-g.val 1 0, g.val 0 0] / W ![-g₀.val 1 0, g₀.val 0 0]) *
          r (integralAction g₀ p)) :
    ThetaSpec.congruenceLaw (ThetaSpec.normalizedResidue h₀ r) := by
  intro g g₀ hg p hp
  unfold ThetaSpec.normalizedResidue
  rw [hr g g₀ hg p hp, mul_div_assoc, star_mul']

private theorem exists_quotient_with_lower_entry :
    ∃ (π : PrimaryPrime) (H : Subgroup Group),
      Geometry H (KubSpec.level * π.val) ∧
      ZContinuationSpec.CommonInvariance ThetaSpec.trivial π H ∧
      Nonempty (VolumeFrame H) ∧ ∃ g ∈ H, g.val 1 0 ≠ 0 := by
  have htwo : Nat.Prime 2 := by decide
  obtain ⟨P, he, hP, _⟩ := (Residue.inert 2 htwo (by decide)).2
  rw [show ((2 : ℕ) : Integer) = 2 by decide] at he
  have hp : Prime (2 : Integer) :=
    Ideal.prime_span_singleton_iff.mp (Ideal.prime_of_isPrime
      (by change principal (2 : Integer) ≠ ⊥; rw [← he]; exact P.property)
      (by change (principal (2 : Integer)).IsPrime; rw [← he]; exact hP.isPrime))
  let π : PrimaryPrime := ⟨-2, (primary_iff _).mpr (by
    rw [← map_one (Ideal.Quotient.mk (principal (3 : Integer))), Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    exact Ideal.mem_span_singleton.mpr ⟨-1, by decide⟩), ((Associated.refl (2 : Integer)).neg_right.prime hp)⟩
  obtain ⟨_, H, _, _, _, _, _, ht, hf, hgeo⟩ := ZQuotient.common_quotient ThetaSpec.trivial π
  let t := KubSpec.level * π.val
  let g := swap * KubSpec.upperShear t * swap⁻¹
  refine ⟨π, H, hgeo, hf, ZEnergy.volume_frame H _ hgeo, g, ht t dvd_rfl swap, ?_⟩
  have ht₀ : t ≠ 0 := mul_ne_zero (by decide) π.property.2.ne_zero
  have hentry : g.val 1 0 = -t := by
    change ((swap * KubSpec.upperShear t * swap⁻¹ : Group) : Matrix (Fin 2) (Fin 2) Integer) 1 0 = -t
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv]
    simp [swap, KubSpec.upperShear, SpecialLinearGroup.coe_mk, Matrix.mul_apply,
      Matrix.adjugate_fin_two, Fin.sum_univ_two]
  rw [hentry]
  exact neg_ne_zero.mpr ht₀

open ZContinuationSpec (continuationDomain convergenceDomain)
open private critical_mem convergence_subset domain_preconnected convergence_open
  frame_quotient_volume residue_map meromorphic_map prism_pullback horizontal_congr_ae
  twistPrism
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFourier
open private projection_on_upper prism_compact integralAction_one integralAction_upper
  horizontal_continuous projection_measurable integralAction_measurable pullback_measure_le lp_pullback
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZHeightTest
open private action_continuousOn from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSpace
open private normalized_cutoff_cover quotientBump quotientBump_compactSupport
  lift_quotientBump_smooth liftReal from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyCore
open private action_of_shear from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZQuotient

local instance (H : Subgroup Group) : MeasurableSpace (OrbitSpace H) := borel _
local instance (H : Subgroup Group) : BorelSpace (OrbitSpace H) := ⟨rfl⟩

private theorem smooth_cutoff_on_compact {H : Subgroup Group} {m : Integer}
    (hg : Geometry H m) {K : Set (OrbitSpace H)} (hK : IsCompact K) :
    ∃ χ : OrbitSpace H → ℂ, SmoothTest χ ∧ EqOn χ (fun _ => 1) K := by
  let : T2Space (OrbitSpace H) := hg.2.2.1.1
  obtain ⟨n, c, b, hb, _, _, hsub, hsum⟩ := normalized_cutoff_cover hg hK
  let ψ (j : Fin n) (x : OrbitSpace H) : ℂ := (quotientBump (c j) (b j) x : ℂ)
  have hc (j : Fin n) : HasCompactSupport (ψ j) :=
    (quotientBump_compactSupport (c j) (hb j).2.1 (hb j).2.2).comp_left Complex.ofReal_zero
  have hsumc (s : Finset (Fin n)) : HasCompactSupport (fun x => ∑ j ∈ s, ψ j x) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact HasCompactSupport.zero (α := OrbitSpace H) (β := ℂ)
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hc j).add ih
  have hs (j : Fin n) : ContDiffOn ℝ ∞ (liftScalar (ψ j)) upper :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (lift_quotientBump_smooth hg.2.2.1 (c j) (hb j).1 (hb j).2.1 (hb j).2.2)).congr
        (fun p hp => by simp [liftScalar, liftReal, hp, ψ])
  refine ⟨fun x => ∑ j, ψ j x, ⟨hsumc _, ?_⟩, ?_⟩
  · exact (ContDiffOn.sum (s := Finset.univ) fun j _ => hs j).congr
      (fun p hp => by simp [liftScalar, hp])
  · intro x hx
    change (∑ j, (quotientBump (c j) (b j) x : ℂ)) = 1
    rw [← Complex.ofReal_sum, hsum x (hsub hx), Complex.ofReal_one]

/-- Transport a translate identity through compact localization and the Laurent residue. -/
private theorem localized_translate_identity
    {ν : Character} {π : PrimaryPrime} {H : Subgroup Group}
    (hg : Geometry H (KubSpec.level * π.val)) (D : VolumeFrame H)
    {r : Coordinates → ℂ} (hr : ZTranslatesSpec.RepresentsResidue D ν π r)
    (g g₀ : Group) (w : ℂ)
    (he : ∀ s ∈ convergenceDomain, ∀ p ∈ upper,
      E ν (integralAction g p) s = w * E ν (integralAction g₀ p) s)
    (Q : PeriodCell) {a b : ℝ} (ha : 0 < a) :
    (fun p => r (integralAction g p)) =ᵐ[prismVolume Q a b]
      fun p => w * r (integralAction g₀ p) := by
  let μ := prismVolume Q a b
  have hpr := prism_compact Q a b
  have hu : prism Q a b ⊆ upper := fun _ h => ha.trans_le h.2.1
  have hproj (j : Group) (p : Coordinates) (hp : p ∈ upper) :
      translatedProjection H j p = project H ⟨integralAction j p, integralAction_upper j hp⟩ :=
    projection_on_upper H _ _
  have hK (j : Group) : IsCompact (translatedProjection H j '' prism Q a b) := by
    apply hpr.image_of_continuousOn
    rw [continuousOn_iff_continuous_domRestrict]
    have hA := (action_continuousOn _ (embedded_det j)).mono hu
    exact (isQuotientMap_quot_mk.continuous.comp
      ((continuousOn_iff_continuous_domRestrict.mp hA).subtype_mk
        (fun p => integralAction_upper j (hu p.property)))).congr
          (fun p => (hproj j p (hu p.property)).symm)
  obtain ⟨χ, hχ, hχ₁⟩ := smooth_cutoff_on_compact hg ((hK g).union (hK g₀))
  have hc (j : Group) : ∃ P : ScalarL2 D →L[ℂ] L2 μ,
      (∀ f, P f =ᵐ[μ] f ∘ translatedProjection H j) ∧
      QuasiMeasurePreserving (translatedProjection H j) μ D.measure := by
    obtain ⟨c, hcn, hle⟩ := pullback_measure_le hg.2.2.1 (frame_quotient_volume hg.2.2.1 D)
      j Q ha isOpen_univ (Set.subset_univ _)
    rw [Measure.restrict_univ] at hle
    have hm : Measurable (translatedProjection H j) :=
      (projection_measurable H).comp (integralAction_measurable j)
    obtain ⟨P, hP⟩ := lp_pullback hm hcn hle
    exact ⟨P, hP, hm, Measure.absolutelyContinuous_of_le_smul hle⟩
  obtain ⟨P, hP, hPm⟩ := hc g
  obtain ⟨P₀, hP₀, hP₀m⟩ := hc g₀
  obtain ⟨⟨F, hF⟩, hR⟩ := hr χ hχ
  obtain ⟨R, hR, rχ, hrχ, hrep⟩ := hR F hF
  let L := P.comp (scalarMap D)
  let L₀ := w • P₀.comp (scalarMap D)
  let Δ := fun s => L (F s) - L₀ (F s)
  have hmer : MeromorphicOn Δ continuationDomain :=
    (meromorphic_map L hF.1).sub (meromorphic_map L₀ hF.1)
  have hpμ : ∀ᵐ p ∂μ, p ∈ prism Q a b := ae_restrict_mem hpr.isClosed.measurableSet
  have heq : Δ =ᶠ[𝓝[≠] (3 : ℂ)] 0 := by
    have h3 : (3 : ℂ) ∈ convergenceDomain := by
      change 2 < (3 : ℂ).re
      norm_num
    filter_upwards [hF.2 _ h3, nhdsWithin_le_nhds (convergence_open.mem_nhds h3)]
      with s hs hs'
    obtain ⟨f, hf, hfχ⟩ := hs
    apply sub_eq_zero.mpr
    apply Lp.ext
    filter_upwards [hP (scalarMap D (F s)), hP₀ (scalarMap D (F s)), hPm.ae_eq_comp hfχ, hP₀m.ae_eq_comp hfχ,
      Lp.coeFn_smul w (P₀ (scalarMap D (F s))), hpμ] with p h₁ h₂ h₃ h₄ hw hp
    change P (scalarMap D (F s)) p = (w • P₀ (scalarMap D (F s))) p
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply] at h₁ h₂ h₃ h₄ hw
    rw [h₁, hw, h₂]
    rw [h₃, h₄]
    change χ (translatedProjection H g p) * f (translatedProjection H g p) =
      w * (χ (translatedProjection H g₀ p) * f (translatedProjection H g₀ p))
    rw [hχ₁ (Or.inl (mem_image_of_mem _ hp)), hχ₁ (Or.inr (mem_image_of_mem _ hp)),
      one_mul, one_mul, hproj g p (hu hp), hproj g₀ p (hu hp), hf, hf]
    change (1 : ℂ) * E ν (integralAction g p) s + 0 * U ν π (integralAction g p) s +
      0 * V ν π (integralAction g p) s =
        w * (1 * E ν (integralAction g₀ p) s + 0 * U ν π (integralAction g₀ p) s +
          0 * V ν π (integralAction g₀ p) s)
    simpa only [one_mul, zero_mul, add_zero] using he s hs' p (hu hp)
  have h3 : (3 : ℂ) ∈ continuationDomain :=
    convergence_subset (by change 2 < (3 : ℂ).re; norm_num)
  have hcrit := meromorphicOrderAt_eq_top_iff.mp
    (hmer.meromorphicOrderAt_eq_top_of_isPreconnected domain_preconnected h3 critical_mem
      (meromorphicOrderAt_eq_top_iff.mpr heq))
  have hL : L R = L₀ R := by
    apply tendsto_nhds_unique (residue_map L hR)
    apply (residue_map L₀ hR).congr'
    exact hcrit.mono (fun s hs => congrArg ((s - criticalParameter) • ·) (sub_eq_zero.mp hs).symm)
  have hLR := Lp.ext_iff.mp hL
  filter_upwards [hLR, hP (scalarMap D R), hP₀ (scalarMap D R),
    Lp.coeFn_smul w (P₀ (scalarMap D R)), hPm.ae_eq_comp hrχ, hP₀m.ae_eq_comp hrχ,
    hpμ] with p h h₁ h₂ hw h₃ h₄ hp
  change P (scalarMap D R) p = (w • P₀ (scalarMap D R)) p at h
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply] at h₁ h₂ h₃ h₄ hw
  rw [h₁, hw, h₂] at h
  change scalarMap D R (translatedProjection H g p) =
    w * scalarMap D R (translatedProjection H g₀ p) at h
  rw [h₃, h₄, hproj g p (hu hp), hproj g₀ p (hu hp), hrep, hrep] at h
  rw [← hproj g p (hu hp), ← hproj g₀ p (hu hp),
    hχ₁ (Or.inl (mem_image_of_mem _ hp)), hχ₁ (Or.inr (mem_image_of_mem _ hp)), one_mul, one_mul] at h
  exact h

private theorem residue_translate_identity
    {ν : Character} {π : PrimaryPrime} {H : Subgroup Group}
    (hg : Geometry H (KubSpec.level * π.val)) (D : VolumeFrame H)
    {r : Coordinates → ℂ} (hr : ZTranslatesSpec.RepresentsResidue D ν π r)
    (hsm : ContinuousOn r upper) (g g₀ : Group) (w : ℂ)
    (he : ∀ s ∈ convergenceDomain, ∀ p ∈ upper,
      E ν (integralAction g p) s = w * E ν (integralAction g₀ p) s) :
    ∀ p ∈ upper, r (integralAction g p) = w * r (integralAction g₀ p) := by
  intro p hp
  let z := horizontal p
  let Q : PeriodCell := ⟨z - (1 + Complex.I), 2, 2 * Complex.I,
    by norm_num [Complex.mul_re, Complex.mul_im]⟩
  let a := p 2 / 2
  let b := p 2 + 1
  have hpa : 0 < p 2 := hp
  have ha : 0 < a := half_pos hpa
  let U := {q : Coordinates | q 0 ∈ Ioo (p 0 - 1) (p 0 + 1) ∧
    q 1 ∈ Ioo (p 1 - 1) (p 1 + 1) ∧ q 2 ∈ Ioo a b}
  have hU : IsOpen U := (isOpen_Ioo.preimage (continuous_apply 0)).inter
    ((isOpen_Ioo.preimage (continuous_apply 1)).inter (isOpen_Ioo.preimage (continuous_apply 2)))
  have hpU : p ∈ U := by
    change _ ∧ _ ∧ p 2 ∈ Ioo a b
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩⟩
  have hsub : U ⊆ prism Q a b := by
    intro q hq
    change _ ∧ _ ∧ q 2 ∈ Ioo a b at hq
    refine ⟨⟨((q 0 - p 0 + 1) / 2, (q 1 - p 1 + 1) / 2), ?_, ?_⟩,
      Ioo_subset_Icc_self hq.2.2⟩
    · obtain ⟨⟨hl, hu⟩, ⟨hl', hu'⟩, _⟩ := hq
      exact ⟨⟨by dsimp; linarith, by dsimp; linarith⟩,
        ⟨by dsimp; linarith, by dsimp; linarith⟩⟩
    · apply Complex.ext <;>
        simp [Q, z, horizontal, Complex.add_re, Complex.sub_re, Complex.mul_re,
           Complex.add_im, Complex.sub_im, Complex.mul_im]
  have hmu : U ⊆ upper := fun _ hq => ha.trans_le (hsub hq).2.1
  have hc (j : Group) : ContinuousOn (fun p => r (integralAction j p)) U :=
    (hsm.comp (action_continuousOn _ (embedded_det j)) (fun _ hp => integralAction_upper j hp)).mono hmu
  exact Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset hsub (localized_translate_identity hg D hr g g₀ w he Q ha))
    hU (hc g) (continuousOn_const.mul (hc g₀)) hpU

private theorem residue_periodic
    {ν : Character} {π : PrimaryPrime} {H : Subgroup Group}
    (hg : Geometry H (KubSpec.level * π.val)) (D : VolumeFrame H)
    {r : Coordinates → ℂ} (hr : ZTranslatesSpec.RepresentsResidue D ν π r)
    (hsm : ContinuousOn r upper) (t : Integer) {p : Coordinates} (hp : p ∈ upper) :
    r (translate t p) = r p := by
  have h := residue_translate_identity hg D hr hsm (KubSpec.upperShear t) 1 1
    (fun s hs q hq => by
      rw [action_of_shear t hq, integralAction_one hq, one_mul]
      exact (ZSeries.periodicity_at_infinity ν).1 s hs q hq t) p hp
  simpa only [action_of_shear t hp, integralAction_one hp, one_mul] using h

private theorem residue_coefficient_ae
    (hres : residueStatement) {ν : Character} {π : PrimaryPrime} {H : Subgroup Group}
    (hg : Geometry H (KubSpec.level * π.val)) (hi : ZContinuationSpec.CommonInvariance ν π H)
    (D : VolumeFrame H) {r : Coordinates → ℂ} (hr : ZTranslatesSpec.RepresentsResidue D ν π r)
    (h : Integer) (hh : h ≠ 0) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (fun y => ∫ z in infinityCell.region, r (CuspSpec.coordinatesAt z y) *
      star (characterAt h z) ∂haar) =ᵐ[volume.restrict (Icc a b)]
      fun y => transform h y criticalParameter * A ν h := by
  obtain ⟨F, F', A₀, A', hA, _, hlocal⟩ := ZFourier.continuation ν π h hh
  have hAeq := (hres.1 ν h hh A₀).mp ⟨F, hA⟩
  subst A₀
  obtain ⟨χ, X, P, R, hχ, hχ₁, hX, hP, hR, hc⟩ := (hlocal H hg hi D).1 a b ha hab
  obtain ⟨S, hS, f, hf, hfp⟩ := (hr χ hχ).2 X hX
  obtain ⟨_, _, hμ⟩ := prism_pullback hg D ha hab
  have hRS : R = P (scalarMap D S) :=
    tendsto_nhds_unique hR (residue_map (P.comp (scalarMap D)) hS)
  have hRr : (R : Coordinates → ℂ) =ᵐ[prismVolume infinityCell a b] r := by
    rw [hRS]
    filter_upwards [hP (scalarMap D S), hμ.ae_eq_comp hf,
      ae_restrict_mem (prism_compact infinityCell a b).isClosed.measurableSet]
      with p hp hs hpr
    have hpu : p ∈ upper := ha.trans_le hpr.2.1
    simp only [Function.comp_apply] at hs
    rw [hp, hs, projection_on_upper H p hpu, hfp, ← projection_on_upper H p hpu,
      hχ₁ (mem_image_of_mem _ hpr), one_mul]
  have he := horizontal_congr_ae h hRr
  have hz (z : ℂ) (y : ℝ) : horizontal (CuspSpec.coordinatesAt z y) = z := by
    simp [horizontal, CuspSpec.coordinatesAt]
  exact ((by simpa only [prismCoefficient, twistPrism, hz] using he :
    (fun y => prismCoefficient a b h R y) =ᵐ[volume.restrict (Icc a b)]
      fun y => ∫ z in infinityCell.region, r (CuspSpec.coordinatesAt z y) *
        star (characterAt h z) ∂haar)).symm.trans hc

open private squarePlane squarePlane_apply cell_integral characterAt_continuous infinityCell_character elementNorm_pos
  argumentScale_pos from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFourier
open private phaseArgument from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZConventions

private theorem additive_integral (u : ℝ) (hu : additivePhase u = 1) :
    (∫ x in Ico (0 : ℝ) 1, additivePhase (u * x)) = if u = 0 then 1 else 0 := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  split_ifs with hz
  · subst u
    simp [additivePhase]
  · let c : ℂ := (2 * Real.pi * u : ℝ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero (by positivity) hz)) Complex.I_ne_zero
    have hexp (x : ℝ) : additivePhase (u * x) = Complex.exp (c * x) := by
      unfold additivePhase
      congr 1
      push_cast [c]
      ring
    simp_rw [hexp]
    rw [integral_exp_mul_complex hc, ← hexp, ← hexp, mul_one, mul_zero, hu]
    simp [additivePhase]

private theorem character_integral (k : Integer) :
    (∫ z in infinityCell.region, characterAt k z ∂haar) = if k = 0 then 1 else 0 := by
  rw [cell_integral, Measure.volume_eq_prod, ← Measure.prod_restrict]
  let α := 2 * (embedding k).im / Real.sqrt 3
  let β := 2 * (embedding k * omega).im / Real.sqrt 3
  have hα : additivePhase α = 1 := by
    unfold α
    rw [← phaseArgument]
    exact phase_integral k
  have hβ : additivePhase β = 1 := by
    unfold β
    rw [← phaseArgument]
    exact (infinityCell_character k).2.2.2.2
  have hsplit (t : ℝ × ℝ) : characterAt k (squarePlane t) =
      additivePhase (α * t.1) * additivePhase (β * t.2) := by
    rw [squarePlane_apply, characterAt, mul_add, phase_add,
      show embedding k * ((t.2 : ℂ) * omega) = embedding k * omega * (t.2 : ℂ) by ring]
    unfold phase α β
    simp only [phaseArgument, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    congr 2 <;> ring
  simp_rw [hsplit]
  rw [integral_prod_mul (fun x : ℝ => additivePhase (α * x)) (fun x : ℝ => additivePhase (β * x)),
    additive_integral α hα, additive_integral β hβ]
  by_cases hk : k = 0
  · subst k
    simp [α, β]
  have hn : ¬ (α = 0 ∧ β = 0) := by
    rintro ⟨hα₀, hβ₀⟩
    have hs : Real.sqrt 3 ≠ 0 := by positivity
    have hi : (embedding k).im = 0 := by
      unfold α at hα₀
      rcases (div_eq_zero_iff.mp hα₀) with h | h
      · exact (mul_eq_zero.mp h).resolve_left two_ne_zero
      · exact (hs h).elim
    have hj : (embedding k * omega).im = 0 := by
      unfold β at hβ₀
      rcases (div_eq_zero_iff.mp hβ₀) with h | h
      · exact (mul_eq_zero.mp h).resolve_left two_ne_zero
      · exact (hs h).elim
    rw [Complex.mul_im, hi, zero_mul, add_zero, Eisenstein.omega_coordinates.2] at hj
    have hre := (mul_eq_zero.mp hj).resolve_right (by positivity)
    exact hk (embedding_injective (by simpa using Complex.ext hre hi))
  by_cases ha : α = 0 <;> by_cases hb : β = 0 <;> simp_all

private theorem character_twist (k h : Integer) (z : ℂ) :
    characterAt k z * star (characterAt h z) = characterAt (k - h) z := by
  change phase (embedding k * z) * conj (phase (embedding h * z)) = phase (embedding (k - h) * z)
  rw [conj_phase, ← phase_add, map_sub, sub_mul, sub_eq_add_neg]

private abbrev cellMeasure := haar.restrict infinityCell.region

private theorem cellMeasure_one : cellMeasure.real univ = 1 := by
  have h := character_integral 0
  simp only [characterAt, map_zero, zero_mul] at h
  have hp : phase 0 = 1 := by simp [phase, trace, additivePhase]
  rw [hp, integral_const] at h
  simpa using congrArg Complex.re (by simpa using h : (cellMeasure.real univ : ℂ) = 1)

private theorem series_character_coefficient {f : ℂ → ℂ} {c : ℂ}
    {v : ZTranslatesSpec.NonzeroIndex → ℂ} (hv : Summable fun k => ‖v k‖)
    (hf : ∀ z, f z = c + ∑' k, v k * characterAt k.val z)
    (h : ZTranslatesSpec.NonzeroIndex) :
    (∫ z in infinityCell.region, f z * star (characterAt h.val z) ∂haar) = v h := by
  let u := cellMeasure
  let : Countable Integer :=
    Function.Injective.countable (f := fun k : Integer => (k.re, k.im))
      (fun _ _ h => QuadraticAlgebra.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  have : IsFiniteMeasureOnCompacts haar := by
    unfold haar
    exact IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top
  have : IsFiniteMeasure u := ⟨by
    change (haar.restrict infinityCell.region) univ < (⊤ : ℝ≥0∞)
    rw [Measure.restrict_apply_univ]
    exact ((isCompact_Icc.prod isCompact_Icc).image (by fun_prop)).measure_lt_top⟩
  let G (k : ZTranslatesSpec.NonzeroIndex) (z : ℂ) := v k * characterAt (k.val - h.val) z
  have hGn (k : ZTranslatesSpec.NonzeroIndex) (z : ℂ) : ‖G k z‖ = ‖v k‖ := by
    simp [G, characterAt, norm_phase]
  have hGi (k : ZTranslatesSpec.NonzeroIndex) : Integrable (G k) u :=
    (integrable_const (‖v k‖)).mono' ((continuous_const.mul (characterAt_continuous _)).aestronglyMeasurable)
      (Eventually.of_forall fun z => (hGn k z).le)
  have hGn' : Summable fun k => ∫ z, ‖G k z‖ ∂u := by
    simp_rw [hGn, integral_const]
    change Summable (fun k => cellMeasure.real univ • ‖v k‖)
    simpa only [cellMeasure_one, one_smul] using hv
  have hsum := hasSum_integral_of_summable_integral_norm hGi hGn'
  have hconst : Integrable (fun z => c * characterAt (-h.val) z) u :=
    (integrable_const ‖c‖).mono'
      ((continuous_const.mul (characterAt_continuous _)).aestronglyMeasurable)
      (Eventually.of_forall fun z => by simp [characterAt, norm_phase])
  have hGc (k : ZTranslatesSpec.NonzeroIndex) : Continuous (G k) :=
    continuous_const.mul (characterAt_continuous _)
  have hsumInt : Integrable (fun z => ∑' k, G k z) u :=
    (integrable_const (∑' k, ‖v k‖)).mono' (Measurable.tsum (fun k => (hGc k).measurable)).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        have hz : (fun k => ‖G k z‖) = fun k => ‖v k‖ := funext fun k => hGn k z
        exact (norm_tsum_le_tsum_norm (hz.symm ▸ hv)).trans_eq (congrArg tsum hz))
  have hf' (z : ℂ) : f z * star (characterAt h.val z) =
      c * characterAt (-h.val) z + ∑' k, G k z := by
    rw [hf, add_mul, ← tsum_mul_right]
    congr 1
    · change c * conj (phase (embedding h.val * z)) = c * phase (embedding (-h.val) * z)
      rw [conj_phase, map_neg, neg_mul]
    · apply tsum_congr
      intro k
      rw [mul_assoc, character_twist]
  simp_rw [hf']
  rw [integral_add hconst hsumInt, ← hsum.tsum_eq, integral_const_mul,
    show (∫ z, characterAt (-h.val) z ∂u) = _ from character_integral (-h.val)]
  simp only [neg_ne_zero.mpr h.property, ite_false, mul_zero, zero_add]
  have hterm (k : ZTranslatesSpec.NonzeroIndex) : (∫ z, G k z ∂u) = if k = h then v k else 0 := by
    change (∫ z, v k * characterAt (k.val - h.val) z ∂u) = _
    rw [integral_const_mul,
      show (∫ z, characterAt (k.val - h.val) z ∂u) = _ from character_integral _]
    by_cases he : k = h
    · simp [he]
    · have he' : k.val ≠ h.val := fun e => he (Subtype.ext e)
      simp [he, sub_ne_zero.mpr he']
  simp_rw [hterm]
  simp

private theorem level_nonzero : embedding KubSpec.level ≠ 0 :=
  fun h => (by decide : KubSpec.level ≠ 0) (embedding_injective (h.trans (map_zero _).symm))

private theorem coordinates_translate (t : Integer) (z : ℂ) (y : ℝ) :
    translate t (CuspSpec.coordinatesAt z y) = CuspSpec.coordinatesAt (z + embedding t) y := by
  ext i
  fin_cases i <;> rfl

private def levelAmplitude (a : Integer → ℂ) (h : Integer) (y : ℝ) : ℂ :=
  a h * ((y : ℂ) * BesselSpec.K (1 / 3) (4 * Real.pi * ‖ZTranslatesSpec.frequency h / lambda‖ * y))

private theorem level_mode_at (a : Integer → ℂ) (h : Integer) (y : ℝ) (z : ℂ) :
    a h * ZTranslatesSpec.mode h (CuspSpec.coordinatesAt z y) =
      levelAmplitude a h y * phase (ZTranslatesSpec.frequency h * z) := by
  simp [ZTranslatesSpec.mode, horizontal, CuspSpec.coordinatesAt, levelAmplitude, mul_assoc]

private theorem amplitudes_summable {a : Integer → ℂ} (ha : ZTranslatesSpec.DerivativesSummable a)
    {y : ℝ} (hy : 0 < y) :
    Summable fun h : ZTranslatesSpec.NonzeroIndex => ‖levelAmplitude a h.val y‖ := by
  obtain ⟨M, hM, hbound⟩ := ha y hy 0
  apply hM.of_nonneg_of_le (fun _ => norm_nonneg _) fun h => ?_
  have hh := hbound h (CuspSpec.coordinatesAt 0 y) le_rfl
  simpa only [norm_iteratedFDeriv_zero, level_mode_at, norm_mul, norm_phase, mul_one] using hh

private theorem frequency_scale (h : Integer) (z : ℂ) :
    ZTranslatesSpec.frequency h * (embedding KubSpec.level * z) = embedding h * z := by
  unfold ZTranslatesSpec.frequency
  rw [← mul_assoc, div_mul_cancel₀ _ level_nonzero]

private theorem levelIndex_nonzero (h : ZTranslatesSpec.NonzeroIndex) :
    KubSpec.level * h.val ≠ 0 := mul_ne_zero (by decide) h.property

private def levelIndex (h : ZTranslatesSpec.NonzeroIndex) : ZTranslatesSpec.NonzeroIndex :=
  ⟨KubSpec.level * h.val, levelIndex_nonzero h⟩

private theorem levelIndex_injective : Function.Injective levelIndex := by
  intro i j h
  exact Subtype.ext (mul_left_cancel₀ (by decide : KubSpec.level ≠ 0) (congrArg Subtype.val h))

private theorem frequency_levelIndex (h : ZTranslatesSpec.NonzeroIndex) :
    ZTranslatesSpec.frequency (levelIndex h).val = embedding h.val := by
  unfold ZTranslatesSpec.frequency levelIndex
  rw [map_mul, mul_comm, mul_div_cancel_right₀ _ level_nonzero]

/-- The full lattice period kills the extra level frequencies by character orthogonality. -/
private theorem infinity_from_level {r : Coordinates → ℂ} {c : ℂ} {a : Integer → ℂ}
    (ha : ZTranslatesSpec.DerivativesSummable a)
    (hr : ∀ p ∈ upper, r p = c * (p 2 : ℂ) ^ (2 - criticalParameter) +
      ∑' h : ZTranslatesSpec.NonzeroIndex, a h.val * ZTranslatesSpec.mode h.val p)
    (hperiod : ∀ t : Integer, ∀ p ∈ upper, r (translate t p) = r p)
    {y : ℝ} (hy : 0 < y) :
    (∀ z : ℂ, r (CuspSpec.coordinatesAt z y) = c * (y : ℂ) ^ (2 - criticalParameter) +
       ∑' h : ZTranslatesSpec.NonzeroIndex, levelAmplitude a (levelIndex h).val y * characterAt h.val z) ∧
    Summable (fun h : ZTranslatesSpec.NonzeroIndex => ‖levelAmplitude a (levelIndex h).val y‖) := by
  let v (h : ZTranslatesSpec.NonzeroIndex) := levelAmplitude a h.val y
  have hv : Summable fun h => ‖v h‖ := amplitudes_summable ha hy
  have hz (z : ℂ) : r (CuspSpec.coordinatesAt z y) =
      c * (y : ℂ) ^ (2 - criticalParameter) +
        ∑' h : ZTranslatesSpec.NonzeroIndex, v h * phase (ZTranslatesSpec.frequency h.val * z) := by
    have h := hr (CuspSpec.coordinatesAt z y) (show CuspSpec.coordinatesAt z y ∈ upper from hy)
    have hy₂ : CuspSpec.coordinatesAt z y 2 = y := rfl
    simpa only [level_mode_at, hy₂] using h
  have hp (t : Integer) (h : ZTranslatesSpec.NonzeroIndex) :
      v h = v h * phase (ZTranslatesSpec.frequency h.val * embedding t) := by
    let F := fun z => r (CuspSpec.coordinatesAt (embedding KubSpec.level * z) y)
    let u := fun k : ZTranslatesSpec.NonzeroIndex =>
      v k * phase (ZTranslatesSpec.frequency k.val * embedding t)
    have hFu (z : ℂ) : F z = c * (y : ℂ) ^ (2 - criticalParameter) +
        ∑' k : ZTranslatesSpec.NonzeroIndex, u k * characterAt k.val z := by
      change r (CuspSpec.coordinatesAt _ y) = _
      rw [← hperiod t _ (show CuspSpec.coordinatesAt (embedding KubSpec.level * z) y ∈ upper from hy),
        coordinates_translate, hz]
      congr 1
      apply tsum_congr
      intro k
      rw [mul_add, phase_add, frequency_scale]
      unfold u characterAt
      ring
    have hvF (z : ℂ) : F z = c * (y : ℂ) ^ (2 - criticalParameter) +
        ∑' k : ZTranslatesSpec.NonzeroIndex, v k * characterAt k.val z := by
      simpa only [F, frequency_scale, characterAt] using hz (embedding KubSpec.level * z)
    have huu : Summable fun k => ‖u k‖ := by simpa [u, norm_mul, norm_phase] using hv
    exact (series_character_coefficient hv hvF h).symm.trans (series_character_coefficient huu hFu h)
  have hzero (k : ZTranslatesSpec.NonzeroIndex) (hk : k ∉ range levelIndex) : v k = 0 := by
    by_contra hvk
    have hlat : ZTranslatesSpec.frequency k.val ∈ lattice := (phase_dual _).mp (by
      rintro w ⟨t, rfl⟩
      exact mul_left_cancel₀ hvk (by simpa only [mul_one] using (hp t k).symm))
    obtain ⟨t, ht⟩ := hlat
    have he : KubSpec.level * t = k.val := by
      apply embedding_injective
      rw [map_mul, ht, ZTranslatesSpec.frequency, mul_comm, div_mul_cancel₀ _ level_nonzero]
    exact hk ⟨⟨t, fun h => k.property (by simpa [h] using he.symm)⟩, Subtype.ext he⟩
  refine ⟨fun z => ?_, hv.comp_injective levelIndex_injective⟩
  rw [hz]
  congr 1
  let f := fun k : ZTranslatesSpec.NonzeroIndex => v k * phase (ZTranslatesSpec.frequency k.val * z)
  change ∑' k, f k = _
  rw [← levelIndex_injective.tsum_eq (f := f) (fun k hk => by by_contra h; exact hk (by simp [f, hzero k h]))]
  simp only [f, v, frequency_levelIndex, characterAt]

private theorem infinity_residue_expansion
    (hres : residueStatement) {π : PrimaryPrime} {H : Subgroup Group}
    (hg : Geometry H (KubSpec.level * π.val))
    (hi : ZContinuationSpec.CommonInvariance ThetaSpec.trivial π H)
    (D : VolumeFrame H) {r : Coordinates → ℂ}
    (hr : ZTranslatesSpec.RepresentsResidue D ThetaSpec.trivial π r)
    (hs : ContinuousOn r upper) (a : Integer → ℂ) (N : ℂ → ℂ)
    (hN : CuspSpec.IsMeanNumerator (CuspSpec.average ThetaSpec.trivial .base 1 1) N)
    (ha : ZTranslatesSpec.DerivativesSummable a)
    (hex : ∀ p ∈ upper, r (integralAction 1 p) =
      N criticalParameter * (p 2 : ℂ) ^ (2 - criticalParameter) +
        ∑' h : ZTranslatesSpec.NonzeroIndex, a h.val * ZTranslatesSpec.mode h.val p) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ p ∈ upper,
      Summable (fun h : ZTranslatesSpec.NonzeroIndex =>
        (BesselSpec.B criticalParameter * d ThetaSpec.trivial h.val) * ThetaSpec.infinityMode h.val p) ∧
      r p = c * (p 2 : ℂ) ^ (2 - criticalParameter) +
        ∑' h : ZTranslatesSpec.NonzeroIndex,
          (BesselSpec.B criticalParameter * d ThetaSpec.trivial h.val) * ThetaSpec.infinityMode h.val p := by
  obtain ⟨N', hN', hne⟩ := Cusp.nonzero_residue_at_infinity ThetaSpec.trivial 1 zero_lt_one
  let c := N criticalParameter
  have hc : c ≠ 0 := fun h => hne ((mean_numerator_unique hN hN').symm.trans h)
  have hf {y : ℝ} (hy : 0 < y) :=
    infinity_from_level (c := c) ha
      (fun p hp => by simpa only [integralAction_one hp] using hex p hp)
      (fun t p hp => residue_periodic hg D hr hs t hp) hy
  have hm (h : ZTranslatesSpec.NonzeroIndex) (y : ℝ) :
      levelAmplitude a (levelIndex h).val y =
        a (levelIndex h).val * ((y : ℂ) *
          BesselSpec.K (1 / 3) (4 * Real.pi * ‖embedding h.val / lambda‖ * y)) := by
    rw [levelAmplitude, frequency_levelIndex]
  have hcoeff (h : ZTranslatesSpec.NonzeroIndex) :
      a (levelIndex h).val = BesselSpec.B criticalParameter * d ThetaSpec.trivial h.val := by
    have he := residue_coefficient_ae hres hg hi D hr h.val h.property
      (a := 1) (b := 2) zero_lt_one (by norm_num)
    obtain ⟨y, hy, hyc⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (μ := (volume : Measure ℝ)) (s := Icc 1 2) (by rw [Real.volume_Icc]; norm_num) he
    have hyp : 0 < y := zero_lt_one.trans_le hy.1
    have hc' := series_character_coefficient (hf hyp).2 (hf hyp).1 h
    have hw : (y : ℂ) *
          BesselSpec.K (1 / 3) (4 * Real.pi * ‖embedding h.val / lambda‖ * y) ≠ 0 := by
      have hK := Bessel.positivity (1 / 3 : ℝ) _ (mul_pos (argumentScale_pos h.property) hyp)
      have hKne : BesselSpec.K (1 / 3) (4 * Real.pi * ‖embedding h.val / lambda‖ * y) ≠ 0 := by
        intro hz
        apply (ne_of_gt hK.1)
        rw [show ((1 / 3 : ℝ) : ℂ) = 1 / 3 by norm_num]
        exact congrArg Complex.re hz
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hyp.ne') hKne
    apply mul_right_cancel₀ hw
    change (∫ z in infinityCell.region, r (CuspSpec.coordinatesAt z y) *
      star (characterAt h.val z) ∂haar) = transform h.val y criticalParameter * A ThetaSpec.trivial h.val at hyc
    rw [← hm, ← hc', hyc, transform, d]
    have hpow : (criticalParameter - 1) / 2 = ((1 / 6 : ℝ) : ℂ) := by
      norm_num [criticalParameter]
    rw [hpow, show criticalParameter - 1 = (1 / 3 : ℂ) by norm_num [criticalParameter],
      ← Complex.ofReal_cpow (elementNorm_pos h.property).le]
    ring
  refine ⟨c, hc, fun p hp => ?_⟩
  have hcoords : CuspSpec.coordinatesAt (horizontal p) (p 2) = p := by
    ext i
    fin_cases i <;> simp [CuspSpec.coordinatesAt, horizontal]
  have hfm (h : ZTranslatesSpec.NonzeroIndex) :
      levelAmplitude a (levelIndex h).val (p 2) * characterAt h.val (horizontal p) =
        (BesselSpec.B criticalParameter * d ThetaSpec.trivial h.val) *
          ThetaSpec.infinityMode h.val p := by
    rw [hm, hcoeff, ThetaSpec.infinityMode, mul_assoc]
  refine ⟨?_, ?_⟩
  · have h := ((hf (show 0 < p 2 from hp)).2).of_norm_bounded
      (f := fun h => levelAmplitude a (levelIndex h).val (p 2) * characterAt h.val (horizontal p))
      (fun h => by simp [characterAt, norm_phase])
    simpa only [hfm] using h
  · simpa only [hcoords, hfm] using (hf (show 0 < p 2 from hp)).1 (horizontal p)

/-- Normalize the smooth Eisenstein residue at a nonzero ramified frequency. -/
theorem construction_conditional (hrec : recursionStatement) (hsupp : supportStatement)
    (hres : residueStatement) (hexp : ZTranslatesSpec.expansionStatement) :
    ThetaSpec.constructionStatement := by
  have heven := coefficient_even_conditional hres
  obtain ⟨C, hC, hexp⟩ := hexp
  have hsome : ∃ h : Integer, h ≠ 0 ∧ d ThetaSpec.trivial h ≠ 0 := by
    obtain ⟨π, H, hH, hHinv, ⟨D⟩, g, hgH, hg⟩ := exists_quotient_with_lower_entry
    obtain ⟨r, hr, hsm, hinv, htr⟩ := hexp ThetaSpec.trivial π H hH hHinv D
    obtain ⟨N, a, hN, _, ha, _, he⟩ := htr 1
    obtain ⟨c, hc, hb⟩ :=
      infinity_residue_expansion hres hH hHinv D hr hsm.continuousOn a N hN ha he
    obtain ⟨h, hh, hne⟩ := nonzero_fourier_coefficient g hg r c hc (hinv g hgH)
      (fun h => BesselSpec.B criticalParameter * d ThetaSpec.trivial h)
      ThetaSpec.infinityMode (fun p hp => (hb p hp).2)
    exact ⟨h, hh, fun hd => hne (by rw [hd, mul_zero])⟩
  obtain ⟨u, m, hd⟩ := existence_at_ramified_index hrec hsupp ThetaSpec.trivial hsome
  let h₀ : Integer := (u : Integer) * ramifiedInteger ^ m
  have hh₀ : h₀ ≠ 0 := mul_ne_zero u.ne_zero (pow_ne_zero _ (by decide))
  have hnorm : ThetaSpec.normalizingFactor h₀ ≠ 0 := mul_ne_zero besselConstant_ne_zero hd
  refine ⟨u, m, hh₀, hd, hnorm, signal_at_ramified_index hrec u m hd, ?_⟩
  intro π H hH hHinv D
  obtain ⟨r, hr, hsm, _, htr⟩ := hexp ThetaSpec.trivial π H hH hHinv D
  obtain ⟨N, a, hN, _, ha, _, he⟩ := htr 1
  obtain ⟨c, hc, hb⟩ :=
    infinity_residue_expansion hres hH hHinv D hr hsm.continuousOn a N hN ha he
  refine ⟨r, conj (c / ThetaSpec.normalizingFactor h₀), hr, ?_, ?_, ?_, ?_, ?_⟩
  · exact (map_ne_zero (starRingEnd ℂ)).mpr (div_ne_zero hc hnorm)
  · unfold ThetaSpec.normalizedResidue
    exact Complex.conjCLE.contDiff.comp_contDiffOn (hsm.div_const _)
  · exact normalized_infinity heven r h₀ hd c hb
  · exact normalized_translates r h₀ hnorm C hC fun g => by
      obtain ⟨N, a, _, hba, hda, hpa, hra⟩ := htr g
      exact ⟨N criticalParameter, a, hba, hda, hpa, hra⟩
  · apply normalized_congruence h₀ r
    intro g g₀ hg
    exact residue_translate_identity hH D hr hsm.continuousOn g g₀ _
      (fun s _ p hp => series_congruence ThetaSpec.trivial g g₀ hg hp s)

theorem coefficient_even : ThetaSpec.evenStatement :=
  coefficient_even_conditional ZRecursion.residue_spec

theorem construction : ThetaSpec.constructionStatement :=
  construction_conditional ZRecursion.coefficient_recursion ZRecursion.coefficient_support
    ZRecursion.residue_spec ZTranslates.translated_expansion

end

end LocalUniformity.Eisenstein.Theta
