import MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.BesselSignedSymbols
import MathGenome.Internal.HarmonicAnalysis01.AN06.Multipliers.Mihlin
import MathGenome.Internal.HarmonicAnalysis01.AN06.Multipliers.TemperedAgreement
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.FunctionSpaces.BesselSquareEstimates
import MathGenome.Internal.FourierSobolev.P102.U3.RandomSignMoments
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! The random-sign square estimates for the Bessel potential proof. -/

open MeasureTheory
open scoped ENNReal NNReal BigOperators ContDiff

namespace AN06.FunctionSpaces

open AN06.Fourier
open AN06.Fourier.Tempered (regularLp regularLp_injective regularLp_toLp multiplier)
open AN06.Multipliers.Mihlin (Exponent StrongOperator HasL2Symbol Agrees SymbolBound)
open P102.U3.RandomSigns

noncomputable section

abbrev besselSquare := @Specs.AN06.FunctionSpaces.besselSquare

private theorem compactMultiplier_agreement {d : ℕ} (hd : 1 ≤ d) (p : Exponent)
    {m : Euclidean d → ℂ} (hs : ContDiff ℝ ∞ m) (hc : HasCompactSupport m)
    {T : L2 d →L[ℂ] L2 d} {R : StrongOperator d p}
    (hT : HasL2Symbol T m) (hR : Agrees T p R) :
    ∀ g, regularLp (R g) = multiplier m (regularLp g) :=
  AN06.Multipliers.TemperedAgreement.agreement hd p.one_lt p.lt_top
    (hc.hasTemperateGrowth hs) (hs.continuous.bounded_above_of_compact_support hc) hT hR

private theorem signedSum_ae {d : ℕ} {p : Exponent} {J : Type} [Fintype J]
    (u : J → Lp ℂ p.val (volume : Measure (Euclidean d))) (σ : Cube J) :
    ((∑ j, (sign (σ j) : ℂ) • u j : Lp ℂ p.val volume) : Euclidean d → ℂ) =ᵐ[volume]
      fun x => signedSum (fun j => u j x) σ := by
  classical
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h := eventuallyEq_sum (s := Finset.univ) fun j _ =>
    Lp.coeFn_smul (sign (σ j) : ℂ) (u j)
  filter_upwards [h] with x hx
  simpa only [signedSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hx

open Classical in
private theorem lowerMoment_enorm {J : Type} [Fintype J] {q c : ℝ} (hq : 0 < q)
    (hc : 0 < c) (a : J → ℂ) (h : c * energy a ^ (q / 2) ≤ moment a q) :
    ENNReal.ofReal c * (∑ j, ‖a j‖ₑ ^ (2 : ℕ)) ^ (q / 2) ≤
      (Fintype.card (Cube J) : ℝ≥0∞)⁻¹ * ∑ σ : Cube J, ‖signedSum a σ‖ₑ ^ q := by
  have hcard : 0 < (Fintype.card (Cube J) : ℝ) := by exact_mod_cast Fintype.card_pos
  have h' := ENNReal.ofReal_le_ofReal h
  rw [moment, Fintype.expect_eq_sum_div_card, ENNReal.ofReal_div_of_pos hcard,
    ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_rpow_of_nonneg (energy_nonneg a) (by positivity),
    ENNReal.ofReal_sum_of_nonneg (fun σ _ => Real.rpow_nonneg (norm_nonneg _) _)] at h'
  simpa only [energy, ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg ‖a j‖),
    ENNReal.ofReal_pow (norm_nonneg _) 2, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le,
    ofReal_norm, div_eq_mul_inv, mul_comm] using h'

private theorem finiteSquare_lintegral {d : ℕ} {p : Exponent} {J : Type} [Fintype J]
    {c : ℝ} (hc : 0 < c) (hq : 0 < p.val.toReal)
    (hK : ∀ a : J → ℂ, c * energy a ^ (p.val.toReal / 2) ≤ moment a p.val.toReal)
    (u : J → Lp ℂ p.val (volume : Measure (Euclidean d))) (B : ℝ≥0∞)
    (hB : ∀ σ : Cube J,
      (∫⁻ x, ‖signedSum (fun j => u j x) σ‖ₑ ^ p.val.toReal ∂volume) ≤ B) :
    (∫⁻ x, (∑ j, ‖u j x‖ₑ ^ (2 : ℕ)) ^ (p.val.toReal / 2) ∂volume) ≤
      (ENNReal.ofReal c)⁻¹ * B := by
  classical
  let q := p.val.toReal
  let F : Cube J → Euclidean d → ℝ≥0∞ := fun σ x =>
    ‖signedSum (fun j => u j x) σ‖ₑ ^ q
  have hF (σ : Cube J) : Measurable (F σ) := by
    apply Measurable.pow_const
    apply Measurable.enorm
    exact Finset.measurable_sum _ fun j _ =>
      measurable_const.mul (Lp.stronglyMeasurable (u j)).measurable
  let card : ℝ≥0∞ := Fintype.card (Cube J)
  have hcard0 : card ≠ 0 := by
    dsimp only [card]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Cube J) ≠ 0)
  have hcardtop : card ≠ ⊤ := ENNReal.natCast_ne_top _
  have hbound : ENNReal.ofReal c *
      (∫⁻ x, (∑ j, ‖u j x‖ₑ ^ (2 : ℕ)) ^ (q / 2) ∂volume) ≤ B := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc
      _ ≤ ∫⁻ x, card⁻¹ * ∑ σ, F σ x ∂volume :=
        lintegral_mono fun x => lowerMoment_enorm hq hc _ (hK (fun j => u j x))
      _ = card⁻¹ * ∑ σ, ∫⁻ x, F σ x ∂volume := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun σ _ => hF σ),
          lintegral_finsetSum _ fun σ _ => hF σ]
      _ ≤ card⁻¹ * ∑ _σ : Cube J, B :=
        mul_le_mul_right (Finset.sum_le_sum fun σ _ => hB σ) _
      _ = B := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← mul_assoc, ENNReal.inv_mul_cancel hcard0 hcardtop, one_mul]
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
    using mul_le_mul_right hbound (ENNReal.ofReal c)⁻¹

private theorem square_le_of_signedSum {d : ℕ} {p : Exponent} {c : ℝ} (hc : 0 < c)
    (hK : ∀ (J : Type) [Fintype J] (a : J → ℂ),
      c * energy a ^ (p.val.toReal / 2) ≤ moment a p.val.toReal)
    (u : ℕ → Lp ℂ p.val (volume : Measure (Euclidean d))) (D : ℝ≥0∞)
    (hD : ∀ (S : Finset ℕ) (σ : Cube S), ‖∑ j : S, (sign (σ j) : ℂ) • u j‖ₑ ≤ D) :
    eLpNorm (besselSquare fun j x => u j x) p.val volume ≤
      ((ENNReal.ofReal c)⁻¹ ^ (1 / p.val.toReal)) * D := by
  classical
  let q := p.val.toReal
  have hp0 : p.val ≠ 0 := (zero_lt_one.trans p.one_lt).ne'
  have hq : 0 < q := ENNReal.toReal_pos hp0 p.lt_top.ne
  let A : ℕ → Euclidean d → ℝ≥0∞ := fun n x =>
    ∑ j ∈ Finset.range n, ‖u j x‖ₑ ^ (2 : ℕ)
  have hA (n : ℕ) : Measurable (A n) :=
    Finset.measurable_sum _ fun j _ => (Lp.stronglyMeasurable (u j)).measurable.enorm.pow_const _
  have hmono : Monotone (fun n x => A n x ^ (q / 2)) := by
    intro m n hmn x
    exact ENNReal.rpow_le_rpow
      (Finset.sum_le_sum_of_subset (Finset.range_mono hmn)) (by positivity)
  have hpoint (x : Euclidean d) : besselSquare (fun j x => u j x) x =
      (⨆ n, A n x) ^ (1 / 2 : ℝ) := by
    simp only [besselSquare, Specs.AN06.FunctionSpaces.besselSquare, ENNReal.tsum_eq_iSup_nat, A]
  have hmeas : Measurable (besselSquare fun j x => u j x) := by
    rw [show (besselSquare fun j x => u j x) = fun x => (⨆ n, A n x) ^ (1 / 2 : ℝ)
      from funext hpoint]
    exact (Measurable.iSup hA).pow_const _
  have hintegral :
      (∫⁻ x, (besselSquare (fun j x => u j x) x) ^ q ∂volume) ≤
        (ENNReal.ofReal c)⁻¹ * D ^ q := by
    have hpowers (x : Euclidean d) : besselSquare (fun j x => u j x) x ^ q =
        ⨆ n, A n x ^ (q / 2) := by
      rw [hpoint, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * q = q / 2 by ring]
      exact map_iSup (ENNReal.orderIsoRpow (q / 2) (by positivity)) (fun n => A n x)
    rw [lintegral_congr hpowers]
    rw [lintegral_iSup (fun n => (hA n).pow_const _) hmono]
    apply iSup_le
    intro n
    have hf := finiteSquare_lintegral hc hq (hK (Finset.range n))
      (fun j : Finset.range n => u j) (D ^ q) (by
        intro σ
        let v : Lp ℂ p.val (volume : Measure (Euclidean d)) :=
          ∑ j : Finset.range n, (sign (σ j) : ℂ) • u j
        have hEq := signedSum_ae (fun j : Finset.range n => u j) σ
        have hInt : (∫⁻ x, ‖v x‖ₑ ^ q ∂volume) = ‖v‖ₑ ^ q := by
          rw [Lp.enorm_def, eLpNorm_eq_eLpNorm' hp0 p.lt_top.ne (Lp.aestronglyMeasurable v)]
          exact lintegral_rpow_enorm_eq_rpow_eLpNorm' hq
        change (∫⁻ x, ‖signedSum (fun j : Finset.range n => u j x) σ‖ₑ ^ q ∂volume) ≤ D ^ q
        have heqInt : (∫⁻ x, ‖v x‖ₑ ^ q ∂volume) =
            ∫⁻ x, ‖signedSum (fun j : Finset.range n => u j x) σ‖ₑ ^ q ∂volume :=
          lintegral_congr_ae (hEq.fun_comp fun z : ℂ => ‖z‖ₑ ^ q)
        rw [← heqInt, hInt]
        exact ENNReal.rpow_le_rpow (hD (Finset.range n) σ) hq.le)
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) hf
    congr 1
    exact (Finset.sum_coe_sort (Finset.range n) (fun j => ‖u j x‖ₑ ^ (2 : ℕ))).symm
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 p.lt_top.ne hmeas.aestronglyMeasurable]
  change (∫⁻ x, (besselSquare (fun j x => u j x) x) ^ q ∂volume) ^ (1 / q) ≤ _
  refine (ENNReal.rpow_le_rpow hintegral (by positivity : 0 ≤ 1 / q)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq.ne', ENNReal.rpow_one]

private theorem multiplier_weightedSum {d : ℕ} {J : Type} [Fintype J]
    (m : J → Euclidean d → ℂ) (hm : ∀ j, (m j).HasTemperateGrowth)
    (ε : J → ℂ) (u : Tempered.Distribution d) :
    multiplier (fun ξ => ∑ j, ε j * m j ξ) u = ∑ j, ε j • multiplier (m j) u := by
  classical
  change TemperedDistribution.fourierMultiplierCLM ℂ
    (fun ξ => ∑ j, (ε j • m j) ξ) u = _
  have hsmul (j : J) : (ε j • m j).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (ε j)).smul (hm j)
  rw [TemperedDistribution.fourierMultiplierCLM_sum ℂ (fun j _ => hsmul j),
    sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [TemperedDistribution.fourierMultiplierCLM_smul (hm j),
    smul_apply]
  rfl

private theorem isRealization_of_agreement {d : ℕ} (p : Exponent) {m : Euclidean d → ℂ}
    (hm : m.HasTemperateGrowth) {T : L2 d →L[ℂ] L2 d} {R : StrongOperator d p}
    (hT : HasL2Symbol T m) (hR : Agrees T p R)
    (hreg : ∀ g, regularLp (R g) = multiplier m (regularLp g)) :
    Specs.AN06.FunctionSpaces.IsBesselSquareRealization p m R := by
  refine ⟨⟨T, hT, hR⟩, hreg, ?_⟩
  intro h
  apply regularLp_injective
  rw [hreg, regularLp_toLp, regularLp_toLp]
  exact TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq hm h

private theorem signedOperator_apply {d : ℕ} {p : Exponent} {S : Finset ℕ}
    (m : ℕ → Euclidean d → ℂ) (hm : ∀ j, (m j).HasTemperateGrowth)
    (R : ℕ → StrongOperator d p)
    (hR : ∀ j g, regularLp (R j g) = multiplier (m j) (regularLp g))
    (σ : Cube S) (U : StrongOperator d p)
    (hU : ∀ g, regularLp (U g) =
      multiplier (fun ξ => ∑ j : S, (sign (σ j) : ℂ) * m j ξ) (regularLp g))
    (g : Lp ℂ p.val (volume : Measure (Euclidean d))) :
    U g = ∑ j : S, (sign (σ j) : ℂ) • R j g := by
  apply regularLp_injective
  calc
    regularLp (U g) = multiplier (fun ξ => ∑ j : S, (sign (σ j) : ℂ) * m j ξ)
        (regularLp g) := hU g
    _ = ∑ j : S, (sign (σ j) : ℂ) • multiplier (m j) (regularLp g) :=
      multiplier_weightedSum (fun j : S => m j) (fun j => hm j)
        (fun j => (sign (σ j) : ℂ)) (regularLp g)
    _ = regularLp (∑ j : S, (sign (σ j) : ℂ) • R j g) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, hR]

private theorem signedSymbol_bounds {d : ℕ} {m : ℕ → Euclidean d → ℂ} {A : ℝ}
    (hsigned : ∀ (S : Finset ℕ) (ε : ℕ → ℝ), (∀ j ∈ S, |ε j| ≤ 1) →
      let b := fun ξ => ∑ j ∈ S, (ε j : ℂ) * m j ξ
      ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ SymbolBound b A)
    (S : Finset ℕ) (σ : Cube S) :
    let b := fun ξ => ∑ j : S, (sign (σ j) : ℂ) * m j ξ
    ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ SymbolBound b A := by
  let ε : ℕ → ℝ := fun j => if hj : j ∈ S then sign (σ ⟨j, hj⟩) else 0
  have hε (j : ℕ) (hj : j ∈ S) : |ε j| ≤ 1 := by
    simp only [ε, dite_eq_left hj, sign]
    split <;> norm_num
  have heq : (fun ξ => ∑ j ∈ S, (ε j : ℂ) * m j ξ) =
      fun ξ => ∑ j : S, (sign (σ j) : ℂ) * m j ξ := by
    funext ξ
    rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro j _
    rw [show ε j = sign (σ j) by simp [ε, j.property]]
  simpa only [heq] using hsigned S ε hε

private theorem square_le_of_uniform_signed_norm {d : ℕ} {p : Exponent}
    (R : ℕ → StrongOperator d p) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hnorm : ∀ (S : Finset ℕ) (σ : Cube S) (g : Lp ℂ p.val (volume : Measure (Euclidean d))),
      ‖∑ j : S, (sign (σ j) : ℂ) • R j g‖ₑ ≤ B * ‖g‖ₑ) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ g : Lp ℂ p.val (volume : Measure (Euclidean d)),
      eLpNorm (besselSquare fun j x => R j g x) p.val volume ≤ (C : ℝ≥0∞) * ‖g‖ₑ := by
  have hp0 : p.val ≠ 0 := (zero_lt_one.trans p.one_lt).ne'
  have hq : 0 < p.val.toReal := ENNReal.toReal_pos hp0 p.lt_top.ne
  obtain ⟨c, _, hc, _, hK⟩ := randomSignMoments p.val.toReal hq
  let K := (ENNReal.ofReal c)⁻¹ ^ (1 / p.val.toReal)
  have hKtop : K ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.inv_ne_top.mpr ((ENNReal.ofReal_pos.mpr hc).ne'))
  let C : ℝ≥0 := 1 + (K * B).toNNReal
  have hC : K * B ≤ (C : ℝ≥0∞) := by
    rw [ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_toNNReal (ENNReal.mul_ne_top hKtop hB)]
    exact le_add_of_nonneg_left zero_le
  have hCpos : 0 < C := zero_lt_one.trans_le (le_add_of_nonneg_right zero_le)
  refine ⟨C, hCpos, fun g => ?_⟩
  have hk (J : Type) [Fintype J] (a : J → ℂ) :
      c * energy a ^ (p.val.toReal / 2) ≤ moment a p.val.toReal := (hK J a).1
  have hsquare := square_le_of_signedSum (d := d) (p := p) hc hk
    (fun j => R j g) (B * ‖g‖ₑ) (fun S σ => hnorm S σ g)
  exact hsquare.trans (by
    change K * (B * ‖g‖ₑ) ≤ (C : ℝ≥0∞) * ‖g‖ₑ
    rw [← mul_assoc]
    exact mul_le_mul_left hC _)

private theorem squareEstimate_of_uniformMihlin {d : ℕ} (hd : 1 ≤ d) (p : Exponent)
    (m : ℕ → Euclidean d → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hsigned : ∀ (S : Finset ℕ) (ε : ℕ → ℝ), (∀ j ∈ S, |ε j| ≤ 1) →
      let b := fun ξ => ∑ j ∈ S, (ε j : ℂ) * m j ξ
      ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ SymbolBound b A) :
    ∃ (C : ℝ≥0) (R : ℕ → StrongOperator d p), 0 < C ∧
      (∀ j, Specs.AN06.FunctionSpaces.IsBesselSquareRealization p (m j) (R j)) ∧
      ∀ g : Lp ℂ p.val (volume : Measure (Euclidean d)),
        eLpNorm (besselSquare fun j x => R j g x) p.val volume ≤ (C : ℝ≥0∞) * ‖g‖ₑ := by
  classical
  obtain ⟨Cp, hCp⟩ := AN06.Multipliers.Mihlin.mihlin d hd
  have hsingle (j : ℕ) : ContDiff ℝ ∞ (m j) ∧ HasCompactSupport (m j) ∧ SymbolBound (m j) A := by
    simpa using hsigned {j} (fun _ => 1) (by simp)
  have hgrowth (j : ℕ) := (hsingle j).2.1.hasTemperateGrowth (hsingle j).1
  have hrealization (j : ℕ) : ∃ (R : StrongOperator d p),
      Specs.AN06.FunctionSpaces.IsBesselSquareRealization p (m j) R := by
    obtain ⟨T, hT, _, R, _, hR, _⟩ := hCp (m j) A (hsingle j).2.2
    have hreg := compactMultiplier_agreement hd p (hsingle j).1 (hsingle j).2.1 hT (hR p)
    exact ⟨R p, isRealization_of_agreement p (hgrowth j) hT (hR p) hreg⟩
  choose R hR using hrealization
  let B := ENNReal.ofReal ((Cp p : ℝ) * A)
  have hnorm (S : Finset ℕ) (σ : Cube S) (g : Lp ℂ p.val (volume : Measure (Euclidean d))) :
      ‖∑ j : S, (sign (σ j) : ℂ) • R j g‖ₑ ≤ B * ‖g‖ₑ := by
    let b : Euclidean d → ℂ := fun ξ => ∑ j : S, (sign (σ j) : ℂ) * m j ξ
    obtain ⟨hs, hcs, hb⟩ := signedSymbol_bounds hsigned S σ
    obtain ⟨T, hT, _, U, hU, hAgree, _⟩ := hCp b A hb
    have hreg := compactMultiplier_agreement hd p hs hcs hT (hAgree p)
    rw [← signedOperator_apply m hgrowth R (fun j => (hR j).2.1) σ (U p) hreg g]
    have hn := ((U p).le_opNorm g).trans
      (mul_le_mul_of_nonneg_right (hU p) (norm_nonneg g))
    have hnn := ENNReal.ofReal_le_ofReal hn
    rw [ENNReal.ofReal_mul (mul_nonneg (NNReal.coe_nonneg (Cp p)) hA)] at hnn
    simpa only [ofReal_norm] using hnn
  obtain ⟨C, hC, hb⟩ := square_le_of_uniform_signed_norm R (B := B) ENNReal.ofReal_ne_top hnorm
  exact ⟨C, R, hC, hR, hb⟩

/-- Both multiplier families satisfy the full square estimate, with the same
constant and with their canonical distributional and Schwartz actions. -/
theorem besselSquareEstimates : Specs.AN06.FunctionSpaces.besselSquareEstimatesType := by
  intro d hd χ s p
  obtain ⟨A, hA, hs⟩ := besselSignedSymbols hd χ s
  obtain ⟨Cm, M, hCm, hM, hm⟩ :=
    squareEstimate_of_uniformMihlin hd p (besselDyadicSymbol χ s) hA
      (fun S ε hε => (hs S ε hε).1)
  obtain ⟨Cn, N, _, hN, hn⟩ :=
    squareEstimate_of_uniformMihlin hd p (besselReproducingSymbol χ s) hA
      (fun S ε hε => (hs S ε hε).2)
  refine ⟨max Cm Cn, M, N, hCm.trans_le (le_max_left _ _), fun j => ⟨hM j, hN j⟩, fun g => ?_⟩
  exact ⟨(hm g).trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr (le_max_left _ _)) _),
    (hn g).trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr (le_max_right _ _)) _)⟩

end

end AN06.FunctionSpaces
