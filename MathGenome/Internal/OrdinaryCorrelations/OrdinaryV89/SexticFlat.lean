import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticFlat
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticRows
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticLargeSieve
import Batteries.Tactic.OpenPrivate

namespace OrdinaryV89.SexticFlat

open LocalUniformity.Eisenstein LocalUniformity.Eisenstein.CompletedSpec
open SexticIdealSizes.Spec (elementsUpTo idealBand)
open SexticSieveDefs.Spec (columnsValue)
open SexticRemoveSixth.Spec (SieveData)
open scoped BigOperators

open private symbol_mul_and_norm from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Rows

noncomputable section

private theorem norm_one_le (n : NonzeroIdeal) : 1 ≤ (idealNorm n : ℝ) := by
  exact_mod_cast ZCount.ideal_norm_pos n

private theorem valid_empty {moduli S} (h : ValidExclusions moduli S) :
    ValidExclusions ∅ S := by
  refine ⟨by simp, h.2.1, h.2.2.1, fun P hP hprime hbad => h.2.2.2 P hP hprime ?_⟩
  exact (by simpa using hbad : 2 ∈ P ∨ 3 ∈ P).imp id Or.inl

private def rowEquiv (H : ℝ) : SexticRows.RowIndex H ≃ elementsUpTo H where
  toFun k := ⟨k.val.val, k.val.property, k.property.2⟩
  invFun k := ⟨⟨k.val, k.property.1⟩,
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (by
      simpa using embedding_injective.ne k.property.1)), k.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private abbrev TestColumns (S : Set (Ideal Integer)) (I : CompactRatios) (Y : ℝ) :=
  {n : SquarefreeGoodIdeal S // n.val.val ∈ idealBand I.lower I.upper Y}

private def bandEmbedding {S I Y} :
    TestColumns S I Y ↪ idealBand I.lower I.upper Y :=
  ⟨fun n => ⟨n.val.val.val, n.property⟩,
    fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext (congrArg
      (fun b : idealBand I.lower I.upper Y => b.val) h)))⟩

private def columnEmbedding {S I Y} : TestColumns S I Y ↪ columnsValue S (I.upper * Y) :=
  ⟨fun n => ⟨n.val.val.val, n.val.val.property,
    fun P => (n.val.property P).trans_lt (by decide), n.property.2⟩,
    fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext (congrArg
      (fun b : columnsValue S (I.upper * Y) => b.val) h)))⟩

private theorem supported_column {I : CompactRatios} (V : Test I) (Y : PositiveScale)
    (n : NonzeroIdeal) (h : V.val ((idealNorm n : ℝ) / Y.val) ≠ 0) :
    n ∈ idealBand I.lower I.upper Y.val := by
  have hb := V.property.2 h
  exact ⟨(le_div_iff₀ Y.property).mp hb.1, (div_le_iff₀ Y.property).mp hb.2⟩

private def columnWeight {moduli S} (data : ResidueData moduli S) (ξ : ResidueCharacter data)
    (f : GoodIdeal S) {I : CompactRatios} (V : Test I) (Y : PositiveScale)
    (n : SquarefreeGoodIdeal S) : ℂ :=
  let v : FixedSpec.PrimaryResidues data.modulus data.three_dvd :=
    Classical.epsilon (FixedSpec.Represents n.val.val)
  CoeffSpec.aValue n.val.val * ξ (Additive.ofMul v) *
    sexticSymbol n.val.val (normalizedGenerator f.val ^ 4) *
    V.val ((idealNorm n.val.val : ℝ) / Y.val) / (Real.sqrt (idealNorm n.val.val : ℝ) : ℂ)

private theorem pSummand_eq {moduli S} (data : ResidueData moduli S)
    (ξ : ResidueCharacter data) (k : NonzeroElement) (f : GoodIdeal S)
    {I : CompactRatios} (V : Test I) (Y : PositiveScale) (n : SquarefreeGoodIdeal S) :
    SexticRows.pSummand data ξ k f V Y n =
      columnWeight data ξ f V Y n * sexticSymbol n.val.val k.val := by
  obtain ⟨v, hv⟩ := (ZFixed.representatives moduli S data.modulus data.three_dvd
    data.valid data.admissible).2.1 n.val.val n.val.property
  have he := Classical.epsilon_spec ⟨v, hv⟩
  rw [SexticRows.pSummand, SexticRows.psi_on_representative data ξ k f n.val _ he,
    (symbol_mul_and_norm ⟨data.valid, n.val.property⟩).1]
  unfold columnWeight
  ring

private theorem weight_sq_le {moduli S} (data : ResidueData moduli S) (ξ : ResidueCharacter data)
    (f : GoodIdeal S) {I : CompactRatios} (V : Test I) (Y : PositiveScale)
    (hV : SexticRows.TestBound V) (n : SquarefreeGoodIdeal S) :
    ‖columnWeight data ξ f V Y n‖ ^ 2 ≤ (idealNorm n.val.val : ℝ)⁻¹ := by
  let : Finite (FixedSpec.PrimaryResidues data.modulus data.three_dvd) :=
    (ZFixed.representatives moduli S data.modulus data.three_dvd data.valid data.admissible).1
  let : Finite (Additive (FixedSpec.PrimaryResidues data.modulus data.three_dvd)) :=
    inferInstanceAs (Finite (FixedSpec.PrimaryResidues data.modulus data.three_dvd))
  have hq := (zero_lt_one (α := ℝ)).trans_le (norm_one_le n.val.val)
  have hv := (SexticRows.testBound_iff_iteratedDeriv V).mp hV 0 (by decide)
    ((idealNorm n.val.val : ℝ) / Y.val)
  simp only [iteratedDeriv_zero] at hv
  unfold columnWeight
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    div_pow, Real.sq_sqrt hq.le]
  simp only [norm_mul, ZCoeff.a_norm moduli S n.val.val ⟨data.valid, n.val.property⟩ n.property,
    AddChar.norm_apply, one_mul]
  rw [inv_eq_one_div]
  apply div_le_div_of_nonneg_right _ hq.le
  exact pow_le_one₀ (by positivity)
    ((mul_le_of_le_one_left (norm_nonneg _)
      ((symbol_mul_and_norm ⟨data.valid, n.val.property⟩).2 _)).trans hv)

private theorem sum_map_eq {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    (e : α ↪ β) (g : β → M) (hg : ∀ b, (¬ ∃ a, e a = b) → g b = 0) :
    (∑ b, g b) = ∑ a, g (e a) := by
  classical
  rw [← Finset.sum_map]
  symm
  exact Finset.sum_subset (Finset.subset_univ _) fun b _ hb =>
    hg b (fun ⟨a, ha⟩ => hb (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, ha⟩))

private theorem sum_map_le {α β : Type*} [Fintype α] [Fintype β]
    (e : α ↪ β) (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    (∑ a, g (e a)) ≤ ∑ b, g b := by
  classical
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => hg b

private theorem pairing_sq_le {α : Type*} [Fintype α] (c p : α → ℂ)
    (hc : (∑ k, ‖c k‖ ^ 2) ≤ 1) :
    ‖∑ k, c k * p k‖ ^ 2 ≤ ∑ k, ‖p k‖ ^ 2 := by
  calc
    _ ≤ (∑ k, ‖c k‖ * ‖p k‖) ^ 2 := by
      simp only [← norm_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ (∑ k, ‖c k‖ ^ 2) * (∑ k, ‖p k‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc
        (Finset.sum_nonneg fun k _ => sq_nonneg ‖p k‖)

private theorem band_sieve {moduli S} (data : ResidueData moduli S)
    (ξ : ResidueCharacter data) (I : CompactRatios) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : ℝ) (f : GoodIdeal S) (V : Test I) (Y : PositiveScale)
      (c : SexticRows.RowIndex H → ℂ),
      1 ≤ H → SexticRows.TestBound V → SexticRows.CoefficientBound H c →
      ‖SexticRows.rowPairing data ξ f V Y H c‖ ^ 2 ≤
        C * (2 * H * (I.upper * Y.val)) ^ δ * Spec.flatTerms H (I.upper * Y.val) := by
  classical
  obtain ⟨C, hC, hsieve⟩ :=
    (SexticLargeSieve.all_rows S (valid_empty data.valid)).2 δ hδ
  obtain ⟨M, hM, hband⟩ := SexticIdealSizes.band_reciprocal I.lower I.upper
    I.lower_pos I.lower_le_upper
  refine ⟨C * M, mul_pos hC hM, fun H f V Y c hH hV hc => ?_⟩
  let B := I.upper * Y.val
  have hBpos : 0 < B := mul_pos (I.lower_pos.trans_le I.lower_le_upper) Y.property
  by_cases hB : 1 ≤ B
  · let A := TestColumns S I Y.val
    let e : A ↪ columnsValue S B := columnEmbedding
    let : Fintype (columnsValue S B) := (SexticSieveDefs.columns_finite S B).fintype
    let : Fintype A := Fintype.ofInjective e e.injective
    let : Fintype (idealBand I.lower I.upper Y.val) :=
      ((ZCount.ideals_up_to_finite B).subset (fun _ h => h.2)).fintype
    let : Fintype (SexticRows.RowIndex H) := Fintype.ofFinite _
    let : Fintype (elementsUpTo H) := Fintype.ofEquiv _ (rowEquiv H)
    let w (n : A) := columnWeight data ξ f V Y n.val
    let z : columnsValue S B → ℂ := Function.extend e w 0
    have hzw (n : A) : z (e n) = w n := e.injective.extend_apply _ _ _
    have hz0 (b : columnsValue S B) (hb : ¬ ∃ a, e a = b) : z b = 0 :=
      Function.extend_apply' _ _ _ hb
    have hmass : (∑ᶠ b : columnsValue S B, ‖z b‖ ^ 2) ≤ M := by
      rw [finsum_eq_sum_of_fintype, sum_map_eq e _ (fun b hb => by simp [hz0 b hb])]
      simp only [hzw]
      calc
        _ ≤ ∑ n : A, (idealNorm n.val.val.val : ℝ)⁻¹ :=
          Finset.sum_le_sum fun n _ => weight_sq_le data ξ f V Y hV n.val
        _ ≤ ∑ j : idealBand I.lower I.upper Y.val, (idealNorm j.val : ℝ)⁻¹ :=
          sum_map_le (bandEmbedding : A ↪ _) (fun b => (idealNorm b.val : ℝ)⁻¹)
            (fun _ => by positivity)
        _ ≤ M := by simpa only [finsum_eq_sum_of_fintype] using hband Y.val Y.property
    have hrow (k : NonzeroElement) :
        SexticRows.P data ξ k f V Y =
          ∑ᶠ b : columnsValue S B, z b * sexticSymbol b.val k.val := by
      rw [finsum_eq_sum_of_fintype, sum_map_eq e _ (fun b hb => by simp [hz0 b hb])]
      let j : A ↪ SquarefreeGoodIdeal S := ⟨Subtype.val, Subtype.val_injective⟩
      change (∑' n, SexticRows.pSummand data ξ k f V Y n) = _
      rw [tsum_eq_sum (s := Finset.univ.map j), Finset.sum_map]
      · refine Finset.sum_congr rfl fun n _ => ?_
        rw [pSummand_eq, hzw]
        rfl
      · intro n hn
        have h0 : V.val ((idealNorm n.val.val : ℝ) / Y.val) = 0 := by
          by_contra h
          exact hn (Finset.mem_map.mpr
            ⟨⟨n, supported_column V Y n.val.val h⟩, Finset.mem_univ _, rfl⟩)
        simp [SexticRows.pSummand, h0]
    have hhc : (∑ k : SexticRows.RowIndex H, ‖c k‖ ^ 2) ≤ 1 := by
      change (∑' k : SexticRows.RowIndex H, ‖c k‖ ^ 2) ≤ 1 at hc
      simpa only [tsum_fintype] using hc
    calc
      _ ≤ ∑ k : SexticRows.RowIndex H, ‖SexticRows.P data ξ k.val f V Y‖ ^ 2 := by
        simpa only [SexticRows.rowPairing, tsum_fintype] using
          pairing_sq_le c (fun k => SexticRows.P data ξ k.val f V Y) hhc
      _ = ∑ᶠ k : elementsUpTo H, ‖∑ᶠ b : columnsValue S B, z b * sexticSymbol b.val k.val‖ ^ 2 := by
        simp only [hrow, finsum_eq_sum_of_fintype]
        exact (rowEquiv H).sum_comp
          (fun k : elementsUpTo H => ‖∑ b : columnsValue S B, z b * sexticSymbol b.val k.val‖ ^ 2)
      _ ≤ C * (2 * H * B) ^ δ *
          (Spec.flatTerms H B * ∑ᶠ b : columnsValue S B, ‖z b‖ ^ 2) :=
        hsieve (⟨(H, B), z⟩ : SieveData S) hH hB
      _ ≤ _ := by
        change _ ≤ (C * M) * (2 * H * B) ^ δ * Spec.flatTerms H B
        rw [show C * M * (2 * H * B) ^ δ * Spec.flatTerms H B =
          C * (2 * H * B) ^ δ * (Spec.flatTerms H B * M) by ring]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hmass (by unfold Spec.flatTerms; positivity))
          (by positivity)
  · have hz (k : NonzeroElement) : SexticRows.P data ξ k f V Y = 0 := by
      change (∑' n, SexticRows.pSummand data ξ k f V Y n) = 0
      have hz' (n : SquarefreeGoodIdeal S) : SexticRows.pSummand data ξ k f V Y n = 0 := by
        have h0 : V.val ((idealNorm n.val.val : ℝ) / Y.val) = 0 := by
          by_contra h
          exact hB ((norm_one_le n.val.val).trans (supported_column V Y n.val.val h).2)
        simp [SexticRows.pSummand, h0]
      simp [hz']
    simp only [SexticRows.rowPairing, hz, mul_zero, tsum_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    unfold Spec.flatTerms
    positivity

private theorem scale_power {a x x' p : ℝ} (ha : 1 ≤ a) (hx : 0 ≤ x)
    (hx' : 0 ≤ x') (h : x' ≤ a * x) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    x' ^ p ≤ a * x ^ p := by
  have ha₀ : 0 ≤ a := zero_le_one.trans ha
  calc
    _ ≤ (a * x) ^ p := Real.rpow_le_rpow hx' h hp
    _ = a ^ p * x ^ p := Real.mul_rpow ha₀ hx
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ha hp')
      (Real.rpow_nonneg hx _)

private theorem scale_terms {a b H H' Y Y' : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hH : 0 ≤ H) (hY : 0 ≤ Y)
    (hH' : 0 ≤ H') (hY' : 0 ≤ Y') (hHle : H' ≤ a * H) (hYle : Y' ≤ b * Y) :
    Spec.flatTerms H' Y' ≤ (a * b) * Spec.flatTerms H Y := by
  have ha₀ : 0 ≤ a := zero_le_one.trans ha
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  have hHpow (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :=
    scale_power ha hH hH' hHle hp hp'
  have hYpow (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :=
    scale_power hb hY hY' hYle hp hp'
  have h₁ : H' ≤ (a * b) * H := hHle.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hH hb) ha₀)
  have h₂ := mul_le_mul hYle (hHpow (1 / 6) (by norm_num) (by norm_num))
    (Real.rpow_nonneg hH' _) (mul_nonneg hb₀ hY)
  have h₃ := mul_le_mul (hHpow (5 / 6) (by norm_num) (by norm_num))
    (hYpow (1 / 3) (by norm_num) (by norm_num))
    (Real.rpow_nonneg hY' _) (by positivity)
  have h₄ := mul_le_mul (hHpow (1 / 3) (by norm_num) (by norm_num))
    (hYpow (5 / 6) (by norm_num) (by norm_num))
    (Real.rpow_nonneg hY' _) (by positivity)
  unfold Spec.flatTerms
  exact (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄).trans_eq (by ring)

theorem flat : Spec.flatStatement := by
  intro moduli S data ξ I ratios hUpper ε hε
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C, hC, h⟩ := band_sieve data ξ I hδ
  let U := max 1 I.upper
  let J := max 1 hUpper
  have hU : 1 ≤ U := le_max_left _ _
  have hJ : 1 ≤ J := le_max_left _ _
  have hU₀ : 0 < U := zero_lt_one.trans_le hU
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ
  refine ⟨C * (2 * J * U) ^ δ * U, by positivity, ?_⟩
  intro D R F H f V Y c hr hV hY hc
  obtain ⟨hD, hR, hF, _, _, hhUpper, hH, hHle⟩ := hr
  have hD₀ : 0 < D := by linarith
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hF₀ : 0 < F := zero_lt_one.trans_le hF
  have hyD : Y.val ≤ D := hY.trans (by
    change D / R / F ≤ D
    exact (div_le_self (by positivity) hF).trans (div_le_self hD₀.le hR))
  have hHD : H ≤ J * D := hHle.trans (mul_le_mul (le_max_right _ _)
    (div_le_self hD₀.le (one_le_pow₀ hR)) (by positivity) hJ₀.le)
  have hB₀ : 0 ≤ I.upper * Y.val :=
    mul_nonneg (I.lower_pos.trans_le I.lower_le_upper).le Y.property.le
  have hB : I.upper * Y.val ≤ U * Y.val :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) Y.property.le
  have hfac : (2 * H * (I.upper * Y.val)) ^ δ ≤ (2 * J * U) ^ δ * D ^ ε := by
    calc
      _ ≤ (2 * (J * D) * (U * D)) ^ δ :=
        Real.rpow_le_rpow (by positivity)
          (mul_le_mul (mul_le_mul_of_nonneg_left hHD (by norm_num))
            (hB.trans (mul_le_mul_of_nonneg_left hyD hU₀.le)) hB₀ (by positivity)) hδ.le
      _ = _ := by
        rw [show 2 * (J * D) * (U * D) = (2 * J * U) * D ^ (2 : ℝ) by
          rw [Real.rpow_two]; ring, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hD₀.le]
        congr 1
        congr 1
        dsimp [δ]
        ring
  have hterm := scale_terms (a := 1) (b := U) le_rfl hU (zero_le_one.trans hH)
    Y.property.le (zero_le_one.trans hH) hB₀ (by simp) hB
  simp only [one_mul] at hterm
  change ‖SexticRows.rowPairing data ξ f.val V Y H c‖ ^ 2 ≤ _
  calc
    _ ≤ C * (2 * H * (I.upper * Y.val)) ^ δ * Spec.flatTerms H (I.upper * Y.val) :=
      h H f.val V Y c hH hV hc
    _ ≤ (C * ((2 * J * U) ^ δ * D ^ ε)) * (U * Spec.flatTerms H Y.val) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hfac hC.le) hterm
        (by unfold Spec.flatTerms; positivity) (by positivity)
    _ = _ := by ring

private theorem factor_power_le {D R F₁ p q : ℝ}
    (hD : 1 ≤ D) (hR : 1 ≤ R) (hF₁ : 1 ≤ F₁)
    (hlarge : D ^ (1 / 100 : ℝ) ≤ max R F₁)
    (hpq : p + q = 7 / 6) (hp : 1 / 3 ≤ 2 * p + q - 1) (hq : 1 / 3 ≤ q) :
    (D / R ^ 2) ^ p * (D / R / F₁) ^ q ≤
      (D / R) * D ^ (1 / 6 - 1 / 300 : ℝ) := by
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hF₀ : 0 < F₁ := zero_lt_one.trans_le hF₁
  have hden : D ^ (1 / 300 : ℝ) ≤ R ^ (2 * p + q - 1) * F₁ ^ q := by
    calc
      _ = (D ^ (1 / 100 : ℝ)) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_mul hD₀.le]
        norm_num
      _ ≤ (max R F₁) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hlarge (by norm_num)
      _ ≤ _ := by
        rcases le_total R F₁ with h | h
        · rw [max_eq_right h]
          exact (Real.rpow_le_rpow_of_exponent_le hF₁ hq).trans
            (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hR (by linarith)))
        · rw [max_eq_left h]
          exact (Real.rpow_le_rpow_of_exponent_le hR hp).trans
            (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hF₁ (by linarith)))
  have heq : (D / R ^ 2) ^ p * (D / R / F₁) ^ q =
      (D / R) * (D ^ (1 / 6 : ℝ) / (R ^ (2 * p + q - 1) * F₁ ^ q)) := by
    rw [Real.div_rpow hD₀.le (by positivity), Real.div_rpow (by positivity) hF₀.le,
      Real.div_rpow hD₀.le hR₀.le, ← Real.rpow_two R, ← Real.rpow_mul hR₀.le,
      Real.rpow_sub hR₀, Real.rpow_one]
    have hDpow : D ^ p * D ^ q = D * D ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hD₀, hpq, show (7 / 6 : ℝ) = 1 + 1 / 6 by norm_num,
        Real.rpow_add hD₀, Real.rpow_one]
    have hRpow : R ^ (2 * p) * R ^ q = R ^ (2 * p + q) := (Real.rpow_add hR₀ _ _).symm
    calc
      _ = (D ^ p * D ^ q) / (R ^ (2 * p) * R ^ q * F₁ ^ q) := by
        field_simp
      _ = _ := by
        rw [hDpow, hRpow]
        field_simp
  rw [heq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.rpow_sub hD₀]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden

theorem large_factor : Spec.largeFactorStatement := by
  intro moduli S data ξ I ratios hUpper ε hε
  obtain ⟨C, hC, hflat⟩ := flat data ξ I ratios hUpper ε hε
  let J := max 1 hUpper
  have hJ : 1 ≤ J := le_max_left _ _
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ
  refine ⟨C * (4 * J), by positivity, ?_⟩
  intro D R F H f V Y c F₁ hr hV hY hc hYeq hlarge
  have hbase := hflat D R F H f V Y c hr hV hY hc
  obtain ⟨hD, hR, hF, _, _, _, hH, hHle⟩ := hr
  have hD₁ : 1 ≤ D := by linarith
  have hD₀ : 0 < D := zero_lt_one.trans_le hD₁
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hF₀ : 0 < F := zero_lt_one.trans_le hF
  change Y.val = D / R / F₁ at hYeq
  change Y.val ≤ D / R / F at hY
  have hF₁₀ : 0 < F₁ := by
    by_contra! h
    exact Y.property.not_ge (hYeq ▸ div_nonpos_of_nonneg_of_nonpos (by positivity) h)
  have hF₁ : 1 ≤ F₁ := hF.trans (by
    rw [hYeq] at hY
    exact (div_le_div_iff_of_pos_left (by positivity : 0 < D / R) hF₁₀ hF₀).mp hY)
  let H₀ := D / R ^ 2
  have hH₀ : 0 < H₀ := by dsimp [H₀]; positivity
  have hHH : H ≤ J * H₀ := hHle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hH₀.le)
  have hscaled := scale_terms hJ (b := 1) le_rfl hH₀.le Y.property.le
    (zero_le_one.trans hH) Y.property.le hHH (by simp)
  simp only [mul_one] at hscaled
  let K := D / R * D ^ (1 / 6 - 1 / 300 : ℝ)
  have hmain : H₀ ≤ K := by
    have hR2 : R ≤ R ^ 2 := by
      rw [pow_two]
      exact le_mul_of_one_le_right hR₀.le hR
    exact (div_le_div_of_nonneg_left hD₀.le hR₀ hR2).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hD₁ (by norm_num)))
  have hpow (p q : ℝ) (hs : p + q = 7 / 6) (hp : 1 / 3 ≤ 2 * p + q - 1)
      (hq : 1 / 3 ≤ q) : H₀ ^ p * Y.val ^ q ≤ K := by
    rw [hYeq]
    exact factor_power_le hD₁ hR hF₁ hlarge hs hp hq
  have hsum : Spec.flatTerms H₀ Y.val ≤ 4 * K := by
    unfold Spec.flatTerms
    rw [mul_comm Y.val]
    nth_rw 1 [← Real.rpow_one Y.val]
    calc
      _ ≤ K + K + K + K :=
        add_le_add (add_le_add (add_le_add hmain (hpow (1 / 6) 1
          (by norm_num) (by norm_num) (by norm_num)))
          (hpow (5 / 6) (1 / 3) (by norm_num) (by norm_num) (by norm_num)))
          (hpow (1 / 3) (5 / 6) (by norm_num) (by norm_num) (by norm_num))
      _ = _ := by ring
  calc
    _ ≤ C * D ^ ε * Spec.flatTerms H Y.val := hbase
    _ ≤ C * D ^ ε * (J * (4 * K)) := mul_le_mul_of_nonneg_left
      (hscaled.trans (mul_le_mul_of_nonneg_left hsum hJ₀.le)) (by positivity)
    _ = _ := by change _ = C * (4 * J) * D ^ ε * K; ring

end

end OrdinaryV89.SexticFlat
