import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticLocal
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticFlat
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticRowInversion
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticSmallCompleted
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticFlat
namespace OrdinaryV89.SexticLocal

open LocalUniformity.Eisenstein CompletedSpec SexticRows.Spec
open SexticRowInversion.Spec
open scoped BigOperators

noncomputable section

open private short_P short_T short_shift shiftedScale_le
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticRowInversion
open private idealFinset_sum from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount
open private mobius_eq_factors from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis

private theorem norm_one_le (b : NonzeroIdeal) : 1 ≤ (idealNorm b : ℝ) := by
  exact_mod_cast ZCount.ideal_norm_pos b

private theorem mobius_norm (b : NonzeroIdeal) : ‖(idealMobius b : ℂ)‖ ≤ 1 := by
  rw [mobius_eq_factors]
  split <;> push_cast <;> simp [norm_pow]

private def cubeCutoff (S : Set (Ideal Integer)) (B : ℝ) : Finset (GoodIdeal S) :=
  ((ZCount.ideals_up_to_finite B).preimage
    (f := fun b : GoodIdeal S => b.val) Subtype.val_injective.injOn).toFinset

private theorem mem_cubeCutoff {S : Set (Ideal Integer)} {B : ℝ} {b : GoodIdeal S} :
    b ∈ cubeCutoff S B ↔ (idealNorm b.val : ℝ) ≤ B := by
  simp [cubeCutoff, idealsUpTo]

private theorem cutoff_reciprocal (S : Set (Ideal Integer)) (δ U : ℝ)
    (hδ : 0 < δ) :
    ∃ L : ℝ, 0 < L ∧ ∀ D B : ℝ, 2 ≤ D → 1 ≤ B → B ≤ max 1 U * D →
      (∑ b ∈ cubeCutoff S B, (idealNorm b.val : ℝ)⁻¹) ≤ L * D ^ δ := by
  classical
  obtain ⟨C, hC, hsum⟩ := ZCount.reciprocal_sum_bound
  refine ⟨C * (1 + max 1 U) ^ δ / δ, by positivity, ?_⟩
  intro D B hD hB hBD
  let t : Finset NonzeroIdeal := (ZCount.ideals_up_to_finite B).toFinset
  have ht : (∑ b ∈ t, (idealNorm b : ℝ)⁻¹) ≤ C * Real.log (2 + B) := by
    have h := hsum B hB
    rw [idealFinset_sum B (fun b : NonzeroIdeal => (idealNorm b : ℝ)⁻¹)] at h
    exact h
  calc
    _ = ∑ b ∈ (cubeCutoff S B).map ⟨Subtype.val, Subtype.val_injective⟩,
        (idealNorm b : ℝ)⁻¹ := by rw [Finset.sum_map]; rfl
    _ ≤ ∑ b ∈ t, (idealNorm b : ℝ)⁻¹ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro b hb
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
        exact (Set.Finite.mem_toFinset _).mpr (mem_cubeCutoff.mp ha)
      · intros
        positivity
    _ ≤ C * Real.log (2 + B) := ht
    _ ≤ C * ((2 + B) ^ δ / δ) :=
      mul_le_mul_of_nonneg_left (Real.log_le_rpow_div (by positivity) hδ) hC.le
    _ ≤ C * (((1 + max 1 U) * D) ^ δ / δ) := by
      gcongr
      linarith
    _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]; ring

private theorem completed_terms_le {D R F H A X q Y : ℝ}
    (hD : 2 ≤ D) (hR : 1 ≤ R) (hF : 1 ≤ F) (hH : 1 ≤ H) (hA : 0 < A)
    (hHF : H ≤ A * (D / R ^ 2)) (hFs : F ≤ D ^ (1 / 100 : ℝ))
    (hq : 1 ≤ q) (hqs : q ≤ D ^ (1 / 50 : ℝ))
    (hX : X = xValue D R F) (hY : Y = X / q ^ 3) :
    F * H + F ^ 3 * H ^ 2 / Y ≤ (A + A ^ 2) * Spec.estimateScale D R := by
  have hσ : 0 < sigmaValue D R := by unfold sigmaValue; positivity
  have hDX : 1 ≤ D := by linarith
  have hYpos : 0 < Y := by rw [hY, hX, xValue]; positivity
  have hpow : D ^ (1 / 10 : ℝ) ≤ D ^ (1 / 6 - 1 / 300 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hDX (by norm_num)
  have hbase : F ≤ D ^ (1 / 10 : ℝ) :=
    hFs.trans (Real.rpow_le_rpow_of_exponent_le hDX (by norm_num))
  have hprod : F ^ 4 * q ^ 3 ≤ D ^ (1 / 10 : ℝ) := by
    calc
      _ ≤ (D ^ (1 / 100 : ℝ)) ^ 4 * (D ^ (1 / 50 : ℝ)) ^ 3 := by gcongr
      _ = _ := by
        rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_mul_natCast (by positivity),
          ← Real.rpow_add (by positivity)]
        norm_num
  have hRR : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have e1 : F * (A * (D / R ^ 2)) = A * sigmaValue D R * (F / R) := by
    unfold sigmaValue
    field_simp
  have e2 : F ^ 3 * (A * (D / R ^ 2)) ^ 2 / Y =
      A ^ 2 * sigmaValue D R * (F ^ 4 * q ^ 3 / R ^ 2) := by
    rw [hY, hX]
    unfold xValue sigmaValue
    field_simp
  have b1 := (div_le_self (show 0 ≤ F by positivity) hR).trans (hbase.trans hpow)
  have b2 := (div_le_self (show 0 ≤ F ^ 4 * q ^ 3 by positivity) hRR).trans (hprod.trans hpow)
  calc
    _ ≤ F * (A * (D / R ^ 2)) + F ^ 3 * (A * (D / R ^ 2)) ^ 2 / Y := by gcongr
    _ ≤ (A + A ^ 2) * Spec.estimateScale D R := by
      rw [e1, e2, Spec.estimateScale]
      calc
        _ ≤ A * sigmaValue D R * D ^ (1 / 6 - 1 / 300 : ℝ) +
            A ^ 2 * sigmaValue D R * D ^ (1 / 6 - 1 / 300 : ℝ) := by gcongr
        _ = _ := by ring


section Rows

variable {moduli S} (data : ResidueData moduli S) (ξ : ResidueCharacter data)
  (f : SquarefreeGoodIdeal S) {I : CompactRatios} (V : Test I)
  {H : ℝ} (c : rowIndexValue H → ℂ)

private def weighted (b : GoodIdeal S) (k : rowIndexValue H) : ℂ :=
  c k * weightValue data ξ k.val f.val b

private theorem weighted_bound (hc : coefficientBoundValue H c) (b : GoodIdeal S) :
    coefficientBoundValue H (weighted data ξ f c b) := by
  classical
  let : Finite (rowIndexValue H) := SexticRows.rowIndexFinite H
  let := Fintype.ofFinite (rowIndexValue H)
  unfold coefficientBoundValue at *
  simp only [tsum_fintype] at *
  refine (Finset.sum_le_sum fun k _ => ?_).trans hc
  rw [weighted, norm_mul]
  have h := SexticRowInversion.weight_norm_le_one data ξ k.val f b
  change ‖weightValue data ξ k.val f.val b‖ ≤ 1 at h
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg _) h) 2

private theorem pairing_inversion (X : PositiveScale) (B : ℝ) (hB : I.upper * X.val ≤ B) :
    rowPairingValue data ξ f.val V X H c =
      ∑ b ∈ cubeCutoff S B, ((idealMobius b.val : ℂ) / (idealNorm b.val : ℂ)) *
        ∑' k, weighted data ξ f c b k * SexticRows.Spec.tValue data ξ k.val f.val V (shiftedScale X b.val) := by
  classical
  let : Finite (rowIndexValue H) := SexticRows.rowIndexFinite H
  let := Fintype.ofFinite (rowIndexValue H)
  have hrow (k : rowIndexValue H) :
      pValue data ξ k.val f.val V X =
        ∑ b ∈ cubeCutoff S B, (idealMobius b.val : ℂ) * cubeCoefficient data ξ k.val f.val b *
          SexticRows.Spec.tValue data ξ k.val f.val V (shiftedScale X b.val) := by
    rw [show pValue data ξ k.val f.val V X =
      ∑' b : GoodIdeal S, (idealMobius b.val : ℂ) * cubeCoefficient data ξ k.val f.val b *
        SexticRows.Spec.tValue data ξ k.val f.val V (shiftedScale X b.val) from
      SexticRowInversion.mobius_inversion data ξ k.val f V X]
    apply tsum_eq_sum
    intro b hb
    have hq := hB.trans_lt (lt_of_not_ge (mt mem_cubeCutoff.mpr hb))
    have ht : SexticRows.Spec.tValue data ξ k.val f.val V (shiftedScale X b.val) = 0 :=
      short_T data ξ k.val f V _ (short_shift X b.val hq)
    rw [ht, mul_zero]
  simp only [rowPairingValue, tsum_fintype, hrow, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro k _
  unfold cubeCoefficient weighted
  ring

private theorem pairing_completed (Y : PositiveScale) (B : ℝ) (hB : I.upper * Y.val ≤ B) :
    (∑' k, c k * SexticRows.Spec.tValue data ξ k.val f.val V Y) =
      ∑ b ∈ cubeCutoff S B, (idealNorm b.val : ℂ)⁻¹ *
        rowPairingValue data ξ f.val V (shiftedScale Y b.val) H (weighted data ξ f c b) := by
  classical
  let : Finite (rowIndexValue H) := SexticRows.rowIndexFinite H
  let := Fintype.ofFinite (rowIndexValue H)
  have hrow (k : rowIndexValue H) :
      SexticRows.Spec.tValue data ξ k.val f.val V Y = ∑ b ∈ cubeCutoff S B,
        cubeCoefficient data ξ k.val f.val b *
          pValue data ξ k.val f.val V (shiftedScale Y b.val) := by
    rw [show SexticRows.Spec.tValue data ξ k.val f.val V Y = ∑' b : GoodIdeal S,
      cubeCoefficient data ξ k.val f.val b * pValue data ξ k.val f.val V (shiftedScale Y b.val)
      from SexticRowInversion.completed_row data ξ k.val f V Y]
    apply tsum_eq_sum
    intro b hb
    have hq := hB.trans_lt (lt_of_not_ge (mt mem_cubeCutoff.mpr hb))
    have hp : pValue data ξ k.val f.val V (shiftedScale Y b.val) = 0 :=
      short_P data ξ k.val f V _ (short_shift Y b.val hq)
    rw [hp, mul_zero]
  simp only [rowPairingValue, tsum_fintype, hrow, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro k _
  unfold cubeCoefficient weighted
  ring

end Rows

private theorem weighted_sum_le {α : Type*} (s : Finset α) (z v : α → ℂ) (w : α → ℝ)
    (M : ℝ) (hz : ∀ b ∈ s, ‖z b‖ ≤ w b) (hv : ∀ b ∈ s, ‖v b‖ ≤ M) :
    ‖∑ b ∈ s, z b * v b‖ ≤ (∑ b ∈ s, w b) * M := by
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => ?_)
  rw [norm_mul]
  exact mul_le_mul (hz b hb) (hv b hb) (norm_nonneg _) ((norm_nonneg _).trans (hz b hb))

private theorem dual_of_truncated (htr : Spec.truncatedEstimate) : Spec.dualEstimate := by
  classical
  intro moduli S data ξ I ratios hUpper ε hε
  obtain ⟨C, hC, hbound⟩ := htr data ξ I ratios hUpper ε hε
  refine ⟨C, hC, ?_⟩
  intro D R F H f V X hr hv hx
  let : Finite (rowIndexValue H) := SexticRows.rowIndexFinite H
  let := Fintype.ofFinite (rowIndexValue H)
  let p (k : rowIndexValue H) := pValue data ξ k.val f.val V X
  let m : ℝ := ∑ k, ‖p k‖ ^ 2
  have hm : 0 ≤ m := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hK : 0 ≤ C * D ^ ε * Spec.estimateScale D R := by
    obtain ⟨hD, hR, _, _, _, _, _, _⟩ := hr
    unfold Spec.estimateScale sigmaValue
    positivity
  change (∑' k, ‖p k‖ ^ 2) ≤ _
  rw [tsum_fintype]
  change m ≤ _
  by_cases hzero : m = 0
  · simpa [hzero] using hK
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 (lt_of_le_of_ne hm (Ne.symm hzero))
  let a (k : rowIndexValue H) : ℂ := star (p k) / (Real.sqrt m : ℂ)
  have ha : coefficientBoundValue H a := by
    simp only [coefficientBoundValue, tsum_fintype, a, norm_div, norm_star,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, div_pow, ← Finset.sum_div,
      Real.sq_sqrt hm]
    exact (div_self hzero).le
  have eq : rowPairingValue data ξ f.val V X H a = (Real.sqrt m : ℂ) := by
    simp only [rowPairingValue, tsum_fintype]
    change (∑ k, (star (p k) / (Real.sqrt m : ℂ)) * p k) = _
    have hid (k : rowIndexValue H) :
        (star (p k) / (Real.sqrt m : ℂ)) * p k =
          ((‖p k‖ ^ 2 : ℝ) : ℂ) / (Real.sqrt m : ℂ) := by
      rw [div_mul_eq_mul_div, mul_comm (star (p k))]
      congr 1
      simpa only [Complex.ofReal_pow, starRingEnd_apply] using Complex.mul_conj' (p k)
    simp_rw [hid, ← Finset.sum_div, ← Complex.ofReal_sum]
    rw [← Complex.ofReal_div]
    congr 1
    exact (div_eq_iff hs.ne').mpr (by rw [← sq, Real.sq_sqrt hm])
  simpa only [eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, Real.sq_sqrt hm]
    using hbound D R F H f V X a hr hv hx ha


/-- One Möbius inversion, with a second expansion on the large-factor tail. -/
theorem truncated_estimate_conditional
    (hflat : SexticFlat.Spec.largeFactorStatement) : Spec.truncatedEstimate := by
  classical
  intro moduli S data ξ I ratios A ε hε
  obtain ⟨Cf, hCf, flat⟩ := hflat data ξ I ratios A (ε / 2) (by positivity)
  obtain ⟨Cs, hCs, completed⟩ :=
    SexticSmallCompleted.completed_estimate data ξ ratios I A (ε / 2) (by positivity)
  have hI : 0 < I.upper := I.lower_pos.trans_le I.lower_le_upper
  obtain ⟨L, hL, hrecip⟩ := cutoff_reciprocal S (ε / 8) I.upper (by positivity)
  let C₀ := Cf + Cs * (A + A ^ 2)
  refine ⟨Cf + (L + L ^ 2) ^ 2 * |C₀|, by positivity, ?_⟩
  intro D R F H f V X c hr hv hx hc
  obtain ⟨hD, hR, hF, _, _, hA, hH, hHA⟩ := id hr
  have hD₁ : 1 ≤ D := by linarith
  have hScale : 0 < Spec.estimateScale D R := by unfold Spec.estimateScale sigmaValue; positivity
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  rw [abs_of_pos hC₀]
  by_cases hlarge : D ^ (1 / 100 : ℝ) ≤ max R F
  · have h := flat D R F H f V X c F hr hv hx.le hc hx hlarge
    change _ ≤ Cf * D ^ (ε / 2) * Spec.estimateScale D R at h
    refine h.trans ?_
    have hconst : Cf ≤ Cf + (L + L ^ 2) ^ 2 * C₀ :=
      le_add_of_nonneg_right (by positivity)
    gcongr
    linarith
  have hRsmall : R < D ^ (1 / 100 : ℝ) := (le_max_left R F).trans_lt (lt_of_not_ge hlarge)
  have hFsmall : F < D ^ (1 / 100 : ℝ) := (le_max_right R F).trans_lt (lt_of_not_ge hlarge)
  -- Every shifted scale is at most X, so the same finite cutoff works in both expansions.
  let B := max 1 (I.upper * X.val)
  let s := cubeCutoff S B
  let q (b : GoodIdeal S) : ℝ := idealNorm b.val
  let W : ℝ := ∑ b ∈ s, (q b)⁻¹
  let K := C₀ * D ^ (ε / 2) * Spec.estimateScale D R
  have hq (b : GoodIdeal S) : 1 ≤ q b := norm_one_le b.val
  have hq0 (b : GoodIdeal S) : 0 ≤ q b := zero_le_one.trans (hq b)
  have hW : 0 ≤ W := Finset.sum_nonneg fun b _ => inv_nonneg.mpr (hq0 b)
  have hK : 0 < K := by dsimp [K]; positivity
  have hBX : I.upper * X.val ≤ B := le_max_right _ _
  have hXD : X.val ≤ D := by
    rw [hx, xValue, sigmaValue]
    exact (div_le_self (by positivity) hF).trans (div_le_self (by positivity) hR)
  have hWbound : W ≤ L * D ^ (ε / 8) := by
    apply hrecip D B hD (le_max_left _ _)
    apply max_le
    · calc
        1 ≤ max 1 I.upper := le_max_left _ _
        _ ≤ max 1 I.upper * D := le_mul_of_one_le_right (by positivity) hD₁
    · exact mul_le_mul (le_max_right 1 I.upper) hXD X.property.le (by positivity)
  have hweight (b : GoodIdeal S) : ‖((idealMobius b.val : ℂ) / (idealNorm b.val : ℂ))‖ ≤
      (q b)⁻¹ := by
    rw [norm_div, Complex.norm_natCast, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (mobius_norm _) (hq0 b)
  have hinv (b : GoodIdeal S) : ‖(idealNorm b.val : ℂ)⁻¹‖ ≤ (q b)⁻¹ := by
    simp [q]
  have hCfK : Cf * D ^ (ε / 2) * Spec.estimateScale D R ≤ K := by
    have hconst : Cf ≤ C₀ := le_add_of_nonneg_right (by positivity)
    dsimp [K]
    gcongr
  have hCsK : Cs * D ^ (ε / 2) * ((A + A ^ 2) * Spec.estimateScale D R) ≤ K := by
    calc
      _ = (Cs * (A + A ^ 2)) * D ^ (ε / 2) * Spec.estimateScale D R := by ring
      _ ≤ K := by dsimp [K, C₀]; gcongr; linarith
  have hblock (b : GoodIdeal S) :
      ‖∑' k, weighted data ξ f c b k *
        SexticRows.Spec.tValue data ξ k.val f.val V (shiftedScale X b.val)‖ ≤ (1 + W) * Real.sqrt K := by
    let Y := shiftedScale X b.val
    have hy : Y.val = X.val / q b ^ 3 := SexticRowInversion.shiftedScale_val X b.val
    have hcb := weighted_bound data ξ f c hc b
    by_cases hb : q b ≤ D ^ (1 / 50 : ℝ)
    · have h := completed f D R F H hr hRsmall hFsmall b.val hb V hv Y
        (hy.trans (by rw [hx])) _ hcb
      have ht := completed_terms_le hD hR hF hH hA hHA hFsmall.le (hq b) hb hx hy
      have hbK : _ ≤ K := (mul_le_mul_of_nonneg_left ht (by positivity :
        0 ≤ Cs * D ^ (ε / 2))).trans hCsK
      exact (Real.le_sqrt_of_sq_le (h.trans hbK)).trans
        (le_mul_of_one_le_left (Real.sqrt_nonneg _) (le_add_of_nonneg_right hW))
    · have hBY : I.upper * Y.val ≤ B :=
        (mul_le_mul_of_nonneg_left (shiftedScale_le X b.val) hI.le).trans hBX
      rw [pairing_completed data ξ f V (weighted data ξ f c b) Y B hBY]
      -- Bound the two reciprocal sums separately, with the flat estimate at the product scale.
      have htail : ‖∑ d ∈ s, (idealNorm d.val : ℂ)⁻¹ *
        rowPairingValue data ξ f.val V (shiftedScale Y d.val) H
          (weighted data ξ f (weighted data ξ f c b) d)‖ ≤ W * Real.sqrt K := by
        apply weighted_sum_le s _ _ (fun d => (q d)⁻¹) _
        · exact fun d _ => hinv d
        intro d _
        let Z := shiftedScale Y d.val
        let F₁ := F * (q b ^ 3 * q d ^ 3)
        have hz : Z.val ≤ xValue D R F :=
          ((shiftedScale_le Y d.val).trans (shiftedScale_le X b.val)).trans_eq hx
        have hzEq : Z.val = sigmaValue D R / F₁ := by
          change (shiftedScale Y d.val).val = _
          rw [SexticRowInversion.shiftedScale_val, hy, hx, xValue]
          change (_ / _ / q d ^ 3) = _
          rw [div_div, div_div]
        have hbig : D ^ (1 / 100 : ℝ) ≤ max R F₁ := by
          calc
            _ ≤ D ^ (1 / 50 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD₁ (by norm_num)
            _ ≤ q b := le_of_lt (lt_of_not_ge hb)
            _ ≤ q b ^ 3 := le_self_pow₀ (hq b) (by decide)
            _ ≤ q b ^ 3 * q d ^ 3 :=
              le_mul_of_one_le_right (by positivity) (one_le_pow₀ (hq d))
            _ ≤ F₁ := le_mul_of_one_le_left (by positivity) hF
            _ ≤ max R F₁ := le_max_right _ _
        exact Real.le_sqrt_of_sq_le ((flat D R F H f V Z _ F₁ hr hv hz
          (weighted_bound data ξ f _ hcb d) hzEq hbig).trans hCfK)
      exact htail.trans (by gcongr; linarith)
  have hnorm : ‖rowPairingValue data ξ f.val V X H c‖ ≤ W * ((1 + W) * Real.sqrt K) := by
    rw [pairing_inversion data ξ f V c X B hBX]
    exact weighted_sum_le s _ _ (fun b => (q b)⁻¹) _
      (fun b _ => hweight b) (fun b _ => hblock b)
  have hpower : 1 ≤ D ^ (ε / 8) := Real.one_le_rpow hD₁ (by positivity)
  have hpoly : W * (1 + W) ≤ (L + L ^ 2) * D ^ (ε / 4) := by
    have he : (D ^ (ε / 8)) ^ 2 = D ^ (ε / 4) := by
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num
      ring_nf
    rw [← he]
    calc
      W * (1 + W) = W + W ^ 2 := by ring
      _ ≤ L * D ^ (ε / 8) + (L * D ^ (ε / 8)) ^ 2 := by gcongr
      _ ≤ (L + L ^ 2) * (D ^ (ε / 8)) ^ 2 := by
        have hp := le_self_pow₀ hpower (n := 2) (by decide)
        nlinarith [mul_le_mul_of_nonneg_left hp hL.le]
  have hnorm' : ‖rowPairingValue data ξ f.val V X H c‖ ≤
      ((L + L ^ 2) * D ^ (ε / 4)) * Real.sqrt K := by
    rw [← mul_assoc] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_right hpoly (Real.sqrt_nonneg _))
  calc
    _ ≤ (((L + L ^ 2) * D ^ (ε / 4)) * Real.sqrt K) ^ 2 := by gcongr
    _ = ((L + L ^ 2) ^ 2 * C₀) * D ^ ε * Spec.estimateScale D R := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hK.le, ← Real.rpow_mul_natCast (by positivity)]
      have he : (ε / 4) * (2 : ℕ) = ε / 2 := by norm_num; ring
      rw [he]
      dsimp [K]
      rw [show D ^ ε = D ^ (ε / 2) * D ^ (ε / 2) by
        rw [← Real.rpow_add (by positivity)]; congr 1; ring]
      ring
    _ ≤ _ := by gcongr; linarith

theorem dual_estimate_conditional
    (hflat : SexticFlat.Spec.largeFactorStatement) : Spec.dualEstimate :=
  dual_of_truncated (truncated_estimate_conditional hflat)

end

end OrdinaryV89.SexticLocal

theorem _root_.«OrdinaryV89».«SexticLocal».«dual_estimate» : _root_.«OrdinaryV89».«SexticLocal».«Spec».«dualEstimate» :=
  @_root_.«OrdinaryV89».«SexticLocal».«dual_estimate_conditional» (@_root_.«OrdinaryV89».«SexticFlat».«large_factor»)
theorem _root_.«OrdinaryV89».«SexticLocal».«truncated_estimate» : _root_.«OrdinaryV89».«SexticLocal».«Spec».«truncatedEstimate» :=
  @_root_.«OrdinaryV89».«SexticLocal».«truncated_estimate_conditional» (@_root_.«OrdinaryV89».«SexticFlat».«large_factor»)
