import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.InitialHeight
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AffineData
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AffineRounding
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MixedInverse
import Batteries.Tactic.OpenPrivate

open scoped BigOperators
open Finset
open ComplexShiftLimits.ShiftSpec (Positive Phase)
open ComplexShiftLimits.AffineRoundingSpec
open ComplexShiftLimits.Companion.ArrayDataSpec
open ComplexShiftLimits.Companion.AnalyticDataSpec (twistPhase)

namespace ComplexShiftLimits

noncomputable section

open private unitPhase_mul_norm phase_prime correlation_le_affineNorm_mean
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AffineRounding
open private delta_le_four_mul from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MixedInverse
open private delta_mono from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.WeightedInverse

private def commonSlope {k : ℕ} (forms : AffineForms k) : Positive :=
  ⟨∏ j, (forms.slope j : ℕ), prod_pos fun j _ => (forms.slope j).pos⟩

private def slopeFactor {k : ℕ} (forms : AffineForms k) (j : Fin k) : ℕ :=
  ∏ i ∈ univ.erase j, (forms.slope i : ℕ)

private theorem slopeFactor_pos {k : ℕ} (forms : AffineForms k) (j : Fin k) :
    0 < slopeFactor forms j :=
  prod_pos fun i _ => (forms.slope i).pos

private theorem slopeFactor_mul {k : ℕ} (forms : AffineForms k) (j : Fin k) :
    slopeFactor forms j * (forms.slope j : ℕ) = (commonSlope forms : ℕ) :=
  prod_erase_mul _ _ (mem_univ j)

private def scaledShift {k : ℕ} (forms : AffineForms k) (j : Fin k) : ℤ :=
  (slopeFactor forms j : ℤ) * forms.intercept j

private theorem scaledShift_injective {k : ℕ} (forms : AffineForms k) :
    Function.Injective (scaledShift forms) := by
  intro i j hij
  apply forms.distinctRatios
  have he (l : Fin k) : (scaledShift forms l : ℝ) =
      ((commonSlope forms : ℕ) : ℝ) *
        ((forms.intercept l : ℝ) / ((forms.slope l : ℕ) : ℝ)) := by
    have ha : ((forms.slope l : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (forms.slope l).pos.ne'
    have hm : (slopeFactor forms l : ℝ) * ((forms.slope l : ℕ) : ℝ) =
        ((commonSlope forms : ℕ) : ℝ) := by exact_mod_cast slopeFactor_mul forms l
    push_cast [scaledShift]
    rw [← hm]
    field_simp
  have hD : ((commonSlope forms : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (commonSlope forms).pos.ne'
  apply mul_left_cancel₀ hD
  rw [← he, ← he, hij]

private theorem scaledArgument {k : ℕ} (forms : AffineForms k) (j : Fin k) (n : ℤ) :
    ((commonSlope forms : ℕ) : ℤ) * n + scaledShift forms j =
      (slopeFactor forms j : ℤ) * AffineDataSpec.affineArgument forms j n := by
  have hm : (slopeFactor forms j : ℤ) * ((forms.slope j : ℕ) : ℤ) =
      ((commonSlope forms : ℕ) : ℤ) := by exact_mod_cast slopeFactor_mul forms j
  rw [AffineDataSpec.affineArgument, scaledShift, mul_add, ← mul_assoc, hm]

private def dilatedWeight {k : ℕ} (forms : AffineForms k) (F : Fin k → Phase)
    (w : ℤ → ℂ) (m : ℤ) : ℂ :=
  if ((commonSlope forms : ℕ) : ℤ) ∣ m then
    w (m / ((commonSlope forms : ℕ) : ℤ)) *
      ∏ j, (((F j (slopeFactor forms j))⁻¹ : Circle) : ℂ)
  else 0

private theorem dilatedWeight_periodic {k : ℕ} (forms : AffineForms k)
    (F : Fin k → Phase) {w : ℤ → ℂ} {Q : Positive}
    (hw : Function.Periodic w ((Q : ℕ) : ℤ)) :
    Function.Periodic (dilatedWeight forms F w)
      (((commonSlope forms : ℕ) * (Q : ℕ) : ℕ) : ℤ) := by
  intro m
  let D : ℤ := ((commonSlope forms : ℕ) : ℤ)
  have hD : D ≠ 0 := Int.natCast_ne_zero.mpr (commonSlope forms).pos.ne'
  change dilatedWeight forms F w (m + ↑((commonSlope forms : ℕ) * (Q : ℕ))) = _
  rw [Nat.cast_mul]
  let c : ℂ := ∏ j, (((F j (slopeFactor forms j))⁻¹ : Circle) : ℂ)
  change (if D ∣ m + D * ((Q : ℕ) : ℤ) then w ((m + D * (Q : ℕ)) / D) * c else 0) =
    if D ∣ m then w (m / D) * c else 0
  simp only [Int.dvd_add_self_mul, Int.add_mul_ediv_left _ _ hD, hw (m / D)]

private theorem dilatedWeight_bounded {k : ℕ} (forms : AffineForms k)
    (F : Fin k → Phase) {w : ℤ → ℂ} (hw : ∀ n, ‖w n‖ ≤ 1) (m : ℤ) :
    ‖dilatedWeight forms F w m‖ ≤ 1 := by
  unfold dilatedWeight
  split_ifs
  · rw [norm_mul, Complex.norm_prod]
    simpa only [Circle.norm_coe, prod_const_one, mul_one] using hw _
  · simp

private def periodicWord {d : Positive} (w : ℤ → ℂ) (hw : ∀ m, ‖w m‖ ≤ 1) :
    PeriodicWeight d :=
  fun n => ⟨w ((n.val : ℕ) : ℤ), hw _⟩

private theorem weightAt_periodicWord {d : Positive} (w : ℤ → ℂ)
    (hw : ∀ m, ‖w m‖ ≤ 1) (hp : Function.Periodic w ((d : ℕ) : ℤ)) (m : ℤ) :
    weightAt (periodicWord (d := d) w hw) m = w m := by
  let : NeZero (d : ℕ) := ⟨d.pos.ne'⟩
  let r : ZMod (d : ℕ) := m
  change w ((OrdinaryV89.AffineRecords.positiveRepresentative d r : ℕ) : ℤ) = w m
  have hm : w m = w (m % ((d : ℕ) : ℤ)) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv m ((d : ℕ) : ℤ)]
    rw [mul_comm ((d : ℕ) : ℤ)]
    exact (hp.int_mul (m / ((d : ℕ) : ℤ))) _
  have hr : (r.val : ℤ) = m % ((d : ℕ) : ℤ) := ZMod.val_intCast m
  rw [hm, ← hr]
  unfold OrdinaryV89.AffineRecords.positiveRepresentative
  split_ifs with hz
  · rw [hz, Nat.cast_zero, hp.eq]
  · rfl

private theorem zeroExtend_scaled {k : ℕ} (forms : AffineForms k)
    (F : Fin k → Phase) (j : Fin k) (n : ℤ) :
    (((F j (slopeFactor forms j))⁻¹ : Circle) : ℂ) *
      OrdinaryV89.zeroExtend (F j).toArithmeticSequence
        (((commonSlope forms : ℕ) : ℤ) * n + scaledShift forms j) =
      OrdinaryV89.zeroExtend (F j).toArithmeticSequence (AffineDataSpec.affineArgument forms j n) := by
  rw [scaledArgument]
  let a := slopeFactor forms j
  let b := AffineDataSpec.affineArgument forms j n
  have ha : 0 < (a : ℤ) := by exact_mod_cast slopeFactor_pos forms j
  have hab : 0 < (a : ℤ) * b ↔ 0 < b := by
    exact mul_pos_iff_of_pos_left ha
  change (_ : ℂ) * OrdinaryV89.zeroExtend _ ((a : ℤ) * b) = OrdinaryV89.zeroExtend _ b
  by_cases hb : 0 < b
  · simp only [OrdinaryV89.zeroExtend, LocalUniformity.zeroExtend, hb, hab.mpr hb, ite_true,
      ShiftLimits.Phase.toArithmeticSequence, Int.toNat_mul ha.le hb.le, Int.toNat_natCast]
    change _ * (F j (slopeFactor forms j * b.toNat) : ℂ) = (F j b.toNat : ℂ)
    rw [ShiftLimits.Phase.map_mul _ (slopeFactor_pos forms j) (Int.pos_iff_toNat_pos.mp hb),
      ← Circle.coe_mul, inv_mul_cancel_left]
  · simp [OrdinaryV89.zeroExtend, LocalUniformity.zeroExtend, hb, hab]

private theorem phaseProduct_zeroExtend {k : ℕ} (forms : AffineForms k)
    (F : Fin k → Phase) (w : ℤ → ℂ) (n : ℕ) :
    w (n : ℤ) * ∏ j, OrdinaryV89.zeroExtend (F j).toArithmeticSequence
      (AffineDataSpec.affineArgument forms j (n : ℤ)) =
      if ∀ j, 0 < AffineDataSpec.affineArgument forms j (n : ℤ) then
        w (n : ℤ) * ∏ j, (F j (AffineDataSpec.affineArgument forms j (n : ℤ)).toNat : ℂ)
      else 0 := by
  classical
  split_ifs with h
  · simp [OrdinaryV89.zeroExtend, LocalUniformity.zeroExtend, ShiftLimits.Phase.toArithmeticSequence, h]
  · push Not at h
    obtain ⟨j, hj⟩ := h
    rw [prod_eq_zero (mem_univ j) (by simp [OrdinaryV89.zeroExtend, LocalUniformity.zeroExtend, not_lt.mpr hj]),
      mul_zero]

private theorem dilatedCorrelation {k : ℕ} (forms : AffineForms k)
    (N : Positive) (F : Fin k → Phase) (w : ℤ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1)
    {Q : Positive} (hp : Function.Periodic w ((Q : ℕ) : ℤ)) :
    weightedCorrelation ((commonSlope forms : ℕ) * (N : ℕ))
      (periodicWord (d := commonSlope forms * Q) (dilatedWeight forms F w)
        (dilatedWeight_bounded forms F hw))
      (scaledShift forms) (fun j => (F j).toArithmeticSequence) =
      phaseCorrelation forms N F w / ((commonSlope forms : ℕ) : ℂ) := by
  classical
  let D := (commonSlope forms : ℕ)
  have hD : 0 < D := (commonSlope forms).pos
  have hDz : (D : ℤ) ≠ 0 := by exact_mod_cast hD.ne'
  let s := Icc 1 (N : ℕ)
  let U := Icc 1 (D * (N : ℕ))
  let g (m : ℕ) := dilatedWeight forms F w m *
    ∏ j, OrdinaryV89.zeroExtend (F j).toArithmeticSequence ((m : ℤ) + scaledShift forms j)
  have hsum : ∑ m ∈ U, g m = ∑ n ∈ s, g (D * n) := by
    rw [← sum_image (f := g) (g := fun n => D * n) (fun _ _ _ _ h => mul_left_cancel₀ hD.ne' h)]
    symm
    apply sum_subset
    · intro m hm
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
      obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
      exact mem_Icc.mpr ⟨Nat.mul_pos hD hn₁, Nat.mul_le_mul_left D hn₂⟩
    · intro m hm hnot
      have hnd : ¬ (D : ℤ) ∣ (m : ℤ) := by
        intro hd
        have hd' : D ∣ m := by exact_mod_cast hd
        obtain ⟨n, rfl⟩ := hd'
        obtain ⟨hm₁, hm₂⟩ := mem_Icc.mp hm
        have hn₁ : 1 ≤ n := by by_contra! hn; simp [show n = 0 by omega] at hm₁
        have hn₂ : n ≤ (N : ℕ) := Nat.le_of_mul_le_mul_left hm₂ hD
        exact hnot (mem_image.mpr ⟨n, mem_Icc.mpr ⟨hn₁, hn₂⟩, rfl⟩)
      change (if (D : ℤ) ∣ (m : ℤ) then _ else _) * _ = 0
      rw [ite_eq_right hnd, zero_mul]
  have hg (n : ℕ) : g (D * n) =
      if ∀ j, 0 < AffineDataSpec.affineArgument forms j (n : ℤ) then
        w (n : ℤ) * ∏ j, (F j (AffineDataSpec.affineArgument forms j (n : ℤ)).toNat : ℂ)
      else 0 := by
    unfold g dilatedWeight
    rw [Nat.cast_mul]
    change ((if (D : ℤ) ∣ (D : ℤ) * (n : ℤ) then _ else _) * _) = _
    rw [ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hDz, mul_assoc, ← prod_mul_distrib]
    have hp : (∏ j, (((F j (slopeFactor forms j))⁻¹ : Circle) : ℂ) *
        OrdinaryV89.zeroExtend (F j).toArithmeticSequence
          ((D : ℤ) * (n : ℤ) + scaledShift forms j)) =
        ∏ j, OrdinaryV89.zeroExtend (F j).toArithmeticSequence
          (AffineDataSpec.affineArgument forms j (n : ℤ)) :=
      prod_congr rfl (fun j _ => zeroExtend_scaled forms F j n)
    rw [hp]
    exact phaseProduct_zeroExtend forms F w n
  unfold weightedCorrelation phaseCorrelation
  simp_rw [weightAt_periodicWord (d := commonSlope forms * Q) _ _
    (dilatedWeight_periodic forms F hp)]
  change (∑ m ∈ U, g m) / ((D * (N : ℕ) : ℕ) : ℂ) = _
  rw [hsum]
  simp_rw [hg]
  rw [Nat.cast_mul, mul_comm (D : ℂ), ← div_div]

private theorem distance_le_modulusLoss_add {N : ℕ} (f : Positive → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) (χ : ResidueSpec.ModelCharacter) (t : ℝ) :
    AffineDataSpec.affineDistance N f χ t ≤
      (∑ p ∈ (Icc 1 N).filter Nat.Prime, (1 - ‖f ⟨max p 1, by omega⟩‖) / (p : ℝ)) +
      AffineDataSpec.affineDistance N (fun n => (canonicalPhase f (n : ℕ) : ℂ)) χ t := by
  unfold AffineDataSpec.affineDistance
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  let m : Positive := ⟨max p 1, by omega⟩
  let u : Circle := unitPhase (f m)
  let z := (u : ℂ) * star (ResidueSpec.characterStar χ p : ℂ) *
    (ShiftSpec.twist (-t) p : ℂ)
  have hnorm : ‖z‖ = 1 := by simp [z]
  have hreal : 0 ≤ 1 - z.re := by linarith [Complex.re_le_norm z]
  have hcanonical : canonicalPhase f (m : ℕ) = u := by
    have hprime := (mem_filter.mp hp).2
    have hm : (m : ℕ) = p := max_eq_left hprime.one_lt.le
    rw [hm]
    exact phase_prime _ hprime
  have hre : (f m * star (ResidueSpec.characterStar χ p : ℂ) *
      (ShiftSpec.twist (-t) p : ℂ)).re = ‖f m‖ * z.re := by
    have he : f m * star (ResidueSpec.characterStar χ p : ℂ) *
        (ShiftSpec.twist (-t) p : ℂ) = (‖f m‖ : ℂ) * z := by
      unfold z
      linear_combination star (ResidueSpec.characterStar χ p : ℂ) *
        (ShiftSpec.twist (-t) p : ℂ) * (unitPhase_mul_norm (f m)).symm
    rw [he, Complex.mul_re]
    simp
  change (1 - _) / (p : ℝ) ≤ (1 - ‖f m‖) / (p : ℝ) + (1 - _) / (p : ℝ)
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
  change 1 - (f m * star (ResidueSpec.characterStar χ p : ℂ) *
    (ShiftSpec.twist (-t) p : ℂ)).re ≤ (1 - ‖f m‖) +
      (1 - ((canonicalPhase f (m : ℕ) : ℂ) * star (ResidueSpec.characterStar χ p : ℂ) *
        (ShiftSpec.twist (-t) p : ℂ)).re)
  rw [hcanonical, hre]
  change 1 - ‖f m‖ * z.re ≤ (1 - ‖f m‖) + (1 - z.re)
  nlinarith only [mul_nonneg (sub_nonneg.mpr (hf m)) hreal]

private theorem delta_triangle_bound (N : ℕ) (u F v : Phase) :
    ShiftSpec.delta N u v ≤ 2 * (ShiftSpec.delta N F u + ShiftSpec.delta N F v) := by
  unfold ShiftSpec.delta ShiftLimits.Phase.delta
  rw [← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro p _
  let a := ‖(F p : ℂ) - (u p : ℂ)‖
  let b := ‖(F p : ℂ) - (v p : ℂ)‖
  have htri : ‖(u p : ℂ) - (v p : ℂ)‖ ≤ a + b := by
    simpa only [a, b, dist_eq_norm, norm_sub_rev (u p : ℂ) (F p : ℂ)] using
      dist_triangle (u p : ℂ) (F p : ℂ) (v p : ℂ)
  have hsq : ‖(u p : ℂ) - (v p : ℂ)‖ ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (by nlinarith only [sq_nonneg (a - b)])
  rw [← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hsq (Nat.cast_nonneg p)

/-- The preliminary inverse bound at the original affine cutoff. -/
theorem initialHeight : InitialHeightSpec.initialHeightStatement := by
  intro k forms q δ hδ
  let D := (commonSlope forms : ℕ)
  have hD : 0 < D := (commonSlope forms).pos
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨Q, C, _, hC, hround⟩ := affineRounding forms q δ hδ
  choose B hB hmod using fun j => modulusLoss δ hδ (forms.slope j)
  obtain ⟨E, N₀, hE, hinv⟩ := Companion.WeightedInverse.weightedInverse k
    (scaledShift forms) (commonSlope forms * Q) (δ / (2 * (D : ℝ)))
    forms.positiveArity (scaledShift_injective forms) (by positivity)
  let K := max E (max 1 (4 * ((N₀ : ℕ) : ℝ)))
  have hEK : E ≤ K := le_max_left _ _
  have h1K : 1 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hN₀K : 4 * ((N₀ : ℕ) : ℝ) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  let A := (∑ j, B j) + C + K + K * (D : ℝ) ^ (max 2 k)
  have hK : 0 < K := hE.trans_le hEK
  have hsumB : 0 ≤ ∑ j, B j := sum_nonneg fun j _ => hB j
  have hheight : 0 ≤ K * (D : ℝ) ^ (max 2 k) := by positivity
  have hKA : K ≤ A := by dsimp [A]; linarith
  refine ⟨A, hK.trans_le hKA, ?_⟩
  intro N row hcorr j
  obtain ⟨F, w, hwp, hwb, hclose, hphase⟩ := hround N row hcorr
  have hN : (N : ℕ) ≤ D * (N : ℕ) := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (N : ℕ) (show 1 ≤ D from hD)
  have hex : ∃ (χ : ResidueSpec.ModelCharacter) (t : ℝ),
      (χ.character.conductor : ℝ) ≤ K ∧ |t| ≤ K * (D : ℝ) ^ (max 2 k) *
        ((N : ℕ) : ℝ) ^ (max 2 k) ∧ ShiftSpec.delta (N : ℕ) (F j) (twistPhase χ t) ≤ K := by
    by_cases hlarge : (N₀ : ℕ) ≤ D * (N : ℕ)
    · let ψ : PeriodicWeight (commonSlope forms * Q) :=
        periodicWord (dilatedWeight forms F w) (dilatedWeight_bounded forms F hwb)
      have heq := dilatedCorrelation forms N F w hwb hwp
      have hlargecorr : δ / (2 * (D : ℝ)) ≤ ‖weightedCorrelation (D * (N : ℕ))
          ψ (scaledShift forms) (fun i => (F i).toArithmeticSequence)‖ := by
        change _ ≤ ‖weightedCorrelation _ (periodicWord _ _) _ _‖
        rw [heq, norm_div, Complex.norm_natCast, ← div_div]
        exact div_le_div_of_nonneg_right hphase hDr.le
      obtain ⟨χ, t, hc, ht, hd⟩ := hinv _ ψ F hlarge hlargecorr j
      refine ⟨χ, t, hc.trans hEK, ?_, (delta_mono hN _ _).trans (hd.trans hEK)⟩
      rw [Nat.cast_mul, mul_pow, ← mul_assoc] at ht
      exact ht.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hEK (by positivity)) (by positivity))
    · let χ : ResidueSpec.ModelCharacter := LocalUniformity.ModelSpec.zeroPair.xi
      have hsmall : ((N : ℕ) : ℝ) ≤ ((N₀ : ℕ) : ℝ) :=
        Nat.cast_le.mpr (hN.trans (le_of_lt (lt_of_not_ge hlarge)))
      refine ⟨χ, 0, ?_, by rw [abs_zero]; positivity, ?_⟩
      · rw [show χ.character.conductor = 1 from χ.primitive, Nat.cast_one]
        exact h1K
      · exact (delta_le_four_mul _ _ _).trans
          ((mul_le_mul_of_nonneg_left hsmall (by norm_num)).trans hN₀K)
  obtain ⟨χ, t, hχ, ht, hd⟩ := hex
  have hLoss := hmod j (forms.intercept j) N (row.functions j) (row.multiplicative j)
    (row.atOne j) (row.bounded j) (hcorr.trans (correlation_le_affineNorm_mean forms row N j))
  have hDist := distance_le_modulusLoss_add (N := (N : ℕ)) (row.functions j)
    (row.bounded j) χ t
  have hDelta := affineDistanceDelta (N : ℕ) (canonicalPhase (row.functions j)) χ t
  change ShiftSpec.delta (N : ℕ) (canonicalPhase (row.functions j)) (twistPhase χ t) = _ at hDelta
  have htri := delta_triangle_bound (N : ℕ) (canonicalPhase (row.functions j)) (F j) (twistPhase χ t)
  have hjB : B j ≤ ∑ i, B i := single_le_sum (fun i _ => hB i) (mem_univ j)
  refine ⟨χ, t, hχ.trans hKA, ?_, ht.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  · dsimp [A]
    linarith [hclose j]
  · dsimp [A]
    linarith

end
end ComplexShiftLimits
