import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticRowInversion
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticRows
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Rows
import Batteries.Tactic.OpenPrivate

namespace OrdinaryV89.SexticRowInversion

open LocalUniformity.Eisenstein CompletedSpec SexticRows
open Spec
open scoped BigOperators
noncomputable section

open private symbol_mul_and_norm
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Rows
open private unitIdeal generator_unitIdeal
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCoeff
open private unitIdeal_rep
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFixed
open private normCard_mul
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount

variable {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
  (D : ResidueData moduli S) (ξ : ResidueCharacter D)
  (k : NonzeroElement) (f : SquarefreeGoodIdeal S)
  {I : CompactRatios} (V : Test I)

private theorem norm_pos (b : NonzeroIdeal) : 0 < (idealNorm b : ℝ) := by
  exact_mod_cast ZCount.ideal_norm_pos b

private theorem one_le_norm (b : NonzeroIdeal) : 1 ≤ (idealNorm b : ℝ) := by
  exact_mod_cast ZCount.ideal_norm_pos b

theorem shiftedScale_val (Y : PositiveScale) (b : NonzeroIdeal) :
    (shiftedScale Y b).val = Y.val / (idealNorm b : ℝ) ^ 3 := by
  simp [shiftedScale, max_eq_right (one_le_norm b)]

private theorem angular_mul (x y : ℂ) : angular (x * y) = angular x * angular y := by
  simp only [angular, norm_mul, Complex.ofReal_mul]
  exact mul_div_mul_comm _ _ _ _

private theorem angular_norm_le_one (z : ℂ) : ‖angular z‖ ≤ 1 := by
  by_cases h : z = 0
  · simp [h, angular]
  · simp [angular, norm_ne_zero_iff.mpr h]

theorem weight_norm_le_one (b : GoodIdeal S) : ‖weight D ξ k f.val b‖ ≤ 1 := by
  have : Finite (FixedSpec.PrimaryResidues D.modulus D.three_dvd) :=
    (SexticIdeals.fixed_primary_representatives moduli S D.modulus D.three_dvd
      D.valid D.admissible).1
  have : Finite (Additive (FixedSpec.PrimaryResidues D.modulus D.three_dvd)) := ‹_›
  obtain ⟨v, hv⟩ := (SexticIdeals.fixed_primary_representatives moduli S D.modulus
    D.three_dvd D.valid D.admissible).2.1 b.val b.property
  have hψ : ‖psi D ξ k f.val b‖ ≤ 1 := by
    rw [psi_on_representative _ _ _ _ _ v hv, norm_mul, AddChar.norm_apply, one_mul]
    exact (symbol_mul_and_norm ⟨D.valid, b.property⟩).2 _
  rw [weight, norm_mul, norm_pow, norm_pow, norm_star]
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hψ)).trans
    (pow_le_one₀ (norm_nonneg _) (angular_norm_le_one _))

theorem weight_one (b : GoodIdeal S) (hb : b.val.val = ⊤) :
    weight D ξ k f.val b = 1 := by
  have he : b.val = unitIdeal := Subtype.ext hb
  have hr : FixedSpec.Represents b.val (1 : FixedSpec.PrimaryResidues D.modulus D.three_dvd) :=
    he ▸ unitIdeal_rep
  rw [weight, psi_on_representative _ _ _ _ _ 1 hr]
  change _ * (ξ 0 * residueSymbolPower 6 b.val 1 _) ^ 3 = _
  rw [ξ.map_zero_eq_one, Symbols.symbol_unit_denominator 6 b.val 1 _ hb]
  simp [SexticIdeals.idealElement, SexticIdeals.Spec.idealElementValue, he,
    generator_unitIdeal, angular]

theorem weight_mul (b c j : GoodIdeal S) (hj : j.val.val = b.val.val * c.val.val) :
    weight D ξ k f.val j = weight D ξ k f.val b * weight D ξ k f.val c := by
  have hrep := (SexticIdeals.fixed_primary_representatives moduli S D.modulus
    D.three_dvd D.valid D.admissible).2.1
  obtain ⟨u, hu⟩ := hrep b.val b.property
  obtain ⟨v, hv⟩ := hrep c.val c.property
  have huv : FixedSpec.Represents j.val (u * v) := by
    unfold FixedSpec.Represents at *
    rw [Eis.normalized_generator_mul b.val c.val j.val hj, map_mul, hu, hv]
    rfl
  have hψ : psi D ξ k f.val j = psi D ξ k f.val b * psi D ξ k f.val c := by
    rw [psi_on_representative _ _ _ _ _ (u * v) huv,
      psi_on_representative _ _ _ _ _ u hu, psi_on_representative _ _ _ _ _ v hv]
    change ξ (Additive.ofMul u + Additive.ofMul v) * residueSymbolPower 6 j.val 1 _ = _
    rw [ξ.map_add_eq_mul, Symbols.symbol_mul_denominator 6 1 b.val c.val j.val _ hj]
    unfold sexticSymbol
    ring
  have he : SexticIdeals.idealElement j.val =
      SexticIdeals.idealElement b.val * SexticIdeals.idealElement c.val := by
    simp only [SexticIdeals.idealElement, SexticIdeals.Spec.idealElementValue,
      Eis.normalized_generator_mul b.val c.val j.val hj, map_mul]
  simp only [weight, he, hψ, angular_mul, star_mul, mul_pow]
  ring

private def goodMul (b c : GoodIdeal S) : GoodIdeal S :=
  ⟨⟨b.val.val * c.val.val, mul_ne_zero b.val.property c.val.property⟩,
    fun P hP hp => ((D.valid.2.2.1 P hP).2.mul_le.mp hp).elim (b.property P hP) (c.property P hP)⟩

private theorem goodMul_norm (b c : GoodIdeal S) :
    idealNorm (goodMul D b c).val = idealNorm b.val * idealNorm c.val :=
  normCard_mul b.val.property c.val.property

private theorem shiftedScale_mul (Y : PositiveScale) (b c : GoodIdeal S) :
    shiftedScale (shiftedScale Y b.val) c.val = shiftedScale Y (goodMul D b c).val := by
  apply Subtype.ext
  simp only [shiftedScale_val, goodMul_norm, Nat.cast_mul, mul_pow, div_div]

private theorem cubeCoefficient_mul (b c : GoodIdeal S) :
    cubeCoefficient D ξ k f.val b * cubeCoefficient D ξ k f.val c =
      cubeCoefficient D ξ k f.val (goodMul D b c) := by
  change weight D ξ k f.val b / _ * (weight D ξ k f.val c / _) =
    weight D ξ k f.val (goodMul D b c) / _
  rw [weight_mul D ξ k f b c (goodMul D b c) rfl, goodMul_norm, Nat.cast_mul,
    mul_div_mul_comm]

private def completedSummand (Y : PositiveScale) (p : GoodIdeal S × SquarefreeGoodIdeal S) : ℂ :=
  cubeCoefficient D ξ k f.val p.1 * pSummand D ξ k f.val V (shiftedScale Y p.1.val) p.2

private theorem completedSummand_finite (Y : PositiveScale) :
    (Function.support (completedSummand D ξ k f V Y)).Finite := by
  let B := {b : GoodIdeal S | (idealNorm b.val : ℝ) ≤ I.upper * Y.val}
  let N := {n : SquarefreeGoodIdeal S | (idealNorm n.val.val : ℝ) ≤ I.upper * Y.val}
  have hB : B.Finite := (ZCount.ideals_up_to_finite _).preimage Subtype.val_injective.injOn
  have hN : N.Finite := (ZCount.ideals_up_to_finite _).preimage
    ((Subtype.val_injective.comp Subtype.val_injective).injOn)
  apply (hB.prod hN).subset
  rintro ⟨b, n⟩ hp
  have hv : V.val ((idealNorm n.val.val : ℝ) / (shiftedScale Y b.val).val) ≠ 0 :=
    fun hz => hp (by simp [completedSummand, pSummand, hz])
  have h := (V.property.2 hv).2
  rw [shiftedScale_val, div_div_eq_mul_div] at h
  have hprod := (div_le_iff₀ Y.property).mp h
  have hb := one_le_norm b.val
  have hn := one_le_norm n.val.val
  have hb3 : (idealNorm b.val : ℝ) ≤ (idealNorm b.val : ℝ) ^ 3 :=
    le_self_pow₀ hb (by decide)
  have hb' : (1 : ℝ) ≤ (idealNorm b.val : ℝ) ^ 3 := hb.trans hb3
  exact ⟨(hb3.trans (le_mul_of_one_le_left (by positivity) hn)).trans hprod,
    (le_mul_of_one_le_right (by positivity) hb').trans hprod⟩

theorem completed_row (Y : PositiveScale) :
    T D ξ k f.val V Y =
      ∑' b : GoodIdeal S, cubeCoefficient D ξ k f.val b *
        P D ξ k f.val V (shiftedScale Y b.val) := by
  have he : T D ξ k f.val V Y = ∑' p : GoodIdeal S × SquarefreeGoodIdeal S,
      completedSummand D ξ k f V Y p := by
    rw [t_eq_double_sum, ← (Equiv.prodComm (GoodIdeal S) (SquarefreeGoodIdeal S)).tsum_eq]
    apply tsum_congr
    rintro ⟨b, n⟩
    simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, completedSummand, cubeCoefficient, pSummand,
      shiftedScale_val, div_div_eq_mul_div, Complex.ofReal_mul, Complex.ofReal_natCast]
    change _ = weight D ξ k f.val b / _ * _
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hs : Summable (completedSummand D ξ k f V Y) :=
    summable_of_hasFiniteSupport (completedSummand_finite D ξ k f V Y)
  rw [he, hs.tsum_prod]
  simp only [completedSummand, tsum_mul_left, P]

private theorem shiftedScale_le (Y : PositiveScale) (b : NonzeroIdeal) :
    (shiftedScale Y b).val ≤ Y.val := by
  rw [shiftedScale_val]
  exact div_le_self Y.property.le (one_le_pow₀ (one_le_norm b))

private theorem short_P (Y : PositiveScale) (h : I.upper * Y.val < 1) :
    P D ξ k f.val V Y = 0 := by
  unfold P
  rw [← tsum_zero (β := SquarefreeGoodIdeal S)]
  apply tsum_congr
  intro n
  have hV : V.val ((idealNorm n.val.val : ℝ) / Y.val) = 0 := by
    by_contra hn
    exact not_lt_of_ge ((one_le_norm _).trans
      ((div_le_iff₀ Y.property).mp (V.property.2 hn).2)) h
  simp [pSummand, hV]

private theorem short_T (Y : PositiveScale) (h : I.upper * Y.val < 1) :
    T D ξ k f.val V Y = 0 := by
  rw [completed_row]
  rw [← tsum_zero (β := GoodIdeal S)]
  apply tsum_congr
  intro b
  rw [short_P D ξ k f V _ (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (shiftedScale_le Y b.val) (I.lower_pos.le.trans I.lower_le_upper))
    h), mul_zero]

private theorem short_shift (Y : PositiveScale) (b : NonzeroIdeal)
    (h : I.upper * Y.val < (idealNorm b : ℝ)) :
    I.upper * (shiftedScale Y b).val < 1 := by
  have hb := le_self_pow₀ (one_le_norm b) (n := 3) (by decide)
  rw [shiftedScale_val, ← mul_div_assoc, div_lt_one (pow_pos (norm_pos b) _)]
  exact h.trans_le hb

theorem row_sums_finite (Y : PositiveScale) :
    (Function.support fun b : GoodIdeal S => cubeCoefficient D ξ k f.val b *
      P D ξ k f.val V (shiftedScale Y b.val)).Finite ∧
    (Function.support fun b : GoodIdeal S =>
      (idealMobius b.val : ℂ) * cubeCoefficient D ξ k f.val b *
        T D ξ k f.val V (shiftedScale Y b.val)).Finite := by
  have hf : {b : GoodIdeal S | (idealNorm b.val : ℝ) ≤ I.upper * Y.val}.Finite :=
    (ZCount.ideals_up_to_finite _).preimage Subtype.val_injective.injOn
  constructor
  · refine hf.subset fun b hb => ?_
    change (idealNorm b.val : ℝ) ≤ I.upper * Y.val
    refine le_of_not_gt fun h => hb ?_
    change cubeCoefficient D ξ k f.val b * P D ξ k f.val V (shiftedScale Y b.val) = 0
    rw [short_P D ξ k f V _ (short_shift Y b.val h), mul_zero]
  · refine hf.subset fun b hb => ?_
    change (idealNorm b.val : ℝ) ≤ I.upper * Y.val
    refine le_of_not_gt fun h => hb ?_
    change (idealMobius b.val : ℂ) * cubeCoefficient D ξ k f.val b *
      T D ξ k f.val V (shiftedScale Y b.val) = 0
    rw [short_T D ξ k f V _ (short_shift Y b.val h), mul_zero]

private theorem norm_le_mul_norms (b c : NonzeroIdeal) :
    (idealNorm b : ℝ) ≤ (idealNorm b : ℝ) * (idealNorm c : ℝ) :=
  le_mul_of_one_le_right (norm_pos b).le (one_le_norm c)

private def inversionSummand (Y : PositiveScale) (p : GoodIdeal S × GoodIdeal S) : ℂ :=
  (idealMobius p.1.val : ℂ) * (cubeCoefficient D ξ k f.val (goodMul D p.1 p.2) *
    P D ξ k f.val V (shiftedScale Y (goodMul D p.1 p.2).val))

private theorem inversionSummand_finite (Y : PositiveScale) :
    (Function.support (inversionSummand D ξ k f V Y)).Finite := by
  let B := {b : GoodIdeal S | (idealNorm b.val : ℝ) ≤ I.upper * Y.val}
  have hB : B.Finite := (ZCount.ideals_up_to_finite _).preimage Subtype.val_injective.injOn
  apply (hB.prod hB).subset
  rintro ⟨b, c⟩ hp
  have h : (idealNorm (goodMul D b c).val : ℝ) ≤ I.upper * Y.val := by
    refine le_of_not_gt fun h => hp ?_
    simp [inversionSummand, short_P D ξ k f V _ (short_shift Y (goodMul D b c).val h)]
  rw [goodMul_norm, Nat.cast_mul] at h
  exact ⟨(norm_le_mul_norms _ _).trans h,
    (norm_le_mul_norms c.val b.val).trans ((mul_comm _ _).le.trans h)⟩

private def productFiberEquiv (j : GoodIdeal S) :
    {p : GoodIdeal S × GoodIdeal S // goodMul D p.1 p.2 = j} ≃
      {b : NonzeroIdeal // j.val.val ≤ b.val} := by
  refine Equiv.ofBijective (fun p => ⟨p.val.1.val, ?_⟩) ⟨?_, ?_⟩
  · exact (congrArg (fun x : GoodIdeal S => x.val.val) p.property).ge.trans Ideal.mul_le_left
  · intro p q h
    have h₁ : p.val.1 = q.val.1 := Subtype.ext
      (congrArg (fun b : {b : NonzeroIdeal // j.val.val ≤ b.val} => b.val) h)
    have hh := p.property.trans q.property.symm
    change goodMul D p.val.1 p.val.2 = goodMul D q.val.1 q.val.2 at hh
    rw [h₁] at hh
    have h₂ : p.val.2 = q.val.2 :=
      Subtype.ext (Subtype.ext (mul_left_cancel₀ q.val.1.val.property
        (congrArg (fun x : GoodIdeal S => x.val.val) hh)))
    exact Subtype.ext (Prod.ext h₁ h₂)
  · intro b
    obtain ⟨c, hc⟩ := Ideal.dvd_iff_le.mpr b.property
    let bg : GoodIdeal S := ⟨b.val, fun P hP h => j.property P hP (b.property.trans h)⟩
    let cg : GoodIdeal S := ⟨⟨c, fun h => j.val.property (by simp [hc, h])⟩,
      fun P hP h => j.property P hP (hc.le.trans (Ideal.mul_le_right.trans h))⟩
    exact ⟨⟨(bg, cg), Subtype.ext (Subtype.ext hc.symm)⟩, rfl⟩

private theorem mobius_fiber (D : ResidueData moduli S) (j : GoodIdeal S) :
    (∑' b : {b : NonzeroIdeal // j.val.val ≤ b.val}, (idealMobius b.val : ℂ)) =
      if j.val.val = ⊤ then 1 else 0 := by
  classical
  let B := {b : NonzeroIdeal | (idealNorm b : ℝ) ≤ idealNorm j.val}
  have hB : B.Finite := ZCount.ideals_up_to_finite _
  have hdiv (b : NonzeroIdeal) (hb : j.val.val ≤ b.val) : b ∈ B := by
    obtain ⟨p, hp⟩ := (productFiberEquiv D j).surjective ⟨b, hb⟩
    have he : p.val.1.val = b := congrArg Subtype.val hp
    change (idealNorm b : ℝ) ≤ idealNorm j.val
    have hj : j.val = (goodMul D p.val.1 p.val.2).val :=
      congrArg Subtype.val p.property.symm
    rw [← he, hj, goodMul_norm, Nat.cast_mul]
    exact norm_le_mul_norms _ _
  have hf : Function.support (fun b : NonzeroIdeal =>
      if j.val.val ≤ b.val then idealMobius b else 0) ⊆ (hB.toFinset : Set NonzeroIdeal) := by
    intro b hb
    have hd : j.val.val ≤ b.val := by
      by_contra h
      exact hb (by simp [h])
    exact hB.mem_toFinset.mpr (hdiv b hd)
  have hm := Eis.mobius_divisor_sum j.val
  rw [finsum_eq_sum_of_support_subset _ hf] at hm
  let divisors := hB.toFinset.filter (fun b => j.val.val ≤ b.val)
  let e : {b : NonzeroIdeal // j.val.val ≤ b.val} ≃ (divisors : Type) :=
    Equiv.subtypeEquivRight fun b => ⟨fun h => Finset.mem_filter.mpr
      ⟨hB.mem_toFinset.mpr (hdiv b h), h⟩, fun h => (Finset.mem_filter.mp h).2⟩
  calc
    _ = ∑' b : (divisors : Type), (idealMobius b.val : ℂ) := e.tsum_eq _
    _ = ∑ b ∈ divisors, (idealMobius b : ℂ) :=
      Finset.tsum_subtype' divisors (fun b => (idealMobius b : ℂ))
    _ = _ := by
      rw [Finset.sum_filter]
      exact_mod_cast hm

private def goodOne : GoodIdeal S :=
  ⟨unitIdeal, fun P hP h => (D.valid.2.2.1 P hP).2.ne_top (top_le_iff.mp h)⟩

private theorem goodOne_norm : idealNorm (goodOne D).val = 1 := by
  change Nat.card (Integer ⧸ (⊤ : Ideal Integer)) = 1
  have : Subsingleton (Integer ⧸ (⊤ : Ideal Integer)) := Ideal.Quotient.subsingleton_iff.mpr rfl
  exact Nat.card_unique

theorem mobius_inversion (Y : PositiveScale) :
    P D ξ k f.val V Y =
      ∑' b : GoodIdeal S, (idealMobius b.val : ℂ) * cubeCoefficient D ξ k f.val b *
        T D ξ k f.val V (shiftedScale Y b.val) := by
  classical
  have hs : Summable (inversionSummand D ξ k f V Y) :=
    summable_of_hasFiniteSupport (inversionSummand_finite D ξ k f V Y)
  symm
  calc
    _ = ∑' p : GoodIdeal S × GoodIdeal S, inversionSummand D ξ k f V Y p := by
      rw [hs.tsum_prod]
      apply tsum_congr
      intro b
      rw [completed_row, ← tsum_mul_left]
      apply tsum_congr
      intro c
      simp only [inversionSummand, ← shiftedScale_mul, ← cubeCoefficient_mul]
      ring
    _ = ∑' j : GoodIdeal S, (if j.val.val = ⊤ then 1 else (0 : ℂ)) *
          (cubeCoefficient D ξ k f.val j * P D ξ k f.val V (shiftedScale Y j.val)) := by
      rw [← (hs.hasSum.tsum_fiberwise (fun p : GoodIdeal S × GoodIdeal S =>
        goodMul D p.1 p.2)).tsum_eq]
      apply tsum_congr
      intro j
      rw [← mobius_fiber D j, ← tsum_mul_right,
        ← (productFiberEquiv D j).tsum_eq]
      apply tsum_congr
      intro p
      have he : goodMul D p.val.1 p.val.2 = j := p.property
      simp only [inversionSummand, he]
      rfl
    _ = P D ξ k f.val V Y := by
      rw [tsum_eq_single (goodOne D)]
      · have hscale : shiftedScale Y (goodOne D).val = Y := by
          apply Subtype.ext
          simp [shiftedScale_val, goodOne_norm]
        rw [ite_eq_left (show (goodOne D).val.val = ⊤ from rfl)]
        change 1 * ((weight D ξ k f.val (goodOne D) / _) * _) = _
        rw [weight_one D ξ k f _ rfl, goodOne_norm, hscale]
        norm_num
      · intro j hj
        have htop : j.val.val ≠ ⊤ := fun h => hj (Subtype.ext (Subtype.ext h))
        simp [htop]

end

end OrdinaryV89.SexticRowInversion
