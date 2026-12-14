import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.LocalGowers
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.LocalOrthogonality
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.LocalInverse
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.LocalOrthogonality
open Filter MeasureTheory
open scoped BigOperators Topology

namespace LocalUniformity.LocalGowers

open AtomSpec CubeSpec Lengths

open private gowers_mul zeroExtend_mul localUniformity_mul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.LocalInverse

private theorem arithmetic_one_bounded {f : ArithmeticSequence}
    (hf : f = liouville ∨ f = moebius) : OneBounded f := by
  rcases hf with rfl | rfl
  · intro n hn
    rw [liouville_eq_parity n hn, norm_pow]
    simp
  · intro n _
    rw [moebius, Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

private theorem orthogonality_bounds {N : NilpotentLieGroup.{0,0}} {k : ℕ}
    {M : FilteredNilmanifold N k} (F : M.Quotient → ℂ) (hF : ∀ z, ‖F z‖ ≤ 1)
    {a : ArithmeticSequence} {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n, 0 < n → ‖a n‖ ≤ C) {X H : ℝ} (hH : 1 ≤ H) (hHX : H ≤ X) :
    0 ≤ localUniformity F a X H ∧ localUniformity F a X H ≤ (2 * C) * (X * H) := by
  have hnonneg x : 0 ≤ localCorrelation F a x H := Real.iSup_nonneg (fun _ => norm_nonneg _)
  refine ⟨integral_nonneg hnonneg, ?_⟩
  have hbound x : localCorrelation F a x H ≤ (2 * C) * H := by
    let J : ShortInterval := ⟨x, H⟩
    refine Real.iSup_le (fun g => ?_) (by positivity)
    calc
      ‖∑ n ∈ J.integers, zeroExtend a n * nilsequence F g n‖
          ≤ ∑ n ∈ J.integers, ‖zeroExtend a n * nilsequence F g n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ J.integers, C := by
        apply Finset.sum_le_sum
        intro n _
        have hz : ‖zeroExtend a n‖ ≤ C := by
          by_cases hn : 0 < n
          · simpa [zeroExtend, hn] using ha n.toNat (Int.pos_iff_toNat_pos.mp hn)
          · simpa [zeroExtend, hn] using hC
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hF _)).trans hz
      _ = (J.integers.card : ℝ) * C := by simp
      _ ≤ (H + 1) * C := by
        apply mul_le_mul_of_nonneg_right _ hC
        have hc := (abs_lt.mp (Lengths.interval_card J (by positivity))).2
        change (J.integers.card : ℝ) - H < 1 at hc
        linarith
      _ ≤ (2 * C) * H := by nlinarith
  have hX : 0 ≤ X := by linarith
  unfold localUniformity
  calc
    _ ≤ ∫ _ in Set.Icc X (2 * X), (2 * C) * H :=
      integral_mono_of_nonneg (Eventually.of_forall hnonneg)
        (integrableOn_const measure_Icc_lt_top.ne) (Eventually.of_forall hbound)
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
      ring

private theorem fixed_tests_of_cutoff {N : NilpotentLieGroup.{0,0}} {k : ℕ}
    {M : FilteredNilmanifold N k} (F : M.Quotient → ℂ) (hF : ∀ z, ‖F z‖ ≤ 1)
    (a b : ArithmeticSequence) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ n, 0 < n → ‖a n‖ ≤ C) (hb : ∀ n, 0 < n → ‖b n‖ ≤ C)
    (hcut : ∀ L : ℝ → ℝ, (∀ X, 0 < L X) → Tendsto L atTop atTop →
      (∀ᶠ X in atTop, L X ≤ X) →
      Tendsto (fun X => sSup ((fun H =>
        (localUniformity F a X H + localUniformity F b X H) / (X * H)) ''
          Set.Icc (L X) X)) atTop (𝓝 0))
    (X H : ℕ → ℝ) (hX : Tendsto X atTop atTop) (hH : Tendsto H atTop atTop)
    (had : ∀ᶠ m in atTop, ShortAdmissible (X m) (H m)) :
    Tendsto (fun m => localUniformity F a (X m) (H m) / (X m * H m)) atTop (𝓝 0) := by
  let S (x h : ℝ) := (localUniformity F a x h + localUniformity F b x h) / (x * h)
  have had' : ∀ᶠ m in atTop, Admissible 1 (X m) (H m) :=
    had.and (hH.eventually_ge_atTop 1)
  obtain ⟨hseq, hcof, _⟩ := Lengths.length_quantifiers 1 S (4 * C)
    (fun x h hh => by
      have ha' := (orthogonality_bounds F hF hC ha hh.2 hh.1.2).1
      have hb' := (orthogonality_bounds F hF hC hb hh.2 hh.1.2).1
      exact div_nonneg (add_nonneg ha' hb') (mul_nonneg (hh.1.1.le.trans hh.1.2) hh.1.1.le))
    (fun x h hh => by
      have ha' := (orthogonality_bounds F hF hC ha hh.2 hh.1.2).2
      have hb' := (orthogonality_bounds F hF hC hb hh.2 hh.1.2).2
      dsimp [S]
      rw [div_le_iff₀ (mul_pos (hh.1.1.trans_le hh.1.2) hh.1.1)]
      linarith)
  have hCof : CutoffVanishes 1 S := by
    intro L hLpos hL hLX
    apply (hcut L hLpos hL hLX).congr'
    filter_upwards [hL.eventually_ge_atTop 1] with x hx
    exact (Lengths.length_sup_eq_Icc 1 S (L x) x (hLpos x) hx).symm
  have hs := hseq.mp (hcof.mpr hCof) X H hX hH had'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs ?_ ?_
  · filter_upwards [had'] with m hm
    exact div_nonneg (orthogonality_bounds F hF hC ha hm.2 hm.1.2).1
      (mul_nonneg (hm.1.1.le.trans hm.1.2) hm.1.1.le)
  · filter_upwards [had'] with m hm
    have hb' := (orthogonality_bounds F hF hC hb hm.2 hm.1.2).1
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hb')
      (mul_nonneg (hm.1.1.le.trans hm.1.2) hm.1.1.le)

private theorem mean_vanishes (j : ℕ) (hj : 2 ≤ j)
    (a : ArithmeticSequence) (C : ℝ) (ha : ∀ n, 0 < n → ‖a n‖ ≤ C)
    (htest : ∀ (X H : ℕ → ℝ), Tendsto X atTop atTop → Tendsto H atTop atTop →
      (∀ᶠ m in atTop, ShortAdmissible (X m) (H m)) →
      ∀ (k : ℕ) (N : NilpotentLieGroup.{0,0}) (M : FilteredNilmanifold N k)
        (d : ℕ) (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ),
        IsFixedObservable B F →
        Tendsto (fun m => localUniformity F a (X m) (H m) / (X m * H m)) atTop (𝓝 0)) :
    UniformVanishes 0 (fun X H =>
      (∫ x in Set.Icc X (2 * X), intervalGowers j ⟨x, H⟩ (zeroExtend a)) / X) := by
  by_contra hfail
  obtain ⟨ε, hε, X, H, _, _, hX, hH, hbad⟩ := Lengths.bad_lengths _ _ hfail
  have had : ∀ᶠ m in atTop, ShortAdmissible (X m) (H m) :=
    Eventually.of_forall fun m => (hbad m).1.1
  let D : ℝ := max 1 C
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  let f : ArithmeticSequence := fun n => (↑D⁻¹ : ℂ) * a n
  have hf : ∀ (m n : ℕ), 0 < n → ‖f n‖ ≤ 3 := by
    intro _ n hn
    dsimp [f]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hD.le)]
    calc
      _ ≤ D⁻¹ * D := mul_le_mul_of_nonneg_left ((ha n hn).trans (le_max_right _ _))
        (inv_nonneg.mpr hD.le)
      _ ≤ 3 := by rw [inv_mul_cancel₀ hD.ne']; norm_num
  have hlim := LocalInverse.meanGowers j hj (fun _ => f) X H hf hX hH had
    (fun k _ N M d B F hF => by
      have ht := htest X H hX hH had k N M d B F hF
      simpa only [f, localUniformity_mul _ _ _ _ (inv_nonneg.mpr hD.le),
        mul_div_assoc, mul_zero] using (tendsto_const_nhds (x := D⁻¹)).mul ht)
  have heq m :
      (∫ x in Set.Icc (X m) (2 * X m), intervalGowers j ⟨x, H m⟩ (zeroExtend f)) / X m =
        D⁻¹ * ((∫ x in Set.Icc (X m) (2 * X m),
          intervalGowers j ⟨x, H m⟩ (zeroExtend a)) / X m) := by
    rw [show zeroExtend f = fun n => (↑D⁻¹ : ℂ) * zeroExtend a n from
      funext (zeroExtend_mul D⁻¹ a)]
    simp_rw [gowers_mul j (by omega) _ _ (inv_nonneg.mpr hD.le), integral_const_mul, mul_div_assoc]
  have hzero := (tendsto_const_nhds (x := D)).mul hlim
  simp only [heq, ← mul_assoc, mul_inv_cancel₀ hD.ne', one_mul, mul_zero] at hzero
  obtain ⟨m, hm⟩ := ((tendsto_order.1 hzero).2 ε hε).exists
  exact (not_lt_of_ge (hbad m).2) hm

theorem meanLocalGowers_conditional
    (horth : LocalOrthogonalitySpec.localOrthogonalityStatement.{0,0}) :
    LocalGowersSpec.meanLocalGowersStatement := by
  intro j hj f hf
  rcases hf with rfl | rfl
  · apply mean_vanishes j hj liouville 1 (arithmetic_one_bounded (Or.inl rfl))
    intro X H hX hH had _ _ _ _ B F hF
    exact fixed_tests_of_cutoff F hF.2.2 liouville moebius 1 zero_le_one
      (arithmetic_one_bounded (Or.inl rfl)) (arithmetic_one_bounded (Or.inr rfl))
      (horth B F hF) X H hX hH had
  · apply mean_vanishes j hj moebius 1 (arithmetic_one_bounded (Or.inr rfl))
    intro X H hX hH had _ _ _ _ B F hF
    exact fixed_tests_of_cutoff F hF.2.2 moebius liouville 1 zero_le_one
      (arithmetic_one_bounded (Or.inr rfl)) (arithmetic_one_bounded (Or.inl rfl))
      (by simpa only [add_comm] using horth B F hF) X H hX hH had

theorem periodicMeanLocalGowers_conditional
    (horth : LocalOrthogonalitySpec.periodicLocalOrthogonalityStatement.{0,0}) :
    LocalGowersSpec.periodicMeanLocalGowersStatement := by
  intro j hj f hf w hw
  obtain ⟨C, hC, hwb⟩ := hw.1
  have hb {g : ArithmeticSequence} (hg : g = liouville ∨ g = moebius) (n : ℕ) (hn : 0 < n) :
      ‖g n * w n‖ ≤ C := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (arithmetic_one_bounded hg n hn)).trans (hwb n hn)
  rcases hf with rfl | rfl
  · apply mean_vanishes j hj _ C (hb (Or.inl rfl))
    intro X H hX hH had _ _ _ _ B F hF
    exact fixed_tests_of_cutoff F hF.2.2 _ _ C hC (hb (Or.inl rfl)) (hb (Or.inr rfl))
      (horth B F hF w w hw hw) X H hX hH had
  · apply mean_vanishes j hj _ C (hb (Or.inr rfl))
    intro X H hX hH had _ _ _ _ B F hF
    exact fixed_tests_of_cutoff F hF.2.2 _ _ C hC (hb (Or.inr rfl)) (hb (Or.inl rfl))
      (by simpa only [add_comm] using horth B F hF w w hw hw) X H hX hH had

end LocalUniformity.LocalGowers

theorem _root_.«LocalUniformity».«LocalGowers».«meanLocalGowers» : _root_.«LocalUniformity».«LocalGowersSpec».«meanLocalGowersStatement» :=
  @_root_.«LocalUniformity».«LocalGowers».«meanLocalGowers_conditional» (@_root_.«LocalUniformity».«LocalOrthogonality».«localOrthogonality».{0, 0})
theorem _root_.«LocalUniformity».«LocalGowers».«periodicMeanLocalGowers» : _root_.«LocalUniformity».«LocalGowersSpec».«periodicMeanLocalGowersStatement» :=
  @_root_.«LocalUniformity».«LocalGowers».«periodicMeanLocalGowers_conditional» (@_root_.«LocalUniformity».«LocalOrthogonality».«periodicLocalOrthogonality».{0, 0})
