import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CrudePair
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.Transfer
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.Correction
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LongBeyond
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Fixed
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.Transfer
namespace OrdinaryV89.CrudePair

open Filter LocalUniformity
open scoped Topology

universe u v

open private height_box_margin rescale_long_twists uniformity_zero from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.Fixed

private theorem correctionBound_pos : 0 < CorrectionSpec.correctionBound := by
  let f : ArithmeticSequence := 1
  have hm : OrdinaryV89.Multiplicative f := ⟨rfl, by
    intro m n _ _ _
    simp [f]⟩
  have hf : OneBounded f := by intro n hn; simp [f]
  obtain ⟨hs, hsum⟩ := Correction.correction_over_index_bound f hm hf
  have hone := (Correction.primePowerCorrection_properties f).1.1
  have hweight := hs.le_tsum 1 (fun d _ => by positivity)
  rw [Nat.cast_one, div_one, hone, norm_one] at hweight
  exact zero_lt_one.trans_le (hweight.trans hsum)

/-- Transfer at the boundedly dilated scales rules out a maximizing pair
outside the enlarged box at the original scale. -/
theorem crudePair_conditional
    (transfer : TransferSpec.transferStatement.{u,v}) :
    CrudePairSpec.crudePairStatement.{u,v} := by
  classical
  intro N k dim M basis F hF η hη
  let C₀ := CorrectionSpec.correctionBound
  have hC₀ : 0 < C₀ := correctionBound_pos
  have htend :
      Tendsto (fun D : ℝ => 3 * C₀ * D ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
      (3 * C₀)
  obtain ⟨D₀, hD₀, htail⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (htend.eventually (eventually_le_nhds (by positivity : 0 < η / 2)))).exists
  let η₀ := η / (4 * C₀)
  obtain ⟨C, B, A, hC, _, hA, htransfer⟩ := transfer basis F hF η₀ (by positivity)
  have hC₁ : 1 ≤ C := by linarith
  have hA₁ : 1 ≤ A + 1 := by linarith
  refine ⟨C, A + 1, ?_⟩
  by_contra! hfailure
  have hbad (j : ℕ) :
      ∃ (X H : ℝ) (f : ArithmeticSequence) (a : ModelPair),
        (j : ℝ) ≤ X ∧ (j : ℝ) ≤ H ∧ ShortAdmissible X H ∧
        OneBounded f ∧ CoprimeMultiplicative f ∧ ModelSpec.IsChoice f X a ∧
        η * X * H ≤ AtomSpec.localUniformity F f X H ∧
        (modelLog X ^ C < (a.xi.character.conductor : ℝ) ∨ X ^ (A + 1) < |a.tau|) := by
    obtain ⟨X, H, f, a, hx, hh, had, hf, hm, ha, hb, hout⟩ :=
      hfailure (j : ℝ) (j : ℝ) hC₁ hA₁
    refine ⟨X, H, f, a, hx, hh, had, hf, hm, ha, hb, ?_⟩
    by_cases hq : (a.xi.character.conductor : ℝ) ≤ modelLog X ^ C
    · exact Or.inr (hout hq)
    · exact Or.inl (lt_of_not_ge hq)
  choose X H f a hX hH had hf hm ha hBias hBeyond using hbad
  choose d hd hdD hExtensionBias using fun j =>
    Fixed.extensionBias basis F hF η D₀ hη hD₀ htail (X j) (H j) (f j)
      (had j) (hf j) (hm j) (hBias j)
  let Y (j : ℕ) := X j / (d j : ℝ)
  let J (j : ℕ) := H j / (d j : ℝ)
  let r (j : ℕ) := LocalUniformity.completeExtension (f j)
  have hd₁ (j : ℕ) : 1 ≤ (d j : ℝ) := by exact_mod_cast hd j
  have hdpos (j : ℕ) : 0 < (d j : ℝ) := one_pos.trans_le (hd₁ j)
  have hXpos (j : ℕ) : 0 < X j := (had j).1.trans_le (had j).2
  have hXlim : Tendsto X atTop atTop := tendsto_atTop_mono hX tendsto_natCast_atTop_atTop
  have hYJ (j : ℕ) : ShortAdmissible (Y j) (J j) :=
    ⟨div_pos (had j).1 (hdpos j), div_le_div_of_nonneg_right (had j).2 (hdpos j).le⟩
  have hJlim : Tendsto J atTop atTop := by
    refine tendsto_atTop_mono ?_
      (Tendsto.atTop_div_const (one_pos.trans_le hD₀) tendsto_natCast_atTop_atTop)
    intro j
    calc
      (j : ℝ) / D₀ ≤ H j / D₀ :=
        div_le_div_of_nonneg_right (hH j) (by positivity)
      _ ≤ J j := div_le_div_of_nonneg_left (had j).1.le (hdpos j) (hdD j)
  have hYlim : Tendsto Y atTop atTop := tendsto_atTop_mono (fun j => (hYJ j).2) hJlim
  have hDil : DilSpec.DilationAlong B Y r := by
    apply Eventually.of_forall
    intro j
    obtain ⟨hmul, _, hbounded⟩ := Correction.completeExtension_properties (f j)
    have hr := hbounded (hf j)
    exact ⟨r j, hr, fun p hp _ => ⟨hr p hp.pos, fun n hn => hmul.2 p n hp.pos hn⟩⟩
  obtain ⟨κ, hκ, hlong⟩ := LongBeyond.longBeyond
  have hLong : DilSpec.LongCriterion A C Y r := by
    refine ⟨κ, hκ, ?_⟩
    intro D hD
    obtain ⟨K, hK, hlim⟩ := hlong A C (D + 1) hA.le hC₁ (by linarith)
    refine ⟨K, hK, ?_⟩
    filter_upwards [hXlim.eventually hlim, hXlim.eventually (height_box_margin A hA.le),
      (Real.tendsto_log_atTop.comp hXlim).eventually_ge_atTop (max 1 (max D₀ (1 + Real.log D₀)))]
      with j hj hmargin hlog
    have hnz : ¬ ModelSpec.ZeroOnPositive (f j) := by
      intro hz
      have hb := hBias j
      rw [uniformity_zero F hz] at hb
      exact (not_le_of_gt (mul_pos (mul_pos hη (hXpos j)) (had j).1)) hb
    have hout :
        modelLog (X j) ^ C < (a j).xi.character.conductor ∨
          X j ^ A + 2 * modelLog (X j) ^ (1 / 50 : ℝ) < |(a j).tau| :=
      (hBeyond j).imp id (fun ht => hmargin.trans_lt ht)
    have hAtX := hj (f j) (a j) (hf j) (hm j) hnz ((ha j).2 hnz) hout
    exact rescale_long_twists hA.le hC₁ hD hκ hK (hXpos j) (hd₁ j) (hdD j) hlog hAtX
  obtain ⟨j, hj⟩ :=
    (htransfer Y J r ⟨hYlim, hJlim, Eventually.of_forall hYJ⟩ hDil hLong).exists
  have hη₀ : η₀ ≤ η / (2 * C₀) :=
    div_le_div_of_nonneg_left hη.le (by positivity) (by linarith)
  have hle : η₀ * Y j * J j ≤ AtomSpec.localUniformity F (r j) (Y j) (J j) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη₀
      ((hYJ j).1.trans_le (hYJ j).2).le) (hYJ j).1.le).trans (hExtensionBias j)
  exact (not_lt_of_ge hle) hj

end OrdinaryV89.CrudePair

universe v8_closure_ded94d86a7cd5916_u0 v8_closure_ded94d86a7cd5916_u1
theorem _root_.«OrdinaryV89».«CrudePair».«crudePair» : _root_.«OrdinaryV89».«CrudePairSpec».«crudePairStatement».{v8_closure_ded94d86a7cd5916_u0, v8_closure_ded94d86a7cd5916_u1} :=
  @_root_.«OrdinaryV89».«CrudePair».«crudePair_conditional».{v8_closure_ded94d86a7cd5916_u0, v8_closure_ded94d86a7cd5916_u1} (@_root_.«OrdinaryV89».«Transfer».«transfer».{v8_closure_ded94d86a7cd5916_u0, v8_closure_ded94d86a7cd5916_u1})
