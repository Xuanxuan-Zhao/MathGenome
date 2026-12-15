import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ModelLocal
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CenteredTransfer
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.Correction
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Scalar
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CenteredTransfer
open Filter Set MeasureTheory
open scoped Topology BigOperators

namespace OrdinaryV89.ModelLocal

open LocalUniformity LocalUniformity.PowerSpec LocalUniformity.PrimePowersSpec
open private at_one positive_polynomials window_bdd correlation_integrable tail_as_terms
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.PrimePowers

noncomputable section

universe u v

private theorem uniformity_nonneg {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    {M : FilteredNilmanifold N k} (F : M.Quotient → ℂ)
    (b : ArithmeticSequence) (X H : ℝ) :
    0 ≤ AtomSpec.localUniformity F b X H := by
  apply integral_nonneg
  intro x
  exact Real.iSup_nonneg (fun _ => norm_nonneg _)

variable {N : NilpotentLieGroup.{u,v}} {k dim : ℕ} {M : FilteredNilmanifold N k}
variable (B : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ)
variable (hF : AtomSpec.IsFixedObservable B F)

include B hF in
private theorem uniformity_sum_le {ι : Type*} (s : Finset ι) (r : ι → ArithmeticSequence)
    (c : ι → ℂ) (b : ArithmeticSequence) {X H : ℝ} (hH : 0 < H) (hHX : H ≤ X)
    (hb : ∀ n : ℕ, 0 < n → b n = ∑ i ∈ s, c i * r i n) :
    AtomSpec.localUniformity F b X H / (X * H) ≤
      ∑ i ∈ s, ‖c i‖ * (AtomSpec.localUniformity F (r i) X H / (X * H)) := by
  let := positive_polynomials B
  have hX := hH.trans_le hHX
  have hin (i : ι) : IntegrableOn (fun x => ‖c i‖ * AtomSpec.localCorrelation F (r i) x H)
      (Icc X (2 * X)) := (correlation_integrable B F hF _ hH hHX).const_mul _
  have hi : IntegrableOn (fun x => ∑ i ∈ s, ‖c i‖ * AtomSpec.localCorrelation F (r i) x H)
      (Icc X (2 * X)) := integrable_finsetSum _ (fun i _ => hin i)
  have hp (x : ℝ) : AtomSpec.localCorrelation F b x H ≤
      ∑ i ∈ s, ‖c i‖ * AtomSpec.localCorrelation F (r i) x H := by
    apply ciSup_le
    intro g
    let I := (ShortInterval.mk x H).integers
    let t := AtomSpec.nilsequence F g
    have hsum : (∑ n ∈ I, zeroExtend b n * t n) =
        ∑ i ∈ s, c i * ∑ n ∈ I, zeroExtend (r i) n * t n := by
      simp only [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n _
      rw [← Finset.sum_mul]
      by_cases hn : 0 < n
      · simp [LocalUniformity.zeroExtend, hn, hb _ (Int.pos_iff_toNat_pos.mp hn)]
      · simp [LocalUniformity.zeroExtend, hn]
    change ‖∑ n ∈ I, zeroExtend b n * t n‖ ≤ _
    rw [hsum]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (le_ciSup (window_bdd F hF.2.2 (r i) ⟨x,H⟩) g) (norm_nonneg _)
  have h := setIntegral_mono_on (correlation_integrable B F hF _ hH hHX)
    hi measurableSet_Icc (fun x _ => hp x)
  apply (div_le_div_of_nonneg_right h (mul_pos hX hH).le).trans_eq
  rw [integral_finsetSum _ (fun i _ => hin i), Finset.sum_div]
  exact Finset.sum_congr rfl (fun i _ => by rw [integral_const_mul, mul_div_assoc]; rfl)

private theorem uniformity_zero (b : ArithmeticSequence) (hb : ModelSpec.ZeroOnPositive b)
    (X H : ℝ) : AtomSpec.localUniformity F b X H = 0 := by
  have he (n : ℤ) : zeroExtend b n = 0 := by
    by_cases hn : 0 < n
    · simp [LocalUniformity.zeroExtend, hn, hb _ (Int.pos_iff_toNat_pos.mp hn)]
    · simp [LocalUniformity.zeroExtend, hn]
  simp [AtomSpec.localUniformity, AtomSpec.localCorrelation, he]

private theorem correction_sum_bound {f : ArithmeticSequence} (hf : Multiplicative f)
    (hb : OneBounded f) (s : Finset ℕ) :
    ∑ d ∈ s, ‖primePowerCorrection f d‖ / (d : ℝ) ≤ correctionBound := by
  obtain ⟨hs, hbound⟩ := Correction.correction_over_index_bound f hf hb
  exact (hs.sum_le_tsum s (fun d _ => by positivity)).trans hbound

include B hF in
private theorem correction_tail_local (f w r : ArithmeticSequence) (hf : Multiplicative f)
    (hb : OneBounded f) (hr : OneBounded r)
    (hw : ∀ d : ℕ, 0 < d → ‖w d‖ ≤ ‖primePowerCorrection f d‖)
    {X H D₀ : ℝ} (hH : 0 < H) (hHX : H ≤ X) (hD : 0 < D₀) :
    AtomSpec.localUniformity F (convolutionTail w r D₀) X H / (X * H) ≤
      3 * correctionBound * D₀ ^ (-(1 / 4 : ℝ)) := by
  have htail := PrimePowers.integratedTail B F hF w r hr X H D₀ hH hHX
  obtain ⟨hs, hh⟩ := Correction.dominated_tail_bound f hf hb w hw D₀ hD
  let s := (initialSegment ⌊3 * X⌋₊).filter (fun d : ℕ => D₀ < (d : ℝ))
  have hsum : ∑ d ∈ s, ‖w d‖ / (d : ℝ) ≤ correctionBound * D₀ ^ (-(1 / 4 : ℝ)) := by
    refine le_trans ?_ ((hs.sum_le_tsum s (fun d _ => by split_ifs <;> positivity)).trans hh)
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro d hd
    exact (ite_eq_left (Finset.mem_filter.mp hd).2).symm
  apply (div_le_iff₀ (mul_pos (hH.trans_le hHX) hH)).mpr
  calc
    _ ≤ 3 * X * H * (correctionBound * D₀ ^ (-(1 / 4 : ℝ))) :=
      htail.trans (mul_le_mul_of_nonneg_left hsum
        (mul_nonneg (mul_nonneg (by norm_num) (hH.trans_le hHX).le) hH.le))
    _ = _ := by ring

private theorem convolution_split (w r : ArithmeticSequence) (D₀ n : ℕ)
    (hn : 0 < n) :
    dirichletConvolution w r n =
      (∑ d ∈ initialSegment D₀, convolutionTerm w r d n) +
        convolutionTail w r D₀ n := by
  have hmain := tail_as_terms w r 0 (max n D₀) n hn.ne' (le_max_left _ _)
  have htail := tail_as_terms w r D₀ (max n D₀) n hn.ne' (le_max_left _ _)
  have hmain' : convolutionTail w r 0 n = dirichletConvolution w r n := by
    unfold convolutionTail dirichletConvolution
    apply Finset.sum_congr rfl
    intro dm hdm
    have h := Nat.mem_divisorsAntidiagonal.mp hdm
    have hd : 0 < dm.1 := Nat.pos_of_ne_zero (by
      intro hz
      exact hn.ne' (by simpa [hz] using h.1.symm))
    rw [Set.indicator_of_mem]
    exact_mod_cast hd
  rw [hmain', show (initialSegment (max n D₀)).filter (fun d : ℕ => (0 : ℝ) < d)
      = initialSegment (max n D₀) from Finset.filter_true_of_mem (fun d hd => by
        exact_mod_cast (Finset.mem_Icc.mp hd).1)] at hmain
  rw [hmain, htail, ← Finset.sum_filter_add_sum_filter_not
    (s := initialSegment (max n D₀)) (p := fun d : ℕ => (D₀ : ℝ) < d)]
  have he : (initialSegment (max n D₀)).filter (fun d : ℕ => ¬ (D₀ : ℝ) < d) =
      initialSegment D₀ := by
    ext d
    simp only [initialSegment, Finset.mem_filter, Finset.mem_Icc, not_lt, Nat.cast_le]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans (le_max_right _ _)⟩, h.2⟩⟩
  rw [he, add_comm]

private theorem residual_positive {f : ArithmeticSequence} {X : ℝ} {a : ModelPair}
    (hm : CoprimeMultiplicative f) (hz : ¬ ModelSpec.ZeroOnPositive f) :
    let v := primePowerCorrection f
    let w := fun d => v d - smoothCorrection (modelCutoff X) f d
    (∀ n : ℕ, 0 < n → ModelSpec.remainder f X a n =
      3 * dirichletConvolution v (centered f X a) n +
        ModelSpec.coefficient f X a * dirichletConvolution w (ModelSpec.complete f X a) n) ∧
    (∀ d : ℕ, 0 < d → (d : ℝ) ≤ modelCutoff X → w d = 0) ∧
    (∀ d : ℕ, ‖w d‖ ≤ ‖v d‖) := by
  have hnz : ∃ n : ℕ, 0 < n ∧ f n ≠ 0 := by
    simpa only [ModelSpec.ZeroOnPositive, not_forall, not_imp, exists_prop] using hz
  obtain ⟨h, hw⟩ := PrimePowers.convolutionResidual (modelCutoff X) f a.xi.character
    a.tau (ModelSpec.coefficient f X a) hm hnz
  refine ⟨?_, hw, ?_⟩
  · intro n hn
    have hcomplete : ModelSpec.complete f X a = completeModel (modelCutoff X) f a.xi.character a.tau := by
      simp [ModelSpec.complete, hz]
    have hcentered : centered f X a = fun m =>
        (completeExtension f m - ModelSpec.coefficient f X a * completeModel (modelCutoff X) f a.xi.character a.tau m) / 3 := by
      funext m
      change (completeExtension f m - ModelSpec.coefficient f X a * ModelSpec.complete f X a m) / 3 = _
      rw [hcomplete]
    rw [ModelSpec.remainder, ModelSpec.model, ite_eq_right hz, hcentered, hcomplete]
    exact h n hn
  · intro d
    by_cases hd : d ∈ smoothNumbers (modelCutoff X) <;> simp [smoothCorrection, hd]

private theorem zero_residual {f : ArithmeticSequence} {X : ℝ} {a : ModelPair}
    (hz : ModelSpec.ZeroOnPositive f) : ModelSpec.ZeroOnPositive (ModelSpec.remainder f X a) := by
  intro n hn
  simp [ModelSpec.remainder, ModelSpec.coefficient, hz, hz n hn]

private theorem nonzero_at_one {f : ArithmeticSequence} (hm : CoprimeMultiplicative f)
    (hz : ¬ ModelSpec.ZeroOnPositive f) : f 1 = 1 :=
  at_one hm (by simpa only [ModelSpec.ZeroOnPositive, not_forall, not_imp, exists_prop] using hz)

private theorem complete_bounded {f : ArithmeticSequence} {X : ℝ} {a : ModelPair}
    (hb : OneBounded f) (hz : ¬ ModelSpec.ZeroOnPositive f) :
    OneBounded (ModelSpec.complete f X a) := by
  simpa [ModelSpec.complete, hz] using
    ModelData.completeModel_one_bounded (modelCutoff X) f a.xi.character a.tau hb

set_option maxHeartbeats 600000 in
/-- The uniform local estimate obtained from centered transfer at fixed divisor scales. -/
theorem localCorrelations_conditional
    (transfer : CenteredTransferSpec.centeredTransferStatement.{u,v}) :
    ModelLocalSpec.localCorrelationsStatement.{u,v} := by
  classical
  change LocalUniformity.SimultaneousModelSpec.localCorrelationsStatement.{u,v}
  intro N k dim M B F hF ε hε
  by_contra! hbad
  have hseq (j : ℕ) := hbad (j : ℝ) (j : ℝ)
  choose X H f a hX hH hshort hf hm ha hbad using hseq
  have hXt : Tendsto X atTop atTop := tendsto_atTop_mono hX tendsto_natCast_atTop_atTop
  have hHt : Tendsto H atTop atTop := tendsto_atTop_mono hH tendsto_natCast_atTop_atTop
  have hnz (j : ℕ) : ¬ ModelSpec.ZeroOnPositive (f j) := by
    intro hz
    have hj := hbad j
    rw [uniformity_zero F _ (zero_residual hz), zero_div, abs_zero] at hj
    exact (not_le_of_gt hε) hj
  have ht (d : ℕ) (hd : 0 < d) := transfer B F hF X H f a
    ⟨hXt, hHt, Eventually.of_forall hshort⟩
    (Eventually.of_forall (fun j => ⟨hf j, hm j, hnz j, (ha j).2 (hnz j)⟩)) d hd
  have hmult (j : ℕ) : Multiplicative (f j) := ⟨nonzero_at_one (hm j) (hnz j), hm j⟩
  have hC : 0 ≤ correctionBound := by
    simpa using correction_sum_bound (hmult 0) (hf 0) ∅
  let δ := ε / (100 * (correctionBound + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsmall : ∀ᶠ t : ℝ in atTop, t ^ (-(1 / 4 : ℝ)) < δ :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_lt
      (tendsto_const_nhds (x := δ)) hδ
  obtain ⟨D₀, hDsmall, hD₀⟩ := ((tendsto_natCast_atTop_atTop.eventually hsmall).and
    (eventually_gt_atTop (0 : ℕ))).exists
  have hDpos : 0 < (D₀ : ℝ) := by exact_mod_cast hD₀
  let s := initialSegment D₀
  have hfinite : ∀ᶠ j in atTop, ∀ d ∈ s,
      AtomSpec.localUniformity F (centered (f j) (X j) (a j)) (X j / d) (H j / d) /
        ((X j / d) * (H j / d)) < δ := by
    rw [Filter.eventually_all_finset]
    intro d hd
    exact (ht d (Finset.mem_Icc.mp hd).1).eventually_lt tendsto_const_nhds hδ
  have hcut : ∀ᶠ j in atTop, (D₀ : ℝ) ≤ modelCutoff (X j) := by
    filter_upwards [hXt.eventually (ModelData.cutoff_eventually_gt 1),
      (Real.tendsto_log_atTop.comp hXt).eventually_ge_atTop (D₀ : ℝ)] with j hj hj'
    exact hj'.trans (by simpa [modelLog] using hj.le)
  have hcoef := hXt.eventually (Scalar.coefficient_size 1 one_pos)
  obtain ⟨j, hj, hjcut, hjc⟩ := (hfinite.and (hcut.and hcoef)).exists
  let v := primePowerCorrection (f j)
  let w := fun d => v d - smoothCorrection (modelCutoff (X j)) (f j) d
  let r := centered (f j) (X j) (a j)
  let g := ModelSpec.complete (f j) (X j) (a j)
  let c := ModelSpec.coefficient (f j) (X j) (a j)
  let head : ArithmeticSequence := fun n => ∑ d ∈ s, convolutionTerm v r d n
  have hjmax := (ha j).2 (hnz j)
  have hg : OneBounded g := complete_bounded (hf j) (hnz j)
  have hc : ‖c‖ ≤ 2 := by simpa only [c, one_add_one_eq_two] using hjc (f j) (a j) (hf j) (hm j) (hnz j) hjmax
  have hr : OneBounded r := by
    intro n hn
    change ‖(completeExtension (f j) n - c * g n) / 3‖ ≤ 1
    rw [norm_div, show ‖(3 : ℂ)‖ = 3 by norm_num]
    apply (div_le_one (by norm_num)).mpr
    calc
      _ ≤ ‖completeExtension (f j) n‖ + ‖c * g n‖ := norm_sub_le _ _
      _ ≤ 1 + 2 * 1 := by
        rw [norm_mul]
        exact add_le_add (ModelData.completeExtension_one_bounded _ (hf j) n hn)
          (mul_le_mul hc (hg n hn) (norm_nonneg _) (by norm_num))
      _ = 3 := by norm_num
  have ⟨hb, hsupport, hw⟩ := residual_positive (X := X j) (a := a j) (hm j) (hnz j)
  have htail_eq : convolutionTail w g D₀ = dirichletConvolution w g := by
    have hw' : Set.indicator {d : ℕ | (D₀ : ℝ) < d} w = w := by
      funext d
      by_cases hd : (D₀ : ℝ) < d
      · exact Set.indicator_of_mem (show d ∈ {i : ℕ | (D₀ : ℝ) < i} from hd) w
      · rw [Set.indicator_of_notMem (show d ∉ {i : ℕ | (D₀ : ℝ) < i} from hd)]
        by_cases h0 : d = 0
        · subst d
          simp [w, v, smoothCorrection, primePowerCorrection]
        · exact (hsupport d (Nat.pos_of_ne_zero h0) ((not_lt.mp hd).trans hjcut)).symm
    exact congrArg (fun w' => dirichletConvolution w' g) hw'
  let U := fun b => AtomSpec.localUniformity F b (X j) (H j) / (X j * H j)
  have htail₁ : U (convolutionTail v r D₀) ≤ 3 * correctionBound * δ :=
    (correction_tail_local B F hF (f j) v r (hmult j) (hf j) hr
      (fun _ _ => le_rfl) (hshort j).1 (hshort j).2 hDpos).trans
      (mul_le_mul_of_nonneg_left hDsmall.le (by positivity))
  have htail₂ : U (convolutionTail w g D₀) ≤ 3 * correctionBound * δ :=
    (correction_tail_local B F hF (f j) w g (hmult j) (hf j) hg
      (fun d _ => hw d) (hshort j).1 (hshort j).2 hDpos).trans
      (mul_le_mul_of_nonneg_left hDsmall.le (by positivity))
  have hhead : U head ≤ correctionBound * δ := by
    calc
      _ ≤ ∑ d ∈ s, U (convolutionTerm v r d) := by
        simpa [U] using uniformity_sum_le B F hF s (convolutionTerm v r) (fun _ => 1)
          head (hshort j).1 (hshort j).2 (by simp [head])
      _ ≤ ∑ d ∈ s, (‖v d‖ / (d : ℝ)) * δ := by
        apply Finset.sum_le_sum
        intro d hd
        exact (PrimePowers.normalizedDilation B F hF v r hr d (Finset.mem_Icc.mp hd).1
          _ _ (hshort j).1 (hshort j).2).trans
          (mul_le_mul_of_nonneg_left (hj d hd).le (by positivity))
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          (correction_sum_bound (hmult j) (hf j) s) hδ.le
  let terms : Fin 3 → ArithmeticSequence := ![head, convolutionTail v r D₀, convolutionTail w g D₀]
  let coeff : Fin 3 → ℂ := ![3, 3, c]
  have hsum := uniformity_sum_le B F hF Finset.univ terms coeff
    (ModelSpec.remainder (f j) (X j) (a j)) (hshort j).1 (hshort j).2 (by
      intro n hn
      rw [Fin.sum_univ_three]
      change _ = 3 * head n + 3 * convolutionTail v r D₀ n + c * convolutionTail w g D₀ n
      rw [htail_eq, hb n hn, convolution_split v r D₀ n hn]
      change 3 * (head n + convolutionTail v r D₀ n) + c * dirichletConvolution w g n = _
      ring)
  rw [Fin.sum_univ_three] at hsum
  change U (ModelSpec.remainder (f j) (X j) (a j)) ≤
    ‖(3 : ℂ)‖ * U head + ‖(3 : ℂ)‖ * U (convolutionTail v r D₀) +
      ‖c‖ * U (convolutionTail w g D₀) at hsum
  rw [show ‖(3 : ℂ)‖ = 3 by norm_num] at hsum
  have hXH : 0 ≤ X j * H j :=
    (mul_pos ((hshort j).1.trans_le (hshort j).2) (hshort j).1).le
  have hU (b : ArithmeticSequence) : 0 ≤ U b :=
    div_nonneg (uniformity_nonneg F b _ _) hXH
  have hu := hU (convolutionTail w g D₀)
  have hmul := mul_le_mul hc htail₂ hu (by norm_num : (0:ℝ) ≤ 2)
  have hδeq : δ * (100 * (correctionBound + 1)) = ε :=
    div_mul_cancel₀ _ (by positivity)
  have hbc := hbad j
  change ε ≤ |U (ModelSpec.remainder (f j) (X j) (a j))| at hbc
  rw [abs_of_nonneg (hU _)] at hbc
  have hupper := hsum.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hhead (by norm_num : (0 : ℝ) ≤ 3))
    (mul_le_mul_of_nonneg_left htail₁ (by norm_num : (0 : ℝ) ≤ 3))) hmul)
  have hstrict : 3 * (correctionBound * δ) + 3 * (3 * correctionBound * δ) +
      2 * (3 * correctionBound * δ) < ε := by
    calc
      _ = (18 * correctionBound) * δ := by ring
      _ < (100 * (correctionBound + 1)) * δ :=
        mul_lt_mul_of_pos_right (by linarith only [hC]) hδ
      _ = ε := (mul_comm _ _).trans hδeq
  exact (not_lt_of_ge hbc) (hupper.trans_lt hstrict)

end

end OrdinaryV89.ModelLocal

universe v8_closure_dda267202f393a72_u0 v8_closure_dda267202f393a72_u1
theorem _root_.«OrdinaryV89».«ModelLocal».«localCorrelations» : _root_.«OrdinaryV89».«ModelLocalSpec».«localCorrelationsStatement».{v8_closure_dda267202f393a72_u0, v8_closure_dda267202f393a72_u1} :=
  @_root_.«OrdinaryV89».«ModelLocal».«localCorrelations_conditional».{v8_closure_dda267202f393a72_u0, v8_closure_dda267202f393a72_u1} (@_root_.«OrdinaryV89».«CenteredTransfer».«centeredTransfer».{v8_closure_dda267202f393a72_u0, v8_closure_dda267202f393a72_u1})
