import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Power
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.TransferCriterion
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Scalar
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PrimePowers
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.TransferCriterion
open Filter Set MeasureTheory
open scoped Topology BigOperators

namespace LocalUniformity.Power

open PowerSpec PrimePowersSpec DilSpec
open private at_one positive_polynomials window_bdd correlation_integrable
  tail_as_terms from MathGenome.Internal.LocalUniformity.LocalUniformity2026.PrimePowers
open private arch_mul arch_norm char_mul char_norm_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Scalar
open private regroup_pairs from MathGenome.Internal.LocalUniformity.LocalUniformity2026.LongConvolution

noncomputable section

universe u v

theorem centeredDilation_conditional : centeredDilationStatement := by
  filter_upwards [Scalar.coefficient_size 1 one_pos] with X hX
  intro f a hf hm hz ha
  have hc : ‖ModelSpec.coefficient f X a‖ ≤ 2 := by simpa only [one_add_one_eq_two] using hX f a hf hm hz ha
  let g := completeModel (modelCutoff X) f a.xi.character a.tau
  have hg : OneBounded g := ModelData.completeModel_one_bounded _ _ _ _ hf
  have heq (n : ℕ) : centered f X a n =
      (completeExtension f n - ModelSpec.coefficient f X a * g n) / 3 := by
    simp [centered, ScalarSpec.completeRemainder, ModelSpec.complete, hz, g]
  refine ⟨?_, ?_⟩
  · intro n hn
    rw [heq, norm_div, show ‖(3 : ℂ)‖ = 3 by norm_num]
    refine (div_le_one (by norm_num)).mpr ?_
    have ht := norm_sub_le (completeExtension f n) (ModelSpec.coefficient f X a * g n)
    rw [norm_mul] at ht
    have hmul := mul_le_mul hc (hg n hn) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
    linarith [ModelData.completeExtension_one_bounded f hf n hn]
  · intro p hp hpR
    refine ⟨hf p hp.pos, fun n hn => ?_⟩
    have ⟨hf', _, hg'⟩ := ModelData.small_prime_agreement (modelCutoff X) f
      a.xi.character a.tau p hp hpR
    have hfm : completeExtension f (p * n) = completeExtension f p * completeExtension f n :=
      ModelData.completeExtension_multiplicative f p n hp.pos hn
    have hgm : g (p * n) = g p * g n :=
      ModelData.completeModel_multiplicative _ _ _ _ p n hp.pos hn
    rw [heq, heq, hfm, hgm, show completeExtension f p = f p from hf', show g p = f p from hg']
    ring

private theorem norm_uniformity_nonneg {N : NilpotentLieGroup.{u,v}} {k dim : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M dim)
    (F : M.Quotient → ℂ) (hF : AtomSpec.IsFixedObservable B F)
    (r : ArithmeticSequence) (X H : ℝ) :
    0 ≤ AtomSpec.localUniformity F r X H := by
  obtain ⟨g⟩ := positive_polynomials B
  apply integral_nonneg
  intro x
  exact (norm_nonneg _).trans (le_ciSup (window_bdd F hF.2.2 r ⟨x,H⟩) g)

private theorem long_centered {A C D κ K X : ℝ} {f : ArithmeticSequence} {a : ModelPair}
    (h : LongTwistBound A C D κ K X (ScalarSpec.completeRemainder f X a)) :
    LongTwistBound A C D κ K X (centered f X a) := by
  intro Z v hlo hhi hv Q iQ hQ χ
  have heq : longTwistedSum (centered f X a) χ Z v =
      longTwistedSum (ScalarSpec.completeRemainder f X a) χ Z v / 3 := by
    simp only [longTwistedSum, centered, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [heq, norm_div, show ‖(3 : ℂ)‖ = 3 by norm_num]
  exact (div_le_self (norm_nonneg _) (by norm_num)).trans (h Z v hlo hhi hv Q hQ χ)

private theorem rescale_long {A C D κ K X d : ℝ} {r : ArithmeticSequence}
    (hd : 1 ≤ d) (hXd : Real.exp 1 ≤ X / d) (hdL : d ≤ Real.log X)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D) (hκ : 0 ≤ κ) (hK : 0 ≤ K)
    (h : LongTwistBound A C (D + 1) κ K X r) :
    LongTwistBound A C D κ K (X / d) r := by
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  have hY : 0 < X / d := (Real.exp_pos _).trans_le hXd
  have hX : 0 < X := (div_pos_iff_of_pos_right hd0).mp hY
  have hYX : X / d ≤ X := div_le_self hX.le hd
  have hlog : Real.log (X / d) ≤ Real.log X := Real.log_le_log hY hYX
  have hlogY : 0 < Real.log (X / d) := zero_lt_one.trans_le (by
    simpa using Real.log_le_log (Real.exp_pos 1) hXd)
  have hlogX := hd0.trans_le hdL
  intro Z v hlo hhi hv Q iQ hQ χ
  have hlo' : X * Real.log X ^ (-(D + 1)) ≤ Z := by
    calc
      _ = X * Real.log X ^ (-D) / Real.log X := by
        rw [show -(D + 1) = -D + -1 by ring, Real.rpow_add hlogX]
        rw [Real.rpow_neg_one, div_eq_mul_inv, mul_assoc]
      _ ≤ X * Real.log X ^ (-D) / d := by
        gcongr
      _ ≤ (X / d) * Real.log (X / d) ^ (-D) := by
        rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hlogY hlog (neg_nonpos.mpr hD)) hY.le
      _ ≤ Z := hlo
  have hhi' : Z ≤ X * Real.log X ^ (D + 1) :=
    hhi.trans (mul_le_mul hYX
      ((Real.rpow_le_rpow hlogY.le hlog hD).trans
        (Real.rpow_le_rpow_of_exponent_le (hd.trans hdL) (by linarith)))
      (Real.rpow_nonneg hlogY.le _) hX.le)
  refine (h Z v hlo' hhi' (hv.trans (Real.rpow_le_rpow hY.le hYX hA)) Q
    (hQ.trans (Real.rpow_le_rpow hlogY.le hlog hC)) χ).trans ?_
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ?_) hK
  · exact Real.rpow_le_rpow_of_nonpos hlogY hlog (neg_nonpos.mpr hκ)
  · exact (mul_nonneg hY.le (Real.rpow_nonneg hlogY.le _)).trans hlo

theorem centeredTransfer_conditional
    (transfer : TransferCriterionSpec.transferCriterionStatement.{u,v}) :
    centeredTransferStatement.{u,v} := by
  intro N k dim M B F hF X H f a hsc hdata d hd
  let Y : ℕ → ℝ := fun j => X j / d
  let J : ℕ → ℝ := fun j => H j / d
  let r : ℕ → ArithmeticSequence := fun j => centered (f j) (X j) (a j)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d : ℝ) := by positivity
  have hY : Tendsto Y atTop atTop := hsc.1.atTop_div_const hd0
  have hJ : Tendsto J atTop atTop := hsc.2.1.atTop_div_const hd0
  have hshort : ∀ᶠ j in atTop, ShortAdmissible (Y j) (J j) :=
    hsc.2.2.mono fun j hj => ⟨div_pos hj.1 hd0, div_le_div_of_nonneg_right hj.2 hd0.le⟩
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [hshort] with j hj
    exact hb.trans_le (div_nonneg (norm_uniformity_nonneg B F hF (r j) (Y j) (J j))
      (mul_nonneg (hj.1.trans_le hj.2).le hj.1.le))
  · intro ε hε
    obtain ⟨C, B₀, A, hC, hB₀, hA, htransfer⟩ := transfer B F hF ε hε
    have hdil : DilationAlong B₀ Y r := by
      filter_upwards [hdata, hsc.1.eventually centeredDilation_conditional,
        hsc.1.eventually (ModelData.cutoff_eventually_gt (B₀ + 1)),
        (Real.tendsto_log_atTop.comp hY).eventually_ge_atTop 1,
        hY.eventually_gt_atTop 0] with j hj hdil hcut hlog hpos
      obtain ⟨hb, hpr⟩ := hdil (f j) (a j) hj.1 hj.2.1 hj.2.2.1 hj.2.2.2
      refine ⟨f j, hb, fun p hp hpr' => hpr p hp (hpr'.trans ?_)⟩
      refine le_trans (Real.rpow_le_rpow (zero_le_one.trans hlog)
        (Real.log_le_log hpos (div_le_self ?_ hd1)) (by linarith)) hcut.le
      exact ((div_pos_iff_of_pos_right hd0).mp hpos).le
    have hlong : LongCriterion A C Y r := by
      obtain ⟨κ, hκ, hs⟩ := Scalar.long_sums
      refine ⟨κ, hκ, fun D hD => ?_⟩
      obtain ⟨K, hK, hest⟩ := hs A C (D+1) hA.le (by linarith) (by linarith)
      refine ⟨K, hK, ?_⟩
      filter_upwards [hdata, hsc.1.eventually hest, hY.eventually_ge_atTop (Real.exp 1),
        (Real.tendsto_log_atTop.comp hsc.1).eventually_ge_atTop (d : ℝ),
        hsc.1.eventually_gt_atTop 0] with j hj hest hYj hlog hjX
      exact rescale_long hd1 hYj hlog (by linarith) (by linarith) (by linarith) hκ.le hK.le
        (long_centered (hest (f j) (a j) hj.1 hj.2.1 hj.2.2.1 hj.2.2.2).1)
    filter_upwards [hshort, htransfer Y J r ⟨hY, hJ, hshort⟩ hdil hlong] with j hj hest
    apply (div_lt_iff₀ (mul_pos (hj.1.trans_le hj.2) hj.1)).mpr
    simpa [mul_assoc] using hest


section Local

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
      · simp [zeroExtend, hn, hb _ (Int.pos_iff_toNat_pos.mp hn)]
      · simp [zeroExtend, hn]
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
    · simp [zeroExtend, hn, hb _ (Int.pos_iff_toNat_pos.mp hn)]
    · simp [zeroExtend, hn]
  simp [AtomSpec.localUniformity, AtomSpec.localCorrelation, he]

private theorem correction_weight_ge (f : ArithmeticSequence) {d : ℕ} (hd : 0 < d) :
    ‖primePowerCorrection f d‖ / (d : ℝ) ≤ correctionWeight f d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold correctionWeight
  gcongr
  calc
    (d : ℝ) ^ (3 / 4 : ℝ) ≤ (d : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hd' (by norm_num)
    _ = _ := Real.rpow_one _

private theorem correction_sum_bound {f : ArithmeticSequence} (hf : f 1 = 1)
    (hb : OneBounded f) (s : Finset ℕ) (hs : ∀ d ∈ s, 0 < d) :
    ∑ d ∈ s, ‖primePowerCorrection f d‖ / (d : ℝ) ≤ correctionBound := by
  obtain ⟨hS, hC⟩ := PrimePowers.correctionBound.2 f hf hb
  exact (Finset.sum_le_sum fun d hd => correction_weight_ge f (hs d hd)).trans
    ((hS.sum_le_tsum s (fun d _ => by unfold correctionWeight; positivity)).trans hC)

private theorem correction_bound_nonneg {f : ArithmeticSequence} (hf : f 1 = 1)
    (hb : OneBounded f) : 0 ≤ correctionBound := by
  simpa using correction_sum_bound hf hb ∅ (by simp)

include B hF in
private theorem correction_tail_local (f w r : ArithmeticSequence) (hf : f 1 = 1)
    (hb : OneBounded f) (hr : OneBounded r)
    (hw : ∀ d : ℕ, 0 < d → ‖w d‖ ≤ ‖primePowerCorrection f d‖)
    {X H D₀ : ℝ} (hH : 0 < H) (hHX : H ≤ X) (hD : 0 < D₀) :
    AtomSpec.localUniformity F (convolutionTail w r D₀) X H / (X * H) ≤
      3 * correctionBound * D₀ ^ (-(1 / 4 : ℝ)) := by
  have htail := PrimePowers.integratedTail B F hF w r hr X H D₀ hH hHX
  obtain ⟨hs, hh⟩ := PrimePowers.correctionTail f w hf hb hw D₀ hD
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
theorem remainderTransfer_conditional
    (transfer : TransferCriterionSpec.transferCriterionStatement.{u,v}) :
    remainderTransferStatement.{u,v} := by
  classical
  intro N k dim M B F hF ε hε
  by_contra! hbad
  have hseq (j : ℕ) := hbad (j : ℝ) (j : ℝ)
  choose X H f a hX hH hshort hf hm ha hbad using hseq
  have hXt : Tendsto X atTop atTop := tendsto_atTop_mono hX tendsto_natCast_atTop_atTop
  have hHt : Tendsto H atTop atTop := tendsto_atTop_mono hH tendsto_natCast_atTop_atTop
  have hnz (j : ℕ) : ¬ ModelSpec.ZeroOnPositive (f j) := by
    intro hz
    have hj := hbad j
    rw [uniformity_zero F _ (zero_residual hz), zero_div] at hj
    exact (not_le_of_gt hε) hj
  have ht (d : ℕ) (hd : 0 < d) := centeredTransfer_conditional transfer B F hF X H f a
    ⟨hXt, hHt, Eventually.of_forall hshort⟩
    (Eventually.of_forall (fun j => ⟨hf j, hm j, hnz j, (ha j).2 (hnz j)⟩)) d hd
  have hC : 0 ≤ correctionBound :=
    correction_bound_nonneg (nonzero_at_one (hm 0) (hnz 0)) (hf 0)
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
  have hcent := hXt.eventually centeredDilation_conditional
  obtain ⟨j, hj, hjcut, hjc, hjr⟩ := (hfinite.and (hcut.and (hcoef.and hcent))).exists
  let v := primePowerCorrection (f j)
  let w := fun d => v d - smoothCorrection (modelCutoff (X j)) (f j) d
  let r := centered (f j) (X j) (a j)
  let g := ModelSpec.complete (f j) (X j) (a j)
  let c := ModelSpec.coefficient (f j) (X j) (a j)
  let head : ArithmeticSequence := fun n => ∑ d ∈ s, convolutionTerm v r d n
  have hjmax := (ha j).2 (hnz j)
  have h1 := nonzero_at_one (hm j) (hnz j)
  have hr : OneBounded r := (hjr (f j) (a j) (hf j) (hm j) (hnz j) hjmax).1
  have hg : OneBounded g := complete_bounded (hf j) (hnz j)
  have hc : ‖c‖ ≤ 2 := by simpa only [c, one_add_one_eq_two] using hjc (f j) (a j) (hf j) (hm j) (hnz j) hjmax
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
    (correction_tail_local B F hF (f j) v r h1 (hf j) hr
      (fun _ _ => le_rfl) (hshort j).1 (hshort j).2 hDpos).trans
      (mul_le_mul_of_nonneg_left hDsmall.le (by positivity))
  have htail₂ : U (convolutionTail w g D₀) ≤ 3 * correctionBound * δ :=
    (correction_tail_local B F hF (f j) w g h1 (hf j) hg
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
          (correction_sum_bound h1 (hf j) s (fun d hd => (Finset.mem_Icc.mp hd).1)) hδ.le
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
  have hu : 0 ≤ U (convolutionTail w g D₀) := div_nonneg
    (norm_uniformity_nonneg B F hF _ _ _) (by
      exact mul_nonneg ((hshort j).1.trans_le (hshort j).2).le (hshort j).1.le)
  have hmul := mul_le_mul hc htail₂ hu (by norm_num : (0:ℝ) ≤ 2)
  have hδeq : δ * (100 * (correctionBound + 1)) = ε :=
    div_mul_cancel₀ _ (by positivity)
  have hbc := hbad j
  change ε ≤ U (ModelSpec.remainder (f j) (X j) (a j)) at hbc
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

end Local

private theorem long_convolution (w r : ArithmeticSequence) {Q : ℕ} [NeZero Q]
    (χ : DirichletCharacter ℂ Q) (Z t : ℝ) :
    longTwistedSum (dirichletConvolution w r) χ Z t =
      ∑ d ∈ initialSegment ⌊Z⌋₊,
        (w d * characterTwist χ (-t) d) * longTwistedSum r χ (Z / d) t := by
  have h := regroup_pairs Z (fun d m =>
    (w d * characterTwist χ (-t) d) * (r m * characterTwist χ (-t) m))
  change _ = ∑ d ∈ LongConvolutionSpec.positiveUpTo Z,
      (w d * characterTwist χ (-t) d) * ∑ m ∈ LongConvolutionSpec.positiveUpTo (Z / d),
        r m * characterTwist χ (-t) m
  simp_rw [Finset.mul_sum]
  rw [h]
  unfold longTwistedSum dirichletConvolution
  apply Finset.sum_congr rfl
  intro n hn
  rw [Nat.sum_divisorsAntidiagonal (fun d m => w d * r m), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  have hn' : 0 < n := (Finset.mem_Icc.mp hn).1
  have hd' : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hn'
  have hm : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn' (Nat.dvd_of_mem_divisors hd)) hd'
  have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  rw [← he, characterTwist, char_mul, arch_mul _ hd' hm]
  rw [he]
  unfold characterTwist
  ring

private theorem twist_bounded {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (t : ℝ) (d : ℕ) : ‖characterTwist χ t d‖ ≤ 1 := by
  rw [characterTwist, norm_mul, arch_norm, mul_one]
  exact char_norm_le χ d

private theorem long_trivial (r : ArithmeticSequence) (hr : OneBounded r)
    {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) (Z t : ℝ) (hZ : 0 ≤ Z) :
    ‖longTwistedSum r χ Z t‖ ≤ Z := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ initialSegment ⌊Z⌋₊, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [norm_mul]
      simpa using mul_le_mul (hr n (Finset.mem_Icc.mp hn).1) (twist_bounded χ (-t) n)
        (norm_nonneg _) zero_le_one
    _ ≤ Z := by
      simp [initialSegment, Nat.card_Icc, Nat.floor_le hZ]

private theorem correction_weight_id (f : ArithmeticSequence) {d : ℕ} (hd : 0 < d) :
    ‖primePowerCorrection f d‖ / (d : ℝ) =
      correctionWeight f d * (d : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [correctionWeight, Real.rpow_neg hd'.le, div_eq_mul_inv, div_eq_mul_inv,
    mul_assoc, ← mul_inv, ← Real.rpow_add hd']
  norm_num

private theorem term_bound (f w r : ArithmeticSequence) (d : ℕ) {Q : ℕ} [NeZero Q]
    (χ : DirichletCharacter ℂ Q) (Z t E : ℝ)
    (hw : ‖w d‖ ≤ ‖primePowerCorrection f d‖)
    (hr : ‖longTwistedSum r χ (Z / d) t‖ ≤ (Z / d) * E) :
    ‖(w d * characterTwist χ (-t) d) * longTwistedSum r χ (Z / d) t‖ ≤
      (‖primePowerCorrection f d‖ / (d : ℝ)) * (Z * E) := by
  rw [norm_mul, norm_mul]
  calc
    _ ≤ ‖primePowerCorrection f d‖ * ((Z / d) * E) := by
      refine mul_le_mul ?_ hr (norm_nonneg _) (norm_nonneg _)
      exact (mul_le_of_le_one_right (norm_nonneg _) (twist_bounded χ (-t) d)).trans hw
    _ = _ := by ring

theorem remainderLongSums_conditional : remainderLongSumsStatement := by
  obtain ⟨κ, hκ, hs⟩ := Scalar.long_sums
  let saving := min κ (1 / 4)
  have hsaving : 0 < saving := lt_min hκ (by norm_num)
  refine ⟨saving, hsaving, fun A C D hA hC hD => ?_⟩
  obtain ⟨K, hK, hest⟩ := hs A C (D + 1) hA hC (by linarith)
  let K₀ := max K 1
  refine ⟨(3 * K₀ + 2) * (|correctionBound| + 1), by positivity, ?_⟩
  filter_upwards [hest, Scalar.coefficient_size 1 one_pos, centeredDilation_conditional,
    ModelData.cutoff_eventually_gt 1, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (0 : ℝ)] with X hest hc hrc hcut hL hX
  intro f a hf hm ha Z t hlo hhi ht Q iQ hQ χ
  have hL0 := zero_lt_one.trans_le hL
  have hZ : 0 ≤ Z := (mul_nonneg hX.le (Real.rpow_nonneg hL0.le _)).trans hlo
  by_cases hz : ModelSpec.ZeroOnPositive f
  · have he : longTwistedSum (ModelSpec.remainder f X a) χ Z t = 0 := by
      unfold longTwistedSum
      exact Finset.sum_eq_zero (fun n hn => by rw [zero_residual hz n (Finset.mem_Icc.mp hn).1, zero_mul])
    rw [he, norm_zero]
    positivity
  have ha' := ha.2 hz
  let v := primePowerCorrection f
  let w := fun d => v d - smoothCorrection (modelCutoff X) f d
  let r := centered f X a
  let g := ModelSpec.complete f X a
  let c := ModelSpec.coefficient f X a
  let L := Real.log X
  let E := L ^ (-saving)
  let S := initialSegment ⌊Z⌋₊
  have hE : 0 ≤ E := Real.rpow_nonneg hL0.le _
  have hK₀ : 0 ≤ K₀ := hK.le.trans (le_max_left _ _)
  have h1 := nonzero_at_one hm hz
  have hr : OneBounded r := (hrc f a hf hm hz ha').1
  have hg : OneBounded g := complete_bounded hf hz
  have hc' : ‖c‖ ≤ 2 := by simpa only [c, one_add_one_eq_two] using hc f a hf hm hz ha'
  have ⟨hb, hw, hw'⟩ := residual_positive (X := X) (a := a) hm hz
  have hbound d (hd : d ∈ S) :
      (‖v d‖ / (d : ℝ)) * (Z * 1) ≤ correctionWeight f d * (Z * E) ∨ (d : ℝ) ≤ L := by
    have hd' : 0 < d := (Finset.mem_Icc.mp hd).1
    by_cases hdL : (d : ℝ) ≤ L
    · exact Or.inr hdL
    · left
      rw [correction_weight_id f hd']
      have hh : (d : ℝ) ^ (-(1 / 4 : ℝ)) ≤ E :=
        (Real.rpow_le_rpow_of_nonpos hL0 (not_le.mp hdL).le (by norm_num)).trans
          (Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg (min_le_right _ _)))
      rw [mul_one, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by unfold correctionWeight; positivity)
      rw [mul_comm _ Z]
      exact mul_le_mul_of_nonneg_left hh hZ
  have hv : ‖longTwistedSum (dirichletConvolution v r) χ Z t‖ ≤ correctionBound * (Z * (K₀ * E)) := by
    rw [long_convolution]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ d ∈ S, correctionWeight f d * (Z * (K₀ * E)) := by
        apply Finset.sum_le_sum
        intro d hd
        have hd' : 0 < d := (Finset.mem_Icc.mp hd).1
        have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd'
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd'
        rcases hbound d hd with hlarge | hsmall
        · refine (term_bound f v r d χ Z t 1 le_rfl ?_).trans (hlarge.trans ?_)
          · simpa using long_trivial r hr χ (Z / (d : ℝ)) t (div_nonneg hZ hd0.le)
          · have he : E ≤ K₀ * E := le_mul_of_one_le_left hE (le_max_right _ _)
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hZ)
              (by unfold correctionWeight; positivity)
        · have hlo' : X * L ^ (-(D + 1)) ≤ Z / d := by
            rw [show -(D + 1) = -D + -1 by ring, Real.rpow_add hL0, Real.rpow_neg_one,
              ← mul_assoc, ← div_eq_mul_inv]
            exact (div_le_div_of_nonneg_left (mul_nonneg hX.le (Real.rpow_nonneg hL0.le _))
              hd0 hsmall).trans (div_le_div_of_nonneg_right hlo hd0.le)
          have hhi' : Z / d ≤ X * L ^ (D + 1) :=
            (div_le_self hZ hd1).trans (hhi.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hL (le_add_of_nonneg_right zero_le_one)) hX.le))
          have hlong := long_centered (hest f a hf hm hz ha').1 (Z / (d : ℝ)) t hlo' hhi' ht Q hQ χ
          have hr' : ‖longTwistedSum r χ (Z / d) t‖ ≤ (Z / d) * (K₀ * E) := by
            refine hlong.trans ?_
            rw [mul_left_comm]
            refine mul_le_mul_of_nonneg_left (mul_le_mul (le_max_left _ _)
              (Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg (min_le_left _ _)))
              (Real.rpow_nonneg hL0.le _) hK₀) (div_nonneg hZ hd0.le)
          exact (term_bound f v r d χ Z t (K₀ * E) le_rfl hr').trans
            (mul_le_mul_of_nonneg_right (correction_weight_ge f hd') (by positivity))
      _ ≤ _ := by
        obtain ⟨hsum, htot⟩ := PrimePowers.correctionBound.2 f h1 hf
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          ((hsum.sum_le_tsum S (fun d _ => by unfold correctionWeight; positivity)).trans htot)
          (by positivity)
  have hwbound : ‖longTwistedSum (dirichletConvolution w g) χ Z t‖ ≤ correctionBound * (Z * E) := by
    rw [long_convolution]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ d ∈ S, correctionWeight f d * (Z * E) := by
        apply Finset.sum_le_sum
        intro d hd
        have hd' : 0 < d := (Finset.mem_Icc.mp hd).1
        by_cases hdL : (d : ℝ) ≤ L
        · have hzero := hw d hd' (hdL.trans (by simpa [modelLog] using hcut.le))
          rw [show w d = 0 from hzero, zero_mul, zero_mul, norm_zero]
          unfold correctionWeight
          positivity
        · have htriv := long_trivial g hg χ (Z / (d : ℝ)) t (by positivity)
          exact (term_bound f w g d χ Z t 1 (hw' d) (by simpa using htriv)).trans
            ((hbound d hd).resolve_right hdL)
      _ ≤ _ := by
        obtain ⟨hsum, htot⟩ := PrimePowers.correctionBound.2 f h1 hf
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          ((hsum.sum_le_tsum S (fun d _ => by unfold correctionWeight; positivity)).trans htot)
          (by positivity)
  have heq : longTwistedSum (ModelSpec.remainder f X a) χ Z t =
      3 * longTwistedSum (dirichletConvolution v r) χ Z t +
        c * longTwistedSum (dirichletConvolution w g) χ Z t := by
    unfold longTwistedSum
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    rw [hb n (Finset.mem_Icc.mp hn).1]
    ring
  rw [heq]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]
  calc
    _ ≤ 3 * (correctionBound * (Z * (K₀ * E))) + 2 * (correctionBound * (Z * E)) :=
      add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num))
        (mul_le_mul hc' hwbound (norm_nonneg _) (by norm_num))
    _ = (3 * K₀ + 2) * correctionBound * (Z * E) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by linarith)) (by positivity))
      (mul_nonneg hZ hE)

end

end LocalUniformity.Power

universe v8_closure_05578e2a0149594b_u0 v8_closure_05578e2a0149594b_u1
theorem _root_.«LocalUniformity».«Power».«centeredDilation» : _root_.«LocalUniformity».«PowerSpec».«centeredDilationStatement» :=
  @_root_.«LocalUniformity».«Power».«centeredDilation_conditional»
theorem _root_.«LocalUniformity».«Power».«centeredTransfer» : _root_.«LocalUniformity».«PowerSpec».«centeredTransferStatement».{v8_closure_05578e2a0149594b_u0, v8_closure_05578e2a0149594b_u1} :=
  @_root_.«LocalUniformity».«Power».«centeredTransfer_conditional».{v8_closure_05578e2a0149594b_u0, v8_closure_05578e2a0149594b_u1} (@_root_.«LocalUniformity».«TransferCriterion».«transferCriterion».{v8_closure_05578e2a0149594b_u0, v8_closure_05578e2a0149594b_u1})
theorem _root_.«LocalUniformity».«Power».«remainderLongSums» : _root_.«LocalUniformity».«PowerSpec».«remainderLongSumsStatement» :=
  @_root_.«LocalUniformity».«Power».«remainderLongSums_conditional»
theorem _root_.«LocalUniformity».«Power».«remainderTransfer» : _root_.«LocalUniformity».«PowerSpec».«remainderTransferStatement».{v8_closure_05578e2a0149594b_u0, v8_closure_05578e2a0149594b_u1} :=
  @_root_.«LocalUniformity».«Power».«remainderTransfer_conditional».{v8_closure_05578e2a0149594b_u0, v8_closure_05578e2a0149594b_u1} (@_root_.«LocalUniformity».«TransferCriterion».«transferCriterion».{v8_closure_05578e2a0149594b_u0, v8_closure_05578e2a0149594b_u1})
