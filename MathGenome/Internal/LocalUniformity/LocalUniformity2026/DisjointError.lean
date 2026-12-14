import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.DisjointError
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Pieces
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Cofactor
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Mass
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpWeight
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PerronError
open Filter MeasureTheory Set Function
open scoped BigOperators

namespace LocalUniformity.DisjointError

open TerminalDataSpec PerronErrorSpec DisjointErrorSpec
open private synthesis from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Pieces

noncomputable section

private def phase (t u : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * Complex.I * (Real.log u : ℂ))

private theorem phase_norm (t u : ℝ) : ‖phase t u‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem phase_add (v τ u : ℝ) :
    phase (v + τ) u = phase v u * phase τ u := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phase_div (v u d : ℝ) (hu : 0 < u) (hd : 0 < d) :
    phase v (u / d) = phase (-v) d * phase v u := by
  unfold phase
  rw [Real.log_div hu.ne' hd.ne', ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phase_cancel (τ u : ℝ) :
    phase τ u * phase (-τ) u = 1 := by
  rw [← phase_add, add_neg_cancel]
  simp [phase]

private theorem phase_integrable (v : ℝ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    IntervalIntegrable (phase v) volume x y := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hxy]
  exact (Complex.continuous_exp.comp_continuousOn
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (Real.continuousOn_log.mono fun u hu => ne_of_gt (hx.trans_le hu.1)))))

private theorem kernel_eq (x l v : ℝ) :
    GshortSpec.shortKernel x l v = ∫ u in x..(x + l), phase v u := by
  unfold GshortSpec.shortKernel
  congr 1
  funext u
  unfold phase
  congr 1
  ring

theorem kernelRecombination_conditional : kernelRecombinationStatement := by
  intro Q _ Ω c d χ x l v hd hx hl
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hxy : x ≤ x + l := le_add_of_nonneg_right hl
  let b := fun τ => PiecesSpec.coefficient c d χ τ
  have hτ (τ : ℝ) :
      (archimedeanTwist τ d * b τ) *
        GshortSpec.shortKernel (x / (d : ℝ)) (l / (d : ℝ)) (v + τ) =
      ((d : ℂ)⁻¹ * archimedeanTwist (-v) d) *
        ∫ u in x..x+l, b τ * (phase v u * phase τ u) := by
    rw [kernel_eq, ← add_div, ← intervalIntegral.inv_smul_integral_comp_div _ (d : ℝ)]
    simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hxy] at hu
    dsimp only
    rw [phase_div _ _ _ (hx.trans_le hu.1) hd',
      neg_add, phase_add (-v) (-τ), phase_add v τ]
    change (phase τ d * b τ) * ((d : ℂ)⁻¹ *
      ((phase (-v) d * phase (-τ) d) * (phase v u * phase τ u))) = _
    calc
      _ = (phase τ d * phase (-τ) d) *
          (((d : ℂ)⁻¹ * phase (-v) d) * (b τ * (phase v u * phase τ u))) := by ring
      _ = _ := by rw [phase_cancel, one_mul]; rfl
  calc
    _ = ∑ τ ∈ Ω, ((d : ℂ)⁻¹ * archimedeanTwist (-v) d) *
        ∫ u in x..x+l, b τ * (phase v u * phase τ u) :=
      Finset.sum_congr rfl fun τ _ => hτ τ
    _ = _ := by
      rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum]
      · congr 1
        apply intervalIntegral.integral_congr
        intro u _
        change (∑ τ ∈ Ω, b τ * (phase v u * phase τ u)) =
          phase v u * PiecesSpec.characterCoefficient Ω c d χ u
        rw [synthesis, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro τ _
        change b τ * (phase v u * phase τ u) = phase v u * (b τ * phase τ u)
        ring
      · intro τ _
        simpa only [phase_add] using
          (phase_integrable (v + τ) hx hxy).const_mul (b τ)

private theorem mem_smallDivisors {L : ℝ} {Q d : ℕ} (hd : d ∈ smallDivisors L Q) :
    IsSupportedOnModulus Q d ∧ (d : ℝ) ≤ L := by
  classical
  obtain ⟨hm, hs⟩ := Finset.mem_filter.mp hd
  refine ⟨hs, ?_⟩
  exact (Nat.le_floor_iff' hs.1.ne').mp (Finset.mem_Icc.mp hm).2

private theorem scale_bounds {t : TerminalParameters} {X Y h P : ℕ → ℝ}
    {ν : ℕ → ℕ → ℝ} (ht : IsTerminalData atTop t X Y h P ν) :
    ∀ᶠ j in atTop,
      let L := SpScaleSpec.L (X j)
      let l := pieceLength t (X j) (h j)
      let w := l * L ^ (-G₀ t.C / 3)
      2 ≤ L ∧ 0 < Y j ∧ L ≤ w ∧ w ≤ l ∧ l ≤ Y j / 2 := by
  obtain ⟨c, E, hc, hE, hh⟩ := ht.2.1.2.2
  obtain ⟨D, hD, hY⟩ := ht.2.1.2.1
  have hX := ht.2.1.1
  have hLog : Tendsto (fun j => SpScaleSpec.L (X j)) atTop atTop :=
    Real.tendsto_log_atTop.comp hX
  have hsmall := hX.eventually ((isLittleO_log_rpow_rpow_atTop (E + D + 1)
    (by norm_num : 0 < (1 : ℝ))).def (c := 1) zero_lt_one)
  obtain ⟨_, hC, _, _, _, _, _, _, hB, _⟩ := ht.1
  have hGap : 0 < G₀ t.C ∧ 1 + (-(-G₀ t.C / 3)) + t.C + 1 ≤ K t := by
    simp only [K, G₀]
    constructor <;> linarith
  filter_upwards [hLog.eventually_ge_atTop (max 2 (2 / c)), hX.eventually_gt_atTop 1,
    hh, hY, hsmall] with j hL hX' hh hY hsmall
  dsimp only
  let L := SpScaleSpec.L (X j)
  let M := (pieceCount t (X j) : ℝ)
  let l := pieceLength t (X j) (h j)
  let s := -G₀ t.C / 3
  have hL₂ : 2 ≤ L := (le_max_left _ _).trans hL
  have hL₀ : 0 < L := by linarith
  have hL₁ : 1 ≤ L := by linarith
  have hX₀ : 0 < X j := by linarith
  have hY₀ : 0 < Y j :=
    (div_pos_iff.mp ((Real.rpow_pos_of_pos hL₀ _).trans_le hY.1)).resolve_right
      (fun hn => hX₀.not_gt hn.2) |>.1
  have hM₀ : 1 ≤ M := by
    have h' : 1 ≤ pieceCount t (X j) := Nat.one_le_iff_ne_zero.mpr
      (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hL₀ _)).ne'
    dsimp [M]
    exact_mod_cast h'
  have hMp : M ≤ 2 * L ^ t.C := by
    have h' := Nat.ceil_lt_add_one (Real.rpow_nonneg hL₀.le t.C)
    have h'' := Real.one_le_rpow hL₁ (by linarith : 0 ≤ t.C)
    change M < _ at h'
    linarith
  have hM : 0 < M := by linarith
  have hs : 0 < L ^ s := Real.rpow_pos_of_pos hL₀ _
  have hcs : 2 ≤ c * L := by
    have := (div_le_iff₀ hc).mp ((le_max_right _ _).trans hL)
    nlinarith
  have hmain : L * M ≤ h j * L ^ s := calc
    _ ≤ L * (2 * L ^ t.C) := by gcongr
    _ ≤ c * L ^ (K t + s) := by
      calc
        _ ≤ (c * L) * (L * L ^ t.C) := by
          calc
            _ = 2 * (L * L ^ t.C) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hcs (by positivity)
        _ = c * L ^ (1 + (1 + t.C)) := by
          rw [Real.rpow_add hL₀, Real.rpow_add hL₀, Real.rpow_one]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hL₁ (by dsimp [s]; linarith [hGap.2])) hc.le
    _ ≤ _ := by
      rw [Real.rpow_add hL₀]
      nlinarith [mul_le_mul_of_nonneg_right hh.1 hs.le]
  have hw₀ : L ≤ l * L ^ s := by
    dsimp [l, pieceLength]
    rw [div_mul_eq_mul_div, le_div_iff₀ hM]
    exact hmain
  have hw₁ : l * L ^ s ≤ l := by
    have hp := Real.rpow_le_rpow_of_exponent_le hL₁ (show s ≤ 0 by dsimp [s]; linarith [hGap.1])
    rw [Real.rpow_zero] at hp
    have hl : 0 ≤ l := le_of_lt (by
      rcases (mul_pos_iff.mp (hL₀.trans_le hw₀)) with h | h
      · exact h.1
      · exact False.elim (hs.not_gt h.2))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp hl
  have hYX : L ^ (-D) * X j ≤ Y j := (le_div_iff₀ hX₀).mp hY.1
  have hsm : L ^ (E + D + 1) ≤ X j := by
    change ‖L ^ (E + D + 1)‖ ≤ 1 * ‖X j ^ (1 : ℝ)‖ at hsmall
    simpa only [Function.comp_apply, Real.norm_of_nonneg (Real.rpow_nonneg hL₀.le _),
      Real.rpow_one, Real.norm_of_nonneg hX₀.le, one_mul] using hsmall
  have hlY : l ≤ Y j / 2 := calc
    l ≤ h j := by
      apply div_le_self (le_trans (mul_nonneg hc.le (Real.rpow_nonneg hL₀.le _)) hh.1) hM₀
    _ ≤ L ^ E := hh.2
    _ ≤ Y j / 2 := by
      have hp := mul_le_mul_of_nonneg_left hsm (Real.rpow_nonneg hL₀.le (-D))
      rw [← Real.rpow_add hL₀, show -D + (E + D + 1) = E + 1 by ring,
        Real.rpow_add hL₀, Real.rpow_one] at hp
      nlinarith [mul_le_mul_of_nonneg_left hL₂ (Real.rpow_nonneg hL₀.le E)]
  exact ⟨hL₂, hY₀, hw₀, hw₁, hlY⟩

private theorem pieces_card {m : ℕ} {Y l : ℝ} {x : Fin m → ℝ}
    (hx : DisjointPieces Y l x) (hl : 0 < l) (_hY : 0 < Y) (hlY : l ≤ Y / 2) :
    (m : ℝ) * l ≤ 2 * Y := by
  let s := fun i : Fin m => Ioc (x i) (x i + l)
  have hsub : (⋃ i, s i) ⊆ Ioc Y (2 * Y + l) := by
    intro u hu
    obtain ⟨i, hi⟩ := mem_iUnion.mp hu
    exact ⟨(hx.1 i).1.trans_lt hi.1, hi.2.trans (add_le_add_left (hx.1 i).2 _)⟩
  have hvol := measure_mono (μ := volume) hsub
  rw [measure_iUnion hx.2 (fun _ => measurableSet_Ioc), tsum_fintype] at hvol
  simp only [Real.volume_Ioc, add_sub_cancel_left, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
      (Nat.cast_nonneg m)] at hvol
  have h := (ENNReal.ofReal_le_ofReal_iff (by linarith : 0 ≤ 2 * Y + l - Y)).mp hvol
  linarith

private theorem shift_setIntegral (f : ℝ → ℝ) (x : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    (∫ u in Icc 0 w, f (x + u)) = ∫ u in Ioc x (x + w), f u := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hw,
    intervalIntegral.integral_comp_add_left, add_zero, intervalIntegral.integral_of_le (by linarith)]

private theorem shift_square_sum {m : ℕ} {Y l w : ℝ} {x : Fin m → ℝ} {E : ℝ → ℂ}
    (hx : DisjointPieces Y l x) (hw : 0 ≤ w) (hwl : w ≤ l) (hlY : l ≤ Y / 2)
    (hE : IntegrableOn (fun u => ‖E u‖ ^ 2) (Icc Y (5 * Y / 2))) :
    (∑ i, ∫ u in Icc 0 w, ‖E (x i + u)‖ ^ 2) ≤
      ∫ u in Icc Y (5 * Y / 2), ‖E u‖ ^ 2 := by
  let s := fun i : Fin m => Ioc (x i) (x i + w)
  have hsub (i : Fin m) : s i ⊆ Icc Y (5 * Y / 2) :=
    fun u hu => ⟨(hx.1 i).1.trans hu.1.le, by linarith [hu.2, (hx.1 i).2]⟩
  have hdis : Pairwise (Disjoint on s) := fun i j hij =>
    (hx.2 hij).mono (Ioc_subset_Ioc_right (by linarith)) (Ioc_subset_Ioc_right (by linarith))
  simp_rw [shift_setIntegral (fun u => ‖E u‖ ^ 2) _ hw]
  change (∑ i, ∫ u in s i, ‖E u‖ ^ 2) ≤ _
  rw [← integral_iUnion_fintype (fun _ => measurableSet_Ioc) hdis
    (fun i => hE.mono_set (hsub i))]
  exact setIntegral_mono_set hE (ae_of_all _ fun _ => sq_nonneg _) <|
    Eventually.of_forall fun u hu => by
      obtain ⟨i, hi⟩ := mem_iUnion.mp hu
      exact hsub i hi

private theorem shift_integrable_square {Y l w x : ℝ} {E : ℝ → ℂ}
    (hx : x ∈ Icc Y (2 * Y)) (hwl : w ≤ l) (hlY : l ≤ Y / 2)
    (hE : IntegrableOn (fun u => ‖E u‖ ^ 2) (Icc Y (5 * Y / 2))) :
    IntegrableOn (fun u => ‖E (x + u)‖ ^ 2) (Icc 0 w) := by
  have hs : (fun u : ℝ => u + x) '' Icc 0 w ⊆ Icc Y (5 * Y / 2) := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨by linarith [hx.1, hu.1], by linarith [hx.2, hu.2]⟩
  rw [show (fun u => ‖E (x + u)‖ ^ 2) = (fun u => ‖E (u + x)‖ ^ 2) by
    funext u; rw [add_comm]]
  have hmap := (measurePreserving_add_right (volume : Measure ℝ) x)
  have hemb : MeasurableEmbedding (fun u : ℝ => u + x) :=
    (Homeomorph.addRight x).isClosedEmbedding.measurableEmbedding
  exact (hmap.integrableOn_image hemb).mp (hE.mono_set hs)

private theorem integrated_norm_bound {w : ℝ} (hw : 0 < w) (f : ℝ → ℂ)
    (h : IntegrableOn (fun u => ‖f u‖ ^ 2) (Icc 0 w)) :
    IntegrableOn (fun u => ‖f u‖) (Icc 0 w) ∧
      (∫ u in Icc 0 w, ‖f u‖) ≤ w * w + (∫ u in Icc 0 w, ‖f u‖ ^ 2) / w := by
  have hconst : IntegrableOn (fun _ : ℝ => w) (Icc 0 w) :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hmajor : IntegrableOn (fun u => w + ‖f u‖ ^ 2 / w) (Icc 0 w) :=
    hconst.add (h.div_const _)
  have hsqrt : AEStronglyMeasurable (fun u => ‖f u‖) (volume.restrict (Icc 0 w)) := by
    have heq : (fun u => Real.sqrt (‖f u‖ ^ 2)) = fun u => ‖f u‖ := by
      funext u
      rw [Real.sqrt_sq (norm_nonneg _)]
    rw [← heq]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable h.aestronglyMeasurable
  have hpt (u : ℝ) : ‖f u‖ ≤ w + ‖f u‖ ^ 2 / w := by
    rw [← sub_le_iff_le_add']
    apply (le_div_iff₀ hw).mpr
    nlinarith [sq_nonneg (‖f u‖ - w)]
  have hnorm : IntegrableOn (fun u => ‖f u‖) (Icc 0 w) :=
    hmajor.mono' hsqrt (ae_of_all _ fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact hpt u)
  refine ⟨hnorm, (integral_mono hnorm hmajor hpt).trans_eq ?_⟩
  rw [integral_add hconst (h.div_const _), integral_div, setIntegral_const, Measure.real,
    Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hw.le, smul_eq_mul]

theorem averagedError_conditional (perron : retainedFormulaStatement) :
    averagedErrorStatement := by
  intro t X Y h P ν r a κ ht hr hk
  obtain ⟨A, hA, hP⟩ := perron t X Y h P ν r a κ ht hr hk.1 hk.2
  refine ⟨2 + A, by linarith, ?_⟩
  filter_upwards [hP, scale_bounds ht] with j hj hs
  intro Q _ hQ d hd χ τ hτ
  dsimp only
  let l := pieceLength t (X j) (h j)
  let L := SpScaleSpec.L (X j)
  let w := l * L ^ (-G₀ t.C / 3)
  let F := fun x => pieceSum t (X j) (P j) (ν j) (r j) χ d τ x l -
    retainedIntegral t (X j) (Y j) (P j) (ν j) (r j) (a j) χ d τ x l
  obtain ⟨hL, hY, hLw, hwl, hlY⟩ := hs
  have hw : 0 < w := by linarith
  have hl : 0 < l := hw.trans_le hwl
  obtain ⟨E, hE, hEq, hSq⟩ := hj Q hQ χ d (mem_smallDivisors hd).1 (mem_smallDivisors hd).2 τ hτ
  have he (u : ℝ) (hu : u ∈ Icc (Y j) (5 * Y j / 2)) : F u = E u := by
    dsimp [F]
    rw [hEq u hu, add_sub_cancel_left]
  intro m x hx
  change (∑ i, ∫ u in Icc 0 w, ‖F (x i + u)‖) / w ≤ _
  have hp (i : Fin m) (u : ℝ) (hu : u ∈ Icc 0 w) : x i + u ∈ Icc (Y j) (5 * Y j / 2) :=
    ⟨by linarith [hu.1, (hx.1 i).1], by linarith [hu.2, (hx.1 i).2]⟩
  have hsum : (∑ i, ∫ u in Icc 0 w, ‖F (x i + u)‖) ≤
      (m : ℝ) * (w * w) + (∫ u in Icc (Y j) (5 * Y j / 2), ‖E u‖ ^ 2) / w := by
    calc
      _ ≤ ∑ i : Fin m, (w * w + (∫ u in Icc 0 w, ‖E (x i + u)‖ ^ 2) / w) := by
        apply Finset.sum_le_sum
        intro i _
        rw [setIntegral_congr_fun measurableSet_Icc (fun u hu => congrArg norm (he _ (hp i u hu)))]
        exact (integrated_norm_bound hw _ (shift_integrable_square (hx.1 i) hwl hlY hE)).2
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        gcongr
        exact shift_square_sum hx hw.le hwl hlY hE
  have hcard := pieces_card hx hl hY hlY
  have hpow : L ^ (-G₀ t.C) = (L ^ (-G₀ t.C / 3)) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ L)]
    congr 1
    push_cast
    ring
  have hw' : w = l * L ^ (-G₀ t.C / 3) := rfl
  calc
    _ ≤ ((m : ℝ) * (w * w) + (A * Y j * l ^ 2 * L ^ (-G₀ t.C)) / w) / w := by
      exact div_le_div_of_nonneg_right (hsum.trans (add_le_add_right
        (div_le_div_of_nonneg_right hSq hw.le) _)) hw.le
    _ = ((m : ℝ) * l + A * Y j) * L ^ (-G₀ t.C / 3) := by
      rw [hpow, hw']
      have hpos := Real.rpow_pos_of_pos (by linarith : 0 < L) (-G₀ t.C / 3)
      field_simp [hl.ne', hpos.ne']

    _ ≤ _ := by
      change _ ≤ (2 + A) * Y j * L ^ (-G₀ t.C / 3)
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith) _)
      linarith


open private band_bounds continuous_primePolynomial measurable_exceptional from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Mass

private theorem band_parameters {t : TerminalParameters} (ht : IsAdmissible t) :
    MassSpec.IsBandParameters t := by
  obtain ⟨hbg, hC, hC₁, hb, _, h₁, h₂, h₃, _⟩ := ht
  exact ⟨hbg, hC, hC₁, hb, h₁, h₂, h₃⟩

private theorem joint_bound {t : TerminalParameters} {X Y h P : ℕ → ℝ} {ν : ℕ → ℕ → ℝ}
    {r a : ℕ → ArithmeticSequence} (ht : IsTerminalData atTop t X Y h P ν)
    (hr : ∀ᶠ j in atTop, IsRemainder t (X j) (r j) (a j)) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ j in atTop,
      ∀ (Q : ℕ) [NeZero Q], IsModulus t (X j) Q →
        MassSpec.jointMass t (X j) (Y j) (a j) Q ≤ A * (mass t (X j) 0 * mass t (X j) 1) := by
  obtain ⟨D, hD, hY⟩ := ht.2.1.2.1
  have hp := band_parameters ht.1
  obtain ⟨A, hA, hJ⟩ := Mass.jointMass t hp D hD
  refine ⟨A, hA, ?_⟩
  filter_upwards [ht.2.1.1.eventually hJ, hY, ht.2.1.1.eventually_gt_atTop 1,
    scale_bounds ht, hr] with j hJ hY hX hscale hr
  intro Q _ hQ
  let L := SpScaleSpec.L (X j)
  have hX₀ : 0 < X j := by linarith
  have hY₁ : X j * L ^ (-D) ≤ Y j := by
    rw [mul_comm]
    exact (le_div_iff₀ hX₀).mp hY.1
  have hY₂ : Y j ≤ X j * L ^ D := by
    rw [mul_comm]
    exact (div_le_iff₀ hX₀).mp hY.2
  have hL : 1 ≤ L := le_trans (by norm_num) hscale.1
  -- Coefficients above the dilation cutoff appear in neither prime band.
  let a' : ArithmeticSequence := fun p => if (p : ℝ) ≤ L ^ (t.B + 1) then a j p else 0
  have ha' : PrimeCoefficientsBounded a' := by
    intro p hp'
    dsimp [a']
    split_ifs with hb
    · exact (hr.2 p hp' hb).1
    · simp
  have heq (i : Fin 2) (U : ℝ) (χ : DirichletCharacter ℂ Q) (v : ℝ) :
      primePolynomial t (X j) i U a' χ v = primePolynomial t (X j) i U (a j) χ v := by
    apply Finset.sum_congr rfl
    intro p hp'
    have hb := (band_bounds hp hL (Finset.mem_filter.mp hp').1).2.2
    have hR : L ^ t.B ≤ L ^ (t.B + 1) :=
      Real.rpow_le_rpow_of_exponent_le hL (by linarith)
    simp only [a', ite_eq_left (hb.trans hR)]
  have he (χ : DirichletCharacter ℂ Q) :
      exceptionalFrequencies t (X j) (Y j) a' χ =
        exceptionalFrequencies t (X j) (Y j) (a j) χ := by
    unfold exceptionalFrequencies
    simp only [heq]
  have hJ' := hJ (Y j) hY₁ hY₂ Q hQ a' ha'
  simpa only [MassSpec.jointMass, heq, he] using hJ'

private def retainedOperator (t : TerminalParameters) (X Y P : ℝ) (ν : ℕ → ℝ)
    (r a : ArithmeticSequence) {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (d : ℕ) (H : ℝ → ℂ) : ℂ :=
  ((2 * (Real.pi : ℂ)) * ((mass t X 0 : ℂ) * (mass t X 1 : ℂ)))⁻¹ *
    ∑ k₁ ∈ dyadicBlocks t X 0, ∑ k₂ ∈ dyadicBlocks t X 1,
      ∫ v in exceptionalFrequencies t X Y a χ,
        primePolynomial t X 0 ((2 : ℝ) ^ k₁) a χ v *
        primePolynomial t X 1 ((2 : ℝ) ^ k₂) a χ v *
        cofactorPolynomial t P ν (cofactorScale Y ((2 : ℝ) ^ k₁) ((2 : ℝ) ^ k₂))
          d r χ v * H v

private theorem block_weight_control (t : TerminalParameters) (X Y P : ℝ) (ν : ℕ → ℝ)
    (r a : ArithmeticSequence) {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (d k₁ k₂ : ℕ) :
    Continuous fun v => primePolynomial t X 0 ((2 : ℝ) ^ k₁) a χ v *
        primePolynomial t X 1 ((2 : ℝ) ^ k₂) a χ v *
        cofactorPolynomial t P ν (cofactorScale Y ((2 : ℝ) ^ k₁) ((2 : ℝ) ^ k₂))
          d r χ v := by
  apply Continuous.mul
  · exact (continuous_primePolynomial ..).mul (continuous_primePolynomial ..)
  · unfold cofactorPolynomial
    simp only [characterTwist, archimedeanTwist]
    fun_prop

private theorem retained_norm_majorant (t : TerminalParameters) (X Y P : ℝ) (ν : ℕ → ℝ)
    (r a : ArithmeticSequence) {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (d : ℕ) (H : ℝ → ℂ) {A B : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hH : ∀ v ∈ exceptionalFrequencies t X Y a χ, ‖H v‖ ≤ B)
    (hBnd : ∀ k₁ ∈ dyadicBlocks t X 0, ∀ k₂ ∈ dyadicBlocks t X 1,
      ∀ v ∈ exceptionalFrequencies t X Y a χ, ‖cofactorPolynomial t P ν
        (cofactorScale Y ((2 : ℝ) ^ k₁) ((2 : ℝ) ^ k₂)) d r χ v‖ ≤ A) :
    ‖retainedOperator t X Y P ν r a χ d H‖ ≤
      (2 * Real.pi * (mass t X 0 * mass t X 1))⁻¹ *
        ((A * B) * ∑ k₁ ∈ dyadicBlocks t X 0, ∑ k₂ ∈ dyadicBlocks t X 1,
          ∫ v in exceptionalFrequencies t X Y a χ,
            ‖primePolynomial t X 0 ((2 : ℝ) ^ k₁) a χ v *
              primePolynomial t X 1 ((2 : ℝ) ^ k₂) a χ v‖) := by
  let E := exceptionalFrequencies t X Y a χ
  have hm (i : Fin 2) : 0 ≤ mass t X i := by unfold mass harmonicMass; positivity
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hnorm : ‖(2 * (Real.pi : ℂ)) * ((mass t X 0 : ℂ) * (mass t X 1 : ℂ))‖ =
      2 * Real.pi * (mass t X 0 * mass t X 1) := by
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hpi, abs_of_nonneg (hm _)]
  unfold retainedOperator
  rw [norm_mul, norm_inv, hnorm]
  apply mul_le_mul_of_nonneg_left _
    (inv_nonneg.mpr (mul_nonneg (mul_nonneg (by norm_num) hpi) (mul_nonneg (hm 0) (hm 1))))
  simp only [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₁ hk₁ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₂ hk₂ => ?_))
  let f := fun v => primePolynomial t X 0 ((2 : ℝ) ^ k₁) a χ v *
      primePolynomial t X 1 ((2 : ℝ) ^ k₂) a χ v
  have hf : IntegrableOn (fun v => A * B * ‖f v‖) E := by
    have hc : Continuous (fun v => A * B * ‖f v‖) :=
      continuous_const.mul (((continuous_primePolynomial ..).mul
        (continuous_primePolynomial ..)).norm)
    exact hc.integrableOn_Icc.mono_set fun v hv => abs_le.mp hv.1
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le hf (ae_restrict_of_forall_mem
    (measurable_exceptional t X Y a χ) fun v hv => ?_)
  simp only [norm_mul]
  calc
    _ ≤ ‖primePolynomial t X 0 ((2 : ℝ) ^ k₁) a χ v‖ *
        ‖primePolynomial t X 1 ((2 : ℝ) ^ k₂) a χ v‖ * A * B := by
      gcongr
      · exact hBnd k₁ hk₁ k₂ hk₂ v hv
      · exact hH v hv
    _ = _ := by ring

private theorem continuous_kernel {z l : ℝ} (hz : 0 < z) (hl : 0 ≤ l) :
    Continuous (GshortSpec.shortKernel z l) := by
  have h : z ≤ z + l := by linarith
  let f := fun v u => phase v (max z u)
  have hf : Continuous f.uncurry := by
    have hlog : Continuous (fun p : ℝ × ℝ => Real.log (max z p.2)) :=
      Real.continuousOn_log.comp_continuous
        (continuous_const.max continuous_snd) (fun p => ne_of_gt (hz.trans_le (le_max_left _ _)))
    unfold f Function.uncurry phase
    fun_prop
  have h' := continuous_parametric_integral_of_continuous (μ := volume) hf
    (isCompact_Icc (a := z) (b := z + l))
  convert h' using 1
  funext v
  rw [kernel_eq, intervalIntegral.integral_of_le h, ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  simp only [f, max_eq_right hu.1]

private theorem retained_operator_sum {ι : Type*} (s : Finset ι)
    (t : TerminalParameters) (X Y P : ℝ) (ν : ℕ → ℝ) (r a : ArithmeticSequence)
    {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) (d : ℕ) (c : ι → ℂ)
    (H : ι → ℝ → ℂ) (hH : ∀ i ∈ s, Continuous (H i)) :
    (∑ i ∈ s, c i * retainedOperator t X Y P ν r a χ d (H i)) =
      retainedOperator t X Y P ν r a χ d (fun v => ∑ i ∈ s, c i * H i v) := by
  classical
  let z := ((2 * (Real.pi : ℂ)) * ((mass t X 0 : ℂ) * (mass t X 1 : ℂ)))⁻¹
  let D₁ := dyadicBlocks t X 0
  let D₂ := dyadicBlocks t X 1
  let E := exceptionalFrequencies t X Y a χ
  let f := fun k₁ k₂ v => primePolynomial t X 0 ((2 : ℝ) ^ k₁) a χ v *
    primePolynomial t X 1 ((2 : ℝ) ^ k₂) a χ v *
    cofactorPolynomial t P ν (cofactorScale Y ((2 : ℝ) ^ k₁) ((2 : ℝ) ^ k₂)) d r χ v
  change (∑ i ∈ s, c i * (z * ∑ k₁ ∈ D₁, ∑ k₂ ∈ D₂, ∫ v in E, f k₁ k₂ v * H i v)) =
    z * ∑ k₁ ∈ D₁, ∑ k₂ ∈ D₂, ∫ v in E, f k₁ k₂ v * ∑ i ∈ s, c i * H i v
  simp_rw [mul_left_comm (c _) z]
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k₁ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k₂ _
  simp_rw [← integral_const_mul]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    congr 1
    funext v
    ring
  · intro i hi
    have hc : Continuous (fun v => c i * (f k₁ k₂ v * H i v)) :=
      continuous_const.mul ((block_weight_control t X Y P ν r a χ d k₁ k₂).mul (hH i hi))
    have hc' : Continuous (fun v => f k₁ k₂ v * (c i * H i v)) := by
      convert hc using 1
      funext v
      ring
    exact hc'.integrableOn_Icc.mono_set fun v hv => abs_le.mp hv.1

private theorem recombined_kernel_norm {Q : ℕ} [NeZero Q] (Ω : Finset ℝ)
    (c : ZMod Q → ℝ → ℂ) (hc : IsPieceSpectrum Ω c) (d : ℕ) (hd : 0 < d)
    (χ : DirichletCharacter ℂ Q) {x l : ℝ} (hx : 0 < x) (hl : 0 ≤ l) (v : ℝ) :
    ‖∑ τ ∈ Ω, (archimedeanTwist τ d * PiecesSpec.coefficient c d χ τ) *
      GshortSpec.shortKernel (x / (d : ℝ)) (l / (d : ℝ)) (v + τ)‖ ≤ l / (d : ℝ) := by
  rw [kernelRecombination_conditional Ω c d χ x l v hd hx hl]
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hi : ‖∫ u in x..x+l, phase v u * PiecesSpec.characterCoefficient Ω c d χ u‖ ≤ l := by
    simpa only [add_sub_cancel_left, one_mul, abs_of_nonneg hl] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun u => phase v u * PiecesSpec.characterCoefficient Ω c d χ u)
        (C := 1) (a := x) (b := x+l) (by
          intro u hu
          have hxy : x ≤ x+l := by linarith
          rw [uIoc_of_le hxy] at hu
          rw [norm_mul, phase_norm, one_mul]
          exact (Pieces.coefficient_bounds Ω c hc d χ).2.1 u (hx.trans hu.1)))
  rw [norm_mul, norm_mul, norm_inv, ← Complex.ofReal_natCast, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hd']
  change (d : ℝ)⁻¹ * ‖phase (-v) d‖ * _ ≤ _
  rw [phase_norm, mul_one, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hd'.le)

private theorem cancel_mass {M A B J H : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : H ≤ (2 * Real.pi * M)⁻¹ * (A * B * J))
    (K : ℝ) (hK : 0 ≤ K) (hJK : J ≤ K * M) :
    H ≤ (2 * Real.pi)⁻¹ * (A * B * K) := by
  rcases hM.eq_or_lt with hM | hM
  · rw [← hM, mul_zero, inv_zero, zero_mul] at h
    exact h.trans (by positivity)
  · apply h.trans
    calc
      _ ≤ (2 * Real.pi * M)⁻¹ * (A * B * (K * M)) := by gcongr
      _ = _ := by field_simp [Real.pi_ne_zero, hM.ne']

set_option maxHeartbeats 600000 in
theorem retainedBound_conditional (cofactor : CofactorSpec.cofactorBoundStatement) :
    retainedBoundStatement := by
  classical
  intro t X Y h P ν r a κ ht hr hk
  obtain ⟨A, hA, hC⟩ := cofactor t X Y h P ν r a κ ht hr hk.1 hk.2
  obtain ⟨B, hB, hJ⟩ := joint_bound ht hr
  refine ⟨(2 * Real.pi)⁻¹ * (A * B), by positivity, ?_⟩
  filter_upwards [hC, hJ, hr, scale_bounds ht] with j hC hJ hr hs
  intro Q _ Ω hΩ c hc
  dsimp only
  let L := SpScaleSpec.L (X j)
  let l := pieceLength t (X j) (h j)
  let D := smallDivisors L Q
  intro x hx
  have hl : 0 < l := lt_of_lt_of_le (by linarith [hs.1]) (hs.2.2.1.trans hs.2.2.2.1)
  have hx₀ : 0 < x := hs.2.1.trans_le hx.1
  have hL₀ : 0 < L := by linarith [hs.1]
  have hR : L ≤ L ^ (t.B + 1) := by
    obtain ⟨_, hTC, _, _, _, _, _, _, hTB, _⟩ := ht.1
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (le_trans (by norm_num) hs.1) (show 1 ≤ t.B + 1 by linarith)
  let b := fun (d : ℕ) (χ : DirichletCharacter ℂ Q) τ =>
    archimedeanTwist τ d * PiecesSpec.coefficient c d χ τ
  let H := fun (d : ℕ) τ v =>
    GshortSpec.shortKernel (x / (d : ℝ)) (l / (d : ℝ)) (v + τ)
  let I := fun (d : ℕ) (χ : DirichletCharacter ℂ Q) =>
    retainedOperator t (X j) (Y j) (P j) (ν j) (r j) (a j) χ d
      (fun v => ∑ τ ∈ Ω, b d χ τ * H d τ v)
  have hbound (d : ℕ) (hd : d ∈ D) :
      (∑ χ : DirichletCharacter ℂ Q, ‖I d χ‖) ≤
        (2 * Real.pi)⁻¹ * ((A * L ^ (-κ)) * (l / (d : ℝ)) * B) := by
    obtain ⟨hd, hdL⟩ := mem_smallDivisors hd
    have hdn : 0 < (d : ℝ) := by exact_mod_cast hd.1
    have hnon (i : Fin 2) : 0 ≤ mass t (X j) i := by unfold mass harmonicMass; positivity
    apply cancel_mass (mul_nonneg (hnon 0) (hnon 1)) (by positivity : 0 ≤ A * L ^ (-κ))
      (show 0 ≤ l / (d : ℝ) by positivity) (J := MassSpec.jointMass t (X j) (Y j) (a j) Q)
      _ B hB.le (hJ Q hΩ.1)
    let C := (2 * Real.pi * (mass t (X j) 0 * mass t (X j) 1))⁻¹
    let bnd := (A * L ^ (-κ)) * (l / (d : ℝ))
    let F := fun χ : DirichletCharacter ℂ Q =>
      ∑ k₁ ∈ dyadicBlocks t (X j) 0, ∑ k₂ ∈ dyadicBlocks t (X j) 1,
        ∫ v in exceptionalFrequencies t (X j) (Y j) (a j) χ,
          ‖primePolynomial t (X j) 0 ((2 : ℝ) ^ k₁) (a j) χ v *
            primePolynomial t (X j) 1 ((2 : ℝ) ^ k₂) (a j) χ v‖
    change (∑ χ, ‖I d χ‖) ≤ C * (bnd * ∑ χ, F χ)
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro χ _
    unfold I
    apply retained_norm_majorant t (X j) (Y j) (P j) (ν j) (r j) (a j) χ d _
      (A := A * L ^ (-κ)) (B := l / (d : ℝ)) (by positivity) (by positivity)
    · intro v _
      exact recombined_kernel_norm Ω c hc d hd.1 χ hx₀ hl.le v
    · intro k₁ hk₁ k₂ hk₂ v hv
      exact hC Q hΩ.1 χ d hd hdL k₁ hk₁ k₂ hk₂ v hv.1
  have heq (d : ℕ) (hd : d ∈ D) (χ : DirichletCharacter ℂ Q) :
      (∑ τ ∈ Ω, DilSpec.dilationCoefficient (a j) d * archimedeanTwist τ d *
        PiecesSpec.coefficient c d χ τ *
        retainedIntegral t (X j) (Y j) (P j) (ν j) (r j) (a j) χ d τ x l) =
        DilSpec.dilationCoefficient (a j) d * I d χ := by
    have hd' : 0 < (d : ℝ) := by exact_mod_cast (mem_smallDivisors hd).1.1
    have hH (τ : ℝ) (_ : τ ∈ Ω) : Continuous (H d τ) :=
      (continuous_kernel (div_pos hx₀ hd') (div_nonneg hl.le hd'.le)).comp
        (continuous_id.add continuous_const)
    calc
      _ = DilSpec.dilationCoefficient (a j) d * (∑ τ ∈ Ω,
          b d χ τ * retainedOperator t (X j) (Y j) (P j) (ν j) (r j) (a j) χ d (H d τ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro τ _
        change DilSpec.dilationCoefficient (a j) d * archimedeanTwist τ d *
          PiecesSpec.coefficient c d χ τ * (retainedOperator t (X j) (Y j) (P j) (ν j)
            (r j) (a j) χ d (H d τ)) = _
        dsimp only [b]
        ring
      _ = _ := by
        exact congrArg (DilSpec.dilationCoefficient (a j) d * ·)
          (retained_operator_sum Ω t (X j) (Y j) (P j) (ν j) (r j) (a j) χ d
            (b d χ) (H d) hH)

  calc
    _ ≤ ∑ d ∈ D, (2 * Real.pi)⁻¹ * ((A * L ^ (-κ)) * (l / (d : ℝ)) * B) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
      refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun χ _ => ?_) (hbound d hd))
      rw [heq d hd χ, norm_mul]
      apply mul_le_of_le_one_left (norm_nonneg _)
      obtain ⟨hd, hdL⟩ := mem_smallDivisors hd
      exact (Dil.dilationOfProduct _ (r j) (a j) d hr.2 hd.1 (fun p _ hp => by
        have hp' : (p : ℝ) ≤ d := by exact_mod_cast Nat.le_of_dvd hd.1 hp
        exact hp'.trans (hdL.trans hR))).1
    _ = ((2 * Real.pi)⁻¹ * (A * B)) * l * L ^ (-κ) * ∑ d ∈ D, (d : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      rw [div_eq_mul_inv]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun d : ℕ => (d : ℝ)⁻¹) (Finset.filter_subset _ _)
        (fun d _ _ => inv_nonneg.mpr (Nat.cast_nonneg d))

private theorem sample_mem {x y : ℝ} {n : ℕ} :
    n ∈ PiecesSpec.samples x y ↔ 0 < n ∧ (n : ℝ) ∈ Ioc x y := by
  simp only [PiecesSpec.samples, Finset.mem_filter, initialSegment, Finset.mem_Icc, mem_Ioc]
  constructor
  · rintro ⟨⟨hn, hy⟩, hx⟩
    exact ⟨hn, hx, (Nat.le_floor_iff' (by omega)).mp hy⟩
  · rintro ⟨hn, hx, hy⟩
    exact ⟨⟨hn, (Nat.le_floor_iff' (by omega)).mpr hy⟩, hx⟩

private theorem sample_card {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ((PiecesSpec.samples x y).card : ℝ) ≤ y - x + 1 := by
  have he : PiecesSpec.samples x y = Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ := by
    ext n
    rw [sample_mem, Finset.mem_Ioc, Nat.floor_lt hx]
    constructor
    · rintro ⟨hn, hnx, hny⟩
      exact ⟨hnx, (Nat.le_floor_iff' hn.ne').mpr hny⟩
    · rintro ⟨hnx, hny⟩
      have hn : 0 < n := by
        by_contra! h
        have hn : n = 0 := by omega
        simp [hn] at hnx
        linarith
      exact ⟨hn, hnx, (Nat.le_floor_iff' hn.ne').mp hny⟩
  rw [he, Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono hxy)]
  have h₁ := Nat.floor_le (hx.trans hxy)
  have h₂ := Nat.lt_floor_add_one x
  linarith

private theorem samples_prefix (f : ℕ → ℂ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (∑ n ∈ PiecesSpec.samples x y, f n) =
      (∑ n ∈ initialSegment ⌊y⌋₊, f n) - ∑ n ∈ initialSegment ⌊x⌋₊, f n := by
  classical
  have hsub : initialSegment ⌊x⌋₊ ⊆ initialSegment ⌊y⌋₊ :=
    fun n hn => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
      (Finset.mem_Icc.mp hn).2.trans (Nat.floor_mono hxy)⟩
  have he : PiecesSpec.samples x y = initialSegment ⌊y⌋₊ \ initialSegment ⌊x⌋₊ := by
    ext n
    rw [sample_mem, Finset.mem_sdiff]
    simp only [initialSegment, Finset.mem_Icc, not_and, not_le, mem_Ioc]
    constructor
    · rintro ⟨hn, hnx, hny⟩
      exact ⟨⟨hn, (Nat.le_floor_iff' hn.ne').mpr hny⟩, fun _ => (Nat.floor_lt hx).mpr hnx⟩
    · rintro ⟨⟨hn, hny⟩, hnx⟩
      exact ⟨hn, (Nat.floor_lt hx).mp (hnx hn), (Nat.le_floor_iff' (by omega)).mp hny⟩
  rw [he, eq_sub_iff_add_eq]
  exact Finset.sum_sdiff hsub

private theorem discrete_change {f : ℕ → ℂ} {w : ℕ → ℝ}
    (hf : ∀ n, 0 < n → ‖f n‖ ≤ w n) {x y u : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) (hu : 0 ≤ u) :
    ‖(∑ n ∈ PiecesSpec.samples (x + u) (y + u), f n) -
        ∑ n ∈ PiecesSpec.samples x y, f n‖ ≤
      (∑ n ∈ PiecesSpec.samples x (x + u), w n) +
        ∑ n ∈ PiecesSpec.samples y (y + u), w n := by
  have he : (∑ n ∈ PiecesSpec.samples (x + u) (y + u), f n) -
        (∑ n ∈ PiecesSpec.samples x y, f n) =
      (∑ n ∈ PiecesSpec.samples y (y + u), f n) -
        (∑ n ∈ PiecesSpec.samples x (x + u), f n) := by
    rw [samples_prefix f (by linarith : 0 ≤ x + u) (by linarith : x + u ≤ y + u),
      samples_prefix f hx hxy, samples_prefix f (hx.trans hxy) (by linarith : y ≤ y + u),
      samples_prefix f hx (by linarith : x ≤ x + u)]
    abel
  have hnorm (a b : ℝ) : ‖∑ n ∈ PiecesSpec.samples a b, f n‖ ≤
      ∑ n ∈ PiecesSpec.samples a b, w n :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => hf n (sample_mem.mp hn).1)
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add (hnorm y (y + u)) (hnorm x (x + u))).trans_eq
    (add_comm _ _))

/-- Sum one family of disjoint strips using its sample count and the long second moment. -/
private theorem strips_bound {m : ℕ} (s : Fin m → Finset ℕ) {D : Finset ℕ}
    (hdis : Pairwise (Disjoint on s)) (hsub : ∀ i, s i ⊆ D)
    (W : ℕ → ℝ) {v q : ℝ} (hv : ∀ i, ((s i).card : ℝ) ≤ v) (hq : 0 < q) :
    (∑ i, ∑ n ∈ s i, W n) ≤ (m : ℝ) * v / q + q * ∑ n ∈ D, W n ^ 2 := by
  classical
  have hp (n : ℕ) : W n ≤ q⁻¹ + q * W n ^ 2 := by
    rw [← sub_le_iff_le_add, ← one_div]
    apply (le_div_iff₀ hq).mpr
    nlinarith [sq_nonneg (q * W n - 1)]
  have hsubD : Finset.univ.biUnion s ⊆ D := by
    intro n hn
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hn
    exact hsub i hi
  calc
    _ ≤ ∑ i, ∑ n ∈ s i, (q⁻¹ + q * W n ^ 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun n _ => hp n
    _ = (∑ i, ((s i).card : ℝ)) * q⁻¹ + q * ∑ n ∈ Finset.univ.biUnion s, W n ^ 2 := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum,
        Finset.sum_mul, Finset.sum_biUnion (fun i _ j _ hij => hdis hij)]
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hq.le)
        simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (fun i _ => hv i)
      · exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsubD fun n _ _ => sq_nonneg _) hq.le

private theorem spacing {m : ℕ} {Y l : ℝ} {x : Fin m → ℝ}
    (hx : DisjointPieces Y l x) (hl : 0 < l) {i j : Fin m} (hij : i ≠ j)
    (hij' : x i ≤ x j) : x i + l ≤ x j := by
  by_contra! h
  have hmem : x i + l ∈ Ioc (x i) (x i + l) := ⟨by linarith, le_rfl⟩
  have hmem' : x i + l ∈ Ioc (x j) (x j + l) := ⟨h, by linarith⟩
  exact Set.disjoint_left.mp (hx.2 hij) hmem hmem'

private theorem scaled_strips_bound {m : ℕ} {Y l u d w q : ℝ} {x : Fin m → ℝ}
    (hx : DisjointPieces Y l x) (_hY : 0 < Y) (hl : 0 < l) (hly : l ≤ Y / 2)
    (hd : 0 < d) (hdw : d ≤ w) (hwl : w ≤ l) (hu : u ∈ Icc 0 w)
    {e : ℝ} (he₀ : 0 ≤ e) (he₁ : e ≤ l) (hq : 0 < q) (W : ℕ → ℝ) :
    (∑ i, ∑ n ∈ PiecesSpec.samples ((x i + e) / d) ((x i + e + u) / d), W n) ≤
      ((m : ℝ) * (2 * (w / d))) / q +
        q * ∑ n ∈ initialSegment ⌊3 * Y / d⌋₊, W n ^ 2 := by
  let s := fun i : Fin m => PiecesSpec.samples ((x i + e) / d) ((x i + e + u) / d)
  have hdis : Pairwise (Disjoint on s) := by
    suffices h : ∀ i j : Fin m, i ≠ j → x i ≤ x j → Disjoint (s i) (s j) by
      intro i j hij
      rcases le_total (x i) (x j) with hh | hh
      · exact h i j hij hh
      · exact (h j i hij.symm hh).symm
    intro i j hij h
    apply Finset.disjoint_left.mpr
    intro n hn hn'
    have h₁ := (sample_mem.mp hn).2.2
    have h₂ := (sample_mem.mp hn').2.1
    have h₃ := spacing hx hl hij h
    have hh₁ := (le_div_iff₀ hd).mp h₁
    have hh₂ := (div_lt_iff₀ hd).mp h₂
    linarith [hu.2]
  have hsub (i : Fin m) : s i ⊆ initialSegment ⌊3 * Y / d⌋₊ := by
    intro n hn
    obtain ⟨hn, _, htop⟩ := sample_mem.mp hn
    apply Finset.mem_Icc.mpr
    refine ⟨hn, (Nat.le_floor_iff' hn.ne').mpr ?_⟩
    exact htop.trans (div_le_div_of_nonneg_right (by linarith [(hx.1 i).2, hu.2]) hd.le)
  apply strips_bound s hdis hsub W _ hq
  intro i
  have ha : 0 ≤ (x i + e) / d := div_nonneg (by linarith [(hx.1 i).1]) hd.le
  refine (sample_card ha (div_le_div_of_nonneg_right (by linarith [hu.1]) hd.le)).trans ?_
  rw [add_div]
  have hh := div_le_div_of_nonneg_right hu.2 hd.le
  have hh' : 1 ≤ w / d := (le_div_iff₀ hd).mpr (by simpa)
  linarith


open private drawWeight_bounds from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Cofactor

private theorem weightMoment_eq {z : ℝ} (W : ℕ → ℝ) :
    SpWeightSpec.weightMoment ⟨0, z⟩ W 2 =
      (∑ n ∈ initialSegment ⌊z⌋₊, W n ^ 2) / z := by
  classical
  unfold SpWeightSpec.weightMoment
  congr 1
  symm
  refine Finset.sum_bij (s := initialSegment ⌊z⌋₊)
    (t := (⟨0, z⟩ : ShortInterval).integers) (fun n _ => (n : ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    have hn₀ : 0 < n := (Finset.mem_Icc.mp hn).1
    have hnz := (Nat.le_floor_iff' hn₀.ne').mp (Finset.mem_Icc.mp hn).2
    apply (mem_integers ..).mpr
    change (0 : ℝ) < ((n : ℤ) : ℝ) ∧ ((n : ℤ) : ℝ) ≤ 0 + z
    simpa only [Int.cast_natCast, zero_add] using ⟨(by exact_mod_cast hn₀ : (0 : ℝ) < n), hnz⟩
  · intro n _ m _ hnm
    exact_mod_cast hnm
  · intro n hn
    have h := (mem_integers ..).mp hn
    have hn' : (0 : ℝ) < (n : ℝ) := h.1
    have hn₀ : 0 < n := by exact_mod_cast hn'
    have he := Int.toNat_of_nonneg hn₀.le
    refine ⟨n.toNat, ?_, he⟩
    have hh : 0 < n.toNat := by omega
    refine Finset.mem_Icc.mpr ⟨hh, (Nat.le_floor_iff' hh.ne').mpr ?_⟩
    rw [← Int.cast_natCast, he]
    simpa only [ShortInterval.v, ShortInterval.length, zero_add] using h.2
  · intro n hn
    have hn₀ : 0 < n := (Finset.mem_Icc.mp hn).1
    simp [SpecdefSpec.intervalWeight, hn₀]

/-- Use the product filter to obtain one moment bound for all moving divisors. -/
private theorem uniform_second_moment {t : TerminalParameters} {X Y h P : ℕ → ℝ}
    {ν : ℕ → ℕ → ℝ} (ht : IsTerminalData atTop t X Y h P ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ j in atTop, ∀ d : ℕ, 0 < d → (d : ℝ) ≤ SpScaleSpec.L (X j) →
      (∑ n ∈ initialSegment ⌊3 * Y j / (d : ℝ)⌋₊, W t (X j) (P j) (ν j) n ^ 2) ≤
        A * (Y j / (d : ℝ)) * SpScaleSpec.L (X j) ^ ε := by
  let F : Filter (ℕ × ℕ) := atTop ×ˢ (⊤ : Filter ℕ)
  let L := fun j => SpScaleSpec.L (X j)
  let D := fun j (d : ℕ) => if 0 < d ∧ (d : ℝ) ≤ L j then (d : ℝ) else 1
  let J := fun u : ℕ × ℕ => (⟨0, 3 * Y u.1 / D u.1 u.2⟩ : ShortInterval)
  have hf : Tendsto (Prod.fst : ℕ × ℕ → ℕ) F atTop := tendsto_fst
  have hdata : SpecdefSpec.IsTerminalWeightData F t.aStar t.b₁ t.B₁ t.sStar
      (some (t.b₂, t.B)) (X ∘ Prod.fst) (P ∘ Prod.fst) (ν ∘ Prod.fst) := by
    obtain ⟨ha, ha', hb, hb', hs, hbb, hp, hν⟩ := ht.2.2
    refine ⟨ha, ha', hb, hb', hs, hbb, hf.eventually hp, ?_⟩
    intro δ hδ
    obtain ⟨A, hA, h⟩ := hν δ hδ
    exact ⟨A, hA, hf.eventually h⟩
  have hlen : SpWeightSpec.IsLongInterval F (X ∘ Prod.fst) J := by
    refine ⟨?_, Eventually.of_forall fun _ => le_rfl⟩
    obtain ⟨E, hE, hY⟩ := ht.2.1.2.1
    refine ⟨E + 2, by linarith, ?_⟩
    filter_upwards [hf.eventually hY, hf.eventually (scale_bounds ht),
      hf.eventually (ht.2.1.1.eventually_gt_atTop 1)] with u hu hs hX
    have hL : 2 ≤ L u.1 := hs.1
    have hL₀ : 0 < L u.1 := by linarith
    have hd : 1 ≤ D u.1 u.2 ∧ D u.1 u.2 ≤ L u.1 := by
      dsimp [D]
      split_ifs with hd
      · exact ⟨by exact_mod_cast hd.1, hd.2⟩
      · exact ⟨le_rfl, by linarith⟩
    have hd₀ : 0 < D u.1 u.2 := by linarith
    have hrat : 0 ≤ Y u.1 / X u.1 := div_nonneg hs.2.1.le (by linarith)
    change L u.1 ^ (-(E + 2)) ≤ (3 * Y u.1 / D u.1 u.2) / X u.1 ∧
      (3 * Y u.1 / D u.1 u.2) / X u.1 ≤ L u.1 ^ (E + 2)
    rw [div_right_comm (3 * Y u.1), mul_div_assoc]
    constructor
    · apply (le_div_iff₀ hd₀).mpr
      calc
        _ ≤ L u.1 ^ (-(E + 2)) * L u.1 :=
          mul_le_mul_of_nonneg_left hd.2 (Real.rpow_nonneg hL₀.le _)
        _ = L u.1 ^ (-(E + 1)) := by
          conv_lhs => rhs; rw [← Real.rpow_one (L u.1)]
          rw [← Real.rpow_add hL₀]
          congr 1
          ring
        _ ≤ L u.1 ^ (-E) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ _ := by linarith [hu.1]
    · calc
        _ ≤ 3 * (Y u.1 / X u.1) := div_le_self (by positivity) hd.1
        _ ≤ 3 * L u.1 ^ E := by linarith [hu.2]
        _ ≤ L u.1 ^ (E + 2) := by
          rw [Real.rpow_add hL₀, Real.rpow_two]
          nlinarith [mul_le_mul_of_nonneg_left (show 3 ≤ (L u.1)^2 by nlinarith)
            (Real.rpow_nonneg hL₀.le E)]
  have hM := SpWeight.longMoments.{0} F _ _ _ _ _ _ _ _ J
    (ht.2.1.1.comp hf) hdata hlen Finset.univ 2 (by norm_num) ε hε
  obtain ⟨A, hA⟩ := Asymptotics.isBigO_iff.mp hM
  let A' := max 1 A
  have hA' : 0 < A' := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨3 * A', by positivity, ?_⟩
  have hMf : ∀ᶠ j in atTop, ∀ d : ℕ,
      ‖SpWeightSpec.weightMoment (J (j, d)) (W t (X j) (P j) (ν j)) 2‖ ≤ A * ‖L j ^ ε‖ := by
    let pred : ℕ × ℕ → Prop := fun u =>
      ‖SpWeightSpec.weightMoment (J u) (W t (X u.1) (P u.1) (ν u.1)) 2‖ ≤ A * ‖L u.1 ^ ε‖
    have hpred : ∀ᶠ u in F, pred u := by
      filter_upwards [hA] with ⟨j, d⟩ hd
      have heq : SpWeightSpec.subproduct Finset.univ (X j) (P j) (ν j)
          t.sStar t.b₁ t.B₁ (some (t.b₂, t.B)) = W t (X j) (P j) (ν j) := by
        funext n
        norm_num [SpWeightSpec.subproduct, Fin.prod_univ_three, SpWeightSpec.weightFactor,
          W, SpecdefSpec.terminalWeight, SpecdefSpec.intermediateWeight]
        ring
      simpa only [Function.comp_apply, pred, heq] using hd
    exact (Filter.mem_prod_top (s := {u | pred u})).mp hpred
  filter_upwards [hMf, scale_bounds ht] with j hm hs
  intro d hd hdL
  have hz : 0 < 3 * Y j / (d : ℝ) := div_pos (by linarith [hs.2.1]) (by exact_mod_cast hd)
  have hL₀ : 0 < L j := by linarith [hs.1]
  have hM' := hm d
  change ‖SpWeightSpec.weightMoment ⟨0, 3 * Y j / D j d⟩
    (W t (X j) (P j) (ν j)) 2‖ ≤ _ at hM'
  have hD : D j d = d := ite_eq_left ⟨hd, hdL⟩
  rw [hD, weightMoment_eq, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hz.le),
    Real.norm_of_nonneg (Real.rpow_nonneg hL₀.le _)] at hM'
  have hbound := (div_le_iff₀ hz).mp hM'
  calc
    _ ≤ A * L j ^ ε * (3 * Y j / (d : ℝ)) := hbound
    _ ≤ A' * (L j ^ ε * (3 * Y j / (d : ℝ))) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg
        (Real.rpow_nonneg hL₀.le ε) hz.le)
    _ = _ := by ring

private theorem coprime_weight_majorant {t : TerminalParameters} {X P : ℝ} {ν : ℕ → ℝ}
    (hν : IsProbabilityWeight (SpecdefSpec.dyadicPrimeBand P) ν) (Q n : ℕ) :
    0 ≤ coprimeW t X P ν Q n ∧ coprimeW t X P ν Q n ≤ W t X P ν n := by
  have hb (i : Fin 2) : 0 ≤ bandMark t X i n := by
    unfold bandMark bandWeight harmonicMass
    positivity
  obtain ⟨h₁, h₂⟩ := drawWeight_bounds (t := t) hν Q n
  refine ⟨mul_nonneg (mul_nonneg h₁ (hb 1)) (hb 0), ?_⟩
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (hb 1)) (hb 0)
  simpa [coprimeW, W, SpecdefSpec.terminalWeight, SpecdefSpec.intermediateWeight,
    bandMark, band, W₀, SpecdefSpec.logPrimeBandWeight] using h

theorem discreteShift_conditional : discreteShiftStatement := by
  intro t X Y h P ν r a ht hr ε hε
  obtain ⟨A, hA, hm⟩ := uniform_second_moment ht hε
  obtain ⟨_, _, _, _, _, _, hν, _⟩ := ht.2.2
  refine ⟨8 + 2 * A, by positivity, ?_⟩
  filter_upwards [scale_bounds ht, hr, hm, hν] with j hs hr hm hν
  intro Q _ _ d hd χ τ
  dsimp only
  let L := SpScaleSpec.L (X j)
  let l := pieceLength t (X j) (h j)
  let w := l * L ^ (-G₀ t.C / 3)
  let q := L ^ (-G₀ t.C / 6)
  let dd : ℝ := d
  let WW := W t (X j) (P j) (ν j)
  let f := fun n => r j n * characterTwist χ τ n * (coprimeW t (X j) (P j) (ν j) Q n : ℂ)
  obtain ⟨hL, hY, hLw, hwl, hlY⟩ := hs
  obtain ⟨hd, hdL⟩ := mem_smallDivisors hd
  have hd₀ : 0 < dd := by dsimp [dd]; exact_mod_cast hd.1
  have hL₀ : 0 < L := by linarith
  have hL₁ : 1 ≤ L := by linarith
  have hw₀ : 0 < w := hL₀.trans_le hLw
  have hl : 0 < l := hw₀.trans_le hwl
  have hq : 0 < q := Real.rpow_pos_of_pos hL₀ _
  have hw : w = l * q ^ 2 := by
    dsimp only [w, q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL₀.le]
    congr 2
    push_cast
    ring
  have hf (n : ℕ) (hn : 0 < n) : ‖f n‖ ≤ WW n := by
    obtain ⟨h₁, h₂⟩ := coprime_weight_majorant (t := t) (X := X j) hν.2.2 Q n
    have hχ : ‖characterTwist χ τ n‖ ≤ 1 := by
      rw [characterTwist, norm_mul]
      change ‖characterSequence χ n‖ * ‖phase τ n‖ ≤ _
      rw [phase_norm, mul_one]
      exact χ.norm_le_one _
    dsimp [f]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h₁]
    have hprod : ‖r j n‖ * ‖characterTwist χ τ n‖ ≤ 1 :=
      (mul_le_of_le_one_right (norm_nonneg _) hχ).trans (hr.1 n hn)
    exact (mul_le_of_le_one_left h₁ hprod).trans h₂
  intro m x hx u hu
  have hshift (i : Fin m) :
      ‖pieceSum t (X j) (P j) (ν j) (r j) χ d τ (x i + u) l -
        pieceSum t (X j) (P j) (ν j) (r j) χ d τ (x i) l‖ ≤
      (∑ n ∈ PiecesSpec.samples ((x i + 0) / dd) ((x i + 0 + u) / dd), WW n) +
      ∑ n ∈ PiecesSpec.samples ((x i + l) / dd) ((x i + l + u) / dd), WW n := by
    have hx₀ : 0 ≤ x i / dd := div_nonneg (hY.le.trans (hx.1 i).1) hd₀.le
    have hxy : x i / dd ≤ (x i + l) / dd :=
      div_le_div_of_nonneg_right (by linarith) hd₀.le
    have hu₀ : 0 ≤ u / dd := div_nonneg hu.1 hd₀.le
    have h := discrete_change hf hx₀ hxy hu₀
    change ‖(∑ n ∈ PiecesSpec.samples ((x i + u) / dd) ((x i + u + l) / dd), f n) -
      ∑ n ∈ PiecesSpec.samples (x i / dd) ((x i + l) / dd), f n‖ ≤ _
    simp only [add_zero, add_div] at h ⊢
    convert h using 2
    ring_nf
  have hstrip (e : ℝ) (he₀ : 0 ≤ e) (he₁ : e ≤ l) :
      (∑ i, ∑ n ∈ PiecesSpec.samples ((x i + e) / dd) ((x i + e + u) / dd), WW n) ≤
        (4 + A) * (Y j / dd) * q * L ^ ε := by
    have hm' := hm d hd.1 hdL
    have hcard := pieces_card hx hl hY hlY
    have hcoef : 1 ≤ L ^ ε := Real.one_le_rpow hL₁ hε.le
    calc
      _ ≤ (m : ℝ) * (2 * (w / dd)) / q + q *
          ∑ n ∈ initialSegment ⌊3 * Y j / dd⌋₊, WW n ^ 2 :=
        scaled_strips_bound hx hY hl hlY hd₀ (hdL.trans hLw) hwl hu he₀ he₁ hq WW
      _ ≤ (m : ℝ) * (2 * (w / dd)) / q + q * (A * (Y j / dd) * L ^ ε) := by
        gcongr
      _ = ((m : ℝ) * l) * (2 * q / dd) + q * (A * (Y j / dd) * L ^ ε) := by
        rw [hw]
        field_simp [hq.ne']
      _ ≤ (2 * Y j) * (2 * q / dd) + q * (A * (Y j / dd) * L ^ ε) := by gcongr
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hcoef (show 0 ≤ 4 * (Y j / dd) * q by positivity)
        linear_combination (norm := ring_nf) hh
        exact le_rfl
  calc
    _ ≤ ∑ i, ((∑ n ∈ PiecesSpec.samples ((x i + 0) / dd) ((x i + 0 + u) / dd), WW n) +
        ∑ n ∈ PiecesSpec.samples ((x i + l) / dd) ((x i + l + u) / dd), WW n) :=
      Finset.sum_le_sum fun i _ => hshift i
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      have hh := add_le_add (hstrip 0 le_rfl hl.le) (hstrip l hl.le le_rfl)
      refine hh.trans_eq ?_
      change _ = (8 + 2 * A) * (Y j / dd) * L ^ (-G₀ t.C / 6 + ε)
      rw [Real.rpow_add hL₀]
      change _ = (8 + 2 * A) * (Y j / dd) * (q * L ^ ε)
      ring

private theorem shortKernel_change {z l u : ℝ} (hz : 0 < z) (hu : 0 ≤ u) (hul : u ≤ l)
    (v : ℝ) :
    ‖GshortSpec.shortKernel (z + u) l v - GshortSpec.shortKernel z l v‖ ≤ 2 * u := by
  simp only [kernel_eq]
  let f := phase v
  have h₁ : IntervalIntegrable f volume z (z + u) := phase_integrable _ hz (by linarith)
  have h₂ : IntervalIntegrable f volume (z + u) (z + l) :=
    phase_integrable _ (by linarith) (by linarith)
  have h₃ : IntervalIntegrable f volume (z + l) (z + u + l) :=
    phase_integrable _ (by linarith) (by linarith)
  have he : (∫ z' in (z + u)..(z + u + l), f z') - (∫ z' in z..(z + l), f z') =
      (∫ z' in (z + l)..(z + u + l), f z') - (∫ z' in z..(z + u), f z') := by
    rw [← intervalIntegral.integral_add_adjacent_intervals h₂ h₃,
      ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
    abel
  change ‖(∫ z' in (z + u)..(z + u + l), f z') - (∫ z' in z..(z + l), f z')‖ ≤ _
  rw [he]
  have hnorm (a b : ℝ) : ‖∫ z' in a..b, f z'‖ ≤ |b - a| := by
    simpa only [one_mul] using intervalIntegral.norm_integral_le_of_norm_le_const
      (f := f) (a := a) (b := b) (C := 1) (fun _ _ => (phase_norm _ _).le)
  refine (norm_sub_le _ _).trans ((add_le_add (hnorm _ _) (hnorm _ _)).trans_eq ?_)
  rw [abs_of_nonneg (by linarith : 0 ≤ z + u + l - (z + l)),
    abs_of_nonneg (by linarith : 0 ≤ z + u - z)]
  ring

private theorem retainedOperator_sub (t : TerminalParameters) (X Y P : ℝ) (ν : ℕ → ℝ)
    (r a : ArithmeticSequence) {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (d : ℕ) {H G : ℝ → ℂ} (hH : Continuous H) (hG : Continuous G) :
    retainedOperator t X Y P ν r a χ d H - retainedOperator t X Y P ν r a χ d G =
      retainedOperator t X Y P ν r a χ d (fun v => H v - G v) := by
  unfold retainedOperator
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k₁ _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k₂ _
  have h := block_weight_control t X Y P ν r a χ d k₁ k₂
  have hsub : exceptionalFrequencies t X Y a χ ⊆ Icc (-(Y ^ (t.C₁ + 3))) (Y ^ (t.C₁ + 3)) :=
    fun _ hv => abs_le.mp hv.1
  have hh : IntegrableOn (fun v => _ * H v) (exceptionalFrequencies t X Y a χ) :=
    (h.mul hH).integrableOn_Icc.mono_set hsub
  have hg : IntegrableOn (fun v => _ * G v) (exceptionalFrequencies t X Y a χ) :=
    (h.mul hG).integrableOn_Icc.mono_set hsub
  rw [← integral_sub hh hg]
  simp only [mul_sub]

private theorem retained_change (t : TerminalParameters) (X Y P : ℝ) (ν : ℕ → ℝ)
    (r a : ArithmeticSequence) {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (d : ℕ) (hd : 0 < d) (τ : ℝ) {x l u A B : ℝ} (hx : 0 < x)
    (hu : 0 ≤ u) (hul : u ≤ l) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hJ : MassSpec.jointMass t X Y a Q ≤ B * (mass t X 0 * mass t X 1))
    (hC : ∀ k₁ ∈ dyadicBlocks t X 0, ∀ k₂ ∈ dyadicBlocks t X 1, ∀ v ∈
      exceptionalFrequencies t X Y a χ,
        ‖cofactorPolynomial t P ν (cofactorScale Y ((2 : ℝ) ^ k₁) ((2 : ℝ) ^ k₂))
          d r χ v‖ ≤ A) :
    ‖retainedIntegral t X Y P ν r a χ d τ (x + u) l -
      retainedIntegral t X Y P ν r a χ d τ x l‖ ≤
      (2 * Real.pi)⁻¹ * (A * (2 * (u / (d : ℝ))) * B) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hl : 0 ≤ l := hu.trans hul
  let H := fun v => GshortSpec.shortKernel ((x + u) / (d : ℝ)) (l / (d : ℝ)) (v + τ)
  let G := fun v => GshortSpec.shortKernel (x / (d : ℝ)) (l / (d : ℝ)) (v + τ)
  have hH : Continuous H :=
    (continuous_kernel (div_pos (by linarith) hd') (div_nonneg hl hd'.le)).comp
      (continuous_id.add continuous_const)
  have hG : Continuous G :=
    (continuous_kernel (div_pos hx hd') (div_nonneg hl hd'.le)).comp
      (continuous_id.add continuous_const)
  change ‖retainedOperator t X Y P ν r a χ d H - retainedOperator t X Y P ν r a χ d G‖ ≤ _
  rw [retainedOperator_sub t X Y P ν r a χ d hH hG]
  have hnorm (v : ℝ) : ‖H v - G v‖ ≤ 2 * (u / (d : ℝ)) := by
    dsimp [H, G]
    rw [add_div]
    exact shortKernel_change (div_pos hx hd') (div_nonneg hu hd'.le)
      (div_le_div_of_nonneg_right hul hd'.le) _
  have h₁ := retained_norm_majorant t X Y P ν r a χ d (fun v => H v - G v)
    hA (show 0 ≤ 2 * (u / (d : ℝ)) by positivity) (fun v _ => hnorm v) hC
  have hM (i : Fin 2) : 0 ≤ mass t X i := by unfold mass harmonicMass; positivity
  refine cancel_mass (mul_nonneg (hM 0) (hM 1)) hA (by positivity) h₁ B hB ?_
  refine (Finset.single_le_sum (s := (Finset.univ : Finset (DirichletCharacter ℂ Q))) ?_
    (Finset.mem_univ χ)).trans hJ
  intro ψ _
  positivity

private theorem average_additive_bound {m : ℕ} {w D : ℝ} (hw : 0 < w)
    (F : Fin m → ℝ → ℝ) (S : ℝ) (hf : ∀ i, IntegrableOn (F i) (Icc 0 w))
    (h : ∀ u ∈ Icc 0 w, S ≤ (∑ i, F i u) + D) :
    S ≤ (∑ i, ∫ u in Icc 0 w, F i u) / w + D := by
  have hi (c : ℝ) : IntegrableOn (fun _ : ℝ => c) (Icc 0 w) :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hs : IntegrableOn (fun u => ∑ i, F i u) (Icc 0 w) :=
    integrable_finsetSum _ (fun i _ => hf i)
  have hc (c : ℝ) : (∫ _u in Icc 0 w, c) = w * c := by
    simp only [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hw.le, smul_eq_mul]
  have hi' := integral_mono_ae (hi S) (hs.add (hi D))
    (ae_restrict_of_forall_mem measurableSet_Icc h)
  change (∫ _u in Icc 0 w, S) ≤ ∫ u in Icc 0 w, (∑ i, F i u) + D at hi'
  rw [integral_add hs (hi D), integral_finsetSum _ (fun i _ => hf i), hc, hc] at hi'
  rw [← sub_le_iff_le_add, le_div_iff₀ hw]
  nlinarith

private theorem exponent_budget {t : TerminalParameters} (h : IsAdmissible t) :
    -G₀ t.C / 6 + 1 ≤ -(2 + 2 * t.C) ∧ -G₀ t.C / 3 ≤ -(2 + 2 * t.C) := by
  have hC := h.2.1
  unfold G₀
  constructor <;> linarith

theorem totalError_conditional (cofactor : CofactorSpec.cofactorBoundStatement)
    (perron : retainedFormulaStatement) : totalErrorStatement := by
  classical
  intro t X Y h P ν r a κ ht hr hk
  obtain ⟨A, hA, hC⟩ := cofactor t X Y h P ν r a κ ht hr hk.1 hk.2
  obtain ⟨B, hB, hJ⟩ := joint_bound ht hr
  obtain ⟨D, hD, hdisc⟩ := discreteShift_conditional t X Y h P ν r a ht hr 1 zero_lt_one
  obtain ⟨M, hM, havg⟩ := averagedError_conditional perron t X Y h P ν r a κ ht hr hk
  obtain ⟨_, _, hE⟩ := perron t X Y h P ν r a κ ht hr hk.1 hk.2
  let N := (2 * Real.pi)⁻¹ * (4 * A * B)
  refine ⟨M + (D + N), by dsimp [N]; positivity, ?_⟩
  filter_upwards [hC, hJ, hdisc, havg, hE, scale_bounds ht] with j hC hJ hdisc havg hE hs
  intro Q _ Ω hΩ
  dsimp only
  let L := SpScaleSpec.L (X j)
  let l := pieceLength t (X j) (h j)
  -- This per-triple saving absorbs the full divisor, character and frequency counts.
  let β := -(2 + 2 * t.C)
  let w := l * L ^ (-G₀ t.C / 3)
  let Ds := smallDivisors L Q
  obtain ⟨hL, hY, hLw, hwl, hlY⟩ := hs
  have hL₀ : 0 < L := by linarith
  have hL₁ : 1 ≤ L := by linarith
  have hw : 0 < w := hL₀.trans_le hLw
  have hl : 0 < l := hw.trans_le hwl
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hb := exponent_budget ht.1
  have hB₁ : L ^ (-G₀ t.C / 6 + 1) ≤ L ^ β := Real.rpow_le_rpow_of_exponent_le hL₁ hb.1
  have hB₂ : L ^ (-G₀ t.C / 3) ≤ L ^ β := Real.rpow_le_rpow_of_exponent_le hL₁ hb.2
  have hκ : L ^ (-κ) ≤ 1 := by
    rw [← Real.rpow_zero L]
    exact Real.rpow_le_rpow_of_exponent_le hL₁ (by linarith [hk.1])
  intro m x hx
  have hcard := pieces_card hx hl hY hlY
  let e := fun d (χ : DirichletCharacter ℂ Q) τ z =>
    pieceSum t (X j) (P j) (ν j) (r j) χ d τ z l -
      retainedIntegral t (X j) (Y j) (P j) (ν j) (r j) (a j) χ d τ z l
  have htriple (d : ℕ) (hd : d ∈ Ds) (χ : DirichletCharacter ℂ Q) (τ : ℝ) (hτ : τ ∈ Ω) :
      (∑ i, ‖e d χ τ (x i)‖) ≤ (M + (D + N)) * Y j * L ^ β := by
    obtain ⟨hdP, hdL⟩ := mem_smallDivisors hd
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hdP.1
    have hd₀ : 0 < (d : ℝ) := by linarith
    obtain ⟨E, hInt, hForm, _⟩ := hE Q hΩ.1 χ d hdP hdL τ (hΩ.2.2 _ hτ)
    have hcongr (i : Fin m) (u : ℝ) (hu : u ∈ Icc 0 w) :
        e d χ τ (x i + u) = E (x i + u) := by
      have hh : x i + u ∈ Icc (Y j) (5 * Y j / 2) :=
        ⟨by linarith [hu.1, (hx.1 i).1], by linarith [hu.2, (hx.1 i).2]⟩
      dsimp [e]
      rw [hForm _ hh, add_sub_cancel_left]
    have hfi (i : Fin m) : IntegrableOn (fun u => ‖e d χ τ (x i + u)‖) (Icc 0 w) :=
      ((integrated_norm_bound hw _ (shift_integrable_square (hx.1 i) hwl hlY hInt)).1).congr_fun
        (fun u hu => congrArg norm (hcongr i u hu).symm) measurableSet_Icc
    have hv (u : ℝ) (hu : u ∈ Icc 0 w) :
        (∑ i, ‖e d χ τ (x i)‖) ≤ (∑ i, ‖e d χ τ (x i + u)‖) + (D + N) * Y j * L ^ β := by
      let f := fun z => pieceSum t (X j) (P j) (ν j) (r j) χ d τ z l
      let g := fun z => retainedIntegral t (X j) (Y j) (P j) (ν j) (r j) (a j) χ d τ z l
      have hdisc' := hdisc Q hΩ.1 d hd χ τ m x hx u hu
      have hf : (∑ i, ‖f (x i + u) - f (x i)‖) ≤ D * Y j * L ^ β := by
        refine hdisc'.trans ?_
        gcongr
        exact div_le_self hY.le hd'
      have hg' (i : Fin m) : ‖g (x i + u) - g (x i)‖ ≤
          (2 * Real.pi)⁻¹ * (A * (2 * (w / (d : ℝ))) * B) := by
        refine (retained_change t _ _ _ _ _ _ χ d hdP.1 τ (hY.trans_le (hx.1 i).1)
          hu.1 (hu.2.trans hwl) hA.le hB.le (hJ Q hΩ.1) ?_).trans ?_
        · intro k₁ hk₁ k₂ hk₂ v hv
          exact (hC Q hΩ.1 χ d hdP hdL k₁ hk₁ k₂ hk₂ v hv.1).trans
            (mul_le_of_le_one_right hA.le hκ)
        · gcongr
          exact hu.2
      have hg : (∑ i, ‖g (x i + u) - g (x i)‖) ≤ N * Y j * L ^ β := by
        calc
          _ ≤ (m : ℝ) * ((2 * Real.pi)⁻¹ * (A * (2 * (w / (d : ℝ))) * B)) := by
            simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (fun i _ => hg' i)
          _ ≤ (m : ℝ) * ((2 * Real.pi)⁻¹ * (A * (2 * w) * B)) := by
            gcongr
            exact div_le_self hw.le hd'
          _ = (2 * Real.pi)⁻¹ * (2 * A * B) * ((m : ℝ) * l) * L ^ (-G₀ t.C / 3) := by
            dsimp [w]; ring
          _ ≤ _ := by
            dsimp [N]
            calc
              _ ≤ (2 * Real.pi)⁻¹ * (2 * A * B) * (2 * Y j) * L ^ β := by gcongr
              _ = _ := by ring
      calc
        _ ≤ ∑ i, (‖e d χ τ (x i + u)‖ + ‖f (x i + u) - f (x i)‖ + ‖g (x i + u) - g (x i)‖) := by
          apply Finset.sum_le_sum
          intro i _
          have heq : e d χ τ (x i) =
              (e d χ τ (x i + u) - (f (x i + u) - f (x i))) + (g (x i + u) - g (x i)) := by
            dsimp [e, f, g]; abel
          conv_lhs => rw [heq]
          exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
        _ ≤ _ := by
          simp only [Finset.sum_add_distrib]
          linarith [hf, hg]
    have ha := average_additive_bound hw _ _ hfi hv
    have hb' := havg Q hΩ.1 d hd χ τ (hΩ.2.2 _ hτ) m x hx
    change (∑ i, ∫ u in Icc 0 w, ‖e d χ τ (x i + u)‖) / w ≤ _ at hb'
    have hb'' := hb'.trans (mul_le_mul_of_nonneg_left hB₂ (mul_nonneg hM.le hY.le))
    linarith [ha, hb'']
  change (∑ i, ∑ d ∈ Ds, ∑ χ : DirichletCharacter ℂ Q, ∑ τ ∈ Ω, ‖e d χ τ (x i)‖) ≤ _
  rw [Finset.sum_comm]
  have hdcard : (Ds.card : ℝ) ≤ L := by
    refine (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans ?_
    simp only [initialSegment, Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.floor_le hL₀.le
  have hχcard : (Fintype.card (DirichletCharacter ℂ Q) : ℝ) ≤ L ^ t.C := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    exact (Nat.cast_le.mpr (Nat.totient_le Q)).trans hΩ.1.2
  calc
    _ ≤ ∑ d ∈ Ds, ∑ χ : DirichletCharacter ℂ Q, ∑ τ ∈ Ω,
        (M + (D + N)) * Y j * L ^ β := by
      apply Finset.sum_le_sum
      intro d hd
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro χ _
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun τ hτ => htriple d hd χ τ hτ
    _ = (Ds.card : ℝ) * (Fintype.card (DirichletCharacter ℂ Q) : ℝ) * Ω.card *
        ((M + (D + N)) * Y j * L ^ β) := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      ring
    _ ≤ L * L ^ t.C * L ^ t.C * ((M + (D + N)) * Y j * L ^ β) := by
      gcongr
      exact hΩ.2.1
    _ = _ := by
      have hpow : L * L ^ t.C * L ^ t.C * L ^ β = L ^ (-1 : ℝ) := by
        conv_lhs => lhs; lhs; lhs; rw [← Real.rpow_one L]
        rw [← Real.rpow_add hL₀, ← Real.rpow_add hL₀, ← Real.rpow_add hL₀]
        congr 1
        dsimp [β]
        ring
      change _ = (M + (D + N)) * Y j * L ^ (-1 : ℝ)
      rw [← hpow]
      ring


end
end LocalUniformity.DisjointError

theorem _root_.«LocalUniformity».«DisjointError».«averagedError» : _root_.«LocalUniformity».«DisjointErrorSpec».«averagedErrorStatement» :=
  @_root_.«LocalUniformity».«DisjointError».«averagedError_conditional» (@_root_.«LocalUniformity».«PerronError».«retained_formula»)
theorem _root_.«LocalUniformity».«DisjointError».«discreteShift» : _root_.«LocalUniformity».«DisjointErrorSpec».«discreteShiftStatement» :=
  @_root_.«LocalUniformity».«DisjointError».«discreteShift_conditional»
theorem _root_.«LocalUniformity».«DisjointError».«kernelRecombination» : _root_.«LocalUniformity».«DisjointErrorSpec».«kernelRecombinationStatement» :=
  @_root_.«LocalUniformity».«DisjointError».«kernelRecombination_conditional»
theorem _root_.«LocalUniformity».«DisjointError».«retainedBound» : _root_.«LocalUniformity».«DisjointErrorSpec».«retainedBoundStatement» :=
  @_root_.«LocalUniformity».«DisjointError».«retainedBound_conditional» (@_root_.«LocalUniformity».«PerronError».«cofactor_bound»)
theorem _root_.«LocalUniformity».«DisjointError».«totalError» : _root_.«LocalUniformity».«DisjointErrorSpec».«totalErrorStatement» :=
  @_root_.«LocalUniformity».«DisjointError».«totalError_conditional» (@_root_.«LocalUniformity».«PerronError».«cofactor_bound») (@_root_.«LocalUniformity».«PerronError».«retained_formula»)
