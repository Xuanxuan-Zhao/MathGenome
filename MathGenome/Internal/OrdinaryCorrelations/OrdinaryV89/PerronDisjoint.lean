import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.PerronDisjoint
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.DisjointError
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PerronError
open Filter MeasureTheory Set LocalUniformity
open scoped BigOperators

namespace OrdinaryV89.PerronDisjoint

open TerminalDataSpec hiding IsAdmissible IsTerminalData exceptionalFrequencies ν₀
open TransferDataSpec (IsTerminalData exceptionalFrequencies)
open OrdinaryV89.PerronErrorSpec
open LocalUniformity.DisjointErrorSpec (smallDivisors DisjointPieces LongHypotheses)
open LocalUniformity.DisjointError (discreteShift_conditional)
open PerronDisjointSpec

open private mem_smallDivisors scale_bounds pieces_card shift_square_sum
  shift_integrable_square integrated_norm_bound exponent_budget
  block_weight_control continuous_kernel
  shortKernel_change cancel_mass average_additive_bound from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.DisjointError
open private continuous_primePolynomial from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.Mass
open private exceptional_measurable character_mass from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PerronError

noncomputable section

private def averagedErrorStatement : Prop :=
  ∀ (t : TerminalParameters) (X Y h P : ℕ → ℝ) (ν : ℕ → ℕ → ℝ)
      (r a : ℕ → ArithmeticSequence) (κ : ℝ),
    IsTerminalData atTop t X Y h P ν →
    (∀ᶠ j in atTop, IsRemainder t (X j) (r j) (a j)) →
    LongHypotheses t X r κ →
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop,
      ∀ (Q : ℕ) [NeZero Q], IsModulus t (X j) Q →
      ∀ d ∈ smallDivisors (SpScaleSpec.L (X j)) Q,
      ∀ (χ : DirichletCharacter ℂ Q) (τ : ℝ), |τ| ≤ Y j ^ t.C₁ →
      let l := pieceLength t (X j) (h j)
      let w := l * SpScaleSpec.L (X j) ^ (-G₀ t.C / 3)
      let E := fun x => pieceSum t (X j) (P j) (ν j) (r j) χ d τ x l -
        retainedIntegral t (X j) (Y j) (P j) (ν j) (r j) (a j) χ d τ x l
      ∀ (m : ℕ) (x : Fin m → ℝ), DisjointPieces (Y j) l x →
        (∑ i, ∫ u in Icc 0 w, ‖E (x i + u)‖) / w ≤
          K * Y j * SpScaleSpec.L (X j) ^ (-G₀ t.C / 3)

private theorem averagedError (perron : retainedFormulaStatement) :
    averagedErrorStatement := by
  intro t X Y h P ν r a κ ht hr hk
  obtain ⟨A, hA, hP⟩ := perron t X Y h P ν r a κ ht hr hk.1 hk.2
  refine ⟨2 + A, by linarith, ?_⟩
  have htComp := TransferData.terminalData_to_companion atTop t X Y h P ν ht
  filter_upwards [hP, scale_bounds htComp] with j hj hs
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

private def adoptedOperator (t : TerminalParameters) (X Y P : ℝ) (ν : ℕ → ℝ)
    (r a : ArithmeticSequence) {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (d : ℕ) (H : ℝ → ℂ) : ℂ :=
  ((2 * (Real.pi : ℂ)) * ((mass t X 0 : ℂ) * (mass t X 1 : ℂ)))⁻¹ *
    ∑ k₁ ∈ dyadicBlocks t X 0, ∑ k₂ ∈ dyadicBlocks t X 1,
      ∫ v in exceptionalFrequencies t X Y a χ,
        primePolynomial t X 0 ((2 : ℝ) ^ k₁) a χ v *
        primePolynomial t X 1 ((2 : ℝ) ^ k₂) a χ v *
        cofactorPolynomial t P ν (cofactorScale Y ((2 : ℝ) ^ k₁) ((2 : ℝ) ^ k₂))
          d r χ v * H v

private theorem adoptedOperator_sub (t : TerminalParameters) (X Y P : ℝ) (ν : ℕ → ℝ)
    (r a : ArithmeticSequence) {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (d : ℕ) {H G : ℝ → ℂ} (hH : Continuous H) (hG : Continuous G) :
    adoptedOperator t X Y P ν r a χ d H - adoptedOperator t X Y P ν r a χ d G =
      adoptedOperator t X Y P ν r a χ d (fun v => H v - G v) := by
  unfold adoptedOperator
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

/-- Bound the retained operator by the block mass on its own exceptional set. -/
private theorem adoptedOperator_norm (t : TerminalParameters) (X Y P : ℝ) (ν : ℕ → ℝ)
    (r a : ArithmeticSequence) {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (d : ℕ) (H : ℝ → ℂ) {A B : ℝ} (hA : 0 ≤ A)
    (hH : ∀ v ∈ exceptionalFrequencies t X Y a χ, ‖H v‖ ≤ B)
    (hC : ∀ k₁ ∈ dyadicBlocks t X 0, ∀ k₂ ∈ dyadicBlocks t X 1,
      ∀ v ∈ exceptionalFrequencies t X Y a χ,
        ‖cofactorPolynomial t P ν (cofactorScale Y ((2 : ℝ) ^ k₁) ((2 : ℝ) ^ k₂))
          d r χ v‖ ≤ A) :
    ‖adoptedOperator t X Y P ν r a χ d H‖ ≤
      (2 * Real.pi * (mass t X 0 * mass t X 1))⁻¹ *
        (A * B * ∑ k₁ ∈ dyadicBlocks t X 0, ∑ k₂ ∈ dyadicBlocks t X 1,
          ∫ v in exceptionalFrequencies t X Y a χ,
            ‖primePolynomial t X 0 ((2 : ℝ) ^ k₁) a χ v *
              primePolynomial t X 1 ((2 : ℝ) ^ k₂) a χ v‖) := by
  have hm (i : Fin 2) : 0 ≤ mass t X i := by unfold mass harmonicMass; positivity
  have hnorm : ‖(2 * (Real.pi : ℂ)) * ((mass t X 0 : ℂ) * (mass t X 1 : ℂ))‖ =
      2 * Real.pi * (mass t X 0 * mass t X 1) := by
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg Real.pi_pos.le, abs_of_nonneg (hm _)]
  unfold adoptedOperator
  rw [norm_mul, norm_inv, hnorm]
  apply mul_le_mul_of_nonneg_left _
    (inv_nonneg.mpr (mul_nonneg (by positivity) (mul_nonneg (hm 0) (hm 1))))
  simp only [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₁ hk₁ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₂ hk₂ => ?_))
  let f := fun v => primePolynomial t X 0 ((2 : ℝ) ^ k₁) a χ v *
    primePolynomial t X 1 ((2 : ℝ) ^ k₂) a χ v
  have hf : IntegrableOn (fun v => A * B * ‖f v‖) (exceptionalFrequencies t X Y a χ) :=
    (continuous_const.mul ((continuous_primePolynomial ..).mul
      (continuous_primePolynomial ..)).norm).integrableOn_Icc.mono_set
        (fun _ hv => abs_le.mp hv.1)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le hf
    (ae_restrict_of_forall_mem (exceptional_measurable t X Y a χ) fun v hv => ?_)
  rw [norm_mul, norm_mul]
  calc
    _ ≤ ‖f v‖ * A * B := by
      gcongr
      · exact hC k₁ hk₁ k₂ hk₂ v hv
      · exact hH v hv
    _ = _ := by ring

private theorem retained_change (t : TerminalParameters) (X Y P : ℝ) (ν : ℕ → ℝ)
    (r a : ArithmeticSequence) {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (d : ℕ) (hd : 0 < d) (τ : ℝ) {x l u A B : ℝ} (hx : 0 < x)
    (hu : 0 ≤ u) (hul : u ≤ l) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hJ : (∑ k₁ ∈ dyadicBlocks t X 0, ∑ k₂ ∈ dyadicBlocks t X 1,
      ∫ v in exceptionalFrequencies t X Y a χ,
        ‖primePolynomial t X 0 ((2 : ℝ) ^ k₁) a χ v *
          primePolynomial t X 1 ((2 : ℝ) ^ k₂) a χ v‖) ≤ B * (mass t X 0 * mass t X 1))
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
  change ‖adoptedOperator t X Y P ν r a χ d H - adoptedOperator t X Y P ν r a χ d G‖ ≤ _
  rw [adoptedOperator_sub t X Y P ν r a χ d hH hG]
  have hnorm (v : ℝ) : ‖H v - G v‖ ≤ 2 * (u / (d : ℝ)) := by
    dsimp [H, G]
    rw [add_div]
    exact shortKernel_change (div_pos hx hd') (div_nonneg hu hd'.le)
      (div_le_div_of_nonneg_right hul hd'.le) _
  have h₁ := adoptedOperator_norm t X Y P ν r a χ d (fun v => H v - G v)
    hA (fun v _ => hnorm v) hC
  have hM (i : Fin 2) : 0 ≤ mass t X i := by unfold mass harmonicMass; positivity
  exact cancel_mass (mul_nonneg (hM 0) (hM 1)) hA (by positivity) h₁ B hB hJ

theorem totalError_conditional (perron : retainedFormulaStatement) : totalErrorStatement := by
  classical
  intro t X Y h P ν r a κ ht hr hk
  have htComp := TransferData.terminalData_to_companion atTop t X Y h P ν ht
  obtain ⟨A, hA, hC⟩ := Cofactor.cofactor_bound t X Y h P ν r a κ htComp hr hk.1 hk.2
  obtain ⟨E, hScale, hYrange⟩ := ht.2.1.2.1
  obtain ⟨B, X₀, hB, _, hJ⟩ := BandMass.bandMass t ht.1 E hScale
  obtain ⟨X₁, _, hLower⟩ := BandMass.bandMassLower t ht.1
  have hX := ht.2.1.1
  obtain ⟨D, hD, hdisc⟩ := discreteShift_conditional t X Y h P ν r a htComp hr 1 zero_lt_one
  obtain ⟨M, hM, havg⟩ := averagedError perron t X Y h P ν r a κ ht hr hk
  obtain ⟨_, _, hE⟩ := perron t X Y h P ν r a κ ht hr hk.1 hk.2
  let N := (2 * Real.pi)⁻¹ * (4 * A * B)
  refine ⟨M + (D + N), by dsimp [N]; positivity, ?_⟩
  filter_upwards [hC, hdisc, havg, hE, scale_bounds htComp, hYrange,
    hX.eventually_ge_atTop X₀, hX.eventually_ge_atTop X₁, hr] with
    j hC hdisc havg hE hs hYrange hX₀ hX₁ hrj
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
  have hb := exponent_budget htComp.1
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
    obtain ⟨_, _, hm₁, hm₂⟩ := hLower (X j) hX₁
    have hmass : (∑ k₁ ∈ dyadicBlocks t (X j) 0, ∑ k₂ ∈ dyadicBlocks t (X j) 1,
        ∫ v in exceptionalFrequencies t (X j) (Y j) (a j) χ,
          ‖primePolynomial t (X j) 0 ((2 : ℝ) ^ k₁) (a j) χ v *
            primePolynomial t (X j) 1 ((2 : ℝ) ^ k₂) (a j) χ v‖) ≤
        B * (mass t (X j) 0 * mass t (X j) 1) := by
      -- The existing character-mass lemma restricts coefficients to the dilation cutoff.
      have hmass' := character_mass t htComp.1 hL₁ χ (r j) (a j) hrj
        (fun a' ha' => (div_le_iff₀ (mul_pos hm₁ hm₂)).mp
          (hJ (X j) (Y j) hX₀ hYrange.1 hYrange.2 Q hΩ.1.2 a' ha').2) 0
      rw [Finset.sum_product] at hmass'
      simpa only [sub_zero, preimage_id'] using hmass'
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
          hu.1 (hu.2.trans hwl) hA.le hB.le hmass ?_).trans ?_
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
end OrdinaryV89.PerronDisjoint

theorem _root_.«OrdinaryV89».«PerronDisjoint».«totalError» : _root_.«OrdinaryV89».«PerronDisjointSpec».«totalErrorStatement» :=
  @_root_.«OrdinaryV89».«PerronDisjoint».«totalError_conditional» (@_root_.«OrdinaryV89».«PerronError».«retained_formula»)
