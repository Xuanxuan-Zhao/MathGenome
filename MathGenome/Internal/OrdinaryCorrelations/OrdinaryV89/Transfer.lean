import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.Transfer
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.TransferWindows
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PerronDisjoint
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ModulusSplit
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.RetainedMain
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.TransferCriterion

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.TransferWindows
open Filter MeasureTheory Set LocalUniformity
open scoped BigOperators Topology

namespace OrdinaryV89.Transfer

open TerminalDataSpec hiding IsAdmissible IsTerminalData
open TransferDataSpec (IsAdmissible IsTerminalData L spectralEnvelope)
open PiecesSpec DisjointErrorSpec
open OrdinaryV89.PerronErrorSpec (pieceSum retainedIntegral)

open private mem_samples from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Pieces
open private drawWeight_bounds from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Cofactor
open private pieces_card scale_bounds mem_smallDivisors exponent_budget continuous_kernel
  shortKernel_change integrated_norm_bound shift_integrable_square average_additive_bound
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.DisjointError
open private averagedError adoptedOperator adoptedOperator_sub from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PerronDisjoint
open private clipped_joint_mass retainedIntegral_majorant from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.RetainedMain
open private trimmedPiece multiplierBound deletionBound eventual_piece_scales
  pieceTestMass terminalLocationDiverges terminalDataOfComparable finiteDyadicCover
  eventually_height_rescale eventually_arithmetic_bound_small eventual_window_le
  combined_piece_disjoint total_piece_lower sum_by_dyadic_family
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.TransferCriterion

noncomputable section
open Classical

/-- The variation of the adopted retained integral is controlled by the
adopted joint mass, evaluated on the same exceptional set as the integral. -/
private theorem retainedShiftBound (t : TerminalParameters) (X Y P : ℝ) (ν : ℕ → ℝ)
    (r a : ArithmeticSequence) {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (d : ℕ) (hd : 0 < d) (τ : ℝ) {x l u A B : ℝ} (hx : 0 < x)
    (hu : 0 ≤ u) (hul : u ≤ l) (hA : 0 ≤ A)
    (hmass : BandMassSpec.jointMass t X Y a Q / (mass t X 0 * mass t X 1) ≤ B)
    (hC : ∀ k₁ ∈ dyadicBlocks t X 0, ∀ k₂ ∈ dyadicBlocks t X 1,
      ∀ v ∈ TransferDataSpec.exceptionalFrequencies t X Y a χ,
        ‖cofactorPolynomial t P ν (cofactorScale Y ((2 : ℝ) ^ k₁) ((2 : ℝ) ^ k₂))
          d r χ v‖ ≤ A) :
    ‖retainedIntegral t X Y P ν r a χ d τ (x + u) l -
      retainedIntegral t X Y P ν r a χ d τ x l‖ ≤
      (2 * Real.pi)⁻¹ * (A * (2 * (u / (d : ℝ)))) * B := by
  let H (z v : ℝ) := GshortSpec.shortKernel (z / (d : ℝ)) (l / (d : ℝ)) (v + τ)
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hcont (z : ℝ) (hz : 0 < z) : Continuous (H z) :=
    (continuous_kernel (div_pos hz hd') (div_nonneg (hu.trans hul) hd'.le)).comp
      (continuous_id.add continuous_const)
  change ‖adoptedOperator t X Y P ν r a χ d (H (x + u)) -
      adoptedOperator t X Y P ν r a χ d (H x)‖ ≤ _
  rw [adoptedOperator_sub t X Y P ν r a χ d (hcont _ (by linarith)) (hcont _ hx)]
  have hkernel (v : ℝ) : ‖H (x + u) v - H x v‖ ≤ 2 * (u / (d : ℝ)) := by
    dsimp [H]
    rw [add_div]
    exact shortKernel_change (div_pos hx hd') (div_nonneg hu hd'.le)
      (div_le_div_of_nonneg_right hul hd'.le) _
  refine (retainedIntegral_majorant t X Y P ν r a χ d _
    hA (fun v _ => hkernel v) hC).trans ?_
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hmass) (by positivity)
  have hM (i : Fin 2) : 0 ≤ mass t X i := by unfold mass harmonicMass; positivity
  apply div_le_div_of_nonneg_right _ (mul_nonneg (hM 0) (hM 1))
  let : Fintype (DirichletCharacter ℂ Q) := Fintype.ofFinite _
  let characterMass (ψ : DirichletCharacter ℂ Q) : ℝ :=
    ∑ k₁ ∈ dyadicBlocks t X 0, ∑ k₂ ∈ dyadicBlocks t X 1,
      ∫ v in TransferDataSpec.exceptionalFrequencies t X Y a ψ,
        ‖primePolynomial t X 0 ((2 : ℝ) ^ k₁) a ψ v *
          primePolynomial t X 1 ((2 : ℝ) ^ k₂) a ψ v‖
  change characterMass χ ≤ ∑ ψ, characterMass ψ
  exact Finset.single_le_sum (f := characterMass) (fun ψ _ => by
    dsimp [characterMass]
    positivity) (Finset.mem_univ χ)

/-- Upgrade the averaged Perron error on disjoint pieces to a pointwise sum,
using the adopted band mass for the variation of the retained terms. -/
private theorem adoptedDisjointError : PerronDisjointSpec.totalErrorStatement := by
  intro T X Y h P ν r a κ hdata hr hlong
  have hcomp := TransferData.terminalData_to_companion atTop T X Y h P ν hdata
  obtain ⟨E, hE, hloc⟩ := hdata.2.1.2.1
  obtain ⟨B, X₀, hB, _, hmass⟩ := clipped_joint_mass BandMass.bandMass hdata.1 hE
  obtain ⟨A, hA, hcofactor⟩ := CofactorBound.cofactor_bound T X Y h P ν r κ hdata
    (hr.mono fun j hj => ⟨a j, hj⟩) hlong.1 hlong.2
  obtain ⟨D, hD, hdiscrete⟩ :=
    LocalUniformity.DisjointError.discreteShift_conditional T X Y h P ν r a hcomp hr 1 zero_lt_one
  obtain ⟨M, hM, haveraged⟩ := averagedError PerronError.retained_formula T X Y h P ν r a κ
    hdata hr hlong
  obtain ⟨_, _, hformula⟩ := PerronError.retained_formula T X Y h P ν r a κ hdata hr hlong.1 hlong.2
  let N := (2 * Real.pi)⁻¹ * (4 * A) * B
  refine ⟨M + (D + N), by dsimp [N]; positivity, ?_⟩
  filter_upwards [hcofactor, hdiscrete, haveraged, hformula, scale_bounds hcomp, hloc, hr,
    hdata.2.1.1.eventually_ge_atTop X₀] with j hC hdS havg hf hs hYsize ha hX
  intro Q _ Ω hQ
  dsimp only
  intro m x hx
  let L := TransferDataSpec.L (X j)
  let l := pieceLength T (X j) (h j)
  let w := l * L ^ (-G₀ T.C / 3)
  let β := -(2 + 2 * T.C)
  let K := M + (D + N)
  let Ds := smallDivisors L Q
  rcases hs with ⟨hL, hY, hLw, hwl, hlY⟩
  have hL₁ : 1 ≤ L := by linarith
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  have hw : 0 < w := hL₀.trans_le hLw
  have hl : 0 < l := hw.trans_le hwl
  have hκ : L ^ (-κ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL₁ (neg_nonpos.mpr hlong.1.le)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hexp := exponent_budget hcomp.1
  have hshiftPow : L ^ (-G₀ T.C / 6 + 1) ≤ L ^ β :=
    Real.rpow_le_rpow_of_exponent_le hL₁ hexp.1
  have havgPow : L ^ (-G₀ T.C / 3) ≤ L ^ β :=
    Real.rpow_le_rpow_of_exponent_le hL₁ hexp.2
  have hmass' := hmass (X j) (Y j) hX hL₁ hYsize.1 hYsize.2 Q hQ.1.2 (r j) (a j) ha
  let S (d : ℕ) (χ : DirichletCharacter ℂ Q) (τ z : ℝ) :=
    pieceSum T (X j) (P j) (ν j) (r j) χ d τ z l
  let R (d : ℕ) (χ : DirichletCharacter ℂ Q) (τ z : ℝ) :=
    retainedIntegral T (X j) (Y j) (P j) (ν j) (r j) (a j) χ d τ z l
  have htriple (d : ℕ) (hd : d ∈ Ds) (χ : DirichletCharacter ℂ Q) (τ : ℝ) (hτ : τ ∈ Ω) :
      (∑ i, ‖S d χ τ (x i) - R d χ τ (x i)‖) ≤ K * Y j * L ^ β := by
    obtain ⟨hsupp, hdL⟩ := mem_smallDivisors hd
    have hd₁ : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hsupp.1
    let f (i : Fin m) (u : ℝ) := ‖S d χ τ (x i + u) - R d χ τ (x i + u)‖
    obtain ⟨F, hF, hFval, _⟩ := hf Q hQ.1 χ d hsupp hdL τ (hQ.2.2 τ hτ)
    have hint (i : Fin m) : IntegrableOn (f i) (Icc 0 w) := by
      have hInt := (integrated_norm_bound hw _ (shift_integrable_square (hx.1 i) hwl hlY hF)).1
      refine hInt.congr_fun (fun u hu => ?_) measurableSet_Icc
      have hmem : x i + u ∈ Icc (Y j) (5 * Y j / 2) :=
        ⟨by linarith [hu.1, (hx.1 i).1], by linarith [hu.2, (hx.1 i).2]⟩
      dsimp [f, S, R]
      rw [hFval _ hmem, add_sub_cancel_left]
    have hpoint u (hu : u ∈ Icc 0 w) :
        (∑ i, ‖S d χ τ (x i) - R d χ τ (x i)‖) ≤
          (∑ i, f i u) + (D + N) * Y j * L ^ β := by
      have hdisc : (∑ i, ‖S d χ τ (x i + u) - S d χ τ (x i)‖) ≤ D * Y j * L ^ β :=
        (hdS Q hQ.1 d hd χ τ m x hx u hu).trans
          (mul_le_mul (mul_le_mul_of_nonneg_left (div_le_self hY.le hd₁) hD.le)
            hshiftPow (Real.rpow_nonneg hL₀.le _) (by positivity))
      have hret : (∑ i, ‖R d χ τ (x i + u) - R d χ τ (x i)‖) ≤ N * Y j * L ^ β := by
        calc
          _ ≤ ∑ _i : Fin m, (2 * Real.pi)⁻¹ * (A * (2 * w)) * B := by
            apply Finset.sum_le_sum
            intro i _
            refine (retainedShiftBound T _ _ _ _ _ _ χ d hsupp.1 τ
              (hY.trans_le (hx.1 i).1) hu.1 (hu.2.trans hwl) hA.le hmass' ?_).trans ?_
            · intro k₁ hk₁ k₂ hk₂ v hv
              exact (hC Q hQ.1 χ d hsupp hdL k₁ hk₁ k₂ hk₂ v hv.1).trans
                (mul_le_of_le_one_right hA.le hκ)
            · gcongr
              exact (div_le_self hu.1 hd₁).trans hu.2
          _ = (N / 2) * ((m : ℝ) * l) * L ^ (-G₀ T.C / 3) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w, N]
            ring
          _ ≤ _ := by
            calc
              _ ≤ (N / 2) * (2 * Y j) * L ^ β :=
                mul_le_mul (mul_le_mul_of_nonneg_left (pieces_card hx hl hY hlY) (by positivity))
                  havgPow (Real.rpow_nonneg hL₀.le _) (by positivity)
              _ = _ := by ring
      calc
        _ ≤ ∑ i, (f i u + ‖S d χ τ (x i + u) - S d χ τ (x i)‖ +
            ‖R d χ τ (x i + u) - R d χ τ (x i)‖) := by
          apply Finset.sum_le_sum
          intro i _
          have heq : S d χ τ (x i) - R d χ τ (x i) =
              (S d χ τ (x i + u) - R d χ τ (x i + u) -
                (S d χ τ (x i + u) - S d χ τ (x i))) +
                (R d χ τ (x i + u) - R d χ τ (x i)) := by abel
          rw [heq]
          exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        _ ≤ _ := by
          simp only [Finset.sum_add_distrib]
          nlinarith only [hdisc, hret]
    have h := average_additive_bound hw f _ hint hpoint
    have hb := havg Q hQ.1 d hd χ τ (hQ.2.2 τ hτ) m x hx
    have hb' : (∑ i, ∫ u in Icc 0 w, f i u) / w ≤ M * Y j * L ^ β :=
      hb.trans (mul_le_mul_of_nonneg_left havgPow (mul_nonneg hM.le hY.le))
    dsimp only [K]
    nlinarith only [h, hb']
  have hDcount : (Ds.card : ℝ) ≤ L := by
    refine (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans ?_
    simp only [initialSegment, Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.floor_le hL₀.le
  have hχcount : (Fintype.card (DirichletCharacter ℂ Q) : ℝ) ≤ L ^ T.C := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    exact (Nat.cast_le.mpr (Nat.totient_le Q)).trans hQ.1.2
  have hK : 0 ≤ K * Y j * L ^ β := by dsimp [K]; positivity
  calc
    _ ≤ ∑ d ∈ Ds, ∑ χ : DirichletCharacter ℂ Q, ∑ τ ∈ Ω, K * Y j * L ^ β := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum fun d hd => ?_
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum fun χ _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun τ hτ => htriple d hd χ τ hτ
    _ ≤ L * (L ^ T.C * (L ^ T.C * (K * Y j * L ^ β))) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      gcongr
      exact hQ.2.1
    _ = K * Y j * L ^ (-1 : ℝ) := by
      have hpow : L * (L ^ T.C * (L ^ T.C * L ^ β)) = L ^ (-1 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one L]
        rw [← Real.rpow_add hL₀ T.C β, ← Real.rpow_add hL₀ T.C (T.C + β),
          ← Real.rpow_add hL₀ 1 (T.C + (T.C + β))]
        congr 1
        dsimp [β]
        ring
      calc
        _ = K * Y j * (L * (L ^ T.C * (L ^ T.C * L ^ β))) := by ring
        _ = _ := by rw [hpow]

private theorem trimmedPiecesBound
    (T : TerminalParameters) (X Y h P : ℕ → ℝ)
    (ν : ℕ → ℕ → ℝ) (r a : ℕ → ArithmeticSequence) (κ : ℝ)
    (hdata : IsTerminalData atTop T X Y h P ν)
    (hr : ∀ᶠ j in atTop, IsRemainder T (X j) (r j) (a j))
    (hlong : LongHypotheses T X r κ) :
    ∃ K₀ K₁ : ℝ, 0 < K₀ ∧ 0 < K₁ ∧ ∀ᶠ j in atTop,
      ∀ (Q : ℕ) [NeZero Q] (Ω : Finset ℝ), IsCommonSpectrum T (X j) (Y j) Q Ω →
      let l := pieceLength T (X j) (h j)
      ∀ (m : ℕ) (x : Fin m → ℝ) (c : Fin m → ZMod Q → ℝ → ℂ),
        DisjointPieces (Y j) l x → (∀ i, IsPieceSpectrum Ω (c i)) →
        0 < l → 0 < Y j → l ≤ Y j / 2 →
        (∑ i, ‖trimmedPiece T (X j) (P j) (ν j) (r j) Q Ω (c i) (x i) l‖) ≤
          K₀ * Y j * L (X j) ^ (-κ) * (1 + Real.log (L (X j))) +
          K₁ * Y j * L (X j) ^ (-1 : ℝ) := by
  classical
  obtain ⟨K₀, hK₀, hretained⟩ :=
    RetainedMain.retained_bound T X Y h P ν r a κ hdata hr hlong.1 hlong.2
  obtain ⟨K₁, hK₁, herr⟩ := adoptedDisjointError T X Y h P ν r a κ hdata hr hlong
  have hLlarge := (Real.tendsto_log_atTop.comp hdata.2.1.1).eventually_ge_atTop 1
  refine ⟨2 * K₀, K₁, by positivity, hK₁, ?_⟩
  filter_upwards [hretained, herr, hr, hLlarge] with j hret he hjr hjL
  intro Q _ Ω hQ
  dsimp only
  intro m x c hx hc hl hY hlY
  let l := pieceLength T (X j) (h j)
  let D := smallDivisors (L (X j)) Q
  let mult (i : Fin m) (d : ℕ) (χ : DirichletCharacter ℂ Q) (τ : ℝ) :=
    DilSpec.dilationCoefficient (a j) d * archimedeanTwist τ d * coefficient (c i) d χ τ
  let S (i : Fin m) (d : ℕ) (χ : DirichletCharacter ℂ Q) (τ : ℝ) :=
    pieceSum T (X j) (P j) (ν j) (r j) χ d τ (x i) l
  let R (i : Fin m) (d : ℕ) (χ : DirichletCharacter ℂ Q) (τ : ℝ) :=
    retainedIntegral T (X j) (Y j) (P j) (ν j) (r j) (a j) χ d τ (x i) l
  have hmult i d (hd : d ∈ D) χ τ (hτ : τ ∈ Ω) : ‖mult i d χ τ‖ ≤ 1 := by
    have hp : ‖archimedeanTwist τ d‖ = 1 := by
      simp only [archimedeanTwist, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
        zero_mul, sub_self, Real.exp_zero]
    have hdil := multiplierBound T (TransferData.admissible_to_companion T hdata.1)
      hjL hjr hQ.1 hd
    have hcoeff := (ModulusSplit.coefficient_bounds Ω (c i) (hc i) d χ).1 τ hτ
    simp only [mult, norm_mul, hp, mul_one]
    exact (mul_le_of_le_one_right (norm_nonneg _) hcoeff).trans hdil
  have hnorm i :
      ‖trimmedPiece T (X j) (P j) (ν j) (r j) Q Ω (c i) (x i) l‖ ≤
        ‖∑ d ∈ D, ∑ χ : DirichletCharacter ℂ Q, ∑ τ ∈ Ω, mult i d χ τ * R i d χ τ‖ +
        ∑ d ∈ D, ∑ χ : DirichletCharacter ℂ Q, ∑ τ ∈ Ω, ‖S i d χ τ - R i d χ τ‖ := by
    have hsplit :
        trimmedPiece T (X j) (P j) (ν j) (r j) Q Ω (c i) (x i) l =
          (∑ d ∈ D, ∑ χ : DirichletCharacter ℂ Q, ∑ τ ∈ Ω, mult i d χ τ * R i d χ τ) +
          (∑ d ∈ D, ∑ χ : DirichletCharacter ℂ Q, ∑ τ ∈ Ω,
            mult i d χ τ * (S i d χ τ - R i d χ τ)) := by
      have heq := ModulusSplit.piece_expansion T (X j) (Y j) (h j) (P j) (ν j)
        (r j) (a j) Q Ω (c i) (x i) hdata.1 hjL hQ (hc i) hjr
      change trimmedPiece T (X j) (P j) (ν j) (r j) Q Ω (c i) (x i) l = _ at heq
      rw [heq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [← mul_add, add_sub_cancel]
      congr 1
      apply Finset.sum_congr rfl
      intro n _
      unfold LocalUniformity.characterTwist LocalUniformity.characterSequence
      ring
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add (le_refl _) ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ hτ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hmult i d hd χ τ hτ)
  have hharm :
      (∑ d ∈ initialSegment ⌊L (X j)⌋₊, (d : ℝ)⁻¹) ≤ 1 + Real.log (L (X j)) := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, initialSegment]
      using harmonic_floor_le_one_add_log (L (X j)) hjL
  have hLpos : 0 < L (X j) := zero_lt_one.trans_le hjL
  let b := K₀ * L (X j) ^ (-κ) * (1 + Real.log (L (X j)))
  have hb : 0 ≤ b := by
    have hlog : 0 ≤ Real.log (L (X j)) := Real.log_nonneg hjL
    dsimp [b]
    positivity
  have hmain i :
      ‖∑ d ∈ D, ∑ χ : DirichletCharacter ℂ Q, ∑ τ ∈ Ω, mult i d χ τ * R i d χ τ‖ ≤ l * b := by
    have hi := hret Q Ω hQ (c i) (hc i) (x i) (hx.1 i)
    refine hi.trans ?_
    calc
      _ ≤ K₀ * l * L (X j) ^ (-κ) * (1 + Real.log (L (X j))) :=
        mul_le_mul_of_nonneg_left hharm (by positivity)
      _ = l * b := by dsimp [b]; ring
  calc
    _ ≤ (m : ℝ) * (l * b) + K₁ * Y j * L (X j) ^ (-1 : ℝ) := by
      have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
        (hnorm i).trans (add_le_add (hmain i) (le_refl _)))
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum
      exact hsum.trans (add_le_add (le_refl _) (he Q Ω hQ m x hx))
    _ ≤ _ := by
      rw [← mul_assoc (m : ℝ) l b]
      refine add_le_add ((mul_le_mul_of_nonneg_right (pieces_card hx hl hY hlY) hb).trans_eq ?_) (le_refl _)
      dsimp [b]
      ring

/-- On any one dyadic family, restore both deletions using the positive samples
of the whole family. The loss exponents are fixed before the family is given. -/
private theorem fullPiecesBound
    (T : TerminalParameters) (X Y h P : ℕ → ℝ)
    (ν : ℕ → ℕ → ℝ) (r a : ℕ → ArithmeticSequence) (κ : ℝ)
    (hdata : IsTerminalData atTop T X Y h P ν)
    (hr : ∀ᶠ j in atTop, IsRemainder T (X j) (r j) (a j))
    (hlong : LongHypotheses T X r κ)
    (hscales : ∀ᶠ j in atTop, 1 ≤ L (X j) ∧ 0 < Y j ∧
      0 < pieceLength T (X j) (h j) ∧ pieceLength T (X j) (h j) ≤ Y j / 2) :
    ∃ K₀ K₁ K₂ K₃ : ℝ, 0 < K₀ ∧ 0 < K₁ ∧ 0 < K₂ ∧ 0 < K₃ ∧
      ∀ᶠ j in atTop,
        ∀ (Q : ℕ) [NeZero Q] (Ω : Finset ℝ), IsCommonSpectrum T (X j) (Y j) Q Ω →
        let l := pieceLength T (X j) (h j)
        ∀ (m : ℕ) (x : Fin m → ℝ) (c : Fin m → ZMod Q → ℝ → ℂ),
          DisjointPieces (Y j) l x → (∀ i, IsPieceSpectrum Ω (c i)) →
          (∑ i, ‖∑ n ∈ samples (x i) (x i + l),
            r j n * (W T (X j) (P j) (ν j) n : ℂ) *
                spectrumValue Ω (c i) (n : ZMod Q) (n : ℝ)‖) ≤
            K₀ * Y j * L (X j) ^ (-κ) * (1 + Real.log (L (X j))) +
            K₁ * Y j * L (X j) ^ (-1 : ℝ) +
            K₂ * Y j * L (X j) ^ (-T.aStar / 2) +
            K₃ * Y j * L (X j) ^ (-(1 / 8 : ℝ)) := by
  classical
  have hastar : 0 < T.aStar := hdata.1.2.2.2.2.2.2.2.2.2.1
  obtain ⟨K₀, K₁, h₀, h₁, htrim⟩ := trimmedPiecesBound T X Y h P ν r a κ hdata hr hlong
  obtain ⟨K₂, h₂, hdel⟩ := ModulusSplit.coprime_deletion atTop T X Y h P ν hdata
    (T.aStar / 2) (by positivity)
  obtain ⟨K₃, h₃, htail⟩ := ModulusSplit.modulus_tail atTop T X Y h P ν hdata (1 / 8) (by norm_num)
  have hprob := hdata.2.2.2.2.2.2.2.2.1
  refine ⟨K₀, K₁, 3 * K₂, 3 * K₃, h₀, h₁, by positivity, by positivity, ?_⟩
  filter_upwards [htrim, hdel, htail, hr, hscales, hprob] with j htrim hdel htail hj hs hp
  intro Q _ Ω hQ
  dsimp only
  intro m x c hx hc
  let l := pieceLength T (X j) (h j)
  have hY : 0 < Y j := hs.2.1
  have hl : 0 < l := hs.2.2.1
  let S (i : Fin m) := samples (x i) (x i + l)
  have hpw (n : ℕ) : 0 ≤ coprimeW T (X j) (P j) (ν j) Q n := by
    have hb (i : Fin 2) : 0 ≤ bandMark T (X j) i n := by
      unfold bandMark bandWeight harmonicMass
      positivity
    exact mul_nonneg (mul_nonneg (drawWeight_bounds (t := T) hp.2.2 Q n).1 (hb 1)) (hb 0)
  have hdS : Pairwise (fun i k => Disjoint (S i) (S k)) := by
    intro i k hik
    exact Finset.disjoint_left.mpr fun n hn hn' =>
      Set.disjoint_left.mp (hx.2 hik) (mem_samples.mp hn).2 (mem_samples.mp hn').2
  have hN : Finset.univ.biUnion S ⊆ initialSegment ⌊3 * Y j⌋₊ := by
    intro n hn
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨hn₀, -, htop⟩ := mem_samples.mp hi
    exact Finset.mem_Icc.mpr ⟨hn₀, (Nat.le_floor_iff' hn₀.ne').mpr
      (htop.trans (by linarith only [(hx.1 i).2, hs.2.2.2, hY]))⟩
  have hd' := deletionBound S hdS (r j)
    (fun i n => spectrumValue Ω (c i) (n : ZMod Q) (n : ℝ))
    (W T (X j) (P j) (ν j)) (coprimeW T (X j) (P j) (ν j) Q)
    (fun n => (modulusPart Q n : ℝ) ≤ L (X j)) hpw
    (fun i n hn => hj.1 n (mem_samples.mp hn).1)
    (fun i n hn => (hc i).2 _ _ (Nat.cast_pos.mpr (mem_samples.mp hn).1))
  have herr := htrim Q Ω hQ m x c hx hc hl hY hs.2.2.2
  have hdel' := hdel Q ⌊3 * Y j⌋₊ hQ.1 (Finset.univ.biUnion S) hN
  have htail' := htail Q ⌊3 * Y j⌋₊ hQ.1 (Finset.univ.biUnion S) hN
  have hfloor : (⌊3 * Y j⌋₊ : ℝ) ≤ 3 * Y j := Nat.floor_le (by positivity)
  have hL : 0 ≤ L (X j) := by linarith only [hs.1]
  have hpow₁ : -T.aStar + T.aStar / 2 = -T.aStar / 2 := by ring
  have hpow₂ : -(1 / 4 : ℝ) + 1 / 8 = -(1 / 8 : ℝ) := by norm_num
  rw [hpow₁] at hdel'
  rw [hpow₂] at htail'
  simp only [not_le] at hd'
  refine hd'.trans (add_le_add (add_le_add herr (hdel'.trans ?_)) (htail'.trans ?_))
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfloor h₂.le)
      (Real.rpow_nonneg hL _)).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfloor h₃.le)
      (Real.rpow_nonneg hL _)).trans_eq (by ring)


/-- On each fixed dyadic range the combined error and the retained integral
have a common log-power saving. -/
private theorem eventualDyadicBound
    (T : TerminalParameters) (X Y h P : ℕ → ℝ)
    (ν : ℕ → ℕ → ℝ) (r a : ℕ → ArithmeticSequence) (κ ε : ℝ)
    (hdata : IsTerminalData atTop T X Y h P ν)
    (hr : ∀ᶠ j in atTop, IsRemainder T (X j) (r j) (a j))
    (hlong : LongHypotheses T X r κ)
    (hεκ : ε ≤ κ) (hε₁ : ε ≤ 1) (hε₂ : ε ≤ T.aStar / 2) (hε₃ : ε ≤ 1 / 8) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop,
      ∀ (Q : ℕ) [NeZero Q] (Ω : Finset ℝ), IsCommonSpectrum T (X j) (Y j) Q Ω →
      let l := pieceLength T (X j) (h j)
      ∀ (m : ℕ) (x : Fin m → ℝ) (c : Fin m → ZMod Q → ℝ → ℂ),
        DisjointPieces (Y j) l x → (∀ i, IsPieceSpectrum Ω (c i)) →
        (∑ i, pieceTestMass (W T (X j) (P j) (ν j)) (r j) Ω (c i) (x i) l) ≤
          K * Y j * (L (X j) ^ (-ε) * (1 + Real.log (L (X j)))) := by
  obtain ⟨K₀, K₁, K₂, K₃, h₀, h₁, h₂, h₃, h⟩ :=
    fullPiecesBound T X Y h P ν r a κ hdata hr hlong
      (eventual_piece_scales hdata.2.1)
  refine ⟨K₀ + K₁ + K₂ + K₃, by positivity, ?_⟩
  filter_upwards [h, eventual_piece_scales hdata.2.1] with j hj hs
  intro Q _ Ω hQ
  dsimp only
  intro m x c hx hc
  refine (hj Q Ω hQ m x c hx hc).trans ?_
  let p := L (X j)
  have hlog : 0 ≤ Real.log p := Real.log_nonneg hs.1
  have hy := hs.2.1.le
  have hp (s : ℝ) (hs' : ε ≤ s) : p ^ (-s) ≤ p ^ (-ε) :=
    Real.rpow_le_rpow_of_exponent_le hs.1 (neg_le_neg hs')
  have hmain : K₀ * Y j * p ^ (-κ) * (1 + Real.log p) ≤
      K₀ * Y j * (p ^ (-ε) * (1 + Real.log p)) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hp κ hεκ) (mul_nonneg h₀.le hy)) (by positivity)
  have herr (K s : ℝ) (hK : 0 ≤ K) (hs' : ε ≤ s) :
      K * Y j * p ^ (-s) ≤ K * Y j * (p ^ (-ε) * (1 + Real.log p)) := by
    refine (mul_le_mul_of_nonneg_left (hp s hs') (mul_nonneg hK hy)).trans ?_
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Real.rpow_nonneg (zero_le_one.trans hs.1) _)
      (by linarith only [hlog])) (mul_nonneg hK hy)
  change K₀ * Y j * p ^ (-κ) * (1 + Real.log p) + K₁ * Y j * p ^ (-1 : ℝ) +
    K₂ * Y j * p ^ (-T.aStar / 2) + K₃ * Y j * p ^ (-(1 / 8 : ℝ)) ≤ _
  rw [show -T.aStar / 2 = -(T.aStar / 2) by ring]
  calc
    _ ≤ K₀ * Y j * (p ^ (-ε) * (1 + Real.log p)) + K₁ * Y j * (p ^ (-ε) * (1 + Real.log p)) +
        K₂ * Y j * (p ^ (-ε) * (1 + Real.log p)) + K₃ * Y j * (p ^ (-ε) * (1 + Real.log p)) :=
          add_le_add (add_le_add (add_le_add hmain (herr K₁ 1 h₁.le hε₁))
            (herr K₂ (T.aStar / 2) h₂.le hε₂)) (herr K₃ (1 / 8) h₃.le hε₃)
    _ = _ := by change _ = (K₀ + K₁ + K₂ + K₃) * Y j * (p ^ (-ε) * (1 + Real.log p)); ring


/-- Spectral windows cannot occur frequently under the terminal arithmetic hypotheses. -/
private theorem noFrequentTerminalSpectrum
    (T : TerminalParameters) {C C₁ : ℕ} (hC : T.C = C) (hC₁ : T.C₁ = (C₁ : ℝ) + 1)
    (X Y h P : ℕ → ℝ) (ν : ℕ → ℕ → ℝ) (r a : ℕ → ArithmeticSequence) (κ : ℝ)
    (hdata : IsTerminalData atTop T X Y h P ν)
    (hr : ∀ᶠ j in atTop, IsRemainder T (X j) (r j) (a j))
    (hlong : LongHypotheses T X r κ)
    {c lo hi lengthLo lengthHi error : ℝ}
    (hlo : 0 < lo) (hlen : 0 < lengthLo) (herr : 0 < error)
    (hspec : ∃ᶠ j in atTop,
      CommonSpectrumSpec.HasCommonSpectrum (X j) (Y j) (h j) (spectralEnvelope c (X j))
        lo hi lengthLo lengthHi error C C₁ (W T (X j) (P j) (ν j)) (r j)) : False := by
  classical
  let good (j : ℕ) :=
    CommonSpectrumSpec.HasCommonSpectrum (X j) (Y j) (h j) (spectralEnvelope c (X j))
      lo hi lengthLo lengthHi error C C₁ (W T (X j) (P j) (ν j)) (r j)
  let h' (j : ℕ) := if hj : good j then Exists.choose hj else h j
  let lo' := min 1 lengthLo
  let hi' := max 1 lengthHi
  have hlo' : 0 < lo' := lt_min one_pos hlen
  have hX := hdata.2.1.1
  have hY := terminalLocationDiverges hX hdata.2.1.2.1
  have hL : Tendsto (fun j => L (X j)) atTop atTop := Real.tendsto_log_atTop.comp hX
  obtain ⟨u, E, hu, hE, hh⟩ := hdata.2.1.2.2
  have hhpos : ∀ᶠ j in atTop, 0 < h j := by
    filter_upwards [hh, hL.eventually_gt_atTop 1] with j hj hjL
    exact (mul_pos hu (Real.rpow_pos_of_pos (zero_lt_one.trans hjL) _)).trans_le hj.1
  have hcomp : ∀ᶠ j in atTop, lo' * h j ≤ h' j ∧ h' j ≤ hi' * h j := by
    filter_upwards [hhpos] with j hj
    by_cases hg : good j
    · have hh' := hg.choose_spec
      simp only [h', dite_eq_left hg]
      obtain ⟨_, _, _, _, _, _, _, hloLength, hhiLength, _⟩ := hh'
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hj.le).trans hloLength,
        hhiLength.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hj.le)⟩
    · simp only [h', dite_eq_right hg]
      exact ⟨mul_le_of_le_one_left hj.le (min_le_left _ _),
        le_mul_of_one_le_left hj.le (le_max_left _ _)⟩
  obtain ⟨d, hcover⟩ := finiteDyadicCover (hi := hi + 1) hlo
  let q (b : Fin d) : ℝ := lo * 2 ^ (b : ℕ)
  have hq (b : Fin d) : 0 < q b := by dsimp [q]; positivity
  have hComparable (q : ℝ) (hq : 0 < q) :
      IsTerminalData atTop T X (fun j => q * Y j) h' P ν := by
    have hd := terminalDataOfComparable T
      (TransferData.terminalData_to_companion atTop T X Y h P ν hdata)
      q lo' hi' hq hlo' h' hcomp
    exact ⟨hdata.1, hd.2⟩
  let ε := min κ (min 1 (min (T.aStar / 2) (1 / 8)))
  have ha : 0 < T.aStar := hdata.1.2.2.2.2.2.2.2.2.2.1
  have hε : 0 < ε := lt_min hlong.1 (lt_min one_pos (lt_min (by positivity) (by norm_num)))
  have hε₂₃ : ε ≤ min (T.aStar / 2) (1 / 8) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hub b := eventualDyadicBound T X (fun j => q b * Y j) h' P ν r a κ ε
    (hComparable (q b) (hq b)) hr hlong (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
    (hε₂₃.trans (min_le_left _ _)) (hε₂₃.trans (min_le_right _ _))
  choose K hK hKbound using hub
  have hbounds := eventually_all.mpr hKbound
  have hheights := eventually_all.mpr (fun b => eventually_height_rescale hY (c := (C₁ : ℝ)) (hq b))
  let B := ∑ b : Fin d, K b * q b
  let δ := lengthLo / 2
  have hsmall := eventually_arithmetic_bound_small hX c ε B hε δ (by dsimp [δ]; positivity)
  have herrSmall := eventually_arithmetic_bound_small hX c 2 (4 * error) (by norm_num) 1 one_pos
  have hsize' : ∀ᶠ j in atTop, h' j ≤ Y j := by
    have hd' := hComparable 1 one_pos
    have hv := eventual_window_le hd'.2.1 one_pos
    simpa only [one_mul] using hv
  have hprob := hdata.2.2.2.2.2.2.2.2.1
  have he : ∀ᶠ j in atTop, ¬ good j := by
    filter_upwards [hbounds, hheights, hsmall, herrSmall, hsize', hprob, hr, hhpos,
      hL.eventually_ge_atTop 1, hL.eventually_ge_atTop (Real.exp 1), hY.eventually_gt_atTop 0]
      with j hjbound hjheight hjsmall hjerr hjsize hp hjr hjh hjL hjLlarge hjY
    intro hj
    let p := L (X j)
    let w := W T (X j) (P j) (ν j)
    let H := spectralEnvelope c (X j)
    let M := Nat.ceil (p ^ C)
    have hM : 0 < M := Nat.ceil_pos.mpr (pow_pos (zero_lt_one.trans_le hjL) _)
    have hpieceCount : pieceCount T (X j) = M := by
      simp only [pieceCount, hC, Real.rpow_natCast, M, p]
    let l := h' j / (M : ℝ)
    have hpieceLen : pieceLength T (X j) (h' j) = l := by
      simp only [pieceLength, hpieceCount, l]
    have hH : 0 < H := Real.exp_pos _
    have hH₁ : 1 ≤ H := by
      have hlog : 1 ≤ Real.log p := (Real.le_log_iff_exp_le (zero_lt_one.trans_le hjL)).mpr hjLlarge
      exact Real.one_le_exp (Real.rpow_nonneg (Real.log_nonneg hlog) _)
    have hh' := hj.choose_spec
    change ∃ (m : ℕ) (I : Fin m → ShortInterval) (A : Fin m → IntegerSequence)
      (Q : ℕ) (Ω : Finset ℝ) (coeff : Fin m → Fin M → ZMod Q → ℝ → ℂ), _ at hh'
    obtain ⟨m, I, A, Q, Ω, coeff, hpos, hlow, hhigh, hcount, hdis,
      hQ, hQsize, hΩsize, hτ, hlocal⟩ := hh'
    rw [← show h' j = hj.choose by simp only [h', dite_eq_left hj]] at hpos hlow hhigh hlocal
    let : NeZero Q := ⟨hQ.ne'⟩
    let J (i : Fin m × Fin M) := SpReconstructSpec.piece (I i.1) M i.2
    let x (i : Fin m × Fin M) := (J i).v
    have hI (i : Fin m) : 0 < (I i).length := (hlocal i).2.2.1 ▸ hpos
    have hlJ (i : Fin m × Fin M) : (J i).length = l := by
      simp only [J, SpReconstructSpec.piece, (hlocal i.1).2.2.1, l]
    have hdis' : Pairwise (fun i k : Fin m × Fin M =>
        Disjoint (Ioc (x i) (x i + l)) (Ioc (x k) (x k + l))) := by
      have hd' := combined_piece_disjoint (M := M) I hI hdis
      intro i k hik
      have hh := hd' hik
      change Disjoint (J i).points (J k).points at hh
      simpa only [ShortInterval.points, hlJ, x] using hh
    have hxb (i : Fin m × Fin M) : x i / Y j ∈ Icc lo (hi + 1) := by
      have hfrac : (i.2 : ℝ) ≤ M := by exact_mod_cast i.2.isLt.le
      have hi₂ : 0 ≤ (i.2 : ℝ) := Nat.cast_nonneg _
      have hMpos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
      have hl₀ : 0 ≤ l := div_nonneg hpos.le hMpos.le
      have hshift := mul_le_mul_of_nonneg_right hfrac hl₀
      have hmul : (M : ℝ) * l = h' j := by
        change (M : ℝ) * (h' j / M) = h' j
        exact mul_div_cancel₀ _ hMpos.ne'
      rw [hmul] at hshift
      obtain ⟨hiLo, hiHi, hiLen, -⟩ := hlocal i.1
      have hxform : x i = (I i.1).v + (i.2 : ℝ) * l := by
        simp only [x, J, SpReconstructSpec.piece, hiLen, l]
      rw [hxform]
      constructor
      · apply (le_div_iff₀ hjY).mpr
        change lo * Y j ≤ (I i.1).v + (i.2 : ℝ) * l
        linarith only [hiLo, mul_nonneg hi₂ hl₀]
      · apply (div_le_iff₀ hjY).mpr
        change (I i.1).v + (i.2 : ℝ) * l ≤ (hi + 1) * Y j
        linarith only [hiHi, hshift, hjsize]
    have hchoose (i : Fin m × Fin M) : ∃ b : Fin d, x i ∈ Icc (q b * Y j) (2 * (q b * Y j)) := by
      obtain ⟨b, hb, hbLo, hbHi⟩ := hcover _ (hxb i)
      refine ⟨⟨b, hb⟩, (le_div_iff₀ hjY).mp hbLo, ?_⟩
      simpa only [q, mul_assoc] using (div_le_iff₀ hjY).mp hbHi
    choose band hband using hchoose
    have hcommon (b : Fin d) : IsCommonSpectrum T (X j) (q b * Y j) Q Ω := by
      refine ⟨⟨hQ, ?_⟩, ?_, fun τ ht => ?_⟩
      · simpa only [hC, Real.rpow_natCast] using hQsize
      · simpa only [hC, Real.rpow_natCast] using hΩsize
      · rw [hC₁]
        exact (hτ τ ht).trans (by simpa only [Real.rpow_natCast] using hjheight b)
    have hpiece (i : Fin m × Fin M) : IsPieceSpectrum Ω (coeff i.1 i.2) :=
      ⟨fun b τ ht => ((hlocal i.1).2.2.2.2.2 i.2).2.1 b τ ht,
        fun b u hu => ((hlocal i.1).2.2.2.2.2 i.2).1 b u hu⟩
    have hw (n : ℕ) : 0 ≤ w n := by
      have hw₀ := drawWeight_bounds (t := T) hp.2.2 Q n
      unfold w W SpecdefSpec.terminalWeight SpecdefSpec.intermediateWeight
      exact mul_nonneg (mul_nonneg (hw₀.1.trans hw₀.2) (by
        unfold SpecdefSpec.logPrimeBandWeight bandWeight harmonicMass
        positivity)) (by unfold SpecdefSpec.logPrimeBandWeight bandWeight harmonicMass; positivity)
    let e := error * (p ^ (2 : ℕ))⁻¹
    have he₀ : 0 ≤ e := by positivity
    have heSmall : 2 * e ≤ H⁻¹ / 2 := by
      have he' := (lt_div_iff₀ (pow_pos hH 2)).mp hjerr
      change 4 * error * (p ^ (-2 : ℝ) * (1 + Real.log p)) * H ^ (2 : ℕ) < 1 at he'
      rw [Real.rpow_neg (zero_le_one.trans hjL), Real.rpow_ofNat] at he'
      have hl : 0 ≤ Real.log p := Real.log_nonneg hjL
      have hm : 0 ≤ 4 * e * H := by positivity
      have hm' := mul_le_mul_of_nonneg_left
        (show 1 ≤ (1 + Real.log p) * H by nlinarith only [hl, hH₁, mul_nonneg hl hH.le]) hm
      have heH : 4 * e * H ≤ 1 := by dsimp [e] at hm'; nlinarith only [hm', he']
      have hf : 4 * e ≤ H⁻¹ := by
        rw [← one_div]
        exact (le_div_iff₀ hH).mpr heH
      linarith only [hf]
    have hbottom := total_piece_lower I A w (r j) Ω coeff hjY hjh hpos hlen hH hlow hcount hM hw
      hjr.1 (fun i => ⟨(mul_nonneg hlo.le hjY.le).trans (hlocal i).1,
        (hlocal i).2.2.1, (hlocal i).2.2.2.2.1⟩)
      he₀ heSmall (fun i k n hn => ((hlocal i).2.2.2.2.2 k).2.2 n hn)
    let f (i : Fin m × Fin M) := pieceTestMass w (r j) Ω (coeff i.1 i.2) (x i) l
    have hupp := sum_by_dyadic_family band (fun b => q b * Y j) x l f hband hdis'
      (fun b => K b * (q b * Y j) * (p ^ (-ε) * (1 + Real.log p))) (by
        intro b n g hg
        rw [← hpieceLen] at hg
        simpa only [hpieceLen, f, w, p, Function.comp_apply] using hjbound b Q Ω (hcommon b) n (x ∘ g)
          (fun i => coeff (g i).1 (g i).2) hg (fun i => hpiece (g i)))
    have hupp' : (∑ i, f i) ≤ B * Y j * (p ^ (-ε) * (1 + Real.log p)) := by
      refine hupp.trans_eq ?_
      simp only [B, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hstrict : B * Y j * (p ^ (-ε) * (1 + Real.log p)) < δ * Y j / H ^ (2 : ℕ) := by
      have hs' := mul_lt_mul_of_pos_right hjsmall hjY
      convert hs' using 1 <;> ring
    exact (not_lt_of_ge (hbottom.trans hupp')) hstrict
  exact hspec he

/-- The adopted arithmetic bounds rule out persistent local bias given the
spectral-window estimate. -/
theorem transfer_conditional.{u,v}
    (windows : TransferWindowsSpec.spectralWindowsStatement.{u,v}) :
    TransferSpec.transferStatement.{u,v} := by
  intro N k dim M basis F hF η₀ hη₀
  obtain ⟨T, C, C₁, hT, hC, hC₁, _, hwindows⟩ := windows basis F hF η₀ hη₀
  obtain ⟨_, hCmin, hHeight, _, hA, _, _, _, hB, _⟩ := hT
  refine ⟨T.C, T.B, T.A, hCmin, hB, by linarith, ?_⟩
  intro X H r hadm hdil hlong
  by_contra hfail
  obtain ⟨ns, _, hscales, hd, hl, hbias⟩ :=
    LocalUniformity.TransferCriterion.failingSubsequence F η₀ T.B T.A T.C
      hadm hdil hlong hfail
  obtain ⟨Y, h, P, ν, a, hdata, hr, c, lo, hi, lengthLo, lengthHi, error,
    _, hlo, _, hlen, _, herr, hspectrum⟩ :=
    hwindows (X ∘ ns) (H ∘ ns) (r ∘ ns) hscales hd (Eventually.of_forall hbias)
  obtain ⟨κ, hκ, hlong⟩ := hl
  exact noFrequentTerminalSpectrum T hC hC₁ (X ∘ ns) Y h P ν (r ∘ ns) a κ
    hdata (hr.mono fun _ hj => hj.1) ⟨hκ, hlong⟩ hlo hlen herr hspectrum

end

end OrdinaryV89.Transfer

universe v8_closure_7639a19c93a887e3_u0 v8_closure_7639a19c93a887e3_u1
theorem _root_.«OrdinaryV89».«Transfer».«transfer» : _root_.«OrdinaryV89».«TransferSpec».«transferStatement».{v8_closure_7639a19c93a887e3_u0, v8_closure_7639a19c93a887e3_u1} :=
  @_root_.«OrdinaryV89».«Transfer».«transfer_conditional».{v8_closure_7639a19c93a887e3_u0, v8_closure_7639a19c93a887e3_u1} (@_root_.«OrdinaryV89».«TransferWindows».«spectralWindows».{v8_closure_7639a19c93a887e3_u0, v8_closure_7639a19c93a887e3_u1})
