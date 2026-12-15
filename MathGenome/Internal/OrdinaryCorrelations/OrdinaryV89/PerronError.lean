import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.PerronError
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.BandMass
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CofactorBound
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PerronError
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.BandMass
open Filter MeasureTheory Set LocalUniformity
open scoped BigOperators

namespace OrdinaryV89.PerronError

open TerminalDataSpec hiding exceptionalFrequencies ν₀
open TransferDataSpec (exceptionalFrequencies ν₀)
open CofactorSpec (recombinedCoeff secondCoeff)
open GshortSpec (shortKernel)

noncomputable section

open private terminal_perron_scales terminal_long_moment_sums band_mass_pair_bounds
  terminal_block_upper terminal_block_count log_endpoint
  finitePiece finitePiece_eq measurable_finitePiece truncatedIntegral
  continuousOn_truncatedIntegral endpoint_error_energy pieceSum_from_coefficients
  continuous_cofactorPolynomial finitePolynomial block_complement_energy
  supported_coeff_square continuousOn_setKernel square_energy_sum square_energy_scaled
  tail_energy square_energy_three square_energy_div_argument translate_setIntegral
  truncated_minus_retained
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.PerronError

open private continuous_primePolynomial band_bounds
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Mass

open private band_parameters
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.PerronError

def pieceSum_conditional : PerronErrorSpec.pieceSumType := @PerronErrorSpec.pieceSum

def retainedIntegral_conditional : PerronErrorSpec.retainedIntegralType :=
  @PerronErrorSpec.retainedIntegral

private theorem exceptional_measurable (t : TerminalParameters) (X Y : ℝ)
    (a : ArithmeticSequence) {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) :
    MeasurableSet (exceptionalFrequencies t X Y a χ) := by
  have hset : exceptionalFrequencies t X Y a χ =
      {v | |v| ≤ Y ^ (t.C₁ + 3)} ∩ ⋃ k ∈ (dyadicBlocks t X 0 : Set ℕ),
        {v | primeMin t X ^ (-ν₀) ≤ ‖primePolynomial t X 0 ((2 : ℝ) ^ k) a χ v‖} := by
    ext v
    simp [exceptionalFrequencies]
  rw [hset]
  exact (isClosed_le continuous_abs continuous_const).measurableSet.inter
    (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
      (isClosed_le continuous_const
        (continuous_primePolynomial t X _ 0 a χ).norm).measurableSet)

private theorem minor_arc_saving {t : TerminalParameters}
    (ht : TransferDataSpec.IsAdmissible t) {L : ℝ} (hL : 1 ≤ L) :
    L ^ (5 : ℕ) * ((L ^ t.b₁) ^ (-ν₀)) ^ (2 : ℕ) ≤ L ^ (-G₀ t.C) := by
  obtain ⟨hg, hC, _, hb, _⟩ := ht
  have hs : 5 + G₀ t.C ≤ 2 * t.b₁ * ν₀ := by
    norm_num [G₀, OrdinaryV89.rho0, ν₀] at hb ⊢
    linarith
  have hLp : 0 < L := zero_lt_one.trans_le hL
  rw [← Real.rpow_natCast L 5, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (Real.rpow_nonneg hLp.le _), ← Real.rpow_mul hLp.le,
    ← Real.rpow_add hLp]
  exact Real.rpow_le_rpow_of_exponent_le hL (by push_cast; linarith)

private theorem piece_scale_savings {t : TerminalParameters}
    (ht : IsAdmissible t) {L δ : ℝ} (hL : 1 ≤ L)
    (hδ : L ^ (t.B + G₀ t.C + 4) ≤ δ) :
    L ^ t.B ≤ δ ∧ L ^ (3 : ℕ) ≤ δ ^ 2 * L ^ (-G₀ t.C) ∧
      1 ≤ δ ^ 2 * L ^ (-G₀ t.C) := by
  have hC := ht.2.1
  have hB := ht.2.2.2.2.2.2.2.2.1
  have hG : 0 < G₀ t.C := by unfold G₀; linarith
  have hδ' : L ^ (G₀ t.C + 3) ≤ δ :=
    (Real.rpow_le_rpow_of_exponent_le hL (by linarith)).trans hδ
  have hδ₁ : 1 ≤ δ := (Real.one_le_rpow hL (by linarith)).trans hδ'
  have hscaled : L ^ (3 : ℕ) ≤ δ ^ 2 * L ^ (-G₀ t.C) := by
    calc
      L ^ (3 : ℕ) = L ^ (G₀ t.C + 3) * L ^ (-G₀ t.C) := by
        rw [← Real.rpow_add (zero_lt_one.trans_le hL),
          show G₀ t.C + 3 + -G₀ t.C = 3 by ring]
        norm_num
      _ ≤ δ * L ^ (-G₀ t.C) := by gcongr
      _ ≤ _ := by gcongr; nlinarith [mul_nonneg (sub_nonneg.mpr hδ₁) (show 0 ≤ δ by linarith)]
  exact ⟨(Real.rpow_le_rpow_of_exponent_le hL (by linarith)).trans hδ,
    hscaled, (one_le_pow₀ hL).trans hscaled⟩

/-- Restrict the band-mass estimate to one character. Dilation only bounds
prime coefficients up to its cutoff, so truncate the coefficient family there. -/
private theorem character_mass (t : TerminalParameters) (ht : IsAdmissible t)
    {X Y C : ℝ} (hL : 1 ≤ SpScaleSpec.L X) {Q : ℕ} [NeZero Q]
    (χ : DirichletCharacter ℂ Q) (r a : ArithmeticSequence)
    (hr : IsRemainder t X r a)
    (hm : ∀ a', PrimeCoefficientsBounded a' → BandMassSpec.jointMass t X Y a' Q ≤ C)
    (τ : ℝ) :
    (∑ i ∈ (dyadicBlocks t X 0 ×ˢ dyadicBlocks t X 1),
      ∫ v in (fun v : ℝ => v - τ) ⁻¹' exceptionalFrequencies t X Y a χ,
        ‖primePolynomial t X 0 ((2 : ℝ) ^ i.1) a χ (v - τ) *
          primePolynomial t X 1 ((2 : ℝ) ^ i.2) a χ (v - τ)‖) ≤ C := by
  classical
  let a' : ArithmeticSequence := fun n =>
    if (n : ℝ) ≤ SpScaleSpec.L X ^ (t.B + 1) then a n else 0
  have ha' : PrimeCoefficientsBounded a' := by
    intro p hp
    by_cases hb : (p : ℝ) ≤ SpScaleSpec.L X ^ (t.B + 1)
    · simpa [a', hb] using (hr.2 p hp hb).1
    · simp [a', hb]
  have hpoly (j : Fin 2) (U : ℝ) (ψ : DirichletCharacter ℂ Q) (v : ℝ) :
      primePolynomial t X j U a' ψ v = primePolynomial t X j U a ψ v := by
    unfold primePolynomial
    apply Finset.sum_congr rfl
    intro p hp
    have hup := (band_bounds (band_parameters ht) hL (Finset.mem_filter.mp hp).1).2.2
    have hcut := hup.trans (Real.rpow_le_rpow_of_exponent_le hL (by linarith : t.B ≤ t.B + 1))
    simp [a', hcut]
  have hset (ψ : DirichletCharacter ℂ Q) :
      exceptionalFrequencies t X Y a' ψ = exceptionalFrequencies t X Y a ψ := by
    unfold exceptionalFrequencies
    simp_rw [hpoly]
  let := Fintype.ofFinite (DirichletCharacter ℂ Q)
  let J := fun ψ : DirichletCharacter ℂ Q =>
    ∑ k₁ ∈ dyadicBlocks t X 0, ∑ k₂ ∈ dyadicBlocks t X 1,
      ∫ v in exceptionalFrequencies t X Y a' ψ,
        ‖primePolynomial t X 0 ((2 : ℝ) ^ k₁) a' ψ v *
          primePolynomial t X 1 ((2 : ℝ) ^ k₂) a' ψ v‖
  have hsingle : J χ ≤ BandMassSpec.jointMass t X Y a' Q :=
    Finset.single_le_sum (f := J)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        integral_nonneg fun _ => norm_nonneg _) (Finset.mem_univ χ)
  refine le_trans ?_ (hsingle.trans (hm a' ha'))
  rw [Finset.sum_product]
  dsimp only [J]
  simp_rw [hset, hpoly]
  refine Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum fun k₂ _ => ?_
  let f : ℝ → ℝ := fun v =>
    ‖primePolynomial t X 0 ((2 : ℝ) ^ k₁) a χ v *
      primePolynomial t X 1 ((2 : ℝ) ^ k₂) a χ v‖
  simpa only [sub_eq_add_neg] using
    ((measurePreserving_add_right volume (-τ)).setIntegral_preimage_emb
      ((Homeomorph.addRight (-τ)).isClosedEmbedding.measurableEmbedding)
      f (exceptionalFrequencies t X Y a χ)).le


set_option maxHeartbeats 2200000 in
/-- Perron inversion with the adopted exceptional set and terminal parameters. -/
theorem retained_formula_conditional
    (hBandMass : BandMassSpec.bandMassStatement)
    (hBandLower : BandMassSpec.bandMassLowerStatement) :
    PerronErrorSpec.retainedFormulaStatement := by
  classical
  intro t X Y h P ν r a κ ht hr hκ hlong
  obtain ⟨cp, hcp, hper⟩ := Perron.truncated_formula
  obtain ⟨cs, hcs, hsq⟩ := OrdinarySquare.ordinaryMeanSquare
  obtain ⟨ce, hce, heng⟩ := Gshort.shortEnergyOn 1 (5 / 2) zero_lt_one (by norm_num)
  have heng' := fun X h U V b hh hX hU hV hc hb ht => by
    simpa only [one_mul] using heng X h U V b hh hX hU hV hc hb ht
  have ht' := TransferData.terminalData_to_companion atTop t X Y h P ν ht
  obtain ⟨D, hD, hscales⟩ := terminal_perron_scales t X Y h ht'.1 ht'.2.1
  obtain ⟨D₀, hD₀, hYrange⟩ := ht.2.1.2.1
  have hX := ht.2.1.1
  have hm := terminal_long_moment_sums SpWeight.longMoments t X Y h P ν ht' D hD
  obtain ⟨_, M, _, hM₀, hmasses⟩ := band_mass_pair_bounds SpWeight.harmonicMass t ht'.1
  obtain ⟨cj, X₀, hcj, _, hjoint⟩ := hBandMass t ht.1 D₀ hD₀
  obtain ⟨X₁, _, hlower⟩ := hBandLower t ht.1
  let m₁min := Real.log (t.B₁ / t.b₁) / 2
  let m₂min := Real.log (t.B / t.b₂) / 2
  obtain ⟨hg, hC, _, hb, _, h₁, h₂, h₃, hB, _⟩ := ht.1
  have hb₁ : 0 < t.b₁ := by
    norm_num [TransferDataSpec.G₀, G₀, OrdinaryV89.rho0] at hb
    linarith
  have hb₂ : 0 < t.b₂ := by linarith
  have hm₁min : 0 < m₁min := div_pos
    (Real.log_pos ((lt_div_iff₀ hb₁).2 (by simpa using h₁))) (by norm_num)
  have hm₂min : 0 < m₂min := div_pos
    (Real.log_pos ((lt_div_iff₀ hb₂).2 (by simpa using h₃))) (by norm_num)
  have hB : 0 < t.B := by linarith
  obtain ⟨cb, hcb, hcof⟩ := CofactorBound.cofactor_bound t X Y h P ν r κ ht
    (hr.mono fun j hj => ⟨a j, hj⟩) hκ hlong
  have hrecomb := CofactorBound.recombination t X Y h P ν r a ht hr
  have hsecond := CofactorBound.second_majorant t X Y h P ν r a ht hr
  let R := t.B / Real.log 2 + 1
  have hR : 0 < R := by
    dsimp [R]
    have := div_pos hB (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    linarith
  let qmax := ((2 * Real.pi) * (m₁min * m₂min))⁻¹
  let Cend := 16 * (1536 * cp) ^ 2 * (3 + Real.log 17) ^ 2 * 16
  let Cblock := ce * cs * 4096 * M ^ 2 * 2
  let Ccomp := qmax ^ 2 * R ^ 4 * Cblock
  let Ctail := qmax ^ 2 * (6 * cb * cj) ^ 2 * (3 / 2)
  have hpip : 0 < 2 * Real.pi := by positivity
  have hqmax : 0 < qmax := by dsimp [qmax]; positivity
  have hCend : 0 ≤ Cend := by dsimp [Cend]; positivity
  have hCblock : 0 ≤ Cblock := by dsimp [Cblock]; positivity
  have hCcomp : 0 ≤ Ccomp := by dsimp [Ccomp]; positivity
  have hCtail : 0 ≤ Ctail := by dsimp [Ctail]; positivity
  refine ⟨3 * (Cend + Ccomp + Ctail) + 1, by positivity, ?_⟩
  filter_upwards [hscales, hm, hX.eventually hmasses, hX.eventually_ge_atTop X₀,
    hX.eventually (eventually_atTop.2 ⟨X₁, hlower⟩), hYrange,
    hcof, hrecomb, hsecond, hr] with j hjScale hjMoment hmj hjX₀ hjlower hjY hBv hRec hSec hrj
  intro Q _ hQ χ d hd hdL τ hτ
  let Xj := X j
  let Yj := Y j
  let L := SpScaleSpec.L Xj
  let l := pieceLength t Xj (h j)
  let T := Yj / (d : ℝ)
  let δ := l / (d : ℝ)
  let Ω := exceptionalFrequencies t Xj Yj (a j) χ
  let F := (fun v : ℝ => v - τ) ⁻¹' Ω
  let I := Icc (-T) T
  let S := Icc T ((5 / 2) * T)
  let s := (dyadicBlocks t Xj 0) ×ˢ (dyadicBlocks t Xj 1)
  let m₁ := mass t Xj 0
  let m₂ := mass t Xj 1
  let q := ((2 * Real.pi : ℂ) * ((m₁ : ℂ) * (m₂ : ℂ)))⁻¹
  let q₀ := ((m₁ : ℂ) * (m₂ : ℂ))⁻¹
  let coeff : ArithmeticSequence := fun n =>
    recombinedCoeff t Xj Yj (P j) (ν j) d Q (r j) (a j) n * characterSequence χ n
  let A (i : ℕ × ℕ) (v : ℝ) := primePolynomial t Xj 0 ((2 : ℝ) ^ i.1) (a j) χ (v - τ)
  let A' (i : ℕ × ℕ) (v : ℝ) := primePolynomial t Xj 1 ((2 : ℝ) ^ i.2) (a j) χ (v - τ)
  let B (i : ℕ × ℕ) (v : ℝ) :=
    cofactorPolynomial t (P j) (ν j) (cofactorScale Yj ((2 : ℝ) ^ i.1) ((2 : ℝ) ^ i.2))
      d (r j) χ (v - τ)
  let G (i : ℕ × ℕ) (v : ℝ) := A i v * A' i v * B i v
  let e₀ := fun z => finitePiece ⌊16 * T⌋₊ (fun n => coeff n * archimedeanTwist τ n) δ z -
    truncatedIntegral ⌊16 * T⌋₊ coeff T τ δ z
  let e₁ := fun z => q * ∑ i ∈ s, ∫ v in I \ F, G i v * shortKernel z δ v
  let e₂ := fun z => q * ∑ i ∈ s, ∫ v in F \ I, G i v * shortKernel z δ v
  let H := T * δ ^ 2 * L ^ (-G₀ t.C)
  obtain ⟨hL, hXj, hYj, hYj2, hScale⟩ := hjScale
  have hL₁ : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hd₁ : 1 ≤ (d : ℝ) := by exact_mod_cast hd.1
  have hdp : 0 < (d : ℝ) := by positivity
  obtain ⟨hT, hδ, hδT, hδpow, hZ⟩ := hScale d hd₁ hdL
  obtain ⟨hδB, hδEnd, hδTail⟩ := piece_scale_savings ht'.1 hL₁ hδpow
  have hTp : 0 < T := by linarith
  have hδp : 0 ≤ δ := by linarith
  have hYp : 0 < Yj := by linarith
  have hTX : T ≤ Xj ^ 2 := (div_le_self hYp.le hd₁).trans hYj2
  have hq : ‖q‖ ≤ qmax := by
    obtain ⟨hmin₁, hmin₂, hp₁, hp₂⟩ := hjlower
    dsimp [q, qmax]
    norm_cast
    rw [norm_inv, norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Real.norm_of_nonneg Real.pi_pos.le,
      Real.norm_of_nonneg hp₁.le, Real.norm_of_nonneg hp₂.le]
    exact inv_anti₀ (by positivity)
      (mul_le_mul_of_nonneg_left (mul_le_mul hmin₁ hmin₂ hm₂min.le hp₁.le) hpip.le)
  obtain ⟨hpoly, hcoeff, hMaj, hSupp⟩ := hRec Q hQ χ d hd hdL
  have hSupport (n : ℕ) (hn : coeff n ≠ 0) : (n : ℝ) ∈ Icc (T / 8) (16 * T) :=
    hSupp n hn
  have hMaj' : (∑ n ∈ initialSegment ⌊16 * T⌋₊, ‖coeff n‖ ^ 2) ≤ 16 * T * L := by
    obtain ⟨hz₁, hz₂⟩ := hZ 1 16 le_rfl (Real.one_le_rpow hL₁ hB.le) (by norm_num) le_rfl
    simp only [div_one] at hz₁ hz₂
    refine (Finset.sum_le_sum fun n hn => pow_le_pow_left₀ (norm_nonneg _) (hMaj n) 2).trans ?_
    exact (hjMoment (16 * T) hz₁ hz₂).1
  have hE₀ := endpoint_error_energy cp hcp.le hper hT hδp hδT coeff τ hSupport
  have hEnd : (∫ z in S, ‖e₀ z‖ ^ 2) ≤ Cend * H := by
    refine hE₀.2.trans ?_
    have hlog := log_endpoint hT hXj hTX hL₁
    calc
      _ ≤ 16 * (1536 * cp) ^ 2 * ((3 + Real.log 17) ^ 2 * L ^ 2) * (16 * T * L) := by gcongr
      _ = Cend * T * L ^ 3 := by dsimp [Cend]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hδEnd (by positivity : 0 ≤ Cend * T)).trans_eq
        (by dsimp [H]; ring)
  have hEm : MeasurableSet Ω := exceptional_measurable t Xj Yj (a j) χ
  have hFm : MeasurableSet F := hEm.preimage (continuous_id.sub continuous_const).measurable
  let V := Yj ^ (t.C₁ + 3)
  have hFsub : F ⊆ Icc (-V + τ) (V + τ) := by
    intro v hv
    have hv' : |v - τ| ≤ V := hv.1
    obtain ⟨hlow, hhigh⟩ := abs_le.mp hv'
    exact ⟨by linarith, by linarith⟩
  have hAc (i : ℕ × ℕ) : Continuous (A i) :=
    (continuous_primePolynomial t Xj _ 0 (a j) χ).comp (continuous_id.sub continuous_const)
  have hA'c (i : ℕ × ℕ) : Continuous (A' i) :=
    (continuous_primePolynomial t Xj _ 1 (a j) χ).comp (continuous_id.sub continuous_const)
  have hBc (i : ℕ × ℕ) : Continuous (B i) :=
    (continuous_cofactorPolynomial t (P j) (ν j) _ d (r j) χ).comp
      (continuous_id.sub continuous_const)
  have hGc (i : ℕ × ℕ) : Continuous (G i) := ((hAc i).mul (hA'c i)).mul (hBc i)
  have hcof' (i : ℕ × ℕ) (hi : i ∈ s) (v : ℝ) (hv : v ∈ F) : ‖B i v‖ ≤ cb := by
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_product.mp hi
    exact (hBv Q hQ χ d hd hdL _ hi₁ _ hi₂ (v - τ) hv.1).trans
      (mul_le_of_le_one_right hcb.le (Real.rpow_le_one_of_one_le_of_nonpos hL₁ (by linarith)))
  have hheight : ∀ v ∈ I, |v - τ| ≤ V := by
    intro v hv
    have hvT : |v| ≤ T := abs_le.mpr hv
    have hC₁ : 2 ≤ t.C₁ := ht.1.2.2.1
    have hT' : T ≤ Yj := div_le_self hYp.le hd₁
    have hy : Yj ≤ Yj ^ t.C₁ := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (show 1 ≤ Yj by linarith) (show 1 ≤ t.C₁ by linarith)
    have hpow : 2 ≤ Yj ^ (3 : ℝ) := by
      rw [show Yj ^ (3 : ℝ) = Yj ^ (3 : ℕ) from Real.rpow_natCast Yj 3]
      nlinarith [mul_nonneg (show 0 ≤ Yj - 2 by linarith) (sq_nonneg Yj)]
    calc
      _ ≤ |v| + |τ| := abs_sub _ _
      _ ≤ 2 * Yj ^ t.C₁ := by linarith
      _ ≤ V := by dsimp [V]; rw [Real.rpow_add hYp]; nlinarith [Real.rpow_pos_of_pos hYp t.C₁]
  have hblockBound (i : ℕ × ℕ) (hi : i ∈ s) :
      (∫ z in S, ‖∫ v in I \ F, G i v * shortKernel z δ v‖ ^ 2) ≤
        Cblock * T * δ ^ 2 * (L * (primeMin t Xj ^ (-ν₀)) ^ 2) := by
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_product.mp hi
    let U := (2 : ℝ) ^ i.1
    let M' := 8 * T / U
    have hU : 1 ≤ U := one_le_pow₀ (by norm_num)
    have hUp : 0 < U := zero_lt_one.trans_le hU
    have hU' := terminal_block_upper ht'.1 Xj hL₁ 0 i.1 hi₁
    have hM' : 0 < M' := by positivity
    have hUδ : U ≤ δ := hU'.trans hδB
    let b : ArithmeticSequence := fun n =>
      secondCoeff t Xj Yj (P j) (ν j) d Q (r j) (a j) i.1 i.2 n * characterSequence χ n
    obtain ⟨hpoly', hmaj', hsup'⟩ := hSec Q hQ χ d hd hdL i.1 hi₁ i.2 hi₂
    have hscale : Yj / ((d : ℝ) * U) = T / U := by dsimp [T]; rw [div_div]
    rw [hscale, show 8 * (T / U) = M' by dsimp [M']; ring] at hpoly'
    rw [hscale] at hsup'
    have hcoef (v : ℝ) : A' i v * B i v = finitePolynomial ⌊M'⌋₊ b (v - τ) := by
      simpa only [A', B, U, finitePolynomial, b, LocalUniformity.characterTwist, mul_assoc] using hpoly' (v - τ)
    have hWsum : (∑ n ∈ initialSegment ⌊M'⌋₊,
        (W₀ t (P j) (ν j) n * bandMark t Xj 1 n) ^ 2) ≤ M' * L := by
      exact (hjMoment M' (hZ U 8 hU hU' (by norm_num) (by norm_num)).1
        (hZ U 8 hU hU' (by norm_num) (by norm_num)).2).2
    have hcoeff₂ : (∑ n ∈ initialSegment ⌊M'⌋₊, ‖b n / (n : ℂ)‖ ^ 2) ≤
        4096 * m₂ ^ 2 * L / M' := by
      apply supported_coeff_square M' m₂ L hM' b _ _ _ hWsum
      · intro n
        simpa only [b, m₂, mul_assoc, mul_left_comm] using hmaj' n
      · intro n hn
        have hw := (hsup' n hn).1
        change T / U / 8 ≤ ↑n at hw
        convert hw using 1
        dsimp [M']
        ring
    have hsmall (v : ℝ) (hv : v ∈ I \ F) :
        ‖A i v‖ ≤ primeMin t Xj ^ (-ν₀) :=
      le_of_not_ge fun hlarge => hv.2 ⟨hheight v hv.1, i.1, hi₁, hlarge⟩
    have Hraw := block_complement_energy (X := T) (Q' := T) (τ := τ) cs ce hsq heng' hδ (by linarith) hM'
      hcs.le (Real.rpow_nonneg (Real.rpow_nonneg hLp.le _) _) b
      (measurableSet_Icc.diff hFm) sdiff_subset (hAc i) hsmall
    have hfactor (v : ℝ) : A i v * finitePolynomial ⌊M'⌋₊ b (v - τ) = G i v := by
      rw [← hcoef]
      exact (mul_assoc ..).symm
    simp_rw [hfactor] at Hraw
    rw [intervalIntegral.integral_of_le (show T ≤ (5 / 2) * T by linarith),
      ← integral_Icc_eq_integral_Ioc] at Hraw
    have Hraw' := (inv_mul_le_iff₀ hTp).1 Hraw
    refine Hraw'.trans ?_
    have hTdiv : T ≤ δ * M' := by
      rw [show δ * M' = (δ * 8 * T) / U by dsimp [M']; ring]
      rw [le_div_iff₀ hUp]
      calc
        _ ≤ δ * T := by
          simpa only [mul_comm] using mul_le_mul_of_nonneg_right hUδ hTp.le
        _ ≤ _ := by nlinarith [mul_nonneg hδp hTp.le]
    have hminor : δ ^ 2 * M' + T * δ ≤ 2 * δ ^ 2 * M' := by
      nlinarith [mul_le_mul_of_nonneg_right hTdiv hδp]
    have hm₂p : 0 < m₂ := hjlower.2.2.2
    have hcoeff' : (∑ n ∈ initialSegment ⌊M'⌋₊, ‖b n / (n : ℂ)‖ ^ 2) ≤
        4096 * M ^ 2 * L / M' := by
      refine hcoeff₂.trans ?_
      gcongr
      exact hmj.2.2.2
    calc
      _ ≤ T * (ce * ((primeMin t Xj ^ (-ν₀)) ^ 2 * cs * (4096 * M ^ 2 * L / M')) *
          (2 * δ ^ 2 * M')) := by
        have hc := mul_le_mul_of_nonneg_left hcoeff'
          (mul_nonneg (sq_nonneg (primeMin t Xj ^ (-ν₀))) hcs.le)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_left hc hce) hminor
            (by positivity) (by positivity)) hTp.le
      _ = _ := by dsimp [Cblock]; field_simp [hM'.ne']
  have hElc (i : ℕ × ℕ) : ContinuousOn (fun z => ∫ v in I \ F, G i v * shortKernel z δ v) S :=
    (continuousOn_setKernel (hGc i) (measurableSet_Icc.diff hFm) sdiff_subset hδp hTp).mono
      (fun _ hz => hz.1)
  have hEs := square_energy_sum s (fun i z => ∫ v in I \ F, G i v * shortKernel z δ v) S
    (fun i _ => ((hElc i).norm.pow 2).integrableOn_Icc)
    (fun i _ => (hElc i).aestronglyMeasurable measurableSet_Icc)
  have hE₁ := square_energy_scaled q S hEs.1
  have hmcard : (s.card : ℝ) ≤ (R * L) ^ 2 := by
    rw [Finset.card_product, Nat.cast_mul, pow_two]
    exact mul_le_mul (terminal_block_count ht'.1 Xj hL₁ 0) (terminal_block_count ht'.1 Xj hL₁ 1)
      (by positivity) (by positivity)
  have hComp : (∫ z in S, ‖e₁ z‖ ^ 2) ≤ Ccomp * H := by
    have hsum := Finset.sum_le_sum (fun i hi => hblockBound i hi)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hval := hEs.2.trans (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (s.card : ℝ)))
    rw [hE₁.2]
    have hsave := minor_arc_saving ht.1 hL₁
    calc
      _ ≤ qmax ^ 2 * ((s.card : ℝ) * ((s.card : ℝ) *
          (Cblock * T * δ ^ 2 * (L * (primeMin t Xj ^ (-ν₀)) ^ 2)))) := by
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hq 2) hval
          (integral_nonneg fun _ => sq_nonneg _) (by positivity)
      _ ≤ qmax ^ 2 * (((R * L) ^ 2) * (((R * L) ^ 2) *
          (Cblock * T * δ ^ 2 * (L * (primeMin t Xj ^ (-ν₀)) ^ 2)))) := by gcongr
      _ = Ccomp * T * δ ^ 2 * (L ^ 5 * (primeMin t Xj ^ (-ν₀)) ^ 2) := by dsimp [Ccomp]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hsave (by positivity : 0 ≤ Ccomp * T * δ ^ 2)).trans_eq
        (by dsimp [H]; ring)
  have hmass : (∑ i ∈ s, ∫ v in F, ‖A i v * A' i v‖) ≤ cj :=
    character_mass t ht'.1 hL₁ χ (r j) (a j) hrj
      (fun a' ha' => (hjoint Xj Yj hjX₀ hjY.1 hjY.2 Q hQ.2 a' ha').1) τ
  have hE₂raw := tail_energy s (fun i v => A i v * A' i v) B
    (fun i _ => (hAc i).mul (hA'c i)) (fun i _ => hBc i) hFm hFsub hδp hδT hTp
    hcb.le hcj.le hcof' hmass
  have hE₂ := square_energy_scaled q S hE₂raw.2.1
  have hTail : (∫ z in S, ‖e₂ z‖ ^ 2) ≤ Ctail * H := by
    rw [hE₂.2]
    calc
      _ ≤ qmax ^ 2 * ((6 * cb * cj) ^ 2 * ((3 / 2) * T)) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hq 2) hE₂raw.2.2
          (integral_nonneg fun _ => sq_nonneg _) (by positivity)
      _ = Ctail * T := by dsimp [Ctail]; ring
      _ ≤ _ := by
        simpa only [mul_one, H, mul_assoc] using
          mul_le_mul_of_nonneg_left hδTail (by positivity : 0 ≤ Ctail * T)
  have h₀m : AEStronglyMeasurable e₀ (volume.restrict S) :=
    (measurable_finitePiece _ _ _).aestronglyMeasurable.sub
      (((continuousOn_truncatedIntegral _ _ _ hTp hδp).mono
        (show S ⊆ Ici T from fun _ hz => hz.1)).aestronglyMeasurable measurableSet_Icc)
  have h₁m : AEStronglyMeasurable e₁ (volume.restrict S) :=
    ((continuousOn_finsetSum s fun i _ => hElc i).const_mul q).aestronglyMeasurable measurableSet_Icc
  have h₂m : AEStronglyMeasurable e₂ (volume.restrict S) :=
    (hE₂raw.1.const_mul q).aestronglyMeasurable measurableSet_Icc
  let e := fun z => e₀ z + e₁ z - e₂ z
  obtain ⟨heI, he⟩ := square_energy_three e₀ e₁ e₂ S h₀m h₁m h₂m hE₀.1 hE₁.1 hE₂.1
  have hErr₀ : (∫ z in S, ‖e z‖ ^ 2) ≤ (3 * (Cend + Ccomp + Ctail)) * H := by
    refine he.trans ((mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hEnd hComp) hTail) (by norm_num)).trans_eq ?_)
    ring
  obtain ⟨hResI, hRes⟩ := square_energy_div_argument hYp.le hdp heI
  refine ⟨fun x => e (x / (d : ℝ)), hResI, ?_, ?_⟩
  · intro x hx
    have hxT : T ≤ x / (d : ℝ) := div_le_div_of_nonneg_right hx.1 hdp.le
    have hxT' : x / (d : ℝ) ≤ (5 / 2) * T := by
      rw [show (5 / 2) * T = (5 * Yj / 2) / (d : ℝ) by dsimp [T]; ring]
      exact div_le_div_of_nonneg_right hx.2 hdp.le
    have hxl : (x + l) / (d : ℝ) ≤ 3 * T := by
      rw [add_div]
      linarith
    have hf (n : ℕ) (hn : ⌊16 * T⌋₊ < n) :
        coeff n * archimedeanTwist τ n = 0 := by
      have h0 : coeff n = 0 := by
        by_contra h
        exact (Nat.not_le_of_gt hn) ((Nat.le_floor_iff (show 0 ≤ 16 * T by positivity)).2 (hSupport n h).2)
      simp [h0]
    have hfEq := finitePiece_eq ⌊16 * T⌋₊ (fun n => coeff n * archimedeanTwist τ n)
      hf (hTp.le.trans hxT) hδp
    rw [← add_div] at hfEq
    have hpiece := pieceSum_from_coefficients t Xj Yj (P j) (ν j) (r j) (a j) χ d τ x l
      hxT hxl hcoeff
    rw [← hfEq] at hpiece
    have hpoly' (v : ℝ) : finitePolynomial ⌊16 * T⌋₊ coeff (v - τ) = q₀ * ∑ i ∈ s, G i v := by
      rw [Finset.sum_product]
      unfold finitePolynomial
      simpa only [A, A', B, G, coeff, LocalUniformity.characterTwist, mul_assoc] using (hpoly (v - τ)).symm
    have htrunc₀ :
        truncatedIntegral ⌊16 * T⌋₊ coeff T τ δ (x / (d : ℝ)) =
          q * ∫ v in -T..T, (∑ i ∈ s, G i v) * shortKernel (x / (d : ℝ)) δ v := by
      unfold truncatedIntegral
      simp_rw [hpoly', mul_assoc, intervalIntegral.integral_const_mul]
      dsimp [q, q₀]
      rw [show (↑(2 * Real.pi) : ℂ) = (2 : ℂ) * (Real.pi : ℂ) by push_cast; rfl,
        div_eq_mul_inv]
      simp only [mul_inv_rev]
      ring
    have hret : PerronErrorSpec.retainedIntegral t Xj Yj (P j) (ν j) (r j) (a j) χ d τ x l =
        q * ∑ i ∈ s, ∫ v in F, G i v * shortKernel (x / (d : ℝ)) δ v := by
      unfold PerronErrorSpec.retainedIntegral
      rw [Finset.sum_product]
      congr 1
      apply Finset.sum_congr rfl
      intro k₁ hk₁
      apply Finset.sum_congr rfl
      intro k₂ hk₂
      let f : ℝ → ℂ := fun v =>
        primePolynomial t Xj 0 ((2 : ℝ) ^ k₁) (a j) χ v *
        primePolynomial t Xj 1 ((2 : ℝ) ^ k₂) (a j) χ v *
        cofactorPolynomial t (P j) (ν j)
          (cofactorScale Yj ((2 : ℝ) ^ k₁) ((2 : ℝ) ^ k₂)) d (r j) χ v *
        shortKernel (x / (d : ℝ)) δ (v + τ)
      symm
      convert translate_setIntegral f Ω (-τ) using 2;
        ext v; simp [f, G, A, A', B, sub_eq_add_neg]
    have hspl := truncated_minus_retained s G (fun i _ => hGc i) hFm hFsub hδp hTp.le
      (x / (d : ℝ))
    have heq : truncatedIntegral ⌊16 * T⌋₊ coeff T τ δ (x / (d : ℝ)) -
        PerronErrorSpec.retainedIntegral t Xj Yj (P j) (ν j) (r j) (a j) χ d τ x l =
          e₁ (x / (d : ℝ)) - e₂ (x / (d : ℝ)) := by
      rw [htrunc₀, hret, ← mul_sub, hspl, mul_sub]
    change LocalUniformity.PerronError.pieceSum t Xj (P j) (ν j) (r j) χ d τ x l =
      PerronErrorSpec.retainedIntegral t Xj Yj (P j) (ν j) (r j) (a j) χ d τ x l + e (x / (d : ℝ))
    rw [hpiece]
    dsimp only [e, e₀]
    linear_combination heq
  · rw [hRes]
    have hRes' := mul_le_mul_of_nonneg_left hErr₀ hdp.le
    refine hRes'.trans ?_
    have hδle : δ ≤ l := div_le_self (by
      have : l = δ * (d : ℝ) := ((div_eq_iff hdp.ne').mp (show l / (d : ℝ) = δ from rfl))
      rw [this]
      positivity) hd₁
    have hTd : (d : ℝ) * T = Yj := by dsimp [T]; field_simp
    calc
      _ = (3 * (Cend + Ccomp + Ctail)) * Yj * δ ^ 2 * L ^ (-G₀ t.C) := by
        dsimp [H]
        rw [← hTd]
        ring
      _ ≤ _ := by gcongr; linarith


end
end OrdinaryV89.PerronError

noncomputable def _root_.«OrdinaryV89».«PerronError».«pieceSum» : _root_.«OrdinaryV89».«PerronErrorSpec».«pieceSumType» :=
  @_root_.«OrdinaryV89».«PerronError».«pieceSum_conditional»
noncomputable def _root_.«OrdinaryV89».«PerronError».«retainedIntegral» : _root_.«OrdinaryV89».«PerronErrorSpec».«retainedIntegralType» :=
  @_root_.«OrdinaryV89».«PerronError».«retainedIntegral_conditional»
theorem _root_.«OrdinaryV89».«PerronError».«retained_formula» : _root_.«OrdinaryV89».«PerronErrorSpec».«retainedFormulaStatement» :=
  @_root_.«OrdinaryV89».«PerronError».«retained_formula_conditional» (@_root_.«OrdinaryV89».«BandMass».«bandMass») (@_root_.«OrdinaryV89».«BandMass».«bandMassLower»)
