import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.RetainedMain
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CofactorBound
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.DisjointError
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.BandMass
open Filter LocalUniformity MeasureTheory Set
open scoped BigOperators

namespace OrdinaryV89.RetainedMain

open RetainedMainSpec
open TransferDataSpec (L dyadicBlocks mass primePolynomial exceptionalFrequencies)
open TerminalDataSpec (cofactorPolynomial cofactorScale IsRemainder pieceLength)
open private continuous_kernel mem_smallDivisors from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.DisjointError
open private continuous_primePolynomial from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.Mass

noncomputable section
open Classical
local instance (Q : ℕ) [NeZero Q] : Fintype (DirichletCharacter ℂ Q) := Fintype.ofFinite _

private theorem clipped_joint_mass (hMass : BandMassSpec.bandMassStatement)
    {t : TerminalParameters} (ht : TransferDataSpec.IsAdmissible t) {E : ℝ} (hE : 0 ≤ E) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧
      ∀ X Y : ℝ, X₀ ≤ X → 1 ≤ L X →
        L X ^ (-E) ≤ Y / X → Y / X ≤ L X ^ E →
        ∀ (Q : ℕ) [NeZero Q], (Q : ℝ) ≤ L X ^ t.C →
          ∀ r a : ArithmeticSequence, IsRemainder t X r a →
            BandMassSpec.jointMass t X Y a Q / (mass t X 0 * mass t X 1) ≤ C := by
  obtain ⟨C, X₀, hC, hX₀, hb⟩ := hMass t ht E hE
  refine ⟨C, X₀, hC, hX₀, ?_⟩
  intro X Y hX hL hy₁ hy₂ Q _ hQ r a ha
  let a' : ArithmeticSequence := fun p =>
    if (p : ℝ) ≤ L X ^ (t.B + 1) then a p else 0
  have ha' : TerminalDataSpec.PrimeCoefficientsBounded a' := by
    intro p hp
    dsimp only [a']
    split_ifs with hpR
    · exact (ha.2 p hp hpR).1
    · simp
  obtain ⟨_, _, _, _, _, _, hB₁, hb₂, _⟩ := ht
  have hpoly (i : Fin 2) (U : ℝ) (χ : DirichletCharacter ℂ Q) (v : ℝ) :
      primePolynomial t X i U a' χ v = primePolynomial t X i U a χ v := by
    apply Finset.sum_congr rfl
    intro p hp
    have hp := (Finset.mem_filter.mp hp).1
    have hpB : (p : ℝ) ≤ L X ^ t.B := by
      fin_cases i
      · exact ((TransferData.mem_firstBand t X p).mp hp).2.2.trans
          (Real.rpow_le_rpow_of_exponent_le hL (hB₁.trans hb₂).le)
      · exact ((TransferData.mem_secondBand t X p).mp hp).2.2
    have hpR := hpB.trans (Real.rpow_le_rpow_of_exponent_le hL (by linarith : t.B ≤ t.B + 1))
    simp only [a', ite_eq_left hpR]
  have hset (χ : DirichletCharacter ℂ Q) :
      exceptionalFrequencies t X Y a' χ = exceptionalFrequencies t X Y a χ := by
    simp only [exceptionalFrequencies, hpoly]
  simpa only [BandMassSpec.jointMass, hset, hpoly] using (hb X Y hX hy₁ hy₂ Q hQ a' ha').2

private theorem recombined_norm {Q : ℕ} [NeZero Q] (Ω : Finset ℝ)
    (c : ZMod Q → ℝ → ℂ) (hc : TerminalDataSpec.IsPieceSpectrum Ω c)
    (d : ℕ) (hd : 0 < d) (χ : DirichletCharacter ℂ Q) {x l : ℝ}
    (hx : 0 < x) (hl : 0 ≤ l) (v : ℝ) :
    ‖∑ τ ∈ Ω, (archimedeanTwist τ d * PiecesSpec.coefficient c d χ τ) *
      GshortSpec.shortKernel (x / (d : ℝ)) (l / (d : ℝ)) (v + τ)‖ ≤ l / (d : ℝ) := by
  rw [DisjointError.kernelRecombination Ω c d χ x l v hd hx hl]
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hphase (u : ℝ) :
      ‖Complex.exp ((v : ℂ) * Complex.I * (Real.log u : ℂ))‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hi : ‖∫ u in x..x+l, Complex.exp ((v : ℂ) * Complex.I * (Real.log u : ℂ)) *
        PiecesSpec.characterCoefficient Ω c d χ u‖ ≤ l := by
    simpa only [add_sub_cancel_left, one_mul, abs_of_nonneg hl] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := 1) (a := x) (b := x+l) (by
          intro u hu
          rw [uIoc_of_le (le_add_of_nonneg_right hl)] at hu
          rw [norm_mul, hphase, one_mul]
          exact (Pieces.coefficient_bounds Ω c hc d χ).2.1 u (hx.trans hu.1)))
  have hdPhase : ‖archimedeanTwist (-v) d‖ = 1 := by
    change ‖Complex.exp (((-v : ℝ) : ℂ) * Complex.I * (Real.log (d : ℝ) : ℂ))‖ = 1
    rw [Complex.ofReal_neg, neg_mul, neg_mul, Complex.exp_neg, norm_inv, hphase, inv_one]
  rw [norm_mul, norm_mul, norm_inv, ← Complex.ofReal_natCast, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hd', hdPhase, mul_one, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hd'.le)

private theorem integral_sum_mul {ι : Type*} (s : Finset ι) (b : ι → ℂ)
    (H : ι → ℝ → ℂ) (hH : ∀ i ∈ s, Continuous (H i))
    (f : ℝ → ℂ) (hf : Continuous f) {E : Set ℝ} {V : ℝ}
    (hE : E ⊆ Icc (-V) V) :
    (∑ i ∈ s, b i * ∫ v in E, f v * H i v) =
      ∫ v in E, f v * ∑ i ∈ s, b i * H i v := by
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum]
  · congr 1
    funext v
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro i hi
    exact (continuous_const.mul (hf.mul (hH i hi))).integrableOn_Icc.mono_set hE

private theorem continuous_cofactor (t : TerminalParameters) (P Z : ℝ) (ν : ℕ → ℝ)
    (d : ℕ) (r : ArithmeticSequence) {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) :
    Continuous (cofactorPolynomial t P ν Z d r χ) := by
  change Continuous (fun v => cofactorPolynomial t P ν Z d r χ v)
  simp only [cofactorPolynomial, LocalUniformity.characterTwist, LocalUniformity.archimedeanTwist]
  fun_prop

private theorem retainedIntegral_sum {ι : Type*} (s : Finset ι)
    (t : TerminalParameters) (X Y P : ℝ) (ν : ℕ → ℝ) (r a : ArithmeticSequence)
    {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) (d : ℕ) (b : ι → ℂ)
    (H : ι → ℝ → ℂ) (hH : ∀ i ∈ s, Continuous (H i)) :
    (∑ i ∈ s, b i * retainedIntegral t X Y P ν r a χ d (H i)) =
      retainedIntegral t X Y P ν r a χ d (fun v => ∑ i ∈ s, b i * H i v) := by
  unfold retainedIntegral
  simp_rw [mul_left_comm (b _), ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k₁ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k₂ _
  simp_rw [← Finset.mul_sum]
  refine integral_sum_mul s b H hH (fun v =>
    primePolynomial t X 0 ((2 : ℝ) ^ k₁) a χ v *
    primePolynomial t X 1 ((2 : ℝ) ^ k₂) a χ v *
    cofactorPolynomial t P ν (cofactorScale Y ((2 : ℝ) ^ k₁) ((2 : ℝ) ^ k₂)) d r χ v)
    (((continuous_primePolynomial ..).mul (continuous_primePolynomial ..)).mul
      (continuous_cofactor ..)) (V := Y ^ (t.C₁ + 3)) ?_
  intro v hv
  exact abs_le.mp hv.1

private theorem continuous_band_norm (t : TerminalParameters) (X : ℝ) (a : ArithmeticSequence)
    {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) (k₁ k₂ : ℕ) :
    Continuous fun v =>
      ‖primePolynomial t X 0 ((2 : ℝ) ^ k₁) a χ v *
        primePolynomial t X 1 ((2 : ℝ) ^ k₂) a χ v‖ :=
  ((continuous_primePolynomial ..).mul (continuous_primePolynomial ..)).norm

private theorem retainedIntegral_majorant (t : TerminalParameters) (X Y P : ℝ) (ν : ℕ → ℝ)
    (r a : ArithmeticSequence) {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (d : ℕ) (H : ℝ → ℂ) {A B : ℝ} (hA : 0 ≤ A)
    (hH : ∀ v ∈ exceptionalFrequencies t X Y a χ, ‖H v‖ ≤ B)
    (hC : ∀ k₁ ∈ dyadicBlocks t X 0, ∀ k₂ ∈ dyadicBlocks t X 1,
      ∀ v ∈ exceptionalFrequencies t X Y a χ, ‖cofactorPolynomial t P ν
        (cofactorScale Y ((2 : ℝ) ^ k₁) ((2 : ℝ) ^ k₂)) d r χ v‖ ≤ A) :
    ‖retainedIntegral t X Y P ν r a χ d H‖ ≤
      ((2 * Real.pi)⁻¹ * (A * B)) *
        ((∑ k₁ ∈ dyadicBlocks t X 0, ∑ k₂ ∈ dyadicBlocks t X 1,
          ∫ v in exceptionalFrequencies t X Y a χ,
            ‖primePolynomial t X 0 ((2 : ℝ) ^ k₁) a χ v *
              primePolynomial t X 1 ((2 : ℝ) ^ k₂) a χ v‖) /
          (mass t X 0 * mass t X 1)) := by
  have hm (i : Fin 2) : 0 ≤ mass t X i := by
    unfold TransferDataSpec.mass TerminalDataSpec.mass harmonicMass
    positivity
  let E := exceptionalFrequencies t X Y a χ
  have hE : MeasurableSet E := by
    have heq : E = {v : ℝ | |v| ≤ Y ^ (t.C₁ + 3)} ∩
        ⋃ k ∈ (dyadicBlocks t X 0 : Set ℕ),
          {v : ℝ | TransferDataSpec.primeMin t X ^ (-TransferDataSpec.ν₀) ≤
            ‖primePolynomial t X 0 ((2 : ℝ) ^ k) a χ v‖} := by
      ext v
      simp [E, exceptionalFrequencies]
    rw [heq]
    refine (measurableSet_le continuous_abs.measurable measurable_const).inter
      (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => ?_)
    exact measurableSet_le measurable_const (continuous_primePolynomial ..).norm.measurable
  have hnorm : ‖(2 * (Real.pi : ℂ)) * ((mass t X 0 : ℂ) * (mass t X 1 : ℂ))‖ =
      2 * Real.pi * (mass t X 0 * mass t X 1) := by
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg Real.pi_pos.le, abs_of_nonneg (hm _)]
  unfold retainedIntegral
  rw [norm_mul, norm_inv, hnorm]
  have hfactor (z : ℝ) :
      (2 * Real.pi)⁻¹ * (A * B) * (z / (mass t X 0 * mass t X 1)) =
        (2 * Real.pi * (mass t X 0 * mass t X 1))⁻¹ * (A * B * z) := by
    rw [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hfactor]
  apply mul_le_mul_of_nonneg_left _
    (inv_nonneg.mpr (mul_nonneg (by positivity) (mul_nonneg (hm 0) (hm 1))))
  simp only [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₁ hk₁ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₂ hk₂ => ?_))
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((continuous_const.mul (continuous_band_norm t X a χ k₁ k₂)).integrableOn_Icc.mono_set
      (fun v hv => abs_le.mp hv.1)) (ae_restrict_of_forall_mem hE fun v hv => ?_)
  rw [norm_mul, norm_mul, mul_comm (A * B), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hC k₁ hk₁ k₂ hk₂ v hv) (hH v hv) (norm_nonneg _) hA) (norm_nonneg _)

set_option maxHeartbeats 600000 in
theorem retained_bound_conditional (hMass : BandMassSpec.bandMassStatement) :
    retainedBoundStatement := by
  intro t X Y h P ν r a κ ht ha hκ hlong
  have hdil : TransferDataSpec.DilationAlong t.B X r :=
    ha.mono fun j hj => ⟨a j, hj⟩
  obtain ⟨A, hA, hC⟩ :=
    CofactorBound.cofactor_bound t X Y h P ν r κ ht hdil hκ hlong
  obtain ⟨E, hE, hY⟩ := ht.2.1.2.1
  obtain ⟨B, X₀, hB, hX₀, hmass⟩ := clipped_joint_mass hMass ht.1 hE
  obtain ⟨c₀, F, hc₀, _, hh⟩ := ht.2.1.2.2
  refine ⟨(2 * Real.pi)⁻¹ * (A * B), by positivity, ?_⟩
  filter_upwards [hC, hY, ha, hh, ht.2.1.1.eventually_ge_atTop (max X₀ (Real.exp 1))]
    with j hC hY ha hh hX
  have hX₁ := le_trans (le_max_left _ _) hX
  have hL : 1 ≤ L (X j) :=
    (Real.le_log_iff_exp_le (by linarith : 0 < X j)).2 ((le_max_right _ _).trans hX)
  have hL₀ : 0 < L (X j) := zero_lt_one.trans_le hL
  have hXp : 0 < X j := by linarith
  have hY₀ : 0 < Y j := by
    have hy : 0 < Y j / X j := (Real.rpow_pos_of_pos hL₀ (-E)).trans_le hY.1
    simpa only [zero_mul] using (lt_div_iff₀ hXp).mp hy
  intro Q _ Ω hΩ c hc
  dsimp only
  let l := pieceLength t (X j) (h j)
  let D := DisjointErrorSpec.smallDivisors (L (X j)) Q
  let S := L (X j) ^ (-κ)
  have hl : 0 ≤ l := div_nonneg
    ((mul_pos hc₀ (Real.rpow_pos_of_pos hL₀ _)).le.trans hh.1) (Nat.cast_nonneg _)
  have hR : L (X j) ≤ L (X j) ^ (t.B + 1) := by
    obtain ⟨_, hTC, _, _, _, _, _, _, hTB, _⟩ := ht.1
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL (show 1 ≤ t.B + 1 by linarith)
  intro x hx
  have hx₀ : 0 < x := hY₀.trans_le hx.1
  let b := fun (d : ℕ) (χ : DirichletCharacter ℂ Q) τ =>
    archimedeanTwist τ d * PiecesSpec.coefficient c d χ τ
  let H := fun (d : ℕ) τ v =>
    GshortSpec.shortKernel (x / (d : ℝ)) (l / (d : ℝ)) (v + τ)
  let I := fun (d : ℕ) (χ : DirichletCharacter ℂ Q) =>
    retainedIntegral t (X j) (Y j) (P j) (ν j) (r j) (a j) χ d
      (fun v => ∑ τ ∈ Ω, b d χ τ * H d τ v)
  have hmass := hmass (X j) (Y j) hX₁ hL hY.1 hY.2 Q hΩ.1.2 (r j) (a j) ha
  have hbound (d : ℕ) (hd : d ∈ D) :
      (∑ χ : DirichletCharacter ℂ Q, ‖I d χ‖) ≤
        ((2 * Real.pi)⁻¹ * (A * S * (l / (d : ℝ)))) * B := by
    obtain ⟨hd, hdL⟩ := mem_smallDivisors hd
    have hconst : 0 ≤ (2 * Real.pi)⁻¹ * (A * S * (l / (d : ℝ))) := by
      exact mul_nonneg (by positivity) (mul_nonneg
        (mul_nonneg hA.le (Real.rpow_nonneg hL₀.le _)) (div_nonneg hl (Nat.cast_nonneg _)))
    calc
      _ ≤ ((2 * Real.pi)⁻¹ * (A * S * (l / (d : ℝ)))) *
          (BandMassSpec.jointMass t (X j) (Y j) (a j) Q /
            (mass t (X j) 0 * mass t (X j) 1)) := by
        unfold BandMassSpec.jointMass
        rw [Finset.sum_div, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro χ _
        exact retainedIntegral_majorant t (X j) (Y j) (P j) (ν j) (r j) (a j) χ d _
          (mul_nonneg hA.le (Real.rpow_nonneg hL₀.le _))
          (fun v _ => recombined_norm Ω c hc d hd.1 χ hx₀ hl v)
          (fun k₁ hk₁ k₂ hk₂ v hv => hC Q hΩ.1 χ d hd hdL k₁ hk₁ k₂ hk₂ v hv.1)
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass hconst
  have heq (d : ℕ) (hd : d ∈ D) (χ : DirichletCharacter ℂ Q) :
      (∑ τ ∈ Ω, DilSpec.dilationCoefficient (a j) d * archimedeanTwist τ d *
        PiecesSpec.coefficient c d χ τ *
        retainedIntegral t (X j) (Y j) (P j) (ν j) (r j) (a j) χ d (H d τ)) =
          DilSpec.dilationCoefficient (a j) d * I d χ := by
    have hd' : 0 < (d : ℝ) := by exact_mod_cast (mem_smallDivisors hd).1.1
    unfold I
    rw [← retainedIntegral_sum Ω _ _ _ _ _ _ _ χ d (b d χ) (H d)
      (fun τ _ => (continuous_kernel (div_pos hx₀ hd') (div_nonneg hl hd'.le)).comp
        (continuous_id.add continuous_const)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => by
      simp only [b]
      ring
  calc
    _ ≤ ∑ d ∈ D, ((2 * Real.pi)⁻¹ * (A * S * (l / (d : ℝ)))) * B := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun χ _ => ?_).trans (hbound d hd))
      rw [heq d hd χ, norm_mul]
      apply mul_le_of_le_one_left (norm_nonneg _)
      obtain ⟨hd, hdL⟩ := mem_smallDivisors hd
      exact (Dil.dilationOfProduct _ (r j) (a j) d ha.2 hd.1 (fun p _ hp => by
        have hp' : (p : ℝ) ≤ d := by exact_mod_cast Nat.le_of_dvd hd.1 hp
        exact hp'.trans (hdL.trans hR))).1
    _ = ((2 * Real.pi)⁻¹ * (A * B)) * l * S * ∑ d ∈ D, (d : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by rw [div_eq_mul_inv]; ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => (d : ℝ)⁻¹)
          (Finset.filter_subset _ _) (fun d _ _ => inv_nonneg.mpr (Nat.cast_nonneg d)))
        (mul_nonneg (mul_nonneg (by positivity) hl) (Real.rpow_nonneg hL₀.le _))

end
end OrdinaryV89.RetainedMain

theorem _root_.«OrdinaryV89».«RetainedMain».«retained_bound» : _root_.«OrdinaryV89».«RetainedMainSpec».«retainedBoundStatement» :=
  @_root_.«OrdinaryV89».«RetainedMain».«retained_bound_conditional» (@_root_.«OrdinaryV89».«BandMass».«bandMass»)
