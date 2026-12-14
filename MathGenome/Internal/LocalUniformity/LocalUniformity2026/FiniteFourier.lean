import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.FiniteFourier

open scoped BigOperators ComplexConjugate

namespace LocalUniformity.FiniteFourier

open FiniteFourierSpec
open Finset

noncomputable section

universe u

def coefficient_conditional : coefficientType.{u} := coefficient

theorem unitary_conditional : unitaryStatement.{u} := by
  intro G _ _ χ x
  exact χ.norm_apply x

theorem characterOrthogonality_conditional : characterOrthogonalityStatement.{u} := by
  classical
  intro G _ _ χ ψ
  simpa only [RCLike.wInner_cWeight_eq_expect, RCLike.inner_apply, mul_comm,
    finiteAverage, LocalUniformity.conjugate, starRingEnd_apply, @eq_comm _ ψ χ]
    using AddChar.wInner_cWeight_eq_boole ψ χ

theorem pointOrthogonality_conditional : pointOrthogonalityStatement.{u} := by
  classical
  intro G _ _ x y
  simpa only [finiteAverage, AddChar.map_sub_eq_div, div_eq_mul_inv, AddChar.inv_apply_eq_conj,
    sub_eq_zero, LocalUniformity.conjugate, starRingEnd_apply] using AddChar.expect_apply_eq_ite (x - y)

theorem completeness_conditional : completenessStatement.{u} := by
  intro G _ _
  exact ⟨AddChar.complexBasis G, AddChar.complexBasis_apply⟩

theorem inversion_conditional : inversionStatement.{u} := by
  classical
  intro G _ _ f x
  symm
  change (∑ χ : AddChar G ℂ, (𝔼 y : G, f y * conj (χ y)) * χ x) = f x
  simp_rw [Finset.expect_mul, ← Finset.expect_sum_comm Finset.univ Finset.univ,
    mul_assoc, mul_comm (conj (_ : ℂ)), ← Finset.mul_sum]
  have h (y : G) :
      (∑ χ : AddChar G ℂ, χ x * conj (χ y)) = if x = y then (Fintype.card G : ℂ) else 0 := by
    simpa only [AddChar.map_sub_eq_div, div_eq_mul_inv, AddChar.inv_apply_eq_conj,
      sub_eq_zero] using AddChar.sum_apply_eq_ite (x - y)
  simp_rw [h, mul_comm (f _)]
  exact Finset.expect_boole_mul f x

theorem parseval_conditional : parsevalStatement.{u} := by
  intro G _ _ f
  change (∑ χ : AddChar G ℂ, ‖coefficient f χ‖ ^ 2) = 𝔼 x : G, ‖f x‖ ^ 2
  have hχ (χ : AddChar G ℂ) :
      (𝔼 x : G, χ x * conj (f x)) = conj (coefficient f χ) := by
    simp [coefficient, finiteAverage, LocalUniformity.conjugate,
      Fintype.expect_eq_sum_div_card, mul_comm]
  have h (x : G) : f x * conj (f x) =
      ∑ χ : AddChar G ℂ, coefficient f χ * (χ x * conj (f x)) := by
    simp only [← mul_assoc, ← Finset.sum_mul, ← inversion_conditional f x]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  calc
    (∑ χ : AddChar G ℂ, ((‖coefficient f χ‖ ^ 2 : ℝ) : ℂ)) =
        𝔼 x : G, ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
      simp_rw [Complex.ofReal_pow, ← Complex.mul_conj', h, Finset.expect_sum_comm, ← Finset.mul_expect, hχ]
    _ = ((𝔼 x : G, ‖f x‖ ^ 2 : ℝ) : ℂ) :=
      (algebraMap.coe_expect (N := ℂ) Finset.univ (fun x : G => ‖f x‖ ^ 2)).symm

def cyclicCharacters_conditional : cyclicCharactersType := cyclicCharacters

theorem cyclicPhase_conditional : cyclicPhaseStatement := by
  intro M _ n x
  change (↑(AddChar.zmod M (n : ZMod M) (x : ZMod M)) : ℂ) = _
  rw [AddChar.zmod_intCast, Circle.coe_exp]
  unfold additivePhase
  push_cast
  congr 1

def cyclicFourier_conditional : cyclicFourierType := cyclicFourier

private theorem cyclicCharacters_apply {M : ℕ} [NeZero M] (n x : ZMod M) :
    cyclicCharacters M n x = ZMod.stdAddChar (x * n) := by
  change (↑(AddChar.zmod M n x) : ℂ) = _
  rw [mul_comm]
  rfl

theorem cyclicFourierDft_conditional : cyclicFourierDftStatement := by
  intro M _ f n
  change (𝔼 x : ZMod M, f x * conj (cyclicCharacters M n x)) = _
  simp_rw [cyclicCharacters_apply, ← AddChar.map_neg_eq_conj, ZMod.dft_apply,
    Fintype.expect_eq_sum_div_card, ZMod.card, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl (fun x _ => mul_comm _ _)

theorem cyclicInversion_conditional : cyclicInversionStatement := by
  intro M _ f x
  rw [inversion_conditional f x]
  exact (Fintype.sum_equiv (cyclicCharacters M) _ _ (fun _ => rfl)).symm

theorem cyclicParseval_conditional : cyclicParsevalStatement := by
  intro M _ f
  rw [← parseval_conditional f]
  exact Fintype.sum_equiv (cyclicCharacters M) _ _ (fun _ => rfl)

def dirichletEquiv_conditional : dirichletEquivType := dirichletEquiv

theorem dirichletOfUnit_conditional : dirichletOfUnitStatement := by
  intro q _ χ a
  exact MulChar.equivToUnitHom_symm_coe _ a

theorem dirichletOffUnits_conditional : dirichletOffUnitsStatement := by
  intro q _ χ a ha
  exact (dirichletEquiv q χ).map_nonunit ha

end

end LocalUniformity.FiniteFourier

universe v8_closure_bbbf64fe9e141dfe_u0
theorem _root_.«LocalUniformity».«FiniteFourier».«characterOrthogonality» : _root_.«LocalUniformity».«FiniteFourierSpec».«characterOrthogonalityStatement».{v8_closure_bbbf64fe9e141dfe_u0} :=
  @_root_.«LocalUniformity».«FiniteFourier».«characterOrthogonality_conditional».{v8_closure_bbbf64fe9e141dfe_u0}
noncomputable def _root_.«LocalUniformity».«FiniteFourier».«coefficient» : _root_.«LocalUniformity».«FiniteFourierSpec».«coefficientType».{v8_closure_bbbf64fe9e141dfe_u0} :=
  @_root_.«LocalUniformity».«FiniteFourier».«coefficient_conditional».{v8_closure_bbbf64fe9e141dfe_u0}
theorem _root_.«LocalUniformity».«FiniteFourier».«completeness» : _root_.«LocalUniformity».«FiniteFourierSpec».«completenessStatement».{v8_closure_bbbf64fe9e141dfe_u0} :=
  @_root_.«LocalUniformity».«FiniteFourier».«completeness_conditional».{v8_closure_bbbf64fe9e141dfe_u0}
noncomputable def _root_.«LocalUniformity».«FiniteFourier».«cyclicCharacters» : _root_.«LocalUniformity».«FiniteFourierSpec».«cyclicCharactersType» :=
  @_root_.«LocalUniformity».«FiniteFourier».«cyclicCharacters_conditional»
noncomputable def _root_.«LocalUniformity».«FiniteFourier».«cyclicFourier» : _root_.«LocalUniformity».«FiniteFourierSpec».«cyclicFourierType» :=
  @_root_.«LocalUniformity».«FiniteFourier».«cyclicFourier_conditional»
theorem _root_.«LocalUniformity».«FiniteFourier».«cyclicFourierDft» : _root_.«LocalUniformity».«FiniteFourierSpec».«cyclicFourierDftStatement» :=
  @_root_.«LocalUniformity».«FiniteFourier».«cyclicFourierDft_conditional»
theorem _root_.«LocalUniformity».«FiniteFourier».«cyclicInversion» : _root_.«LocalUniformity».«FiniteFourierSpec».«cyclicInversionStatement» :=
  @_root_.«LocalUniformity».«FiniteFourier».«cyclicInversion_conditional»
theorem _root_.«LocalUniformity».«FiniteFourier».«cyclicParseval» : _root_.«LocalUniformity».«FiniteFourierSpec».«cyclicParsevalStatement» :=
  @_root_.«LocalUniformity».«FiniteFourier».«cyclicParseval_conditional»
theorem _root_.«LocalUniformity».«FiniteFourier».«cyclicPhase» : _root_.«LocalUniformity».«FiniteFourierSpec».«cyclicPhaseStatement» :=
  @_root_.«LocalUniformity».«FiniteFourier».«cyclicPhase_conditional»
noncomputable def _root_.«LocalUniformity».«FiniteFourier».«dirichletEquiv» : _root_.«LocalUniformity».«FiniteFourierSpec».«dirichletEquivType» :=
  @_root_.«LocalUniformity».«FiniteFourier».«dirichletEquiv_conditional»
theorem _root_.«LocalUniformity».«FiniteFourier».«dirichletOfUnit» : _root_.«LocalUniformity».«FiniteFourierSpec».«dirichletOfUnitStatement» :=
  @_root_.«LocalUniformity».«FiniteFourier».«dirichletOfUnit_conditional»
theorem _root_.«LocalUniformity».«FiniteFourier».«dirichletOffUnits» : _root_.«LocalUniformity».«FiniteFourierSpec».«dirichletOffUnitsStatement» :=
  @_root_.«LocalUniformity».«FiniteFourier».«dirichletOffUnits_conditional»
theorem _root_.«LocalUniformity».«FiniteFourier».«inversion» : _root_.«LocalUniformity».«FiniteFourierSpec».«inversionStatement».{v8_closure_bbbf64fe9e141dfe_u0} :=
  @_root_.«LocalUniformity».«FiniteFourier».«inversion_conditional».{v8_closure_bbbf64fe9e141dfe_u0}
theorem _root_.«LocalUniformity».«FiniteFourier».«parseval» : _root_.«LocalUniformity».«FiniteFourierSpec».«parsevalStatement».{v8_closure_bbbf64fe9e141dfe_u0} :=
  @_root_.«LocalUniformity».«FiniteFourier».«parseval_conditional».{v8_closure_bbbf64fe9e141dfe_u0}
theorem _root_.«LocalUniformity».«FiniteFourier».«pointOrthogonality» : _root_.«LocalUniformity».«FiniteFourierSpec».«pointOrthogonalityStatement».{v8_closure_bbbf64fe9e141dfe_u0} :=
  @_root_.«LocalUniformity».«FiniteFourier».«pointOrthogonality_conditional».{v8_closure_bbbf64fe9e141dfe_u0}
theorem _root_.«LocalUniformity».«FiniteFourier».«unitary» : _root_.«LocalUniformity».«FiniteFourierSpec».«unitaryStatement».{v8_closure_bbbf64fe9e141dfe_u0} :=
  @_root_.«LocalUniformity».«FiniteFourier».«unitary_conditional».{v8_closure_bbbf64fe9e141dfe_u0}
