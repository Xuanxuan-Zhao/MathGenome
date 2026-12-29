import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U116.Smooth
import MathGenome.Internal.LinearPDE.P201.Potential.GreenCompactC2

/-! R057-P2-01-116. Pair the weak normalization with smooth tests. -/
noncomputable section
open MeasureTheory P201Specs
namespace NotesR057.P201.U116
set_option maxHeartbeats 800000
variable {n : ℕ} {Ω : Domain n} {𝕜 : Type} [RCLike 𝕜]

private def secondSum (φ : Test 𝕜 Ω) : Test 𝕜 Ω :=
  ∑ i : Fin n, P102.U4.testPartialWord Ω (({i,i} : MultiIndex n).sort (· ≤ ·)) φ

private lemma secondSum_coe (φ : Test 𝕜 Ω) : ⇑(secondSum φ) = laplacian φ := by
  change (FunLike.coeAddMonoidHom (Test 𝕜 Ω) (Space n) 𝕜)
    (∑ i : Fin n, P102.U4.testPartialWord Ω (({i,i} : MultiIndex n).sort (· ≤ ·)) φ) = _
  rw [map_sum]
  funext y
  rw [Finset.sum_apply]
  simp only [FunLike.coeAddMonoidHom_apply, P102.U4.testPartialWord_coe]
  rfl

private lemma restrict_eq (g : Space n → 𝕜) (φ : Test 𝕜 Ω) :
    (∫ y in (Ω : Set _), g y * (-laplacian φ y)) =
    ∫ y, g y * (-laplacian φ y) := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  rw [← secondSum_coe, (secondSum φ).zero_on_compl hy]
  simp

theorem smoothReal : Specs.smoothReal := by
  intro n _ Ω x _ g hg h φ
  have hi := P201.GreenCompactC2.green_mul_compact_continuous_integrable Ω g
    (-(secondSum φ) : Test ℝ Ω) hg (-(secondSum φ)).continuous
    (-(secondSum φ)).hasCompactSupport (-(secondSum φ)).tsupport_subset
  change Integrable (fun y => g y * (-(secondSum φ y))) volume at hi
  rw [secondSum_coe] at hi
  have he := congrArg (fun T : Distribution ℝ Ω => T φ) h
  change -(distributionLaplacian (regularDistribution Ω g) φ) = φ x at he
  rw [P201.GreenConstruction.regular_laplacian_pairing Ω g hg φ] at he
  refine ⟨hi, hi.integrableOn, ?_, ?_⟩
  · rw [restrict_eq]
    simpa only [mul_neg, integral_neg] using he
  · simpa only [mul_neg, integral_neg] using he

private lemma complexIntegrable {g : Space n → ℂ}
    (hg : LocallyIntegrableOn g (Ω : Set _) volume) (φ : Test ℂ Ω) :
    Integrable (fun y => g y * (-laplacian φ y)) volume := by
  have hi : Integrable (fun y => g y * secondSum φ y) volume := by
    simpa only [ContinuousLinearMap.mul_apply', mul_comm] using
      (secondSum φ).integrable_bilin (ContinuousLinearMap.mul ℂ ℂ) hg
  rw [secondSum_coe] at hi
  simp_rw [mul_neg]
  exact hi.neg

theorem smoothComplex : Specs.smoothComplex := by
  intro n _ Ω x _ g hg h φ
  have ha (U : Distribution ℂ Ω) :
      distributionLaplacian U φ = U (secondSum φ) := by
    simp [secondSum, map_sum, distributionDerivative, P102.U4.distributionPartial]
  have he := h φ
  change -(distributionLaplacian (regularDistribution Ω g) φ) = φ x at he
  rw [ha, ← map_neg, P102.U4.regular_pairing n ℂ Ω g hg] at he
  change (∫ y in (Ω : Set _), g y * (-(secondSum φ y))) = φ x at he
  rw [secondSum_coe] at he
  have hi' := complexIntegrable hg φ
  exact ⟨hi', hi'.integrableOn, he, (restrict_eq g φ).symm.trans he⟩

private lemma projectWord (L : ℂ →L[ℝ] ℝ) (φ : Test ℂ Ω) (l : List (Fin n)) :
    P102.U4.partialWord (L ∘ φ) l = L ∘ P102.U4.partialWord φ l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext y
    simp only [P102.U4.partialWord, ih]
    rw [fderiv_comp y L.differentiableAt
      ((P102.U4.partialWord_contDiff φ.contDiff l).differentiable (by simp)).differentiableAt]
    simp

private lemma projectLap (L : ℂ →L[ℝ] ℝ) (φ : Test ℂ Ω) (y : Space n) :
    laplacian (TestFunction.postcompCLM L φ) y = L (laplacian φ y) := by
  simp only [TestFunction.postcompCLM_apply, laplacian, multiPartial,
    P102.U4.multiPartial, projectWord L φ, Function.comp_apply, map_sum]

theorem smoothMixed : Specs.smoothMixed := by
  intro n hn Ω x hx g hg h φ
  have hc : LocallyIntegrableOn (fun y => (g y : ℂ)) (Ω : Set _) volume := by
    intro y hy
    obtain ⟨s, hs, hi⟩ := hg y hy
    exact ⟨s, hs, Integrable.ofReal (𝕜 := ℂ) hi⟩
  have hi := complexIntegrable hc φ
  have hp (L : ℂ →L[ℝ] ℝ) :
      L (∫ y, (g y : ℂ) * (-laplacian φ y)) = L (φ x) := by
    rw [← L.integral_comp_comm hi]
    refine Eq.trans ?_ (smoothReal hn Ω x hx g hg h (TestFunction.postcompCLM L φ)).2.2.2
    apply integral_congr_ae
    filter_upwards [] with y
    rw [projectLap, ← Complex.real_smul, map_smul, map_neg, smul_eq_mul]
  have he : (∫ y, (g y : ℂ) * (-laplacian φ y)) = φ x :=
    Complex.ext (hp Complex.reCLM) (hp Complex.imCLM)
  exact ⟨hi, hi.integrableOn, (restrict_eq _ φ).trans he, he⟩

end NotesR057.P201.U116
