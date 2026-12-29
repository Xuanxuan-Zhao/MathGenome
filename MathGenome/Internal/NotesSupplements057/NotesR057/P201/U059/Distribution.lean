import MathGenome.Internal.NotesSupplements057.NotesR057.P201.U059.Components
import MathGenome.Internal.LinearPDE.P201.Elliptic.DirichletResolvent

/-! R057-P2-01-059. Real projections of the divergence equation. -/
noncomputable section
open MeasureTheory P201 P201Specs.Dirichlet
open scoped ENNReal Matrix.Norms.Elementwise
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
namespace NotesR057.P201.U059
variable {n : ℕ} (Ω : Domain n) (A : MatrixField n) (hA : MemLp A ∞ (domainMeasure Ω))

include hA in
theorem flux_component_memLp (u : Vℂ Ω) (i : Fin n) :
    MemLp (fun x => ∑ j, (A x i j : ℂ) * hFirstDerivative u.val j x) 2 (domainMeasure Ω) := by
  apply memLp_finsetSum
  intro j _
  have he : MemLp (fun x => A x i j) ∞ (domainMeasure Ω) :=
    (Dirichlet.entryCLM i j).comp_memLp' hA
  exact (Complex.ofRealCLM.comp_memLp' he).mul (Lp.memLp (hFirstDerivative u.val j))

private lemma regular_project (F : ℂ →L[ℝ] ℝ) (g : Space n → ℂ) (r : Space n → ℝ)
    (hg : MemLp g 2 (domainMeasure Ω)) (hr : MemLp r 2 (domainMeasure Ω))
    (h : ∀ᵐ x ∂domainMeasure Ω, r x = F (g x)) (φ : Test ℝ Ω) :
    F (regularDistribution Ω g (TestFunction.postcompCLM Complex.ofRealCLM φ)) =
      regularDistribution Ω r φ := by
  rw [P102.U4.regular_pairing n ℂ Ω g (locallyIntegrableOn_of_locallyIntegrable_restrict
        (hg.locallyIntegrable (by norm_num))),
      P102.U4.regular_pairing n ℝ Ω r (locallyIntegrableOn_of_locallyIntegrable_restrict
        (hr.locallyIntegrable (by norm_num)))]
  have hi : Integrable (fun x => φ x • g x) (domainMeasure Ω) :=
    memLp_one_iff_integrable.mp
      ((φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport).smul hg)
  change F (∫ x, g x * (φ x : ℂ) ∂domainMeasure Ω) = ∫ x, r x * φ x ∂domainMeasure Ω
  simp_rw [mul_comm (g _) _, ← Complex.real_smul]
  rw [← F.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [map_smul, hx, smul_eq_mul, mul_comm]

include hA in
private lemma divergence_project (F : ℂ →L[ℝ] ℝ) (u : Vℂ Ω) (v : Vℝ Ω)
    (h : ∀ᵐ x ∂domainMeasure Ω, ∀ j, hFirstDerivative v.val j x =
      F (hFirstDerivative u.val j x)) (φ : Test ℝ Ω) :
    F (negativeDivergenceC Ω A u (TestFunction.postcompCLM Complex.ofRealCLM φ)) =
      negativeDivergenceDistribution Ω (fun x => WithLp.toLp 2
        (fun i => ∑ j, A x i j * hFirstDerivative v.val j x)) φ := by
  change F ((-(∑ i : Fin n, P102.U4.distributionPartial ({i} : MultiIndex n)
    (regularDistribution Ω (fun x => ∑ j, (A x i j : ℂ) * hFirstDerivative u.val j x))))
    (TestFunction.postcompCLM Complex.ofRealCLM φ)) =
    (-(∑ i : Fin n, P102.U4.distributionPartial ({i} : MultiIndex n)
    (regularDistribution Ω (fun x => ∑ j, A x i j * hFirstDerivative v.val j x)))) φ
  simp only [neg_apply, sum_apply, P102.U4.distributionPartial,
    Multiset.card_singleton, pow_one, Multiset.sort_singleton, smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul, neg_one_mul, Finset.sum_neg_distrib,
    neg_neg, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [SobolevScalars.testPartial_postcomp]
  apply regular_project Ω F _ _ (flux_component_memLp Ω A hA u i)
    (DirichletResolvent.flux_component_memLp Ω A hA v.val i)
  filter_upwards [h] with x hx
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hx, ← Complex.real_smul, map_smul, smul_eq_mul]

private lemma real_tests_ext (S T : Distribution ℂ Ω)
    (h : ∀ φ : Test ℝ Ω, S (TestFunction.postcompCLM Complex.ofRealCLM φ) =
      T (TestFunction.postcompCLM Complex.ofRealCLM φ)) : S = T := by
  apply ContinuousLinearMap.ext
  intro ψ
  let r : Test ℝ Ω := TestFunction.postcompCLM Complex.reCLM ψ
  let s : Test ℝ Ω := TestFunction.postcompCLM Complex.imCLM ψ
  have he : ψ = TestFunction.postcompCLM Complex.ofRealCLM r +
      Complex.I • TestFunction.postcompCLM Complex.ofRealCLM s := by
    apply TestFunction.ext
    intro x
    change ψ x = ((ψ x).re : ℂ) + Complex.I * ((ψ x).im : ℂ)
    rw [mul_comm Complex.I, Complex.re_add_im]
  rw [he, map_add, map_add, map_smul, map_smul, h r, h s]

include hA in
theorem distribution_iff_components (u : Vℂ Ω) (f : Hℂ Ω) :
    negativeDivergenceC Ω A u = regularDistribution Ω f ↔
      negativeDivergenceDistribution Ω (fun x => WithLp.toLp 2
        (fun i => ∑ j, A x i j * hFirstDerivative (reV Ω u).val j x)) =
          regularDistribution Ω (reH Ω f) ∧
      negativeDivergenceDistribution Ω (fun x => WithLp.toLp 2
        (fun i => ∑ j, A x i j * hFirstDerivative (imV Ω u).val j x)) =
          regularDistribution Ω (imH Ω f) := by
  have dr := divergence_project Ω A hA Complex.reCLM u (reV Ω u) (reV_first_ae Ω u)
  have di := divergence_project Ω A hA Complex.imCLM u (imV Ω u) (imV_first_ae Ω u)
  have fr := regular_project Ω Complex.reCLM f (reH Ω f) (Lp.memLp f)
    (Lp.memLp _) (reH_ae Ω f)
  have fi := regular_project Ω Complex.imCLM f (imH Ω f) (Lp.memLp f)
    (Lp.memLp _) (imH_ae Ω f)
  constructor
  · intro h
    constructor
    · apply ContinuousLinearMap.ext
      intro φ
      rw [← dr φ, h, fr φ]
    · apply ContinuousLinearMap.ext
      intro φ
      rw [← di φ, h, fi φ]
  · rintro ⟨hr, hi⟩
    apply real_tests_ext Ω
    intro φ
    apply Complex.ext
    · exact (dr φ).trans (by rw [hr]; exact (fr φ).symm)
    · exact (di φ).trans (by rw [hi]; exact (fi φ).symm)

include hA in
theorem distribution_iff_solves (u : Vℂ Ω) (f : Hℂ Ω) :
    negativeDivergenceC Ω A u = regularDistribution Ω f ↔
      Solves Ω A (pivot Ω (reH Ω f)) (reV Ω u).val ∧
      Solves Ω A (pivot Ω (imH Ω f)) (imV Ω u).val := by
  exact (distribution_iff_components Ω A hA u f).trans (and_congr
    (DirichletResolvent.distribution_iff_solves Ω A hA (reV Ω u) (reH Ω f))
    (DirichletResolvent.distribution_iff_solves Ω A hA (imV Ω u) (imH Ω f)))

end NotesR057.P201.U059
