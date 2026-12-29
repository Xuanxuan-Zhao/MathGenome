import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C04_03
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory P201
open scoped ContDiff
open private P201.sphereSurface_norm_ae P201.omega_pos from MathGenome.Internal.LinearPDE.P201.Potential.Fundamental
namespace FourVolumes.EQ01.C04_03

theorem radialFlux : Spec.radialFlux := by
  intro 𝕜 _ n hn r hr g d hg u normal μ
  have hp (x : Space n) (hx : ‖x‖ = r) : DifferentiableAt ℝ u x ∧ normal x = d := by
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (hx.symm ▸ hr.ne' : ‖x‖ ≠ 0)
    have hnorm : DifferentiableAt ℝ (fun y : Space n => ‖y‖) x :=
      differentiableAt_id.norm ℝ hx0
    have hd := (show HasDerivAt g d ‖x‖ by rwa [hx]).hasFDerivAt.comp x hnorm.hasFDerivAt
    refine ⟨hd.differentiableAt, ?_⟩
    change fderiv ℝ (g ∘ fun y : Space n => ‖y‖) x (r⁻¹ • x) = _
    rw [hd.fderiv]
    simp [hnorm.fderiv_norm_self, hx, hr.ne']
  have he : normal =ᵐ[μ] fun _ => d :=
    (P201.sphereSurface_norm_ae n r hr).mono fun x hx => (hp x hx).2
  have hm : μ.real Set.univ = omega n * r ^ (n - 1) := sphereSurfaceMass 0 r hr.le
  have : IsFiniteMeasure μ := by
    have hpos : 0 < μ.real Set.univ := hm.symm ▸ mul_pos (P201.omega_pos hn) (pow_pos hr _)
    exact ⟨lt_top_iff_ne_top.mpr (ENNReal.toReal_pos_iff.mp hpos).2.ne⟩
  refine ⟨hp, (integrable_const d).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_const, hm]

theorem kernelFlux : Spec.kernelFlux := by
  intro n hn r hr normal
  exact ⟨(radialFlux n hn r hr _ _ (fundamentalFlux n hn r hr).1).2.1,
    (fundamentalOutwardFlux n hn r hr).2⟩

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

private def project (L : 𝕜 →L[ℝ] ℝ) (φ : Test 𝕜 (⊤ : Domain n)) :
    Test ℝ (⊤ : Domain n) :=
  ⟨L ∘ φ, L.contDiff.comp φ.contDiff, φ.hasCompactSupport.comp_left L.map_zero,
    Set.subset_univ _⟩

private theorem project_word (L : 𝕜 →L[ℝ] ℝ) (φ : Test 𝕜 (⊤ : Domain n))
    (w : List (Fin n)) :
    P102.U4.partialWord (project L φ) w = L ∘ P102.U4.partialWord φ w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext x
    simp only [P102.U4.partialWord, ih]
    rw [fderiv_comp x L.differentiableAt
      ((P102.U4.partialWord_contDiff φ.contDiff w).differentiable (by simp)).differentiableAt]
    simp

private theorem lap_apply (T : Distribution 𝕜 (⊤ : Domain n))
    (φ : Test 𝕜 (⊤ : Domain n)) :
    (-distributionLaplacian T) φ = -∑ i : Fin n, T (P102.U4.testPartialWord ⊤ [i,i] φ) := by
  simp [distributionLaplacian, P201Specs.distributionLaplacian,
    P201Specs.distributionDerivative, P102.U4.distributionPartial, Multiset.sort_cons]

theorem fundamental : Spec.fundamental := by
  intro 𝕜 _ n hn Φ
  have h := (normalizedNewtonTheorem n hn).1
  have hΦ : LocallyIntegrable Φ volume := by
    intro x
    obtain ⟨s, hs, hi⟩ := h x
    exact ⟨s, hs, hi.ofReal (𝕜 := 𝕜)⟩
  refine ⟨hΦ, ?_⟩
  intro φ
  suffices ∀ L : 𝕜 →L[ℝ] ℝ,
      L ((-distributionLaplacian (regularDistribution ⊤ Φ)) φ) = L (φ 0) from
    RCLike.ext (this RCLike.reCLM) (this RCLike.imCLM)
  intro L
  have hr : (-distributionLaplacian (regularDistribution ⊤ (fundamentalKernel n)))
      (project L φ) = L (φ 0) := by rw [fundamentalSolution n hn]; rfl
  rw [← hr, lap_apply, lap_apply, map_neg, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  let ψ := P102.U4.testPartialWord ⊤ [i,i] φ
  have hi : Integrable (fun x => Φ x * ψ x) volume :=
    hΦ.integrable_smul_right_of_hasCompactSupport ψ.continuous ψ.hasCompactSupport
  rw [P102.U4.regular_pairing n 𝕜 ⊤ Φ (hΦ.locallyIntegrableOn _),
    P102.U4.regular_pairing n ℝ ⊤ _ (h.locallyIntegrableOn _)]
  simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
  rw [← L.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [ψ, P102.U4.testPartialWord_coe, project_word, Function.comp_apply,
    Φ, ← RCLike.real_smul_eq_coe_mul, map_smul, smul_eq_mul]

theorem newton : Spec.newton := by
  intro 𝕜 _ n hn f Φ u
  obtain ⟨hloc, hδ⟩ := fundamental (𝕜 := 𝕜) n hn
  let T := regularDistribution (⊤ : Domain n) Φ
  have hu : u = P102.U4.localConvolution T f := by
    funext x
    symm
    simpa [T, u] using P102.U4.localConvolution_regularIntegral n 𝕜 ⊤ Φ
      (hloc.locallyIntegrableOn _) f x (by simp [P102.U4.convolutionDomain])
  refine ⟨?_, hu, ?_, ?_, ?_⟩
  · intro x
    exact hloc.integrable_smul_right_of_hasCompactSupport
      (P102.U4.translatedKernel f x).continuous (P102.U4.translatedKernel f x).hasCompactSupport
  · rw [hu]
    exact P102.U4.rightCompactConvolution_smoothKernel T f
  · rw [hu]
    exact P102.U4.localConvolution_contDiff T f
  · intro x
    rw [hu]
    have hpart (α : MultiIndex n) :
        multiPartial (P102.U4.localConvolution T f) α =
          P102.U4.localConvolution (distributionDerivative α T) f :=
      P102.U4.localConvolution_distributionPartial P102.U4.distributionConvolution T f α
    have he : laplacian (P102.U4.localConvolution T f) x =
        P102.U4.localConvolution (distributionLaplacian T) f x := by
      unfold laplacian P201Specs.laplacian distributionLaplacian P201Specs.distributionLaplacian
      simp_rw [hpart]
      simp [P102.U4.localConvolution, P102.U4.convolutionDomain]
    rw [he]
    simp only [P102.U4.localConvolution, P102.U4.convolutionDomain, Set.mem_ofPred_eq,
      TopologicalSpace.Opens.mem_top, implies_true, ↓reduceDIte]
    change (-distributionLaplacian T) (P102.U4.translatedKernel f x) = f x
    rw [hδ]
    change f (x - 0) = f x
    rw [sub_zero]

end FourVolumes.EQ01.C04_03
