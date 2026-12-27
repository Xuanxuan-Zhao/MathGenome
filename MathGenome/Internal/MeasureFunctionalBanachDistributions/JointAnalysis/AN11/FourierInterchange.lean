import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.FourierInterchange
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.CompactFrequency
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.Schwartz
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
namespace JointAnalysis.AN11
open TopologicalSpace P102.U4 FiniteJets MeasureTheory Filter
open scoped FourierTransform
open Expected (Ambient momentWave)
open private stageK J js jetBound wave c from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.CompactFrequency
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {d : ℕ} (χ : TestSpace ℂ (Ambient d)) (ψ : SchwartzMap (Space d) ℂ)

private theorem intJet (m : ℕ) :
    Integrable (fun ξ => ψ ξ • J χ m [] ξ) := by
  obtain ⟨C,hC,h⟩ := jetBound χ m []
  have hi := ((ψ.integrable.norm.add (ψ.integrable_pow_mul volume m)).const_mul
    (C * 2^(m-1)))
  apply hi.mono' (ψ.continuous.smul (js χ m []).continuous).aestronglyMeasurable
  filter_upwards with ξ
  change ‖ψ ξ • J χ m [] ξ‖ ≤ _
  rw [norm_smul]
  calc
    _ ≤ ‖ψ ξ‖ * (C * (2^(m-1) * (1^m + ‖ξ‖^m))) :=
      mul_le_mul_of_nonneg_left ((h ξ).trans (mul_le_mul_of_nonneg_left
        (add_pow_le zero_le_one (norm_nonneg ξ) m) hC)) (norm_nonneg _)
    _ = C * 2^(m-1) * (‖ψ ξ‖ + ‖ξ‖^m * ‖ψ ξ‖) := by ring

private abbrev cutWave (ξ : Space d) := smoothCutoffStage χ (momentWave [] ξ)
private def term (l : List (Fin d)) (x ξ : Space d) :=
  ψ ξ * partialWord (cutWave χ ξ) l x

private theorem termEval (l : List (Fin d)) (x : Space d) :
    ∃ A : Jets ℂ (stageK χ) l.length →L[ℂ] ℂ, ‖A‖ ≤ 1 ∧
      ∀ ξ, term χ ψ l x ξ = A (ψ ξ • J χ l.length [] ξ) := by
  by_cases hx : x ∈ tsupport χ
  · let a : Word d l.length := ⟨⟨l.length, Nat.lt_succ_self _⟩, l.get⟩
    let y : stageK χ := ⟨x,hx⟩
    let A : Jets ℂ (stageK χ) l.length →L[ℂ] ℂ :=
      (ContinuousMap.evalCLM ℂ y).comp (ContinuousLinearMap.proj a)
    refine ⟨A, A.opNorm_le_bound zero_le_one (fun z => ?_), fun ξ => ?_⟩
    · rw [one_mul]
      exact ((z a).norm_coe_le_norm y).trans (norm_le_pi_norm z a)
    · rw [map_smul, smul_eq_mul]
      change _ = ψ ξ * J χ l.length [] ξ a y
      rw [J, jet_apply, ← partialWord_ofFn (cutWave χ ξ).contDiff l.get, List.ofFn_get]
      rfl
  · refine ⟨0, by simp, fun ξ => ?_⟩
    have hs : tsupport (cutWave χ ξ) ⊆ tsupport χ := by
      change tsupport (fun z => (momentWave [] ξ).val z * χ z) ⊆ _
      exact tsupport_mul_subset_right
    have hz : iteratedFDeriv ℝ l.length (cutWave χ ξ) x = 0 := by
      by_contra hn
      exact hx (hs (support_iteratedFDeriv_subset (𝕜 := ℝ) l.length hn))
    have he := partialWord_ofFn (cutWave χ ξ).contDiff l.get x
    rw [List.ofFn_get, hz] at he
    simp [term, he]

private theorem termInt (l : List (Fin d)) (x : Space d) :
    Integrable (term χ ψ l x) := by
  obtain ⟨A,_,ha⟩ := termEval χ ψ l x
  rw [funext ha]
  exact A.integrable_comp (intJet χ ψ _)

private theorem alongLine {f : Space d → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (l : List (Fin d)) (i : Fin d) (x : Space d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => partialWord f l (x + s • coordinateVector d i))
      (partialWord f (i::l) (x + t • coordinateVector d i)) t := by
  have hp : HasDerivAt (fun s : ℝ => x + s • coordinateVector d i)
      (coordinateVector d i) t := by
    simpa using ((hasDerivAt_id' t).smul_const (coordinateVector d i)).const_add x
  exact (((partialWord_contDiff hf l).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hp)

private abbrev cutFT := smoothCutoffStage χ (schwartzToSmooth d ℂ (𝓕 ψ))

private theorem integralWord (l : List (Fin d)) (x : Space d) :
    partialWord (cutFT χ ψ) l x = ∫ ξ, term χ ψ l x ξ := by
  induction l generalizing x with
  | nil =>
    change 𝓕 (ψ : Space d → ℂ) x * χ x = ∫ ξ, ψ ξ * (1 * wave ξ x * χ x)
    rw [Real.fourier_eq', ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with ξ
    have he : (↑(-2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ) * Complex.I =
        c * ∑ j : Fin d, (x j : ℂ) * ξ j := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
        star_trivial, c]
      push_cast
      ring
    rw [he, smul_eq_mul, wave, one_mul, mul_comm _ (ψ ξ), mul_assoc]
  | cons i l ih =>
    let p := fun s : ℝ => x + s • coordinateVector d i
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s => term χ ψ l (p s))
      (F' := fun s => term χ ψ (i::l) (p s))
      (x₀ := (0 : ℝ)) (s := Set.univ) univ_mem
      (Eventually.of_forall fun s => (termInt χ ψ l (p s)).aestronglyMeasurable)
      (termInt χ ψ l (p 0)) (termInt χ ψ (i::l) (p 0)).aestronglyMeasurable
      (by
        filter_upwards with ξ
        intro t _
        obtain ⟨A,hA,ha⟩ := termEval χ ψ (i::l) (p t)
        rw [ha]
        exact (A.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hA))
      (intJet χ ψ (i::l).length).norm
      (Eventually.of_forall fun ξ t _ =>
        (alongLine (cutWave χ ξ).contDiff l i x t).const_mul (ψ ξ))
    have h0 := alongLine (cutFT χ ψ).contDiff l i x 0
    simp_rw [ih] at h0
    simpa only [p, zero_smul, add_zero] using h0.unique hd.2

/-- The integral converges in the Banach space of finite jets on the cutoff support. -/
private theorem integralJet (m : ℕ) :
    jet ℂ (stageK χ) m (cutFT χ ψ) = ∫ ξ, ψ ξ • J χ m [] ξ := by
  funext a
  ext y
  let A : Jets ℂ (stageK χ) m →L[ℂ] ℂ :=
    (ContinuousMap.evalCLM ℂ y).comp (ContinuousLinearMap.proj a)
  change _ = A (∫ ξ, ψ ξ • J χ m [] ξ)
  rw [← A.integral_comp_comm (intJet χ ψ m), jet_apply,
    ← partialWord_ofFn (cutFT χ ψ).contDiff, integralWord]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [map_smul, smul_eq_mul]
  change _ = ψ ξ * J χ m [] ξ a y
  rw [J, jet_apply, ← partialWord_ofFn (cutWave χ ξ).contDiff]
  rfl

/-- The bilinear Fourier pairing of AN11-C03-03, including absolute integrability. -/
theorem fourierInterchange : Expected.fourierInterchange := by
  intro d u h ψ
  obtain ⟨χ,hχ⟩ := exists_supportCutoff u h
  obtain ⟨m,L,hL⟩ := distribution_factorization ℂ u (stageK χ) χ.tsupport_subset
  have pair (f : SmoothFunctions ℂ (Ambient d)) :
      Expected.compactExtensionValue u h f = L (jet ℂ (stageK χ) m (smoothCutoffStage χ f)) :=
    ((compactExtension_spec u h).2.2 χ hχ f).trans (hL (smoothCutoffStage χ f)).symm
  have he : (fun ξ => Expected.compactFourierValue u h ξ * ψ ξ) =
      fun ξ => L (ψ ξ • J χ m [] ξ) := by
    funext ξ
    rw [map_smul, smul_eq_mul, mul_comm, J, ← pair]
    apply congrArg (fun z => ψ ξ * Expected.compactExtensionValue u h z)
    apply Subtype.ext
    funext x
    change wave ξ x = 1 * wave ξ x
    rw [one_mul]
  rw [he]
  refine ⟨L.integrable_comp (intJet χ ψ m), ?_⟩
  rw [pair, L.integral_comp_comm (intJet χ ψ m), ← integralJet]

end JointAnalysis.AN11
