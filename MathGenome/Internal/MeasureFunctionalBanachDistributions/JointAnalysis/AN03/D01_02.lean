import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.FunctionSpaces.BochnerDominatedConvergence
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D01_01

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
universe u v w z

namespace JointAnalysis.AN03.D01_02
open D01_01

theorem identification :
  ∀ {X : Type u} {E : Type v} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (f : X → E), BochnerIntegrable μ f ↔ Integrable f μ := by
  intro X E m inst μ f
  rw [← ExpandedFA.FunctionSpaces.bochnerIntegrable_identification μ f]
  constructor
  · rintro ⟨_, s, hs, ht⟩
    exact ⟨s, fun n => (simple_iff μ _).mp (hs n), ht⟩
  · intro h
    have hi := (ExpandedFA.FunctionSpaces.bochnerIntegrable_identification μ f).mp h
    obtain ⟨s, hs, ht⟩ := h
    exact ⟨hi.aestronglyMeasurable, s, fun n => (simple_iff μ _).mpr (hs n), ht⟩

theorem criterion :
  ∀ {X : Type u} {E : Type v} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (f : X → E), AEStronglyMeasurable f μ →
    (BochnerIntegrable μ f ↔ (∫⁻ x, ‖f x‖ₑ ∂μ) < ∞) := by
  intro X E m inst μ f hf
  rw [identification]
  simp only [Integrable, hf, true_and, hasFiniteIntegral_iff_enorm]

theorem extension :
  ∀ {X : Type u} {E : Type v} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (μ : Measure X),
    CompleteSpace (Lp E 1 μ) ∧
    Continuous (L1.integralCLM (E := E) (μ := μ)) ∧
    (∀ (f : X → E) (hf : Integrable f μ), (∫ x, f x ∂μ) = L1.integralCLM (hf.toL1 f)) ∧
    (∀ s : Lp.simpleFunc E 1 μ, L1.integralCLM (s : Lp E 1 μ) =
      (Lp.simpleFunc.toSimpleFunc s).integral μ) ∧
    (∀ J : Lp E 1 μ → E, Continuous J →
      (∀ s : Lp.simpleFunc E 1 μ, J (s : Lp E 1 μ) =
        (Lp.simpleFunc.toSimpleFunc s).integral μ) → J = L1.integralCLM) := by
  intro X E m inst realE complete μ
  have hs (s : Lp.simpleFunc E 1 μ) :
      L1.integralCLM (s : Lp E 1 μ) = (Lp.simpleFunc.toSimpleFunc s).integral μ := by
    rw [← L1.integral_eq, L1.SimpleFunc.integral_L1_eq_integral]
    rfl
  refine ⟨inferInstance, L1.integralCLM.continuous, ?_, hs, ?_⟩
  · intro f hf
    exact (MeasureTheory.integral_eq f hf).trans (L1.integral_eq _)
  · intro J hJ hJs
    apply (Lp.simpleFunc.denseRange (E := E) (μ := μ) ENNReal.one_ne_top).equalizer hJ
      L1.integralCLM.continuous
    funext s
    exact (hJs s).trans (hs s).symm

theorem map_integral :
  ∀ {𝕜 : Type w} [RCLike 𝕜] {X : Type u} {E : Type v} {F : Type z}
    [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (μ : Measure X) (T : E →L[𝕜] F) (f : X → E),
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    letI : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ 𝕜 F
    Integrable f μ → Integrable (fun x => T (f x)) μ ∧
      T (∫ x, f x ∂μ) = ∫ x, T (f x) ∂μ := by
  intro 𝕜 k X E F m e ke ce a kf cf μ T f
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ 𝕜 F
  intro hf
  exact ⟨T.integrable_comp hf, (T.integral_comp_comm hf).symm⟩

theorem norm_bound :
  ∀ {X : Type u} {E : Type v} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (μ : Measure X) (f : X → E) (A : Set X),
    Integrable f μ → MeasurableSet A →
    ‖∫ x in A, f x ∂μ‖ ≤ ∫ x in A, ‖f x‖ ∂μ := by
  intro X E m inst realE complete μ f A _ _
  exact norm_integral_le_integral_norm f

theorem dominated_convergence :
  ∀ {X : Type u} {E : Type v} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (μ : Measure X)
    (g : ℕ → X → E) (f : X → E) (b : X → ℝ),
    (∀ n, AEStronglyMeasurable (g n) μ) → Integrable b μ →
    (∀ n, ∀ᵐ x ∂μ, ‖g n x‖ ≤ b x) →
    (∀ᵐ x ∂μ, Tendsto (fun n => ‖g n x - f x‖) atTop (𝓝 0)) →
    BochnerIntegrable μ f ∧ (∀ n, Integrable (g n) μ) ∧
    Tendsto (fun n => ∫ x, ‖g n x - f x‖ ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  intro X E m inst realE complete μ g f b hg hb hbound hlim
  obtain ⟨_, hgi, hfi, _, herr, hint⟩ :=
    ExpandedFA.FunctionSpaces.bochner_dominated_convergence μ g f b
      (fun n => (strong_iff μ _).mp (hg n))
      ((ExpandedFA.FunctionSpaces.bochnerIntegrable_identification μ b).mpr hb)
      hbound hlim
  exact ⟨(identification μ f).mpr
    ((ExpandedFA.FunctionSpaces.bochnerIntegrable_identification μ f).mp hfi),
    fun n => (ExpandedFA.FunctionSpaces.bochnerIntegrable_identification μ _).mp (hgi n),
    herr, hint⟩

end JointAnalysis.AN03.D01_02
