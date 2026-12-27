import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.PettisSeries
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.BochnerCompletion
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D01_02

open MeasureTheory
universe u v w
namespace JointAnalysis.AN03.D01_05
open D01_01 D01_04

theorem bochner_pettis :
  ∀ {X : Type u} [MeasurableSpace X] {E : Type v} [NormedAddCommGroup E]
    (𝕜 : Type) [RCLike 𝕜] [NormedSpace 𝕜 E] [CompleteSpace E]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure X) [μ.IsComplete] (f : X → E),
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    BochnerIntegrable μ f → ∃ hp : PettisIntegrable 𝕜 μ f,
      ∀ (A : Set X) (hA : MeasurableSet A),
        pettisIntegral 𝕜 μ f hp A hA = ∫ x in A, f x ∂μ := by
  intro X m E e 𝕜 k ke ce mk bk μ c f
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  intro hf
  have hi := (D01_02.identification μ f).mp hf
  have hr (A : Set X) : Represents 𝕜 μ f A (∫ x in A, f x ∂μ) :=
    fun ℓ => (ℓ.integral_comp_comm hi.integrableOn).symm
  have hp : PettisIntegrable 𝕜 μ f := by
    refine ⟨fun ℓ => ?_, fun A _ => ⟨_, hr A⟩⟩
    have h := ℓ.integrable_comp hi
    exact (C02_04.scalarIntegrable_iff μ _).mpr
      ⟨h.aemeasurable.nullMeasurable.measurable_of_complete, h⟩
  exact ⟨hp, fun A hA => represents_unique 𝕜 μ f A
    (pettisIntegral_spec 𝕜 μ f hp A hA) (hr A)⟩

theorem representative_completion :
  ∀ {X : Type u} [MeasurableSpace X] {E : Type v} [NormedAddCommGroup E]
    (𝕜 : Type) [RCLike 𝕜] [NormedSpace 𝕜 E] [CompleteSpace E]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure X) (f : X → E),
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    BochnerIntegrable μ f →
    (∃ g : X → E, StronglyMeasurable g ∧ f =ᵐ[μ] g ∧ BochnerIntegrable μ g ∧
      (∀ ℓ : E →L[𝕜] 𝕜, C02_04.scalarIntegrable μ (fun x => ℓ (g x))) ∧
      ∀ A : Set X, MeasurableSet A →
        Represents 𝕜 μ g A (∫ x in A, g x ∂μ) ∧
        (∫ x in A, g x ∂μ) = ∫ x in (A : Set (NullMeasurableSpace X μ)), f x ∂μ.completion) ∧
    (∃ hp : PettisIntegrable 𝕜 μ.completion f,
      ∀ (A : Set (NullMeasurableSpace X μ)) (hA : MeasurableSet A),
        pettisIntegral 𝕜 μ.completion f hp A hA = ∫ x in A, f x ∂μ.completion) := by
  intro X m E e 𝕜 k ke ce mk bk μ f
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  intro hf
  refine ⟨?_, bochner_pettis 𝕜 μ.completion f ((BochnerCompletion.classes μ f).2.2.2.2.mp hf)⟩
  have hi := (D01_02.identification μ f).mp hf
  obtain ⟨g, hg, he⟩ := hi.aestronglyMeasurable
  have hgi := hi.congr he
  refine ⟨g, hg, he, (D01_02.identification μ g).mpr hgi, ?_, ?_⟩
  · intro ℓ
    exact (C02_04.scalarIntegrable_iff μ _).mpr
      ⟨(ℓ.continuous.comp_stronglyMeasurable hg).measurable, ℓ.integrable_comp hgi⟩
  · intro A hA
    exact ⟨fun ℓ => (ℓ.integral_comp_comm hgi.integrableOn).symm,
      (integral_congr_ae (ae_restrict_of_ae he.symm)).trans
        (BochnerCompletion.setIntegral_eq μ f hi.aestronglyMeasurable A hA)⟩

theorem countably_additive :
  ∀ {X : Type u} [MeasurableSpace X] {E : Type v} [NormedAddCommGroup E]
    (𝕜 : Type) [RCLike 𝕜] [NormedSpace 𝕜 E] [CompleteSpace E]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure X) [μ.IsComplete]
    (f : X → E) (hf : PettisIntegrable 𝕜 μ f)
    (A : ℕ → Set X) (hA : ∀ n, MeasurableSet (A n)),
    Pairwise (Function.onFun Disjoint A) →
    HasSum (fun n => pettisIntegral 𝕜 μ f hf (A n) (hA n))
      (pettisIntegral 𝕜 μ f hf (⋃ n, A n) (MeasurableSet.iUnion hA)) := by
  exact @PettisSeries.hasSum_pettisIntegral.{u,v}

theorem map_pettis :
  ∀ {X : Type u} [MeasurableSpace X] {E : Type v} [NormedAddCommGroup E]
    (𝕜 : Type) [RCLike 𝕜] [NormedSpace 𝕜 E] [CompleteSpace E]
    {F : Type w} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure X) [μ.IsComplete]
    (f : X → E) (hf : PettisIntegrable 𝕜 μ f) (T : E →L[𝕜] F),
    ∃ ht : PettisIntegrable 𝕜 μ (T ∘ f), ∀ (A : Set X) (hA : MeasurableSet A),
      pettisIntegral 𝕜 μ (T ∘ f) ht A hA = T (pettisIntegral 𝕜 μ f hf A hA) := by
  intro X m E e 𝕜 k ke ce F a kf cf mk bk μ c f hf T
  have hr (A : Set X) (hA : MeasurableSet A) :
      Represents 𝕜 μ (T ∘ f) A (T (pettisIntegral 𝕜 μ f hf A hA)) :=
    fun ℓ => pettisIntegral_spec 𝕜 μ f hf A hA (ℓ.comp T)
  have ht : PettisIntegrable 𝕜 μ (T ∘ f) :=
    ⟨fun ℓ => hf.1 (ℓ.comp T), fun A hA => ⟨_, hr A hA⟩⟩
  exact ⟨ht, fun A hA => represents_unique 𝕜 μ (T ∘ f) A
    (pettisIntegral_spec 𝕜 μ _ ht A hA) (hr A hA)⟩

end JointAnalysis.AN03.D01_05
