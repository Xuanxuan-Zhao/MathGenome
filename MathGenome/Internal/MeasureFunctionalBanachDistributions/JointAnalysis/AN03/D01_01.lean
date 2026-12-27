import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.FunctionSpaces.BochnerDefinitions
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
universe u v
namespace JointAnalysis.AN03.D01_01


def BochnerIntegrable {X : Type u} {E : Type v} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (f : X → E) : Prop :=
  AEStronglyMeasurable f μ ∧ ∃ s : ℕ → SimpleFunc X E,
    (∀ n, Integrable (s n) μ) ∧
    Tendsto (fun n => eLpNorm (f - ⇑(s n)) 1 μ) atTop (𝓝 0)

theorem strong_iff :
  ∀ {X : Type u} {E : Type v} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (f : X → E), AEStronglyMeasurable f μ ↔
      ∃ s : ℕ → SimpleFunc X E, ∀ᵐ x ∂μ,
        Tendsto (fun n => ‖s n x - f x‖) atTop (𝓝 0) := by
  intro X E m inst μ f
  exact (ExpandedFA.FunctionSpaces.strongMeasurable_identification μ f).symm

theorem simple_iff :
  ∀ {X : Type u} {E : Type v} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (s : SimpleFunc X E),
    Integrable s μ ↔ ∀ y, y ≠ 0 → μ (s ⁻¹' {y}) < ∞ := by
  intro X E m inst μ s
  exact SimpleFunc.integrable_iff

open scoped Classical in
theorem partition :
  ∀ {X : Type u} {E : Type v} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (μ : Measure X) (s : SimpleFunc X E)
    (r : ℕ) (A : Fin r → Set X) (w : Fin r → E),
    (∀ j, MeasurableSet (A j)) → Pairwise (Function.onFun Disjoint A) →
    (∀ j, w j ≠ 0 → μ (A j) < ∞) →
    (∀ x, s x = ∑ j, (A j).indicator (fun _ => w j) x) →
    Integrable s μ ∧ s.integral μ = ∑ j with w j ≠ 0, μ.real (A j) • w j := by
  intro X E m inst realE complete μ s r A w hA _hd hfin hs
  let t : Fin r → X → E := fun j => (A j).indicator (fun _ => w j)
  have ht : ∀ j ∈ Finset.univ, Integrable (t j) μ := by
    intro j _
    apply (integrable_indicator_iff (hA j)).mpr
    by_cases hj : w j = 0
    · simp [hj]
    · exact integrableOn_const (hfin j hj).ne
  have he : (s : X → E) = fun x => ∑ j, t j x := funext hs
  have hi : Integrable s μ := he.symm ▸ integrable_finsetSum Finset.univ ht
  refine ⟨hi, ?_⟩
  rw [s.integral_eq_integral hi, he, integral_finsetSum Finset.univ ht, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  dsimp [t]
  rw [integral_indicator_const _ (hA j)]
  by_cases hj : w j = 0 <;> simp [hj]

theorem representative :
  ∀ {X : Type u} {E : Type v} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (f : X → E), AEStronglyMeasurable f μ →
    ∃ g : X → E, StronglyMeasurable g ∧ f =ᵐ[μ] g ∧ Measurable (fun x => ‖g x‖) ∧
      eLpNorm f 1 μ = ∫⁻ x, ‖g x‖ₑ ∂μ := by
  rintro X E m inst μ f ⟨g, hg, hfg⟩
  refine ⟨g, hg, hfg, hg.norm.measurable, ?_⟩
  rw [eLpNorm_congr_ae hfg, eLpNorm_one_eq_lintegral_enorm hg.aestronglyMeasurable]

theorem class_eq :
  ∀ {X : Type u} {E : Type v} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (f g : X → E) (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ),
    (AEEqFun.mk f hf = AEEqFun.mk g hg ↔ f =ᵐ[μ] g) ∧
    (f =ᵐ[μ] g → eLpNorm f 1 μ = eLpNorm g 1 μ ∧
      (BochnerIntegrable μ f ↔ BochnerIntegrable μ g)) := by
  intro X E m inst μ f g hf hg
  refine ⟨AEEqFun.mk_eq_mk, fun h => ⟨eLpNorm_congr_ae h, ?_⟩⟩
  have eq (s : ℕ → SimpleFunc X E) :
      (fun n => eLpNorm (f - ⇑(s n)) 1 μ) = fun n => eLpNorm (g - ⇑(s n)) 1 μ :=
    funext fun n => eLpNorm_congr_ae (h.sub (EventuallyEq.refl _ _))
  constructor
  · rintro ⟨_, s, hs, ht⟩
    exact ⟨hg, s, hs, (eq s) ▸ ht⟩
  · rintro ⟨_, s, hs, ht⟩
    exact ⟨hf, s, hs, (eq s).symm ▸ ht⟩

end JointAnalysis.AN03.D01_01
