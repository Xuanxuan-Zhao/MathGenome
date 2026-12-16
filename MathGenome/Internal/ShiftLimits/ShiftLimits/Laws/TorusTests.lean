import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.FiniteFourier
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.ProductConvergence
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.TorusTests
import Mathlib.MeasureTheory.Integral.Pi

open Filter MeasureTheory
open scoped Topology

namespace ShiftLimits

noncomputable section

abbrev torusMoment := @TorusTestsSpec.moment

private theorem finiteFourierMoment_map_restrict {ι : Type*}
    (μ : ProbabilityMeasure (ι → Circle)) (H : Finset ι) (a : ι → ℤ) :
    finiteFourierMoment (μ.map H.restrict) (fun i : H => a i) = torusMoment μ H a := by
  change (∫ x, finiteCircleMonomial (fun i : H => a i) x
      ∂((μ : Measure (ι → Circle)).map H.restrict)) =
    ∫ x, circleMonomial H a x ∂(μ : Measure (ι → Circle))
  rw [integral_map (Finset.measurable_restrict H).aemeasurable
    (finiteCircleMonomial (fun i : H => a i)).continuous.aestronglyMeasurable]
  apply integral_congr_ae
  exact Eventually.of_forall fun x =>
    Finset.prod_coe_sort (s := H) (f := fun i => (x i : ℂ) ^ a i)

private theorem exists_exponent_extension {ι : Type*} (H : Finset ι) (b : H → ℤ) :
    ∃ a : ι → ℤ, (fun i : H => a i) = b := by
  classical
  refine ⟨fun i => if h : i ∈ H then b ⟨i, h⟩ else 0, ?_⟩
  funext i
  exact dite_eq_left i.property

/-- Signed moments on finite sets of sites determine the probability law. -/
theorem torusLaw_eq_iff_moments {ι : Type*}
    (μ ν : ProbabilityMeasure (ι → Circle)) :
    μ = ν ↔ ∀ (H : Finset ι) (a : ι → ℤ), torusMoment μ H a = torusMoment ν H a := by
  constructor
  · rintro rfl H a
    rfl
  · intro h
    apply probabilityMeasure_ext_finiteMarginals μ ν
    intro H
    apply (finiteLaw_eq_iff_moments _ _).mpr
    intro b
    obtain ⟨a, rfl⟩ := exists_exponent_extension H b
    simpa only [finiteFourierMoment_map_restrict] using h H a

/-- Weak convergence on a countable product of circles is equivalent to convergence
of each finite signed moment to its value under the specified limit law. -/
theorem torusLaw_weakConverges_iff_moments {ι : Type*} [Countable ι]
    (μs : ℕ → ProbabilityMeasure (ι → Circle)) (μ : ProbabilityMeasure (ι → Circle)) :
    WeakConverges atTop μs μ ↔ ∀ (H : Finset ι) (a : ι → ℤ),
      Tendsto (fun n => torusMoment (μs n) H a) atTop (𝓝 (torusMoment μ H a)) := by
  let : PolishSpace Circle := (Metric.isClosed_sphere : IsClosed (Metric.sphere (0 : ℂ) 1)).polishSpace
  change ProcessSpec.WeakConverges atTop μs μ ↔ _
  rw [weakConverges_pi_iff_finiteMarginals (E := fun _ : ι => Circle) μs μ]
  constructor
  · intro h H a
    simpa only [finiteFourierMoment_map_restrict] using
      (finiteLaw_weakConverges_iff_moments atTop _ _).mp (h H) (fun i : H => a i)
  · intro h H
    apply (finiteLaw_weakConverges_iff_moments atTop _ _).mpr
    intro b
    obtain ⟨a, rfl⟩ := exists_exponent_extension H b
    simpa only [finiteFourierMoment_map_restrict] using h H a

/-- Factorization of the monomial integrals characterizes the product of the given
one-site probability measures. -/
theorem torusLaw_eq_product_iff_moments {ι : Type*}
    (μ : ProbabilityMeasure (ι → Circle)) (ν : ι → ProbabilityMeasure Circle) :
    (μ : Measure (ι → Circle)) = Measure.infinitePi (fun i => (ν i : Measure Circle)) ↔
      ∀ (H : Finset ι) (a : ι → ℤ),
        torusMoment μ H a = ∏ i ∈ H, fourierMoment (ν i) (a i) := by
  let ρ : ProbabilityMeasure (ι → Circle) :=
    ⟨Measure.infinitePi (fun i => (ν i : Measure Circle)), inferInstance⟩
  have prodMoment (H : Finset ι) (a : ι → ℤ) :
      torusMoment ρ H a = ∏ i ∈ H, fourierMoment (ν i) (a i) := by
    rw [← finiteFourierMoment_map_restrict]
    change (∫ x, ∏ i : H, (x i : ℂ) ^ a i
        ∂((Measure.infinitePi (fun i => (ν i : Measure Circle))).map H.restrict)) =
      ∏ i ∈ H, fourierMoment (ν i) (a i)
    rw [Measure.infinitePi_map_restrict,
      integral_fintype_prod_eq_prod (fun (i : H) (z : Circle) => (z : ℂ) ^ a i)]
    exact Finset.prod_coe_sort (s := H) (f := fun i => fourierMoment (ν i) (a i))
  change (μ : Measure (ι → Circle)) = (ρ : Measure (ι → Circle)) ↔ _
  rw [ProbabilityMeasure.toMeasure_injective.eq_iff, torusLaw_eq_iff_moments]
  simp only [prodMoment]

theorem processLaw_eq_iff_moments (μ ν : ProcessLaw Circle) :
    μ = ν ↔ ∀ (H : Finset ℤ) (a : ℤ → ℤ), processMoment μ H a = processMoment ν H a :=
  torusLaw_eq_iff_moments μ ν

theorem processLaw_weakConverges_iff_moments (μs : ℕ → ProcessLaw Circle)
    (μ : ProcessLaw Circle) :
    WeakConverges atTop μs μ ↔ ∀ (H : Finset ℤ) (a : ℤ → ℤ),
      Tendsto (fun n => processMoment (μs n) H a) atTop (𝓝 (processMoment μ H a)) :=
  torusLaw_weakConverges_iff_moments μs μ

theorem processLaw_eq_iid_iff_moments (μ : ProcessLaw Circle) (ν : ProbabilityMeasure Circle) :
    μ = iid ν ↔ ∀ (H : Finset ℤ) (a : ℤ → ℤ),
      processMoment μ H a = ∏ i ∈ H, fourierMoment ν (a i) := by
  rw [← ProbabilityMeasure.toMeasure_injective.eq_iff]
  exact torusLaw_eq_product_iff_moments μ (fun _ => ν)

end

end ShiftLimits
