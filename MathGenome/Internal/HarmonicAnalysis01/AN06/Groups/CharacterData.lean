import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.PontryaginDual

/-! The character group, bidual evaluation, and scalar Fourier integrals for Chapter 4. -/

open MeasureTheory
open scoped ComplexConjugate

namespace AN06.Groups

universe u

/-- Continuous circle-valued characters with the compact-open topology. -/
abbrev CharacterGroup (G : Type u) [Monoid G] [TopologicalSpace G] : Type u :=
  PontryaginDual G

/-- The character group of an additively written monoid. -/
abbrev AddCharacterGroup (A : Type u) [AddMonoid A] [TopologicalSpace A] : Type u :=
  PontryaginDual (Multiplicative A)

variable {G : Type u} [Monoid G] [TopologicalSpace G]

/-- The canonical evaluation homomorphism into the character bidual. -/
noncomputable def bidualEval : G →* CharacterGroup (CharacterGroup G) where
  toFun x := show PontryaginDual (PontryaginDual G) from
    { toFun := fun χ => χ x
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := show Continuous (fun χ : G →ₜ* Circle => χ x) from
        continuous_eval_const x }
  map_one' := PontryaginDual.ext fun χ => map_one χ
  map_mul' x y := PontryaginDual.ext fun χ => map_mul χ x y

@[simp]
theorem bidualEval_apply (x : G) (χ : CharacterGroup G) : bidualEval x χ = χ x :=
  rfl

theorem continuous_bidualEval (G : Type u) [Monoid G] [TopologicalSpace G]
    [LocallyCompactSpace G] : Continuous (bidualEval (G := G)) := by
  refine ContinuousMonoidHom.continuous_of_continuous_uncurry
    (fun x : G => bidualEval x) ?_
  exact (continuous_eval (F := G →ₜ* Circle)).comp continuous_swap

variable [MeasurableSpace G]

/-- The scalar Fourier integral of a representative at a character. -/
noncomputable def fourierIntegral (μ : Measure G) (f : G → ℂ) (χ : CharacterGroup G) : ℂ :=
  ∫ x, f x * conj (χ x : ℂ) ∂μ

/-- The scalar Fourier transform of an L¹ class, evaluated using its representative. -/
noncomputable def fourier (μ : Measure G) (f : G →₁[μ] ℂ) (χ : CharacterGroup G) : ℂ :=
  fourierIntegral μ f χ

theorem fourier_apply {μ : Measure G} (f : G →₁[μ] ℂ) (χ : CharacterGroup G) :
    fourier μ f χ = ∫ x, f x * conj (χ x : ℂ) ∂μ :=
  rfl

theorem integrable_fourierIntegrand [OpensMeasurableSpace G] {μ : Measure G} {f : G → ℂ}
    (hf : Integrable f μ) (χ : CharacterGroup G) :
    Integrable (fun x => f x * conj (χ x : ℂ)) μ := by
  have hχ : Continuous (fun x => conj (χ x : ℂ)) :=
    Complex.continuous_conj.comp (continuous_subtype_val.comp (map_continuous χ))
  exact hf.mul_bdd (c := 1) hχ.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simp)

theorem fourierIntegral_congr_ae {μ : Measure G} {f g : G → ℂ} (h : f =ᵐ[μ] g) :
    fourierIntegral μ f = fourierIntegral μ g := by
  funext χ
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

theorem integrable_fourierL1Integrand [OpensMeasurableSpace G] {μ : Measure G}
    (f : G →₁[μ] ℂ) (χ : CharacterGroup G) :
    Integrable (fun x => f x * conj (χ x : ℂ)) μ :=
  integrable_fourierIntegrand (L1.integrable_coeFn f) χ

theorem fourier_eq_of_ae_eq {μ : Measure G} (f : G →₁[μ] ℂ) {g : G → ℂ} (h : (f : G → ℂ) =ᵐ[μ] g) :
    fourier μ f = fourierIntegral μ g :=
  fourierIntegral_congr_ae h

end AN06.Groups
