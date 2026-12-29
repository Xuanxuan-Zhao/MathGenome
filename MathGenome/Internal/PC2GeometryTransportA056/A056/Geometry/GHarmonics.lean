import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GHarmonics

noncomputable section
namespace A056.Geometry.GHarmonics

abbrev SphereSmooth : ∀ {n : ℕ}, (UnitSphere n → ℝ) → Prop := @Geometry.SphereSmooth
abbrev SphereEven : ∀ {n : ℕ}, (UnitSphere n → ℝ) → Prop := @Geometry.SphereEven
abbrev cosineTransform : ∀ {n : ℕ}, (UnitSphere n → ℝ) → (UnitSphere n → ℝ) := @Geometry.cosineTransform
abbrev polynomialLaplacian : (n : ℕ) → MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ := @Geometry.polynomialLaplacian
abbrev restrictPolynomial : (n : ℕ) → MvPolynomial (Fin n) ℝ →ₗ[ℝ] (UnitSphere n → ℝ) := @Geometry.restrictPolynomial
abbrev sphericalHarmonics : (n : ℕ) → ℕ → Submodule ℝ (UnitSphere n → ℝ) := @Geometry.sphericalHarmonics
abbrev IsHarmonicProjection : ∀ {n : ℕ}, ℕ → (UnitSphere n → ℝ) → (UnitSphere n → ℝ) → Prop := @Geometry.IsHarmonicProjection
abbrev sphereRadialExtension : ∀ {n : ℕ}, (UnitSphere n → ℝ) → E n → ℝ := @Geometry.sphereRadialExtension
abbrev rotationDerivative : ∀ {n : ℕ}, Fin n → Fin n → (UnitSphere n → ℝ) → (UnitSphere n → ℝ) := @Geometry.rotationDerivative
abbrev sphereLaplacian : ∀ {n : ℕ}, (UnitSphere n → ℝ) → (UnitSphere n → ℝ) := @Geometry.sphereLaplacian

end A056.Geometry.GHarmonics

namespace A056.Geometry
variable {n l : ℕ}

theorem mem_sphericalHarmonics_iff (Y : UnitSphere n → ℝ) :
    Y ∈ sphericalHarmonics n l ↔
      ∃ P : MvPolynomial (Fin n) ℝ, P.IsHomogeneous l ∧
        (∑ i : Fin n, MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) = 0 ∧
        ∀ u : UnitSphere n, MvPolynomial.aeval (fun i => u.val i) P = Y u := by
  rw [sphericalHarmonics, Submodule.mem_map]
  simp only [Submodule.mem_inf, MvPolynomial.mem_homogeneousSubmodule,
    LinearMap.mem_ker, polynomialLaplacian, LinearMap.sum_apply, LinearMap.comp_apply,
    and_assoc]
  apply exists_congr
  intro P
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  exact funext_iff

@[simp] theorem sphereRadialExtension_apply (f : UnitSphere n → ℝ) (u : UnitSphere n) :
    sphereRadialExtension f u.val = f u := by
  have hu : ‖u.val‖ = 1 := by simp
  have hn : u.val ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  unfold sphereRadialExtension
  rw [dite_eq_right hn]
  apply congrArg f
  apply Subtype.ext
  simp [hu]

end A056.Geometry
