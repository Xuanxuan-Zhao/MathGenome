import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.DatumSerreRoots
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.ComplexLieBaseChange
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The compact semisimple Lie algebra and marked Cartan in the realization
of an integral root datum in Result D02.08. -/

namespace GeoEleven.D02.DatumCompactFormSpecs

open IntegralRootDatum IntegralDatumSpecs DatumSimpleBasesSpecs
open DatumSerreAlgebraSpecs SerreCartanSpecs
open LieAlgebrasAndRepresentations.Serre LieAlgebrasAndRepresentations.RealForms
open _root_.Specs.LieAlgebrasAndRepresentations
open _root_.Specs.GeoEleven.C05.Complexification (space)
open scoped TensorProduct

universe u

/-- The scalar for the period-lattice convention `ℝ/ℤ`. -/
noncomputable def periodScalar : ℂ := (↑(2 * Real.pi) : ℂ) * Complex.I

/-- The compact form realizes the semisimple part of the datum. The two scalar
extension maps identify the compact Cartan with the Serre Cartan and compare
its roots and coroots in the normalization of the period lattice. -/
def realizationType : Prop := by
  classical
  exact ∀ {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ] (D : IntegralRootDatum Λ)
    (x : {x // isRegularValue D x}),
    let A := cartanMatrixValue D x
    let L := Algebra A
    let H := cartanValue D x
    ∃ finite : Module.Finite ℂ L,
      letI := finite
      ∃ σ : Conjugation L,
      let S := σ.fixed
      ∃ (_ : Module.Finite ℝ S) (T : LieSubalgebra ℝ S)
        (j : corootSpan D.coroots ≃ₗ[ℝ] T) (E : space S ≃ₗ⁅ℂ⁆ L)
        (Eₜ : space T ≃ₗ⁅ℂ⁆ H)
        (e : D.roots ≃ RootDecomposition.rootSet_value H),
        (∀ v : S, v ≠ 0 → TraceCriterion.killingForm_value ℝ S v v < 0) ∧
        IsLieAbelian T ∧
        (∀ v : S, (∀ t : T, ⁅(t : S), v⁆ = 0) → v ∈ T) ∧
        (∀ (z : ℂ) (v : S), E (z ⊗ₜ[ℝ] v) = z • (v : L)) ∧
        (∀ w : space T,
          (Eₜ w : L) = E (_root_.Specs.GeoEleven.C05.ComplexLieBaseChange.map T.incl w)) ∧
        (∀ i : Simple D x,
          (Eₜ (1 ⊗ₜ[ℝ] j (corootVector D (simpleRoot D i))) : L) =
            periodScalar • h A i) ∧
        (∀ (β : D.roots) (y : corootSpan D.coroots),
          (e β).val (Eₜ (1 ⊗ₜ[ℝ] j y)) =
            periodScalar * (restrictRoot D.coroots β.val y : ℂ)) ∧
        (∀ β : D.roots,
          RootForm.coroot_value H (e β).val =
            periodScalar⁻¹ • Eₜ (1 ⊗ₜ[ℝ] j (corootVector D β))) ∧
        ∀ β γ : D.roots,
          (e β).val (RootForm.coroot_value H (e γ).val) =
            (restrictRoot D.coroots β.val (corootVector D γ) : ℂ)

end GeoEleven.D02.DatumCompactFormSpecs
