import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.SerreCartan
import MathGenome.Internal.LieAlgebrasAndRepresentations.Specs.LieAlgebrasAndRepresentations.RootForm

/-! The coroot comparison for the semisimple Cartan in the realization in D02.08.
The comparison uses algebraic normalization (the root evaluates to two on its
coroot). To identify with the compact torus convention of D02.08, multiply this
Cartan map by (2\pi i). -/

namespace GeoEleven.D02.DatumSerreRootsSpecs

open IntegralRootDatum IntegralDatumSpecs DatumSimpleBasesSpecs DatumSerreAlgebraSpecs
open SerreCartanSpecs LieAlgebrasAndRepresentations.Serre
open _root_.Specs.LieAlgebrasAndRepresentations

universe u

/-- The real Cartan identification given by the simple coroot basis intertwines
all root evaluations and carries every prescribed coroot to the Killing-normalized
algebra coroot. Its image spans the complex Cartan. -/
def corootCorrespondenceType : Prop := by
  classical
  exact ∀ {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ] (D : IntegralRootDatum Λ)
    (x : {x // isRegularValue D x}),
    let A := cartanMatrixValue D x
    let H := cartanValue D x
    ∃ finite : Module.Finite ℂ (Algebra A),
      letI := finite
      ∃ F : corootSpan D.coroots →ₗ[ℝ] H,
        Function.Injective F ∧ Submodule.span ℂ (Set.range F) = ⊤ ∧
        (∀ i : Simple D x, (F (corootVector D (simpleRoot D i)) : Algebra A) = h A i) ∧
        ∃ e : D.roots ≃ RootDecomposition.rootSet_value H,
          (∀ (β : D.roots) (y : corootSpan D.coroots),
            (e β).val (F y) = (restrictRoot D.coroots β.val y : ℂ)) ∧
          (∀ β : D.roots, F (corootVector D β) = RootForm.coroot_value H (e β).val)

end GeoEleven.D02.DatumSerreRootsSpecs
