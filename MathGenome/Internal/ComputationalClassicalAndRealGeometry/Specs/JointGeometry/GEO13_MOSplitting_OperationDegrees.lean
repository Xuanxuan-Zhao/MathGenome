import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_OperationCoproduct

noncomputable section

open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.EM.Specs (Family ShiftModel operationUnit)
open JointGeometry.StableBasis.Specs (HClass)
open JointGeometry.OperationCoproduct.Specs (Grade Total)
open Specs.JointGeometry.GEO13 (hilbertProduct steenrodParts)

namespace JointGeometry.MOSplitting.OperationDegrees.Specs

/-- The homogeneous inclusions with the scalar action of the selected bialgebra. -/
def inclusion (S : ShiftModel.{0}) (D : Family.{0})
    [∀ d, AddCommGroup (Grade S D d)] [∀ d, Module F₂ (Grade S D d)]
    [DirectSum.GSemiring (Grade S D)] [Bialgebra F₂ (Total S D)]
    : letI : Module F₂ (Total S D) := Algebra.toModule
      ∀ (hscalar : ∀ (d : ℕ) (t : F₂) (x : Grade S D d),
        DirectSum.of (Grade S D) d (t • x) =
          @SMul.smul F₂ (Total S D) Algebra.toSMul t (DirectSum.of (Grade S D) d x))
        (d : ℕ), Grade S D d →ₗ[F₂] Total S D :=
  letI : Module F₂ (Total S D) := Algebra.toModule
  fun hscalar d => { DirectSum.of (Grade S D) d with map_smul' := hscalar d }

namespace Expected

/-- Degree data for the chosen stable operation groups and their homogeneous images. -/
def operationDegrees : Prop :=
  ∀ (D : Family.{0}) (S : ShiftModel.{0})
    (G : ∀ d, AddCommGroup (Grade S D d))
    (V : letI := G
      ∀ d, Module F₂ (Grade S D d)),
    letI := G
    letI := V
    ∀ (g : DirectSum.GSemiring (Grade S D)),
      letI := g
      ∀ (B : Bialgebra F₂ (Total S D)),
        letI := B
        letI : Module F₂ (Total S D) := Algebra.toModule
        ∀ (hscalar : ∀ (d : ℕ) (t : F₂) (x : Grade S D d),
          DirectSum.of (Grade S D) d (t • x) =
          @SMul.smul F₂ (Total S D) Algebra.toSMul t (DirectSum.of (Grade S D) d x)),
          let incl := inclusion S D hscalar
          let Agrade : ℕ → Submodule F₂ (Total S D) := fun d => (incl d).range
          (∀ q : ℤ, q < 0 → Subsingleton (HClass S D q)) ∧
          (∀ d : ℕ, FiniteDimensional F₂ (Grade S D d) ∧ FiniteDimensional F₂ (Agrade d)) ∧
          PowerSeries.mk (fun d => (Module.finrank F₂ (Grade S D d) : ℤ)) =
            hilbertProduct steenrodParts ∧
          PowerSeries.mk (fun d => (Module.finrank F₂ (Agrade d) : ℤ)) =
            hilbertProduct steenrodParts ∧
          (DirectSum.of (Grade S D) 0 (operationUnit S D) = 1 →
            ∀ a : Total S D, a ∈ Agrade 0 ↔ ∃ t : F₂, algebraMap F₂ (Total S D) t = a)

end Expected
end JointGeometry.MOSplitting.OperationDegrees.Specs
