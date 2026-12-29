import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.GaussianNull
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.HaarGeometry
import Mathlib.Analysis.Matrix.Order

noncomputable section
open MeasureTheory Matrix
open scoped MatrixOrder InnerProductSpace
namespace A056.PolarRotation
open GaussianNull

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
def array {d : ℕ} (x : Entries d d) : Mat d := Matrix.of fun i j => x (i,j)

def coordinates {d : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (b : E d ≃ₗᵢ[ℝ] H) : Mat d ≃⋆ₐ[ℝ] (H →L[ℝ] H) :=
  Matrix.toEuclideanCLM.trans b.conjStarAlgEquiv

def IsPolar {d : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (b : E d ≃ₗᵢ[ℝ] H) (f : Entries d d → Orthogonal H) : Prop :=
  Measurable f ∧ (∀ᵐ x ∂law d d, IsUnit (array x)) ∧
  ∀ x, IsUnit (array x) →
    (f x : H →L[ℝ] H) = coordinates b (array x * (CFC.abs (array x))⁻¹)

namespace Spec

def polar_law : Prop :=
  ∀ {d : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (b : E d ≃ₗᵢ[ℝ] H),
    ∃ f, IsPolar b f ∧ (law d d).map f = orthogonalHaar H

def stabilizer_polar : Prop :=
  ∀ {n : ℕ} (W : Submodule ℝ (E n)),
    ∃ (b : E (Module.finrank ℝ ↥Wᗮ) ≃ₗᵢ[ℝ] ↥Wᗮ) (f : Entries _ _ → Orthogonal ↥Wᗮ),
      IsPolar b f ∧ (law _ _).map (extendRotation W ∘ f) = stabilizerLaw W

def projection_rank : Prop :=
  ∀ {n m : ℕ} (P V : G n m), ∀ᵐ Q ∂planeLaw V,
    Module.finrank ℝ (Q.val.toLinearMap.comp (planeSubspace P).subtype).range = m

end Spec
end A056.PolarRotation
