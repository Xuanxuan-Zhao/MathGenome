import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.VerticalSymbol
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_8
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
namespace IndexGeometry.GEO12.BottKoszul
open Vertical TOP05 TOP05.KoszulSpec TOP05.KoszulClassSpec

abbrev Space (r : ℕ) := EuclideanSpace ℂ (Fin r)
variable {r : ℕ}

def interior (x : Space r) : Op r := ∑ j, x j • iota j

def comparison : Prop := ∀ r : ℕ,
  ∃ F : Forms (Space r) ≃ₗ[ℂ] Fiber r,
    (∀ a, Vertical.grading r (F a) = F (KoszulClassSpec.grading a)) ∧
    (∀ x a, interior x (F a) = F (contract x a)) ∧
    (∀ x a, ContinuousLinearMap.adjoint (interior x) (F a) =
      F (wedge (innerₛₗ ℂ x) a)) ∧
    ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      (e : OrthonormalBasis (Fin r) ℝ V),
      (∀ v η a, bott e v η (F a) =
        F (symbol (z e v η) (innerₛₗ ℂ (z e v η)) a)) ∧
      (∀ g : V ≃ₗᵢ[ℝ] V, ∃ U : Space r ≃ₗᵢ[ℂ] Space r,
        (∀ v η, U (z e v η) = z e (g v) (g η)) ∧
        ∀ v η (a b : Forms (Space r)),
          (∀ n w, b n (U ∘ w) = a n w) →
          ∀ n w, F.symm (bott e (g v) (g η) (F b)) n (U ∘ w) =
            F.symm (bott e v η (F a)) n w)

def normal : Prop :=
  ∀ {r : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : OrthonormalBasis (Fin r) ℝ V) (v η : V),
    bott e v η = interior (z e v η) + ContinuousLinearMap.adjoint (interior (z e v η)) ∧
    (∀ a, Vertical.grading r (bott e v η a) = -(bott e v η (Vertical.grading r a))) ∧
    (∀ a, bott e v η (bott e v η a) = ((‖v‖^2 + ‖η‖^2 : ℝ) : ℂ) • a) ∧
    (v ≠ 0 ∨ η ≠ 0 → Set.BijOn (bott e v η)
      {a | Vertical.grading r a = a} {a | Vertical.grading r a = -a})

def factors : Prop :=
  (∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : OrthonormalBasis (Fin 1) ℝ V) (v η : V),
      bott e v η (EuclideanSpace.single ∅ 1) =
        EuclideanSpace.single {0} (star (z e v η 0))) ∧
  (∀ r, Power r (Space r) (fun x => innerₛₗ ℂ x)) ∧
  clutchType ∧ bundleType.{0}

open scoped TensorProduct InnerProductSpace

def total (x : Space r) : Op r := interior x + ContinuousLinearMap.adjoint (interior x)

/-- Graded tensor formula in arbitrary orthogonal splitting coordinates. -/
def directSum : Prop :=
  ∀ {m n t : ℕ} (s : (Space m × Space n) ≃ₗ[ℂ] Space t),
    (∀ v w, ⟪s v,s w⟫_ℂ = ⟪v.1,w.1⟫_ℂ + ⟪v.2,w.2⟫_ℂ) →
    ∃ T : (Fiber m ⊗[ℂ] Fiber n) ≃ₗ[ℂ] Fiber t,
      ∀ a b, Vertical.grading t (T (a ⊗ₜ[ℂ] b)) =
        T (Vertical.grading m a ⊗ₜ[ℂ] Vertical.grading n b) ∧
      ∀ x y, total (s (x,y)) (T (a ⊗ₜ[ℂ] b)) =
        T (total x a ⊗ₜ[ℂ] b) + T (Vertical.grading m a ⊗ₜ[ℂ] total y b)

end IndexGeometry.GEO12.BottKoszul
