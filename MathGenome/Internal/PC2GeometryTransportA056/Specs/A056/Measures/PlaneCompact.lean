import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PlaneData
import Mathlib.LinearAlgebra.Trace

noncomputable section
open scoped InnerProductSpace
namespace A056.PlaneCompactSpec

def plane_trace_iff : Prop := ∀ {n m : ℕ} (P : E n →L[ℝ] E n),
  (IsStarProjection P ∧ Module.finrank ℝ P.range = m) ↔
  star P = P ∧ P * P = P ∧ LinearMap.trace ℝ (E n) P.toLinearMap = (m : ℝ)

def plane_closed_bounded : Prop := ∀ (n m : ℕ),
  let S := {P : E n →L[ℝ] E n | IsStarProjection P ∧ Module.finrank ℝ P.range = m}
  IsClosed S ∧ Bornology.IsBounded S

def plane_compact : Prop := ∀ (n m : ℕ), CompactSpace (G n m)

def plane_eval : Prop := ∀ (n m : ℕ),
  Continuous (fun p : G n m × E n => p.1.val p.2)

def plane_complement : Prop := ∀ (n m : ℕ),
  ∃ c : G n m → G n (n - m), Continuous c ∧ ∀ V, (c V).val = perpProj V

def plane_frame : Prop := ∀ {n m : ℕ} (V : G n m),
  Nonempty (OrthonormalBasis (Fin m) ℝ (planeSubspace V))

/-- Joint continuity for the operator norm topology on the orthogonal group. -/
def plane_action : Prop := ∀ (n m : ℕ),
  ∃ a : (E n ≃ₗᵢ[ℝ] E n) → G n m → G n m,
    (∀ R V, planeSubspace (a R V) =
      (planeSubspace V).map R.toLinearEquiv.toLinearMap) ∧
    ∀ {T : Type} [TopologicalSpace T] (R : T → E n ≃ₗᵢ[ℝ] E n) (V : T → G n m),
      Continuous (fun t => (R t).toContinuousLinearEquiv.toContinuousLinearMap) →
      Continuous V → Continuous (fun t => a (R t) (V t))

def plane_transitive : Prop := ∀ {n m : ℕ} (V W : G n m),
  ∃ R : E n ≃ₗᵢ[ℝ] E n,
    (planeSubspace V).map R.toLinearEquiv.toLinearMap = planeSubspace W

end A056.PlaneCompactSpec
