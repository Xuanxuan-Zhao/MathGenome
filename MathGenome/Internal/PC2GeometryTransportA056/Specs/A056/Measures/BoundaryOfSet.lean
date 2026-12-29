import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.OrientedData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C04_DE_GIORGI

noncomputable section
open MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
namespace A056.BoundaryOfSetSpec

def dx (k : ℕ) : Covector (k+1) (↑k+1) :=
  (forgetContinuityEquiv (k+1) (k+1)).symm
    (EuclideanSpace.basisFun (Fin (k+1)) ℝ).toBasis.det

def top : Prop :=
  ∀ {N : ℕ} {s : Set (E N)}, NullMeasurableSet s (euclideanVolume N) →
    let T := orientedCurrent ⊤ (N : ℤ) s (fun _ => 1) (fun _ => standardOrientation N)
    IsIntegerRectifiable T ∧
    (∀ α : TestForm ⊤ (N : ℤ) (N := N),
      T α = ∫ x in s, standardOrientation N (α x) ∂euclideanVolume N) ∧
    (N = 0 → currentBoundary T = 0)

def boundary : Prop :=
  ∀ {k : ℕ} {s : Set (E (k+1))}, HasLocallyFinitePerimeter Set.univ s →
    (∃ (μ : Measure (Set.univ : Set (E (k+1)))) (ν : ↥(Set.univ : Set (E (k+1))) → E (k+1)), IsOutwardPolar s μ ν) ∧
    ∀ {μ : Measure (Set.univ : Set (E (k+1)))} {ν}, IsOutwardPolar s μ ν →
    let M := reducedBoundary μ ν
    let T := orientedCurrent ⊤ (↑k+1) s (fun _ => 1) (fun _ => standardOrientation (k+1))
    ∃ ξ : E (k+1) → ExteriorVector (k+1) k,
      @Measurable _ _ _ (borel _) ξ ∧
      (∀ x ∈ M, IsUnitSimple (m := k) (ξ x) ∧
        ∀ η : ExteriorVector (k+1) k, η = ξ x ↔
          ∀ X, η ((dx k).curryLeft X) = ⟪X, reducedNormal μ ν x⟫) ∧
      (0 < k → OrientedCarrier true ⊤ k M (fun _ => 1) ξ) ∧
      IsIntegerRectifiable (currentBoundary T) ∧
      cast (congrArg (Current (N := k+1) ⊤) (add_sub_cancel_right (k : ℤ) 1)) (currentBoundary T) = orientedCurrent ⊤ k M (fun _ => 1) ξ ∧
      ∀ β : TestForm (N := k+1) ⊤ k,
        (cast (congrArg (Current (N := k+1) ⊤) (add_sub_cancel_right (k : ℤ) 1)) (currentBoundary T)) β = ∫ x in M, ξ x (β x) ∂H k

end A056.BoundaryOfSetSpec
