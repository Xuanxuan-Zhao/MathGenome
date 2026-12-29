import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.FaceFlux

noncomputable section
open Set MeasureTheory Metric P201 P102.U4.GraphPieces P102.U4.GraphArea
open P102.Sobolev.Geometry P102.Sobolev.Extension
open scoped InnerProductSpace ContDiff
namespace FourVolumes.EQ01.C02_03.Spec
variable {m : ℕ}
abbrev E (m : ℕ) := Space (m+1)
abbrev PatchChart (S : Domain (m+1)) :=
  BoundaryChart (geometricOpen (graphFrame m) S : Set (Ambient m))
abbrev patch {S : Domain (m+1)} (C : PatchChart S) :=
  graphFrame m '' chartImage C.frame C.graphFunction C.center C.radius C.height

/-- Local Lipschitz graph description with the outward unit normal in rigid coordinates. -/
def Oriented (S : Domain (m+1)) (U : Set (E m)) (ν : E m → E m) : Prop :=
  ∀ x ∈ frontier (S : Set _) ∩ U, ∃ C : PatchChart S, x ∈ patch C ∧ patch C ⊆ U ∧
    ∃ a : Space m → Space m,
    GradientRepresentative ⟨ball C.center C.radius, isOpen_ball⟩ C.graphFunction a ∧
    ∀ᵐ z ∂surfaceMeasure ⟨ball C.center C.radius, isOpen_ball⟩ C.graphFunction,
      ν (graphFrame m (C.frame z)) =
        graphFrame m (C.frame.linearIsometryEquiv (normalField a z))

/-- It suffices for the divergence alone among the first derivatives to extend. -/
def Regular (S : Domain (m+1)) (U : Set (E m)) (F : E m → E m) : Prop :=
  ContDiffOn ℝ 1 F ((S : Set _) ∩ U) ∧ ContinuousOn F (closure (S : Set _) ∩ U) ∧
  ∃ d : E m → ℝ, ContinuousOn d (closure (S : Set _) ∩ U) ∧
    EqOn d (divergence F) ((S : Set _) ∩ U)

def extension : Prop :=
  ∀ {m : ℕ} (S : Domain (m+1)), IsBoundedLipschitzOpen S →
    ∀ ν, P201Specs.SmoothFlux.IsGeometricNormalField S ν →
    ∀ u : E m → ℝ, Spatial.Spec.CkUpToBoundary S 1 u →
    ∀ (i : Fin (m+1)) (v : E m → ℝ), ContDiff ℝ ∞ v → HasCompactSupport v →
    -(∫ x in S, u x * gradient v x i) = (∫ x in S, gradient u x i * v x) -
      ∫ x, v x * (u x * ν x i) ∂boundaryMeasure S

/-- The pairings on the two open sides use the respective traces.
The interface measure is Hausdorff measure on the minus boundary restricted to U. -/
def jump : Prop :=
  ∀ {m : ℕ} (U : Set (E m)), IsOpen U →
    ∀ (A B : Domain (m+1)), Disjoint (A : Set (E m)) (B : Set (E m)) →
    frontier (A : Set (E m)) ∩ U = frontier (B : Set (E m)) ∩ U →
    U ⊆ (A : Set (E m)) ∪ (B : Set (E m)) ∪ frontier (A : Set (E m)) →
    ∀ (ν F G : E m → E m), Oriented A U ν → Oriented B U (-ν) →
    Regular A U F → Regular B U G →
    ∀ v : E m → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ U →
    -((∫ x in A, inner ℝ (F x) (gradient v x)) + (∫ x in B, inner ℝ (G x) (gradient v x))) =
      (∫ x in A, divergence F x * v x) + (∫ x in B, divergence G x * v x) +
      ∫ x in U, v x * inner ℝ (G x - F x) (ν x) ∂boundaryMeasure A

def stepFlux (m : ℕ) (x : E m) : E m :=
  if 0 < x (Fin.last m) then coordinate (m+1) (Fin.last m) else 0

def plane : Prop :=
  ∀ m : ℕ, (∀ x : E m, x (Fin.last m) ≠ 0 → divergence (stepFlux m) x = 0) ∧
    ∀ v : E m → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
    -(∫ x, inner ℝ (stepFlux m x) (gradient v x)) =
      ∫ y : Space m, v (graphFrame m (WithLp.toLp 2 (y, (0 : ℝ))))
end FourVolumes.EQ01.C02_03.Spec
