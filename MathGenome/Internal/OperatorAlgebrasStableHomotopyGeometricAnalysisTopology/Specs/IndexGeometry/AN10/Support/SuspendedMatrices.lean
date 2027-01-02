import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Suspension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.StableData

noncomputable section
namespace IndexGeometry.AN10.SuspendedMatrices.Spec
open StableData.Spec Star.Spec Suspension.Spec
universe u
set_option maxHeartbeats 1000000

abbrev U := ForcedUnitization.{u}
abbrev T := unitInterval

def functions : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A],
  ∃ e : U (SA A) →⋆ₐ[ℂ] C(T, U A), Isometry e ∧
    (∀ x t, (e x t).fst = x.fst ∧ (e x t).snd = x.snd.val t) ∧
    ∀ f : C(T, U A), f ∈ Set.range e ↔ ∃ c : ℂ,
      (∀ t, (f t).fst = c) ∧ ∀ t ∈ ({0,1} : Set T), f t = algebraMap ℂ (U A) c

/-- Fixing the scalar matrix gives precisely the based loop fiber.
The continuity test applies in particular to homotopies on the closed square. -/
def matrices : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A],
  ∃ E : ∀ n, AugMat (SA A) n →⋆ₐ[ℂ] C(T, AugMat A n),
    (∀ n, Isometry (E n)) ∧
    (∀ n (x : AugMat (SA A) n) t i j,
      (E n x t i j).fst = (x i j).fst ∧ (E n x t i j).snd = (x i j).snd.val t) ∧
    (∀ n (P : Mat ℂ n) (f : C(T, AugMat A n)),
      (∃ x, scalarPart (SA A) x = P ∧ E n x = f) ↔
      (∀ t, scalarPart A (f t) = P) ∧ ∀ t ∈ ({0,1} : Set T), f t = scalarLift A P) ∧
    (∀ n (P : Mat ℂ n) t, E n (scalarLift (SA A) P) t = scalarLift A P) ∧
    (∀ n (x : AugMat (SA A) n),
      (RelativeUnitary (SA A) x ↔ ∀ t, RelativeUnitary A (E n x t)) ∧
      (RelativeInvertible (SA A) x ↔ ∀ t, RelativeInvertible A (E n x t)) ∧
      (Projection (U (SA A)) x ↔ ∀ t, Projection (U A) (E n x t))) ∧
    (∀ m n (x : AugMat (SA A) m) (y : AugMat (SA A) n) t,
      E (m+n) (blockSum x y) t = blockSum (E m x t) (E n y t)) ∧
    (∀ m n (h : m ≤ n) (x : AugMat (SA A) m) t,
      E n (identityPad (U (SA A)) h x) t = identityPad (U A) h (E m x t) ∧
      E n (zeroPad (U (SA A)) h x) t = zeroPad (U A) h (E m x t)) ∧
    ∀ n (p : T → AugMat (SA A) n), Continuous p ↔
      Continuous (fun st : T × T => E n (p st.1) st.2)

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing
/-- Applied pointwise, the second coordinate is fixed at P, and the first
coordinate ranges over ordinary loops based at the ordinary scalar lift. -/

def ordinary : Prop :=
  ∀ (A : Type u) [CStarAlgebra A],
  ∃ D : ∀ n, AugMat A n ≃⋆ₐ[ℂ] (Mat A n × Mat ℂ n),
    (∀ n, Isometry (D n)) ∧
    (∀ n x, D n x = (amplify (fun a : U A => a.snd + a.fst • (1 : A)) x, scalarPart A x)) ∧
    (∀ n P, (D n (scalarLift A P)).1 = amplify (algebraMap ℂ A) P) ∧
    (∀ n x, scalarPart A x = 1 →
      (RelativeUnitary A x ↔ (D n x).1 ∈ unitary _) ∧
      (RelativeInvertible A x ↔ IsUnit (D n x).1)) ∧
    (∀ n x, Projection (U A) x ↔ Projection A (D n x).1 ∧ Projection ℂ (D n x).2) ∧
    (∀ m n x y, (D (m+n) (blockSum x y)).1 = blockSum (D m x).1 (D n y).1) ∧
    ∀ m n (h : m ≤ n) x,
      (D n (identityPad (U A) h x)).1 = identityPad A h (D m x).1 ∧
      (D n (zeroPad (U A) h x)).1 = zeroPad A h (D m x).1

end IndexGeometry.AN10.SuspendedMatrices.Spec
