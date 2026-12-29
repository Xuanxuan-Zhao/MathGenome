import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Forms
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace FourVolumes.EQ01.C07_12.Spec
open FourVolumes.EQ01.Forms.Spec
universe u v

/-- Restriction in both arguments, allowing different trial and multiplier spaces. -/
def discrete {V : Type u} {Q : Type v} [NormedAddCommGroup V] [NormedAddCommGroup Q]
    [NormedSpace ℝ V] [NormedSpace ℝ Q] (b : Coupling V Q)
    (X : Submodule ℝ V) (Y : Submodule ℝ Q) : Coupling X Y :=
  ((ContinuousLinearMap.compL ℝ Y Q ℝ).flip Y.subtypeL).comp (b.comp X.subtypeL)

def fortin : Prop :=
  ∀ {V : Type u} {Q : Type v} [NormedAddCommGroup V] [NormedAddCommGroup Q]
    [InnerProductSpace ℝ V] [InnerProductSpace ℝ Q] [CompleteSpace V] [CompleteSpace Q]
    (b : Coupling V Q) (β C : ℝ), 0 < β → 0 < C →
    (∀ q : Q, β * ‖q‖ ≤ ‖transpose b q‖) →
    ∀ (X : Submodule ℝ V) (Y : Submodule ℝ Q),
    IsClosed (X : Set V) → IsClosed (Y : Set Q) →
    ∀ P : V →L[ℝ] X, ‖P‖ ≤ C →
    (∀ (x : V) (q : Y), b (P x) q = b x q) →
    ∀ q : Y, β / C * ‖q‖ ≤ ‖transpose (discrete b X Y) q‖

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def dot : Coupling Plane Plane := innerSL ℝ
def full : Submodule ℝ Plane := ⊤
def axis : Submodule ℝ Plane := Submodule.span ℝ {EuclideanSpace.single 0 1}
def inclusion : Plane →L[ℝ] full :=
  (ContinuousLinearMap.id ℝ Plane).codRestrict full (fun _ => Submodule.mem_top)
def vertical : full := inclusion (EuclideanSpace.single 1 1)

def kernelExample : Prop :=
  IsClosed (full : Set Plane) ∧ IsClosed (axis : Set Plane) ∧
  (∀ q : Plane, ‖transpose dot q‖ = ‖q‖) ∧
  ‖inclusion‖ ≤ 1 ∧ (∀ (x : Plane) (q : axis), dot (inclusion x) q = dot x q) ∧
  kernel dot = ⊥ ∧ vertical ≠ 0 ∧ vertical ∈ kernel (discrete dot full axis) ∧
  (∀ x ∈ kernel dot, 1 * ‖x‖ ^ 2 ≤ (0 : Coupling Plane Plane) x x) ∧
  ¬ Function.Injective (block (restricted full 0) (discrete dot full axis))

end FourVolumes.EQ01.C07_12.Spec
