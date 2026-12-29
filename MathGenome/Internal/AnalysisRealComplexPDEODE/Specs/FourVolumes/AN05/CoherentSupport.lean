import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.SpaceCharts
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section
open CategoryTheory TopologicalSpace Opposite
universe u
namespace FourVolumes.AN05
variable {X : TopCat.{u}}

def moduleSupport {R : Rings X} (F : Modules R) : Set X :=
  {x | Nontrivial ↥((underlying F).presheaf.stalk x)}

/-- The chosen relation columns are written as rows, transposing the square minor. -/
def relationMinor (A : ComplexSpace X) {V : Opens X} {b m : ℕ}
    (r : Fin m → Fin b → Scalars A.ring V) (e : Fin b ↪ Fin m) : Scalars A.ring V :=
  letI : CommRing (Scalars A.ring V) := { (inferInstance : Ring (Scalars A.ring V)) with
    mul_comm := A.comm V }
  (Matrix.of fun i => r (e i)).det

def Expected.supportByMinors : Prop :=
  ∀ {X : TopCat.{u}} (A : ComplexSpace X) (F : Modules A.ring)
    {U V : Opens X} {b m : ℕ} (s : Fin b → Sections F U) (h : V ≤ U)
    (r : Fin m → ↥(relations F s h)), generates F s →
    (∀ (W : Opens X) (k : W ≤ V) (a : ↥(relations F s (k.trans h))) (x : X), x ∈ W →
      ∃ (T : Opens X) (l : T ≤ W), x ∈ T ∧ ∃ c : Fin m → Scalars A.ring T,
        (∑ j, c j • restrictTuple A.ring (l.trans k) (r j).val) = restrictTuple A.ring l a.val) →
    ∀ y : V, y.val ∈ moduleSupport F ↔
      ∀ e : Fin b ↪ Fin m, VanishesAt A (relationMinor A (fun j => (r j).val) e) y

def Expected.coherentSupport : Prop :=
  ∀ {X : TopCat.{u}} (A : ComplexSpace X) (F : Modules A.ring), coherent F →
    IsClosed (moduleSupport F) ∧ SpaceAnalyticSubset A (moduleSupport F)

end FourVolumes.AN05
