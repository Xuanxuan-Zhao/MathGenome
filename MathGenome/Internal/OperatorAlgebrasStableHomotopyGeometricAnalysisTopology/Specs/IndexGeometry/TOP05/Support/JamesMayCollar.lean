import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesMayGeometry

open Set KTheoryFoundations.QuasifibrationExcisionSpec
namespace IndexGeometry.TOP05.JamesApproximation.May.CollarSpec

def steps {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E,B)) (F : ℕ → Set B) : Prop :=
  ∀ n : ℕ, ∃ U : Set (F (n+1)), IsOpen U ∧
    U ∪ {z : F (n+1) | z.val ∉ F n} = univ ∧
    Nonempty (Collar (restrictProjection (restrictProjection p (F (n+1))) U)
      (restrictProjection p (F n)))

def firstCollar : Prop := ∀ r : ℕ, 1 ≤ r → steps (first (r+1)) (firstStage (r+1))
def secondCollar : Prop := ∀ r : ℕ, 1 ≤ r → steps (second r) (secondStage r)

end IndexGeometry.TOP05.JamesApproximation.May.CollarSpec
