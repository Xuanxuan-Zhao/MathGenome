import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Geometry.CubeGeometry
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open MeasureTheory Set
open scoped ENNReal

namespace Specs.AN06.Geometry

/-- An intersecting cube of at most the side length of Q lies in the concentric triple of Q. -/
def CubeSetSubsetTripleOfInter : Prop :=
  ∀ {d : ℕ} (R Q : CubeValue d), (R.2 : ℝ) ≤ (Q.2 : ℝ) →
    (cubeSetValue R ∩ cubeSetValue Q).Nonempty →
    cubeSetValue R ⊆ cubeSetValue (cubeDilateValue 3 (by norm_num) Q)

/-- Every cube in a finite indexed family is covered by the triple of a single selected cube. -/
def ExistsDisjointCubeTripleCover : Prop :=
  ∀ {d : ℕ} {ι : Type} (Q : ι → CubeValue d) (s : Finset ι),
    ∃ t : Finset ι, t ⊆ s ∧ (t : Set ι).PairwiseDisjoint (fun i => cubeSetValue (Q i)) ∧
      ∀ i ∈ s, ∃ j ∈ t,
        cubeSetValue (Q i) ⊆ cubeSetValue (cubeDilateValue 3 (by norm_num) (Q j))

def IsOpenCubeMaximalSuperlevel : Prop :=
  ∀ {d : ℕ} {f : Point d → ℂ}, LocallyIntegrable f volume → ∀ a : ℝ≥0∞,
    IsOpen {x | a < cubeMaximalValue f x}

def ExistsFiniteCubeCoverOfCompact : Prop :=
  ∀ {d : ℕ} {f : Point d → ℂ}, LocallyIntegrable f volume → ∀ (a : ℝ≥0∞) {K : Set (Point d)},
    IsCompact K → K ⊆ {x | a < cubeMaximalValue f x} →
    ∃ s : Finset (CubeValue d), (∀ Q ∈ s, a < absAverageValue f Q) ∧
      K ⊆ ⋃ Q ∈ s, openCubeSetValue Q

def MeasurableCubeMaximal : Prop :=
  ∀ {d : ℕ} {f : Point d → ℂ}, LocallyIntegrable f volume → Measurable (cubeMaximalValue f)

end Specs.AN06.Geometry
