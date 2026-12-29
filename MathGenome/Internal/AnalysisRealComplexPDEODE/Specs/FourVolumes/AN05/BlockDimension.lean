import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Blocks
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CechDescent

open CategoryTheory CategoryTheory.Limits
namespace FourVolumes.AN05.BlockDimension
open Cech Godement

/-- Bound the number of distinct indices containing any one point. -/
def Fine (X : TopCat.{0}) (d : ℕ) : Prop :=
  ∀ U : Cover X, ∃ V : Cover X, Nonempty (Refinement V U) ∧
    ∀ (x : X) (l : List (Idx V)), l.Nodup → (∀ i ∈ l, x ∈ V.sets i) → l.length ≤ d + 1

def Bound (X : TopCat.{0}) (d : ℕ) : Prop :=
  Fine X d ∧ ∀ (A : AbSheaf X) (q : ℕ), d < q → IsZero ((H X q).obj A)

def rectangleType : Prop :=
  ∀ {m : ℕ} (Q : Block m), Bound (TopCat.of ↥(blockSet Q)) (blockDim Q)

def planarType : Prop :=
  ∀ {m : ℕ} (Q : PlanarBlock m), Bound (TopCat.of ↥(planarBlockSet Q)) (planarBlockDim Q)

end FourVolumes.AN05.BlockDimension
