import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.BlockHolomorphic
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.BlockDimension

open CategoryTheory.Limits
namespace FourVolumes.AN05.BlockO
open BlockHolomorphic ManifoldForms Godement

def presentationType : Prop :=
  ∀ n : ℕ, ∃ A : ComplexAtlas (ambient n), coord n ∈ A.charts n ∧ Nonempty (Dolbeault A 0)

def rectangleOType : Prop :=
  ∀ {n : ℕ} (A : ComplexAtlas (ambient n)), coord n ∈ A.charts n →
    ∀ (C : Dolbeault A 0) (Q : Block n) (q : ℕ), 0 < q →
      IsZero ((H (TopCat.of ↥(blockSet Q)) q).obj
        (inverseImage (X := ambient n) (blockSet Q) C.omega.sheaf))

def rectangleBoundType : Prop :=
  ∀ {n : ℕ} (Q : Block n) (F : AbSheaf (TopCat.of ↥(blockSet Q))) (q : ℕ),
    blockDim Q < q → IsZero ((H (TopCat.of ↥(blockSet Q)) q).obj F)

def planarOType : Prop :=
  ∀ {n : ℕ} (A : ComplexAtlas (ambient n)), coord n ∈ A.charts n →
    ∀ (C : Dolbeault A 0) (Q : PlanarBlock n) (q : ℕ), 0 < q →
      IsZero ((H (TopCat.of ↥(planarBlockSet Q)) q).obj
        (inverseImage (X := ambient n) (planarBlockSet Q) C.omega.sheaf))

def planarBoundType : Prop :=
  ∀ {n : ℕ} (Q : PlanarBlock n) (F : AbSheaf (TopCat.of ↥(planarBlockSet Q))) (q : ℕ),
    planarBlockDim Q < q → IsZero ((H (TopCat.of ↥(planarBlockSet Q)) q).obj F)

end FourVolumes.AN05.BlockO
