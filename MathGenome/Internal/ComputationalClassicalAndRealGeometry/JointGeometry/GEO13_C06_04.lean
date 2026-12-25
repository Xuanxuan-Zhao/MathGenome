import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CompactEuler
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C06_04

namespace JointGeometry.GEO13

open Specs.JointGeometry.GEO13_C06_04
open Specs.JointGeometry.GEO13_Cells (DefinableLevels)
open Set FirstOrder

universe u v w i

/-- The geometric Euler characteristic is the signed cell sum in every
compatible definable cylindrical decomposition. -/
theorem geometricEuler_cellFormula : cellFormulaStatement.{u,v,w} := by
  intro F _ _ _ _ E ho n X hX
  refine ⟨cell_decomposition E ho n {X} (finite_singleton X) ?_, ?_⟩
  · intro Y hY
    rcases mem_singleton_iff.mp hY with rfl
    exact hX
  · intro d hd hc
    exact eulerCellSum E X d hd hc

theorem geometricEuler_finiteAdditivity : finiteAdditivityStatement.{u,v,w,i} := by
  intro F _ _ _ _ E ho n ι I X hX hdisj
  exact eulerCharacteristic_biUnion ho I X hX hdisj

theorem geometricEuler_multiplicativity : multiplicativityStatement.{u,v,w} :=
  eulerProduct

theorem geometricEuler_bijectionInvariance : bijectionInvarianceStatement.{u,v,w} :=
  eulerBijection

private theorem definableLevels_of_pure {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [IsRealClosed F] (E : Expansion.{u,v,w} F)
    {n : ℕ} {cells : Set (Cell F n)} (L : CylindricalLevels F cells)
    (h : DefinableLevels (pureExpansion F) L) : DefinableLevels E L := by
  induction L with
  | zero => trivial
  | succ previous stackOver ih =>
    refine ⟨ih h.1, fun c j => ?_⟩
    let _ := orderedRingStructure F
    let _ := E.interpretation
    let _ : E.inclusion.IsExpansionOn F := E.preserves
    have hs : (univ : Set F).Definable orderedRingLanguage
        (sectionCell (stackOver c) j).carrier := h.2 c j
    exact hs.map_expansion E.inclusion

theorem semialgebraic_geometricEuler_decomposition : semialgebraicDecompositionStatement.{u,v,w} := by
  intro F _ _ _ _ n X hX
  have hx : Definable (pureExpansion F) X := (GEO13_Pure.definableIffSemialgebraic X).mpr hX
  obtain ⟨⟨d, hd, hc⟩, hsum⟩ :=
    geometricEuler_cellFormula (pureExpansion F) (GEO13_Pure.pureIsOMinimal F) X hx
  exact ⟨d, hd, hc, hsum d hd hc, fun E => definableLevels_of_pure E d.2 hd⟩

theorem geometricEuler_compactComparison : compactComparisonStatement.{i} :=
  compactEuler_eq_ordinaryEuler

end JointGeometry.GEO13
