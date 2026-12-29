import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.WeakFunctions

open CategoryTheory TopologicalSpace Opposite
universe u
namespace FourVolumes.AN05.Expected

/-- Direct image identification for every normalization. On the regular part
the inverse is precisely pullback along the normalization map. -/
def normalizationImage : Prop :=
  ∀ {X Y : TopCat.{u}} {A : ComplexSpace X} {B : ComplexSpace Y}
    (f : HolomorphicMorphism B A), IsNormalization f →
    ∃ e : directImage f.map B.ring ≅ weakSheaf A,
      ∀ (U : Opens X) (s : weakSections A U),
        (directImage f.map B.ring).obj.map
          (homOfLE (show regPart A U ≤ U from inf_le_left)).op (e.inv.hom.app (op U) s) =
        f.pull.hom.app (op (regPart A U)) s.val

end FourVolumes.AN05.Expected
