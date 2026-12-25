import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C05_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Curve
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Pure

namespace JointGeometry.GEO13_C05_01

open Set
open Specs.JointGeometry.GEO13_C05_01
open Specs.JointGeometry.GEO13_OMin

universe u v w

theorem definable_curve_selection : definableCurveSelectionStatement.{u, v, w} :=
  GEO13.definable_curve_selection

theorem semialgebraic_curve_selection : semialgebraicCurveSelectionStatement.{u} := by
  intro F _ _ _ _ n X a hX ha
  obtain ⟨γ, hcont, hgraph, hzero, hmem⟩ :=
    definable_curve_selection (pureExpansion F) (GEO13_Pure.pureIsOMinimal F)
      ((GEO13_Pure.definableIffSemialgebraic X).mpr hX) ha
  refine ⟨γ, hcont, ?_, hzero, hmem⟩
  apply (GEO13_Pure.definableMapIffSemialgebraicMap _).mp
  unfold Specs.JointGeometry.GEO13_OMin.DefinableMap
  convert hgraph using 1
  ext z
  constructor
  · rintro ⟨x, hx, hy⟩
    exact ⟨⟨x.val 0, x.property⟩, congrFun hx 0, hy⟩
  · rintro ⟨t, ht, hy⟩
    refine ⟨⟨fun _ => t.val, t.property⟩, ?_, hy⟩
    exact funext (fun i => Fin.eq_zero i ▸ ht)

end JointGeometry.GEO13_C05_01
