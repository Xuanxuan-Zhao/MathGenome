import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Curve
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Syntax

namespace Specs.JointGeometry.GEO13_C05_01

open Set _root_.JointGeometry.OrderedRing

universe u v w

/-- Curve selection in an arbitrary o-minimal expansion of a real closed field. -/
abbrev definableCurveSelectionStatement : Prop :=
  GEO13_Curve.curveSelectionStatement.{u, v, w}

/-- Curve selection for semialgebraic sets. The graph uses the single input
coordinate (x_0) of the interval followed by the output coordinates. -/
def semialgebraicCurveSelectionStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    {n : ℕ} {X : Set (Fin n → F)} {a : Fin n → F},
    IsSemialgebraic X →
    letI := Preorder.topology F
    letI := GEO13_RCF.coordinateTopology F n
    a ∈ closure X →
    ∃ γ : Ico (0 : F) 1 → (Fin n → F),
      Continuous γ ∧
      IsSemialgebraicMap
        (fun x : {x : Fin 1 → F | x 0 ∈ Ico (0 : F) 1} => γ ⟨x.val 0, x.property⟩) ∧
      γ ⟨0, le_rfl, zero_lt_one⟩ = a ∧
      ∀ t : Ico (0 : F) 1, 0 < t.val → γ t ∈ X

end Specs.JointGeometry.GEO13_C05_01
