import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Choice
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Projections

namespace Specs.JointGeometry.GEO13_C06_03

open Set Filter Topology GEO13_OMin

universe u v w i

def choiceStatement : Prop := GEO13_Choice.choiceStatement.{u,v,w,i}
def imageStatement : Prop := GEO13_Projections.closedBoundedImageStatement.{u,v,w}
def projectionStatement : Prop := GEO13_Projections.closedProjectionStatement.{u,v,w}

/-- A definable set is closed and bounded exactly when continuous definable
curves in it have a limit in it at zero. The graph and continuity are tested
on the open unit interval. A scalar input is encoded by its one coordinate. -/
def curveCriterionStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
  ∀ (E : Expansion.{u,v,w} F), IsOMinimal E →
  ∀ {n : ℕ} {s : Set (Fin n → F)}, Definable E s →
    letI := Preorder.topology F
    let I := Ioo (0 : F) 1
    (IsClosed s ∧ ∃ B : F, ∀ x ∈ s, ∀ j : Fin n, |x j| ≤ B) ↔
      ∀ q : F → Fin n → F,
        DefinableMap E (fun x : {z : Fin 1 → F // z 0 ∈ I} => q (x.val 0)) →
        ContinuousOn q I → MapsTo q I s →
        ∃ a ∈ s, Tendsto q (𝓝[I] 0) (𝓝 a)

end Specs.JointGeometry.GEO13_C06_03
