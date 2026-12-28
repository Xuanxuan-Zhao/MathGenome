import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BLineClass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BPlane

noncomputable section
namespace JointTopology.Bundles.LineClass
open LineSpaces P202.Cellular

def AdditiveLaws {K R : Type} [RCLike K] [CommRing R] {q : ℤ}
    (c : Classifier K R q) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CWStructure X] (V : VBundle K X) (h : V.rank = 1),
    (∀ (W : VBundle K X) (k : W.rank = 1),
      ∃ t : (V.tensor W).rank = 1, c (V.tensor W) t = c V h + c W k) ∧
    ∃ d : V.dual.rank = 1, c V.dual d = -c V h

def realLinesType : Prop :=
  ∃ (w : H (ZMod 2) 1 (Infinite ℝ)) (w₁ : Classifier ℝ (ZMod 2) 1),
    res ℝ (ZMod 2) 1 w ≠ 0 ∧ Classifies w w₁ ∧ AdditiveLaws w₁

/-- The dual of the tautological restriction to the complex projective line is O(1). -/
def complexLinesType : Prop :=
  ∃ (a : H ℤ 2 (Infinite ℂ)) (c₁ : Classifier ℂ ℤ 2),
    Classifies a c₁ ∧ AdditiveLaws c₁ ∧
    ∃ g, fundamental g ∧ eval (res ℂ ℤ 2 a) g = -1 ∧
      ∀ [CWStructure CP] (T : VBundle ℂ (Infinite ℂ)), Taut T → T.rank = 1 →
        ∃ d : (T.pullback (incl ℂ)).dual.rank = 1,
          eval (c₁ (T.pullback (incl ℂ)).dual d) g = 1

def linePlanesType : Prop :=
  Plane.groupsStatement ∧ Plane.lineStatement.{0} ∧ Plane.correspondenceStatement.{0} ∧
  Plane.framesStatement.{0} ∧ Plane.rightStatement.{0} ∧ Plane.isosStatement.{0} ∧
  Plane.pullbackStatement.{0,0}

end JointTopology.Bundles.LineClass
