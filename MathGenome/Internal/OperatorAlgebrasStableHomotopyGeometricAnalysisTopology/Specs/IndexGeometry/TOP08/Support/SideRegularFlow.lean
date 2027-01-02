import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SideMorse

namespace IndexGeometry.TOP08.SideMorse
open JointTopology HandleData MorseData Set
universe u

def regularFlowType : Prop :=
  ∀ {d : ℕ} (C : Region.{u} d) (f : C.W.X → ℝ) (r : Radius),
    IsMorse C.W.smooth f →
    {x | IsCritical C.W.smooth f x}.Finite →
    (∀ x, IsCritical C.W.smooth f x → x ∉ boundary C.W.smooth) →
    InjOn f {x | IsCritical C.W.smooth f x} →
    (∀ x, f x ∈ Icc (0:ℝ) 1) →
    level f 0 = range C.lo → level f 1 = range C.hi →
    (∀ p, p.2.val < r.val → f (C.left.j p) = p.2.val) →
    (∀ p, p.2.val < r.val → f (C.right.j p) = 1 - p.2.val) →
    (∀ p, p.1.2.val < r.val →
      f (C.side p) = p.2.val ∧ ¬ IsCritical C.W.smooth f (C.side p)) →
    ∃ H : Height C, H.h = f

end IndexGeometry.TOP08.SideMorse
