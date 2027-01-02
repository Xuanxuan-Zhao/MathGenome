import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomRealization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomSmashGeometry

noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra JointGeometry.Spectra.Specs
open scoped OnePoint
open scoped unitInterval
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.OrderedSmash.Transition
open BottSpaceSpec ThomFunctorSpec Block
variable {B : BU}
def addLines (M : Realization B) (r : ℕ) (t : Times) (a : M.A.level r) (k : ℕ) :
    M.A.level (r+k) := by
  letI : T2Space B.Space := B.tower.cw.hausdorff
  exact vector (universal B) _ _ (raiseBy (M.obj (universal B)) r t
    ((universalHomeo B M.A r).symm a) k)

def added (M : Realization B) (a b k : ℕ) (h : a+k = b)
    (t u : Times) (v : M.A.level (a+a)) : M.A.level (b+b) :=
  castSpace (congrArg M.A.level (show a+a+k+k = b+b by omega))
    (addLines M (a+a+k) t (addLines M (a+a) u v k) k)

def orderedMotionSpec : Prop :=
  ∀ {B : BU} (T : Realization B) (R : ThomRingSpec.Ring T.A) (P : Base B)
    (a b : ℕ), a < b → ∀ (z0 z1 : C(P.X × P.X,B.Space)),
    Presented P a → Placed R P P a a z0 → Placed R P P b b z1 →
    Presented (target P P z1) (b+b) →
    ∃ (d : ContinuousMap.Homotopy z1 z0)
      (act : C(I × T.A.level (b+b),T.A.level (b+b))),
      (∀ t, act (t,T.A.pt _) = T.A.pt _) ∧
      (∀ x, act (0,x) = x) ∧
      (∀ t p v, Supports (target P P z1) T.A (b+b) p v →
        Supports (target P P (d.toContinuousMap.comp (sliceAt _ t))) T.A (b+b) p (act (t,v))) ∧
      ∀ k (h : a+k = b) t u p q x y,
        Supports P T.A a p x → Supports P T.A a q y →
        act (1,R.mul b b (castSpace (congrArg T.A.level h) (addLines T a t x k))
          (castSpace (congrArg T.A.level h) (addLines T a u y k))) =
        added T a b k h t u (R.mul a a x y)
end IndexGeometry.TOP05.ThomFunctor.Exterior.OrderedSmash.Transition
