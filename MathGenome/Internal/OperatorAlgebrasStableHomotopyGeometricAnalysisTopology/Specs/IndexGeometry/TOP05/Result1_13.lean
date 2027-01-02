import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_12
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Bockstein
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Counit

noncomputable section
namespace IndexGeometry.TOP05.FirstSquareSpec
open PowerLiftSpec (k)
open BocksteinSpec OrdinarySpec JointGeometry.Spectra.Specs
universe u v t w

def general : Prop :=
  connecting.{u,v,t,w} ∧ stability.{u,v,t,w}

def modFour : Prop :=
  ∃ s : Sequence k (ZMod 4) k,
    (∀ a, s.inc a = (2 : ZMod 4) * a.val) ∧
    (∀ b, s.proj b = (b.val : k)) ∧
    ∃ β : ∀ (n : ℕ) (X : BasedSpace.{0}), Op (red X) k k n ((n+1 : ℕ) : ℤ),
      (∀ n X, Formula s _ _ _ (β n X)) ∧
      CounitSpec.Stable (A := k) (fun n X x => β n X x) ∧
      ∀ (S : SteenrodSpec.Squares) n X x,
        (S.M.rel (SmashSpec.pt X)).coh ((n+1 : ℕ) : ℤ) (β n X x) =
          S.relative (SmashSpec.pt X) n 1 ((S.M.rel (SmashSpec.pt X)).coh n x)

end IndexGeometry.TOP05.FirstSquareSpec
