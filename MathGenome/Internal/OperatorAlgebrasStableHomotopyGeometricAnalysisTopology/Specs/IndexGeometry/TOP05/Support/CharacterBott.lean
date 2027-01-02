import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.CharacterOrientation

noncomputable section
open JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.CharacterBottSpec
open CharacterSpec ChernSpec Products ProductSpec PeriodicSpec PeriodicTheory
set_option backward.isDefEq.respectTransparency false

def double_suspension : Prop :=
  let ν := Top03Specs.AbsoluteProductAlgebra.cupRing ℚ
  ∀ u : Q Loop, Positive u → ∃ μ : ZRing,
    ∀ t a, TensorRing.{0} t → AbsoluteLaws μ ν t a →
    ∀ (X : B) [CompactSpace X] [T2Space X] [CompactSpace (suspension (suspension X))]
      [T2Space (suspension (suspension X))], FiniteBased X →
    ∀ e, BottStep t X e → ∀ (z : G 0 X) h k
      (f : C(Loop × X,suspension X)) (g : C(Loop × suspension X,suspension (suspension X))),
      (∀ s x, f (suspMk S0 s (Sum.inl ()),x) = suspMk X s x) →
      (∀ x, f (Loop.point,x) = (suspension X).point) →
      (∀ s x, g (suspMk S0 s (Sum.inl ()),x) = suspMk (suspension X) s x) →
      (∀ x, g (Loop.point,x) = (suspension (suspension X)).point) →
      pb ν (g.comp ((ContinuousMap.id Loop).prodMap f))
        (a (suspension (suspension X)) k (e z).val) = box ν u (box ν u (a X h z.val))

end IndexGeometry.TOP05.CharacterBottSpec
