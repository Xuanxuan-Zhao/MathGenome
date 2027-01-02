import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RealGluing
namespace IndexGeometry.TOP05.RealGluingSpec
open RealSpec
universe u
def tensorFormsType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X],
      ∀ V W E F, Form V E → Form W F →
        ∃ L : Box E F, Nonempty (Form (V.tensor W)
          (pull L.bundle (show Map (fixed X) (times (fixed X) (fixed X)) from
            ⟨⟨fun x => (x,x),continuous_id.prodMk continuous_id⟩,fun _ => rfl⟩)))

end IndexGeometry.TOP05.RealGluingSpec
