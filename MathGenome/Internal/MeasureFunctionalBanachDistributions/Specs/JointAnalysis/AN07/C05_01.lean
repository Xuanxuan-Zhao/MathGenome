import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TVS
import Mathlib.Topology.Baire.Lemmas

namespace JointAnalysis.AN07.C05_01Spec

def DenseIntersection : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompleteSpace X] {ι : Type*} [Countable ι]
    (G : ι → Set X), (∀ i, IsOpen (G i)) → (∀ i, Dense (G i)) → Dense (⋂ i, G i)

def ClosedCover : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {ι : Type*} [Countable ι] (F : ι → Set X), (∀ i, IsClosed (F i)) →
    (⋃ i, F i) = Set.univ → ∃ i, (interior (F i)).Nonempty

def FSpaceBaire : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E],
    ExpandedFA.P1.FSpace 𝕜 E → BaireSpace E

end JointAnalysis.AN07.C05_01Spec
