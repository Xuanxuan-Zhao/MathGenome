import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Cells
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.RealizationHomotopy

noncomputable section
open CategoryTheory Convexity
open scoped Simplicial
namespace Specs.JointFoundations.FND08
universe u

abbrev InteriorPoint (n : ℕ) :=
  {t : StdSimplex ℝ (Fin (n+1)) // ∀ i, 0 < t.weights i}

abbrev CellPoint (X : SSet.{u}) :=
  Σ n : ℕ, X.nonDegenerate n × InteriorPoint n

def cellEval (X : SSet.{u}) (p : CellPoint X) : |X| :=
  chart X p.2.1.val (ULift.up p.2.2.val)

def uniqueInterior : Prop :=
  ∀ X : SSet.{u}, Function.Bijective (cellEval X)

def subspaceRealization : Prop :=
  ∀ (X : SSet.{u}) (A : X.Subcomplex), Topology.IsEmbedding (SSet.toTop.map A.ι)

def compactSupport : Prop :=
  ∀ (X : SSet.{u}) (K : Set |X|), IsCompact K →
    ∃ A : X.Subcomplex, SSet.Finite A ∧ K ⊆ Set.range (SSet.toTop.map A.ι)

def unitMono : Prop :=
  ∀ X : SSet.{u}, Mono (sSetTopAdj.unit.app X)

end Specs.JointFoundations.FND08
