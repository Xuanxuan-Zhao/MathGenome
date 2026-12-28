import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Locality
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.LocalSyntax
import Mathlib.ModelTheory.Graph

open FirstOrder FirstOrder.Language
universe u v w z
namespace Specs.JointFoundations.FND03

def countAgreement_type : Prop :=
  ∀ (L : Language.{u,v}) [L.IsRelational] [Finite (Σ n, L.Relations n)]
    (M : Type w) (N : Type z)
    [L.Structure M] [Finite M] [Nonempty M]
    [L.Structure N] [Finite N] [Nonempty N] (q : ℕ),
    equalRootCounts L (localityRadius q) M N →
    ∀ p : L.Sentence, quantifierRank_value p ≤ q → (M ⊨ p ↔ N ⊨ p)

def localSentenceTest_type : Prop := basicLocalSentence_type.{u,v,w}

def noDegreeTwoConnectivity_type : Prop :=
  ¬ ∃ p : Language.graph.Sentence, ∀ (V : Type) [Finite V] [Nonempty V]
    (G : SimpleGraph V), (∀ x, Nat.card (G.neighborSet x) ≤ 2) →
      ((letI := G.structure; V ⊨ p) ↔ G.Connected)

def noConnectivity_type : Prop :=
  ¬ ∃ p : Language.graph.Sentence, ∀ (V : Type) [Finite V] [Nonempty V]
    (G : SimpleGraph V), (letI := G.structure; V ⊨ p) ↔ G.Connected

end Specs.JointFoundations.FND03
