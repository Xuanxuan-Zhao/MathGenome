import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalOddRound

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.InternalOddComparison
open TypeRecords LiftData ResponseTree InternalIteration InternalEvaluation InternalOddRound
universe u

/-- The inclusion under Subtype.val is expanded into ground, outer and members. -/
def Expected.members : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (A : M),
  assumptions W P A → ∀ c a, InternalIteration.Finite W.r P.ω c a → Bounds W P c a →
  ∀ [Nonempty (Carrier W P c a)] (U : World (Carrier W P c a)),
  modelsZF U.r → modelsZF W.r →
  (∀ x : Carrier W P c a, ∀ z, W.r z x.val ↔ ∃ y, U.r y x ∧ y.val = z) →
  ∀ D A', assumptions U D A' → D.ω.val = P.ω → D.δ.val = P.δ →
  ∀ l m p τ d κ y K B lab (e : Over U),
  admissible U D l τ d → admissible U D m κ y → U.r τ κ → Internal.Elastic U l d →
  e.B.κ = τ → inV U e.E.graph D.δ → Inacc U e.B.support →
  ExactStrength U e e.B.support → aboveOmega U κ e.B.support →
  Image U e τ K → Image U e d B → Internal.Lower U l m p κ y K B →
  Internal.labels U l lab →
  InternalOneStep.Changed.{u,u} U e τ d K B κ (InternalRecordTests.lowerCode U l m p κ y lab) →
  ∀ c' o b, Next W.r a o → Same W.r c c' a → Stable W.r P.ω c c' a →
  InternalIteration.Finite W.r P.ω c' o → Bounds W P c' o → InternalStages.Result W.r P.ω c' o →
  W.r b a → Active W.r c' a b τ.val e.B.support.val e.E.graph.val →
  ∀ r, TypeRecords.Domain W r → W.r τ.val r →
  InternalStages.AgreeBelow W.r (InternalIteration.Domain W.r P.ω c' a)
    (InternalIteration.Domain W.r P.ω c' b) r →
  ∀ x z, Map W.r P.ω c' b o τ.val x → Map W.r P.ω c' b o d.val z →
    W.r κ.val x ∧ W.r (InternalRecordTests.lowerCode U l m p κ y lab).val z

end PC2D1.FND06.InternalOddComparison
