import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.LfpEval
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.LfpRun

open FirstOrder FirstOrder.Language JointFoundations.FND03
universe u v w
namespace Specs.JointFoundations.FND03
open PolyInput

/-- Correctness is required on every labeling of every ordered structure.
The running-time bound applies to all words, including malformed inputs.
The order symbol is part of the full listing s. -/
def orderedCapture_type : Prop :=
  ∀ {L : Language.{u,v}} [L.IsRelational] [Finite (Σ k, L.Relations k)]
    {d} (s : Listing L d) (O : L.Relations 2) (P : Word → Prop),
    (∃ σ : LfpSentence L, ∀ {M : Type w} [L.Structure M] [Finite M] [Nonempty M],
      orderedInput_value M O → ∀ {n} (e : Fin n ≃ M),
        lfpHolds_value M σ ↔ P (relationCode_value L s e)) ↔
    (∀ {M : Type w} [L.Structure M] [Finite M] [Nonempty M],
      orderedInput_value M O → ∀ {n} (e f : Fin n ≃ M),
        P (relationCode_value L s e) ↔ P (relationCode_value L s f)) ∧
    ∃ T : Machine, deterministic_value T ∧ polyTime_value T ∧
      ∀ {M : Type w} [L.Structure M] [Finite M] [Nonempty M],
        orderedInput_value M O → ∀ {n} (e : Fin n ≃ M),
          accepts_value T (relationCode_value L s e) ↔ P (relationCode_value L s e)

def d07_05_type : Prop :=
  lfpUpdate_mono_type.{u,v,w} ∧ orderedCapture_type.{u,v,w}

end Specs.JointFoundations.FND03
