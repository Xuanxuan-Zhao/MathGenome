import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ResponseTree
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalRecordTests

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.InternalLiftTests
open PreExtender TypeRecords LiftData D01_09e1 ResponseTree
universe u v w
variable {M : Type u} {N : Type v} {B : Type w}
  (W : World M) (U : World N) (V : World B)

/-- Transitive stage in common coordinates. -/
def inside (j : M ↪ B) := ∀ a z, V.r z (j a) ↔ ∃ y, W.r y a ∧ j y = z

def operations : Prop :=
  ∀ [Nonempty M] [Nonempty B], SetTheory.models W.r Core.ZFC →
  SetTheory.models V.r Core.ZFC → ∀ j : M ↪ B, inside W V j →
    InternalRecordTests.Transfer W V j ∧
    (∀ k l n p, insertBeforeLast W k l n p ↔ insertBeforeLast V (j k) (j l) (j n) (j p)) ∧
    ∀ l n p, initialSlots W l n p ↔ initialSlots V (j l) (j n) (j p)

variable [Nonempty M] [Nonempty N] [Nonempty B]

/-- q is the synchronized input, with its individual keys named as parameters.
The conclusion uses the target copy of that same graph. -/
def requests (P : Data M) (H : {C // Hierarchy W C}) : Prop :=
  ∀ k s t l n κ b r, request W P H k s t l n κ b r →
  (∃ f η, height W P H k s t κ b f η) ∧
  ∃ q, sync W P k s t q ∧
    (∀ i y, W.r i k → graphValue W.r q i y → inV W i κ ∧ inV W y κ) ∧
    (∀ ρ, Domain W ρ → W.r κ ρ → inV W q ρ) ∧
    ∀ {N : Type v} [Nonempty N] (U : World N) {B : Type w} [Nonempty B] (V : World B),
    SetTheory.models U.r Core.ZFC → SetTheory.models V.r Core.ZFC →
    ∀ (j : M ↪ B) (e : N ↪ B), inside W V j → inside U V e →
    ∀ (P' : Data N) (G : {C // Hierarchy U C}) k' l' n' κ' b' q',
    j P.δ = e P'.δ → j k = e k' → j l = e l' → j n = e n' →
    j κ = e κ' → j b = e b' → j q = e q' →
    ∀ η x, Internal.Realizes U G.val η P'.δ n' x κ' b' →
      ∃ a S f, Internal.Get U x l' a ∧ IsOrdinal U.r a ∧ Internal.Succ U a η ∧
        Internal.Get U x (U.num 0) S ∧ graphOn U.r f k' ∧ Homogeneity.node U.r S k' q' f ∧
        ∀ i, U.r i k' → ∃ h y, Internal.Succ U i h ∧ U.r h l' ∧
          graphValue U.r f i y ∧ Internal.Get U x h (U.pair i y)

/-- Only the endpoint slots of the odd realization are needed.
The middle slots are arbitrary, hence include every indexed graph. -/
def responses (P : Data M) (H : {C // Hierarchy W C}) : Prop :=
  ∀ k l n κ b η x L S C, Internal.NatCode W k → Internal.Succ W k l → Internal.Succ W l n →
    Internal.Realizes W H.val η P.δ n x κ b → Internal.Get W x l L →
    Internal.Get W x (W.num 0) S → twoBelow W η L → W.r P.δ L →
    inV W S C → W.r C L →
    ∀ {N : Type v} [Nonempty N] (U : World N) {B : Type w} [Nonempty B] (V : World B),
    SetTheory.models U.r Core.ZFC → SetTheory.models V.r Core.ZFC →
    ∀ (j : M ↪ B) (e : N ↪ B), inside W V j → inside U V e →
    ∀ (P' : Data N) (G : {D // Hierarchy U D}) l' n' κ' b',
    j P.δ = e P'.δ → j l = e l' → j n = e n' → j κ = e κ' → j b = e b' →
    declares U P' G l' n' κ' b' (fun ν a T => U.r P'.δ a ∧ inV U T a ∧ twoBelow U ν a)

def Expected.transfer : Prop :=
  InternalRecordTests.Expected.tests.{u,w} ∧
  (∀ {M : Type u} {B : Type w} (W : World M) (V : World B), operations W V) ∧
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (A : M)
    (H : {C // Hierarchy W C}) (T L L₁ R Γ : M), assumptions W P A →
    Defined W H → listing W P T → indiscernibles W P H L L₁ →
    construction W P H T L L₁ R Γ → requests.{u,v,w} W P H ∧ responses.{u,v,w} W P H

/-- Agreement of the stages themselves suffices. Neither inclusion needs
to cover an entire level of the ambient universe. -/
def Expected.flatAcross : Prop :=
  ∀ {M : Type u} [Nonempty M] {N : Type v} [Nonempty N] {B : Type w} [Nonempty B]
    (W : World M) (U : World N) (V : World B),
    SetTheory.models W.r Core.ZFC → SetTheory.models U.r Core.ZFC →
    SetTheory.models V.r Core.ZFC → ∀ (j : M ↪ B) (e : N ↪ B),
    inside W V j → inside U V e →
    ∀ n κ b l d ρ n' κ' b' l', Internal.Record W n κ b → flat W n κ b l d →
    Domain W ρ → W.r κ ρ →
    (∀ x, inV W x ρ → ∃ y, j x = e y) → (∀ y, inV U y κ' → ∃ x, j x = e y) →
    j n = e n' → j κ = e κ' → j b = e b' → j l = e l' →
    ∃ d', j d = e d' ∧ flat U n' κ' b' l' d'

end PC2D1.FND06.InternalLiftTests
