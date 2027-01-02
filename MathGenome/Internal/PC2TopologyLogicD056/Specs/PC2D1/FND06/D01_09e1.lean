import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.LiftData
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09c3

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.D01_09e1
open PreExtender TypeRecords LiftData
universe u
variable {M : Type u} [Nonempty M] (W : World M) (P : Data M)
  (H : {A // Hierarchy W A})

/-- The structures computed internally by the uniform definition of c2. -/
def Defined : Prop :=
  ∃ φ : TupleForm 3, ∀ η, IsOrdinal W.r η → ∀ l d,
    Core.satisfies W.r φ ![η,l,d] ↔ l = (H.val η).lower ∧ d = (H.val η).elastic

/-- Semantic reading of declarations on realized complete records.
The lower test in (ii) itself ensures realizability. -/
def declares (l n κ b : M) (R : M → M → M → Prop) : Prop :=
  ∀ η x, Internal.Realizes W H.val η P.δ n x κ b →
    ∀ a S, Internal.Get W x l a → Internal.Get W x (W.num 0) S → R η a S

def twoBelow (η a : M) : Prop :=
  IsOrdinal W.r a ∧ ∃ i j, Internal.Succ W a i ∧ Internal.Succ W i j ∧ Internal.Succ W j η

def insertBeforeLast (l n m p : M) : Prop :=
  Internal.Inj W n m p ∧ (∀ i, W.r i l → Internal.Get W p i i) ∧ Internal.Get W p l n

namespace Expected

def available : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M), SetTheory.models W.r Core.ZFC →
    ∃ H : {A // Hierarchy W A}, Defined W H

def graphs : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (H : {A // Hierarchy W A}),
    Defined W H → ∀ A, assumptions W P A → ∀ k s t κ b,
    (∃ g d, graphOn W.r g d ∧ ∀ f η, graphValue W.r g f η ↔ height W P H k s t κ b f η) ∧
    ∀ f, sectionMem W P k s t f → (∃ η, witness W P H k f κ b η) →
      ∃ η, height W P H k s t κ b f η

def transitive : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (H : {A // Hierarchy W A}),
    ∀ A, assumptions W P A → ∀ i a c σ z j d e τ y k s t κ b,
    prec W P H i a c σ z j d e τ y → prec W P H j d e τ y k s t κ b →
    prec W P H i a c σ z k s t κ b

def first : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (H : {A // Hierarchy W A}),
    Defined W H → ∀ A, assumptions W P A → ∀ k s t κ b l n,
    supported W P H k s t κ b → Internal.Succ W k l → Internal.Succ W l n →
    declares W P H l n κ b (fun η a _ => twoBelow W η a) →
    ∀ s' t', Omega.finiteSeq W.r P.X l s' → Omega.finiteSeq W.r P.ω l t' →
    Homogeneity.cut W.r s' k s → Homogeneity.cut W.r t' k t →
    ∀ β, W.r β P.δ → ∃ τ d m r p, W.r β τ ∧ Internal.Succ W n m ∧
      prec W P H l s' t' τ d k s t κ b ∧ flat W m τ d n r ∧ Internal.Elastic W n r ∧
      declares W P H n m τ d (fun η a _ => IsOrdinal W.r a ∧ Internal.Succ W a η) ∧
      insertBeforeLast W l n m p ∧ Internal.Exceeds W H P.δ n m p τ d κ b

def second : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (H : {A // Hierarchy W A}),
    Defined W H → ∀ A, assumptions W P A → ∀ k s t κ b l n r τ d,
    supported W P H k s t κ b → Internal.Succ W k l → flat W n κ b l r →
    admissible W P n τ d → bareLower W n τ d l κ r →
    declares W P H l n τ d (fun _ a S => W.r P.δ a ∧ inV W S a) →
    prec W P H k s t τ d k s t κ b

end Expected
end PC2D1.FND06.D01_09e1
