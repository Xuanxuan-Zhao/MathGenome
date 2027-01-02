import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.ScottFamily
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C04_01
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.StringCodes

open FirstOrder
namespace PC2D1.FND05.ScottSearch
open Presentation EffectiveSyntax C04_01 FND04.PairData
universe u v

/-- The named diagram is supplied as the base diagram together with the
ordered values of the additional constants, including repetitions. -/
def namedUniform {L : Language.{u,v}} (S : Signature L) (A : L.Structure ℕ)
    {k : ℕ} (p : Fin k → ℕ) : Prop :=
  fullComputable S A ∧ ∃ e, ∀ (B : L.Structure ℕ) (q : Fin k → ℕ),
    (∃ f : Iso B A, ∀ j, isoFn f (q j) = p j) →
    ∃ f : Iso B A, (∀ j, isoFn f (q j) = p j) ∧
      ∀ i, isoFn f i ∈ Oracle.phi e (fullAtomic S B)
        (pairT (StringCodes.code (List.ofFn q)) i)

/-- As in Presentation.diagram, free slots are names. Slots below k
are the new language constants, and slot k+n names element n. -/
def valuation {k : ℕ} (q : Fin k → ℕ) (i : ℕ) : ℕ :=
  if h : i < k then q ⟨i,h⟩ else i - k

def expandedAtomic {L : Language.{u,v}} (S : Signature L) (B : L.Structure ℕ)
    {k : ℕ} (q : Fin k → ℕ) : Set ℕ :=
  {c | ∃ φ : L.Formula ℕ, fc S id φ = c ∧ φ.IsAtomic ∧
    @Language.Formula.Realize L ℕ B _ φ (valuation q)}

def expandedUniform {L : Language.{u,v}} (S : Signature L) (A : L.Structure ℕ)
    {k : ℕ} (p : Fin k → ℕ) : Prop :=
  fullComputable S A ∧ Computable (Oracle.bit (expandedAtomic S A p)) ∧
  ∃ e, ∀ (B : L.Structure ℕ) (q : Fin k → ℕ),
    (∃ f : Iso B A, ∀ j, isoFn f (q j) = p j) →
    ∃ f : Iso B A, (∀ j, isoFn f (q j) = p j) ∧
      Oracle.computes e (expandedAtomic S B q) (isoFn f)

namespace Expected
def conversions : Prop := ∀ {L : Language.{u,v}} (S : Signature L) (A : L.Structure ℕ)
    {k : ℕ} (p : Fin k → ℕ), namedUniform S A p ↔ expandedUniform S A p

def search : Prop := ∀ {L : Language.{u,v}} (S : Signature L) (A : L.Structure ℕ)
    {k : ℕ} (p : Fin k → ℕ), ScottFamily.hasCEScott S A p → namedUniform S A p

def forget : Prop := ∀ {L : Language.{u,v}} (S : Signature L) (A : L.Structure ℕ)
    {k : ℕ} (p : Fin k → ℕ), namedUniform S A p → relativelyCategorical S A

def empty : Prop := ∀ {L : Language.{u,v}} (S : Signature L) (A : L.Structure ℕ)
    (p : Fin 0 → ℕ), namedUniform S A p → uniformlyCategorical S A
def expandedSearch : Prop := ∀ {L : Language.{u,v}} (S : Signature L) (A : L.Structure ℕ)
    {k : ℕ} (p : Fin k → ℕ), ScottFamily.hasCEScott S A p → expandedUniform S A p

def expandedForget : Prop := ∀ {L : Language.{u,v}} (S : Signature L) (A : L.Structure ℕ)
    {k : ℕ} (p : Fin k → ℕ), expandedUniform S A p → relativelyCategorical S A

def expandedEmpty : Prop := ∀ {L : Language.{u,v}} (S : Signature L) (A : L.Structure ℕ)
    (p : Fin 0 → ℕ), expandedUniform S A p → uniformlyCategorical S A
end Expected
end PC2D1.FND05.ScottSearch
