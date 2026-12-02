import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.FiniteCSPDecisionProcedure

namespace TopicsUA.CSP.FiniteDecisionCorrectnessSpec

open UniversalAlgebra WalksSpec FiniteDecisionSpec
open ExplicitCSPTablesSpec (RelationData represents preserves)
open Affine.LearningSpec (ExplicitTermination)

universe u v s

/-- Semantic correctness of the concrete recursive procedure on compatible,
arity-bounded table inputs, before any normalization. -/
def FrameCorrect.{a,b} : Prop :=
  ∀ {A : Type a} [Fintype A] [LinearOrder A] {m : ℕ} {w : (Fin m → A) → A}
    (terminate : ExplicitTermination.{a,b}) (data : FixedData w) (S : Frame.{a,b} w),
    OperationIdentitiesSpec.specialWNU w →
    arityBounded data.arityBound S →
    S.meaning.CompatibleSpec (domainAlgebras S.operations) →
    (decideWith terminate data S = true ↔ S.meaning.SolvableSpec)

/-- Correctness on the entire word space for the fixed compiler and fixed
lookup data, including rejection when decoding fails. -/
def EncodedCorrect : Prop :=
  ∀ {L : Signature.{s}} (B : Template.{s,u} L) [LinearOrder B.Carrier]
    (rel : RelationData B) (e : TimeModelSpec.SymbolEnumeration L)
    {m : ℕ} {w : (Fin m → B.Carrier) → B.Carrier}
    (terminate : ExplicitTermination.{u,0}) (data : FixedData w),
    represents B rel → OperationIdentitiesSpec.specialWNU w → preserves B w →
    TimeModelSpec.maxArity L ≤ data.arityBound →
    ∀ word : TimeModelSpec.Word,
      (match TimeModelSpec.decodeInstance e word with
      | none => false
      | some I => decideWith terminate data (templateFrame B rel I)) = true ↔
        TimeModelSpec.cspLanguage e B word

/-- A specified WNU polymorphism gives a specialization of the same program.
The term, order and finite lookups are chosen once for the template. -/
def WNUEncodedCorrect : Prop :=
  ∀ {L : Signature.{s}} (B : Template.{s,u} L)
    {n : ℕ} (f : (Fin n → B.Carrier) → B.Carrier),
    3 ≤ n → OperationIdentitiesSpec.wnu f → preserves B f →
    ∃ (order : LinearOrder B.Carrier) (rel : RelationData B) (m : ℕ)
      (t : Term (OperationIdentitiesSpec.signature n) (Fin m)),
      letI := order
      let w := t.eval (OperationIdentitiesSpec.algebra f)
      represents B rel ∧ OperationIdentitiesSpec.specialWNU w ∧ preserves B w ∧
      ∃ (data : FixedData w), data.arityBound = TimeModelSpec.maxArity L ∧
        ∀ (terminate : ExplicitTermination.{u,0}) (e : TimeModelSpec.SymbolEnumeration L)
          (word : TimeModelSpec.Word),
          (match TimeModelSpec.decodeInstance e word with
          | none => false
          | some I => decideWith terminate data (templateFrame B rel I)) = true ↔
            TimeModelSpec.cspLanguage e B word

end TopicsUA.CSP.FiniteDecisionCorrectnessSpec
