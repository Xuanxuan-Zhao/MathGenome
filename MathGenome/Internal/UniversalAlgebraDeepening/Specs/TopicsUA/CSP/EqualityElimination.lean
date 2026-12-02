import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.TimeModel
import Mathlib.Data.List.Dedup
import Mathlib.Logic.Relation

namespace TopicsUA.CSP

universe u v

/-- Ordinary constraints together with additional variable identifications. -/
structure InstanceWithEqualities (L : Signature.{u}) where
  base : Instance L
  equalities : List (Fin base.numVars × Fin base.numVars)

namespace EqualityEliminationSpec

open TimeModelSpec (Word SymbolEnumeration unary)

variable {L : Signature.{u}}

/-- Start with the variable indices as labels. For each listed pair, replace
every occurrence of the second endpoint's current label by the first's. -/
def labels {n : Nat} (es : List (Fin n × Fin n)) : Fin n → Fin n :=
  es.foldl (fun f p i => if f i = f p.2 then f p.1 else f i) id

def representatives (I : InstanceWithEqualities L) : List (Fin I.base.numVars) :=
  (List.ofFn (labels I.equalities)).dedup

def classOf (I : InstanceWithEqualities L) :
    Fin I.base.numVars → Fin (representatives I).length :=
  fun i => ⟨(representatives I).idxOf (labels I.equalities i),
    List.idxOf_lt_length_iff.mpr <| List.mem_dedup.mpr <|
      List.mem_ofFn.mpr ⟨i, rfl⟩⟩

def eliminate (I : InstanceWithEqualities L) : Instance L :=
  ⟨(representatives I).length, I.base.constraints.map (fun c => ⟨c.1, classOf I ∘ c.2⟩)⟩

/-- The explicit unary length of the equality list and its ordered endpoint
pairs precede the ordinary, unchanged CSP encoding. -/
def encode (e : SymbolEnumeration L) (I : InstanceWithEqualities L) : Word :=
  unary I.equalities.length ++
    I.equalities.flatMap (fun p => unary p.1.val ++ unary p.2.val) ++
    TimeModelSpec.encodeInstance e I.base

def ClassOfType :=
  ∀ {L : Signature.{u}} (I : InstanceWithEqualities L),
    Fin I.base.numVars → Fin (eliminate I).numVars

def EliminateType := ∀ {L : Signature.{u}}, InstanceWithEqualities L → Instance L

def EncodeType :=
  ∀ {L : Signature.{u}}, SymbolEnumeration L → InstanceWithEqualities L → Word

def ClassOfSurjective :=
  ∀ {L : Signature.{u}} (I : InstanceWithEqualities L), Function.Surjective (classOf I)

def ClassOfEqIff :=
  ∀ {L : Signature.{u}} (I : InstanceWithEqualities L) (x y : Fin I.base.numVars),
    classOf I x = classOf I y ↔
      Relation.EqvGen (fun a b => (a, b) ∈ I.equalities) x y

def SatisfiesPullback :=
  ∀ {L : Signature.{u}} (I : InstanceWithEqualities L) (D : Template.{u, v} L)
    (a : Specs.assignment (eliminate I) D),
    Specs.satisfies (eliminate I) D a ↔ Specs.satisfies I.base D (a ∘ classOf I)

def SolutionDescendsUniquely :=
  ∀ {L : Signature.{u}} (I : InstanceWithEqualities L) (D : Template.{u, v} L)
    (a : Specs.assignment I.base D),
    Specs.satisfies I.base D a →
    (∀ p ∈ I.equalities, a p.1 = a p.2) →
    ∃! b : Specs.assignment (eliminate I) D,
      Specs.satisfies (eliminate I) D b ∧ b ∘ classOf I = a

def SatisfiableIff :=
  ∀ {L : Signature.{u}} (I : InstanceWithEqualities L) (D : Template.{u, v} L),
    Specs.satisfiable (eliminate I) D ↔
      ∃ a : Specs.assignment I.base D,
        Specs.satisfies I.base D a ∧ ∀ p ∈ I.equalities, a p.1 = a p.2

def OutputSize :=
  ∀ {L : Signature.{u}} (e : SymbolEnumeration L) (I : InstanceWithEqualities L),
    (TimeModelSpec.encodeInstance e (eliminate I)).length ≤
      3 + (encode e I).length *
        (2 + Fintype.card L.Symbol + TimeModelSpec.maxArity L * (encode e I).length)

def PolynomialTime :=
  ∀ {L : Signature.{u}} (e : SymbolEnumeration L),
    ∃ transform : Word → Word, TimeModelSpec.polyTime id id transform ∧
      ∀ I : InstanceWithEqualities L,
        transform (encode e I) = TimeModelSpec.encodeInstance e (eliminate I)

end EqualityEliminationSpec
end TopicsUA.CSP
