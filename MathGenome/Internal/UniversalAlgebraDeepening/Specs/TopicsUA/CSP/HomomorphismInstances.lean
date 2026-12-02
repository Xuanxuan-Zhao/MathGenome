import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.TimeModel

namespace TopicsUA.CSP

universe u v w

/-- An explicit presentation of a finite relational structure. The vertices are numbered
from zero, and every relation tuple is recorded with its symbol. Repeated rows are allowed. -/
structure StructureTable (L : Signature.{u}) where
  numVertices : Nat
  rows : List (Σ s : L.Symbol, Fin (L.arity s) → Fin numVertices)

namespace HomomorphismInstancesSpec

def StructureOfInstanceType := ∀ {L : Signature.{u}}, Instance L → RelStructure.{u, 0} L

def structureOfInstance : StructureOfInstanceType.{u} := fun I =>
  ⟨Fin I.numVars, fun s => {x | (⟨s, x⟩ : Constraint _ I.numVars) ∈ I.constraints}⟩

def TableOfInstanceType := ∀ {L : Signature.{u}}, Instance L → StructureTable L

def tableOfInstance : TableOfInstanceType.{u} := fun I => ⟨I.numVars, I.constraints⟩

def InstanceOfTableType := ∀ {L : Signature.{u}}, StructureTable L → Instance L

def instanceOfTable : InstanceOfTableType.{u} := fun T => ⟨T.numVertices, T.rows⟩

def StructureOfTableType :=
  ∀ {L : Signature.{u}}, StructureTable L → RelStructure.{u, 0} L

def structureOfTable : StructureOfTableType.{u} := fun T =>
  ⟨Fin T.numVertices, fun s => {x | ⟨s, x⟩ ∈ T.rows}⟩

set_option linter.checkUnivs false in
def RepresentsType :=
  ∀ {L : Signature.{u}}, StructureTable L → RelStructure.{u, v} L → Prop

def represents : RepresentsType.{u, v} := fun {L} T A =>
  ∃ e : Fin T.numVertices ≃ A.Carrier,
    ∀ (s : L.Symbol) (x : Fin (L.arity s) → Fin T.numVertices),
      (⟨s, x⟩ ∈ T.rows) ↔ (fun j => e (x j)) ∈ A.Rel s

def EncodeTableType :=
  ∀ {L : Signature.{u}}, TimeModelSpec.SymbolEnumeration L → StructureTable L → TimeModelSpec.Word

/-- The bit header distinguishes relation tables from CSP instances. The remaining
fields explicitly encode the vertex count, row count, and tagged tuples. -/
def encodeTable : EncodeTableType.{u} := fun e T =>
  [false] ++ TimeModelSpec.unary T.numVertices ++ TimeModelSpec.unary T.rows.length ++
    T.rows.flatMap (TimeModelSpec.encodeConstraint e)

def ExchangeHeaderType := TimeModelSpec.Word → TimeModelSpec.Word

def exchangeHeader : ExchangeHeaderType
  | [] => []
  | b :: bs => (!b) :: bs

def DecodeTableType :=
  ∀ {L : Signature.{u}}, TimeModelSpec.SymbolEnumeration L →
    TimeModelSpec.Word → Option (StructureTable L)

def decodeTable : DecodeTableType.{u} := fun e w =>
  (TimeModelSpec.decodeInstance e (exchangeHeader w)).map tableOfInstance

def SatisfiesIffIsHom : Prop :=
  ∀ {L : Signature.{u}} (I : Instance L) (D : Template.{u, v} L)
    (a : Fin I.numVars → D.Carrier),
    Specs.satisfies I D a ↔ Specs.isHom (structureOfInstance I) D.toRelStructure a

def SatisfiableIffNonemptyHom : Prop :=
  ∀ {L : Signature.{u}} (I : Instance L) (D : Template.{u, v} L),
    Specs.satisfiable I D ↔ Nonempty (Specs.hom (structureOfInstance I) D.toRelStructure)

def InstanceStructureOfTable : Prop :=
  ∀ {L : Signature.{u}} (T : StructureTable L),
    structureOfInstance (instanceOfTable T) = structureOfTable T

def TableStructureOfInstance : Prop :=
  ∀ {L : Signature.{u}} (I : Instance L),
    structureOfTable (tableOfInstance I) = structureOfInstance I

def FiniteStructureHasTable : Prop :=
  ∀ {L : Signature.{u}} (A : RelStructure.{u, v} L) [Finite A.Carrier],
    ∃ T : StructureTable L, represents T A

def PresentedStructureHom : Prop :=
  ∀ {L : Signature.{u}} (T : StructureTable L) (A : RelStructure.{u, v} L)
    (D : Template.{u, w} L), represents T A →
    (Specs.satisfiable (instanceOfTable T) D ↔ Nonempty (Specs.hom A D.toRelStructure))

def TranslateInstanceEncoding : Prop :=
  ∀ {L : Signature.{u}} (e : TimeModelSpec.SymbolEnumeration L) (I : Instance L),
    exchangeHeader (TimeModelSpec.encodeInstance e I) = encodeTable e (tableOfInstance I)

def TranslateTableEncoding : Prop :=
  ∀ {L : Signature.{u}} (e : TimeModelSpec.SymbolEnumeration L) (T : StructureTable L),
    exchangeHeader (encodeTable e T) = TimeModelSpec.encodeInstance e (instanceOfTable T)

def DecodeTableExact : Prop :=
  ∀ {L : Signature.{u}} (e : TimeModelSpec.SymbolEnumeration L)
    (w : TimeModelSpec.Word) (T : StructureTable L),
    decodeTable e w = some T ↔ encodeTable e T = w

def TranslationLength : Prop :=
  ∀ w : TimeModelSpec.Word, (exchangeHeader w).length = w.length

/-- The same word operation performs both conversions, in opposite directions. -/
def TranslationTime : Prop :=
  TimeModelSpec.polyTime id id exchangeHeader

end HomomorphismInstancesSpec
end TopicsUA.CSP
