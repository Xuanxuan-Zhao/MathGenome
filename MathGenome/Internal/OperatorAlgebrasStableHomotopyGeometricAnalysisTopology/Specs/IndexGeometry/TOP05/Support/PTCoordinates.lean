import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result4_4

noncomputable section
open scoped OnePoint
namespace IndexGeometry.TOP05.PTCoordinatesSpec
open BordismSpec StructuredZeroSpec

def same_reads : Prop :=
  ∀ {G : StructureGroup} {r q : ℕ} {X : TopCat.{0}}
    {P : Grass G r q} {v : V q} {a b : Target G r q X} {x : X},
    Reads a P v x → Reads b P v x → a = b

def family_reads : Prop :=
  ∀ {G : StructureGroup} {r q d : ℕ} {X : TopCat.{0}} [CompactSpace X] [T2Space X]
    {B : Type} [TopologicalSpace B] {D : B → Datum G r d q},
    Family D → Admissible G r q → 0 < r → ∀ (label : C(B,X)) (w : C(B,V q)),
    (∀ x, w x ∈ (D x).plane.space) →
    ∃ f : C(B,Target G r q X), ∀ x, Reads (f x) (D x).plane (w x) (label x)

def collapse_exists : Prop :=
  ∀ {G : StructureGroup} {n : ℕ} {X : TopCat.{0}} [CompactSpace X] [T2Space X]
    (A : Cycle G n X), G ≠ .framed → 0 < A.r →
    ∃ f : Map G A.r A.q A.d X, Collapse A f

def independent : Prop :=
  ∀ {G : StructureGroup} {n : ℕ} {X : TopCat.{0}} {A : Cycle G n X}
    {f g : Map G A.r A.q A.d X} [CompactSpace X] [T2Space X],
    G ≠ .framed → Collapse A f → Collapse A g → f.f.HomotopicRel g.f {∞}

end IndexGeometry.TOP05.PTCoordinatesSpec
