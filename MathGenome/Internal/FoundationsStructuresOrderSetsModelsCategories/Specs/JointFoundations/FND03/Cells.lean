import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.C01_04
import Mathlib.Order.WithBotTop
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Constructions
import Mathlib.Order.Bounds.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas

open FirstOrder Set
universe u v w
namespace JointFoundations.FND03

abbrev Power (M : Type w) (n : ℕ) := Fin n → M

variable (L : Language.{u,v}) {M : Type w} [L.Structure M] [LinearOrder M]

/-- Only the parameter-free definition of the distinguished order is needed. -/
def OrderedExpansion (M : Type w) [L.Structure M] [LinearOrder M] : Prop :=
  Nonempty M ∧ DenselyOrdered M ∧ NoMinOrder M ∧ NoMaxOrder M ∧
  (∅ : Set M).Definable₂ L {p | p.1 < p.2}

def openInterval (a b : WithBotTop M) : Set M :=
  {x | a < WithBotTop.coe x ∧ WithBotTop.coe x < b}

def LinePiece (S : Set M) : Prop :=
  (∃ x, S = {x}) ∨ ∃ a b : WithBotTop M, a < b ∧ S = openInterval a b

def OMinimal (M : Type w) [L.Structure M] [LinearOrder M] : Prop :=
  OrderedExpansion L M ∧ ∀ (A : Set M) (S : Set M), A.Definable₁ L S →
    ∃ P : Set (Set M), P.Finite ∧ (∀ T ∈ P, LinePiece T) ∧ S = ⋃₀ P

variable (A : Set M) {n : ℕ}

def baseTuple (x : Power M (n+1)) : Power M n := fun i => x i.castSucc

/-- Values of the total representative outside the domain are immaterial. -/
def scalarGraph (D : Set (Power M n)) (f : Power M n → M) : Set (Power M (n+1)) :=
  {x | baseTuple x ∈ D ∧ x (Fin.last n) = f (baseTuple x)}

def DefScalar (D : Set (Power M n)) (f : Power M n → M) : Prop :=
  A.Definable L (scalarGraph D f)

variable [TopologicalSpace M] [OrderTopology M]

def Endpoint (C : Set (Power M n)) (e : Power M n → WithBotTop M) : Prop :=
  (∀ x ∈ C, e x = ⊥) ∨ (∀ x ∈ C, e x = ⊤) ∨
  ∃ f, DefScalar L A C f ∧ ContinuousOn f C ∧ ∀ x ∈ C, e x = WithBotTop.coe (f x)

def strip (C : Set (Power M n)) (a b : Power M n → WithBotTop M) :
    Set (Power M (n+1)) :=
  {x | baseTuple x ∈ C ∧ x (Fin.last n) ∈ openInterval (a (baseTuple x)) (b (baseTuple x))}

/-- Starting at the unique zero-tuple makes the first graph a point
and the first strip an interval. F records the free coordinates. -/
inductive Cell (L : Language.{u,v}) {M : Type w} [L.Structure M] [LinearOrder M]
    (A : Set M) [TopologicalSpace M] [OrderTopology M] : ∀ {n : ℕ}, Set (Power M n) → Set (Fin n) → Prop
  | zero : Cell L A (n := 0) univ ∅
  | graph {n : ℕ} {C : Set (Power M n)} {F : Set (Fin n)} (h : Cell L A C F)
      (f : Power M n → M) (hd : DefScalar L A C f) (hc : ContinuousOn f C) :
      Cell L A (scalarGraph C f) (Fin.castSucc '' F)
  | band {n : ℕ} {C : Set (Power M n)} {F : Set (Fin n)} (h : Cell L A C F)
      (a b : Power M n → WithBotTop M) (ha : Endpoint L A C a) (hb : Endpoint L A C b)
      (hab : ∀ x ∈ C, a x < b x) :
      Cell L A (strip C a b) (insert (Fin.last n) (Fin.castSucc '' F))

def PartitionByCells (P : Set (Set (Power M n))) : Prop :=
  P.Finite ∧ ⋃₀ P = univ ∧ P.PairwiseDisjoint id ∧
    ∀ C ∈ P, ∃ F, Cell L A C F

def Cylindrical : ∀ {n : ℕ}, Set (Set (Power M n)) → Prop
  | 0, P => PartitionByCells L A P
  | _ + 1, P => PartitionByCells L A P ∧ Cylindrical ((fun C => baseTuple '' C) '' P)

def Compatible (P : Set (Set (Power M n))) (S : Set (Power M n)) : Prop :=
  ∃ Q ⊆ P, S = ⋃₀ Q

def ContinuousOnCells (P : Set (Set (Power M n))) (D : Set (Power M n))
    (f : Power M n → M) : Prop :=
  ∀ C ∈ P, C ⊆ D → ContinuousOn f C

def FiberBound (Y : Set (Power M (n+1))) (N : ℕ) : Prop :=
  ∀ x : Power M n, let S := {y : M | Fin.snoc x y ∈ Y}
                   S.Finite → S.ncard ≤ N

end JointFoundations.FND03

open JointFoundations.FND03
namespace Specs.JointFoundations.FND03

def isOMinimal_type := ∀ (L : Language.{u,v}) (M : Type w) [L.Structure M] [LinearOrder M], Prop
def isOMinimal_value : isOMinimal_type.{u,v,w} := @OMinimal

def decompositionAt_type := ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M]
    [LinearOrder M] [TopologicalSpace M] [OrderTopology M], Set M → ℕ → Prop

def decompositionAt_value : decompositionAt_type.{u,v,w} :=
  fun L {M} _ _ _ _ A n =>
    ∀ (S : Set (Set (Power M n))) (G : Set (Set (Power M n) × (Power M n → M))),
      S.Finite → G.Finite → (∀ D ∈ S, A.Definable L D) →
      (∀ g ∈ G, DefScalar L A g.1 g.2) →
      ∃ P, Cylindrical L A P ∧ (∀ D ∈ S, Compatible P D) ∧
        ∀ g ∈ G, Compatible P g.1 ∧ ContinuousOnCells P g.1 g.2

def uniformFinitenessAt_type := ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M],
  Set M → ℕ → Prop

def uniformFinitenessAt_value : uniformFinitenessAt_type.{u,v,w} :=
  fun L {M} _ A n => ∀ Y : Set (Power M (n+1)), A.Definable L Y → ∃ N, FiberBound Y N

def definableEndpoints_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M],
    OrderedExpansion L M → ∀ {A S : Set M}, A.Definable₁ L S →
    ∀ x, IsGLB S x ∨ IsLUB S x → x ∈ dcl L A

def finiteExtrema_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M],
    OrderedExpansion L M → ∀ {A S : Set M}, A.Definable₁ L S → S.Finite → S.Nonempty →
    (∃ x ∈ dcl L A, IsLeast S x) ∧ (∃ x ∈ dcl L A, IsGreatest S x)

def noUnrealizedCuts_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M],
    OMinimal L M → ∀ {A S : Set M}, A.Definable₁ L S →
    ∃ a b : WithBotTop M, IsGLB (WithBotTop.coe '' S) a ∧ IsLUB (WithBotTop.coe '' S) b

end Specs.JointFoundations.FND03
