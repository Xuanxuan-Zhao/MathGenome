import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.RealizeTypes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.TypeSpace

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure TopologicalSpace
open JointFoundations.FND03
universe u v w z

namespace Specs.JointFoundations.FND03

def realizePartialTypeOver_type : Prop :=
  ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (A : Set M) {n : ℕ} (s : Set (TupleFormula L[[A]] n)),
    IsPartialTypeOver_value L A s →
    ∃ (N : Type (max u v w)) (_ : L.Structure N) (_ : Nonempty N)
      (e : M ↪ₑ[L] N) (a : Fin n → N),
      letI := constantsOn.structure (fun b : A => e b.val)
      ∀ φ ∈ s, φ.Realize a

def uniqueExtensionTupleType_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {N : Type z} [L.Structure N] [Nonempty N] (e : M ↪ₑ[L] N)
    (A : Set M) {n : ℕ} (a : Fin n → N),
    ∃! p : TypesOver L A n,
      letI := constantsOn.structure (fun b : A => e b.val)
      ∀ φ : TupleFormula L[[A]] n, p ∈ typeBasic (namedTheory L A) φ ↔ φ.Realize a

def stoneSpaceOverParameters_type : Prop :=
  ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] (A : Set M) (n : ℕ),
    IsTopologicalBasis (Set.range (typeBasic (namedTheory L A) (n := n))) ∧
    (∀ φ : TupleFormula L[[A]] n, IsClopen (typeBasic (namedTheory L A) φ)) ∧
    CompactSpace (TypesOver L A n) ∧ T2Space (TypesOver L A n)

def stoneSpaceOverTheory_type : Prop :=
  ∀ {L : Language.{u,v}} (T : L.Theory) (n : ℕ),
    IsTopologicalBasis (Set.range (typeBasic T (n := n))) ∧
    (∀ φ : TupleFormula L n, IsClopen (typeBasic T φ)) ∧
    CompactSpace (TypeSpace T n) ∧ T2Space (TypeSpace T n)

end Specs.JointFoundations.FND03
