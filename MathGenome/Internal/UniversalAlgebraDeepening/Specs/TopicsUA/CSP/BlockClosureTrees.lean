import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.StrongArcPruning
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CrucialInstanceDefinitions
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Set.Card

namespace TopicsUA.CSP.BlockClosureTreesSpec

open UniversalAlgebra
open OperationIdentitiesSpec (signature)
open Strong.StepsSpec (DividingType dividingStep isStrong isStrongIn)
open ArcPruningTreesSpec (arcClosure rootValues)

universe u v w f

variable {V : Type v} {D : V → Type u} {n : ℕ}
variable {A : ∀ x, Algebra (signature n) (D x)} {z : V}

/-- A block names a congruence class which meets the cap at the dividing variable. -/
def blockSet (U : ∀ x, Set (D x)) (σ : Congruence (A z))
    (q : Quotient σ.toSetoid) : Set (D z) :=
  U z ∩ σ.quotientMap ⁻¹' {q}

abbrev Block (U : ∀ x, Set (D x)) (σ : Congruence (A z)) :=
  {q : Quotient σ.toSetoid // (blockSet U σ q).Nonempty}

noncomputable def blockCap (U : ∀ x, Set (D x)) (σ : Congruence (A z))
    (b : Block U σ) (x : V) : Set (D x) := by
  classical
  exact if h : x = z then h.symm ▸ blockSet U σ b.val else U x

noncomputable def blockClosure (I : TableInstance D) (U : ∀ x, Set (D x))
    (σ : Congruence (A z)) (b : Block U σ) : ∀ x, Set (D x) :=
  arcClosure I (blockCap U σ b)

noncomputable def totalSize [Finite V] (U : ∀ x, Set (D x)) : ℕ :=
  letI := Fintype.ofFinite V
  ∑ x, (U x).ncard

def blockArcClosures.{ud, vd} : Prop :=
  ∀ {V : Type vd} {D : V → Type ud} {n : ℕ} [Finite V] [∀ x, Finite (D x)]
    (A : ∀ x, Algebra (signature n) (D x)) (I : TableInstance D)
    (U : ∀ x, Set (D x)) (z : V) (σ : Congruence (A z))
    (t : DividingType) (C : Set (D z)),
    I.CompatibleSpec A → I.CycleConsistentSpec →
    (∀ k : I.Index, (I.table k).scope.Nonempty) →
    (∀ x, I.UsedSpec x) → CrucialInstanceSpec.incidenceConnected I →
    I.ArcConsistentCapSpec U → (∀ x, isStrong (A x) () (U x)) →
    dividingStep () t σ C (U z) →
    (∀ a ∈ U z, ∃! b : Block U σ, a ∈ blockSet U σ b.val) ∧
    ∀ b : Block U σ,
      dividingStep () t σ (blockSet U σ b.val) (U z) ∧
      IsGreatest {L | L ≤ blockCap U σ b ∧ I.ArcConsistentCapSpec L}
        (blockClosure I U σ b) ∧
      ((∀ x, blockClosure I U σ b x = ∅) ∨
        ((∀ x, (blockClosure I U σ b x).Nonempty ∧
          isStrongIn (A x) () (blockClosure I U σ b x) (blockCap U σ b x) ∧
          isStrong (A x) () (blockClosure I U σ b x)) ∧
          totalSize (blockClosure I U σ b) < totalSize U))

/-- Capped solutions with their values still in the ambient domains. -/
def cappedSolutions {W : Type w} {E : W → Type u} (J : TableInstance E)
    (U : ∀ x, Set (E x)) : Set (∀ x, E x) :=
  {a | a ∈ J.solutionsSpec ∧ ∀ x, a x ∈ U x}

structure RootedTree (D : V → Type u) (x : V) where
  Vertex : Type v
  finiteVertex : Finite Vertex
  parent : Vertex → V
  tables : TableInstance (fun y => D (parent y))
  root : Vertex
  parent_root : parent root = x

def witnesses (I : TableInstance D) (U : ∀ x, Set (D x))
    (σ : Congruence (A z)) (L : ∀ x, RootedTree D x) : Prop :=
  ∀ x, ExpandedCoverSpec.treeCover I (L x).parent (L x).tables ∧
    (L x).tables.SubdirectSolutionsSpec ∧
    ((L x).tables.capSpec (fun y => U ((L x).parent y))).SubdirectSolutionsSpec ∧
    ∀ b : Block U σ, rootValues (L x).tables (L x).root (blockCap U σ b) =
      blockClosure I U σ b ((L x).parent (L x).root)

def simultaneousBlockTrees.{ud, vd} : Prop :=
  ∀ {V : Type vd} {D : V → Type ud} {n : ℕ} [Finite V] [∀ x, Finite (D x)]
    (A : ∀ x, Algebra (signature n) (D x)) (I : TableInstance D)
    (U : ∀ x, Set (D x)) (z : V) (σ : Congruence (A z)),
    I.ArcConsistentSpec → I.ArcConsistentCapSpec U →
    ∃ L : ∀ x, RootedTree D x, witnesses I U σ L

/-- Move a table to fresh variables with the same parents. -/
def copyTable {X : Type w} {Y : Type f} {p : X → V} {q : Y → V}
    (e : X ↪ Y) (h : ∀ x, q (e x) = p x) (T : Table (fun x => D (p x))) :
    Table (fun y => D (q y)) :=
  ⟨T.scope.map e, {r | (fun i : T.scope =>
    cast (congrArg D (h i.val)) (r ⟨e i.val, Finset.mem_map.mpr ⟨i.val, i.property, rfl⟩⟩)) ∈ T.rows}⟩

noncomputable def tablesOf {X : Type w} {E : X → Type u} {K : Type f} [Finite K]
    (T : K → Table E) : List (Table E) :=
  letI := Fintype.ofFinite K
  List.ofFn (T ∘ (Fintype.equivFin K).symm)

section Attachment

variable {W : Type w} (p : W → V) (L : ∀ x, RootedTree D x)

abbrev Attachment :=
  W ⊕ (Σ i : W, {y : (L (p i)).Vertex // y ≠ (L (p i)).root})

instance finiteAttachment [Finite W] : Finite (Attachment p L) := by
  let _ (i : W) : Finite ((L (p i)).Vertex) := (L (p i)).finiteVertex
  infer_instance

def attachmentParent : Attachment p L → V
  | .inl i => p i
  | .inr ⟨i, y⟩ => (L (p i)).parent y.val

noncomputable def treeEmbedding (i : W) : (L (p i)).Vertex ↪ Attachment p L := by
  classical
  let e (y : (L (p i)).Vertex) : Attachment p L :=
    if h : y = (L (p i)).root then .inl i else .inr ⟨i, ⟨y, h⟩⟩
  refine ⟨e, ?_⟩
  have leftInverse : Function.LeftInverse
      (fun a : Attachment p L =>
        match a with
        | .inl _ => (L (p i)).root
        | .inr ⟨k, y⟩ =>
          if h : k = i then h ▸ y.val else (L (p i)).root) e := by
    intro y
    by_cases hy : y = (L (p i)).root
    · simp [e, hy]
    · simp [e, hy]
  exact leftInverse.injective

theorem treeEmbedding_parent (i : W) (y : (L (p i)).Vertex) :
    attachmentParent p L (treeEmbedding p L i y) = (L (p i)).parent y := by
  classical
  by_cases hy : y = (L (p i)).root
  · simpa [treeEmbedding, attachmentParent, hy] using (L (p i)).parent_root.symm
  · simp [treeEmbedding, attachmentParent, hy]

noncomputable def attach [Finite W] (K : TableInstance (fun i => D (p i))) :
    TableInstance (fun y => D (attachmentParent p L y)) :=
  ⟨K.constraints.map (copyTable Function.Embedding.inl (fun _ => rfl)) ++
    tablesOf (fun k : Σ i : W, (L (p i)).tables.Index =>
      copyTable (treeEmbedding p L k.1) (treeEmbedding_parent p L k.1)
        ((L (p k.1)).tables.table k.2))⟩

end Attachment

def attachBlockTrees.{ud, vd, wd} : Prop :=
  ∀ {V : Type vd} {D : V → Type ud} {n : ℕ} {W : Type wd} [Finite W]
    (A : ∀ x, Algebra (signature n) (D x)) (I : TableInstance D)
    (U : ∀ x, Set (D x)) (z : V) (σ : Congruence (A z))
    (L : ∀ x, RootedTree D x) (p : W → V) (K : TableInstance (fun i => D (p i))),
    witnesses I U σ L → ExpandedCoverSpec.expandedCover I p K →
    let P := attach p L K
    let q := attachmentParent p L
    ExpandedCoverSpec.expandedCover I q P ∧
    (I.CompatibleSpec A → K.CompatibleSpec (fun i => A (p i)) →
      P.CompatibleSpec (fun y => A (q y))) ∧
    ∀ b : Block U σ,
      (fun a : ∀ y, D (q y) => fun i => a (Sum.inl i)) ''
        cappedSolutions P (fun y => blockCap U σ b (q y)) =
          cappedSolutions K (fun i => blockClosure I U σ b (p i)) ∧
      ((∀ x, blockClosure I U σ b x = ∅) → Nonempty W →
        cappedSolutions P (fun y => blockCap U σ b (q y)) = ∅)

section Ties

variable {W : Type w} {p : W → V}

/-- Simultaneous binary ties use the ambient congruence on the copies of the dividing
variable. The definition also admits a repeated endpoint. -/
noncomputable def tieTable (σ : Congruence (A z)) (x y : {x : W // p x = z}) :
    Table (fun x => D (p x)) := by
  classical
  let scope : Finset W := {x.val, y.val}
  exact ⟨scope, {r |
    σ.quotientMap (x.property ▸ r ⟨x.val, by simp [scope]⟩) =
    σ.quotientMap (y.property ▸ r ⟨y.val, by simp [scope]⟩)}⟩

variable {F : Type f} {X : F → Type w} (p : ∀ j, X j → V)

def unionParent (y : Σ j, X j) : V := p y.1 y.2

noncomputable def tiedUnion [Finite F] [∀ j, Finite (X j)]
    (K : ∀ j, TableInstance (fun x => D (p j x))) (σ : Congruence (A z)) :
    TableInstance (fun y => D (unionParent p y)) :=
  ⟨tablesOf (fun k : Σ j, (K j).Index =>
      copyTable ⟨Sigma.mk k.1, fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩
        (fun _ => rfl) ((K k.1).table k.2)) ++
    tablesOf (fun xy : {x // unionParent p x = z} × {x // unionParent p x = z} =>
      tieTable (p := unionParent p) σ xy.1 xy.2)⟩

end Ties

def tieBlockTrees.{ud, vd, wd, fd} : Prop :=
  ∀ {V : Type vd} {D : V → Type ud} {n : ℕ} {F : Type fd} {X : F → Type wd}
    [Finite F] [∀ j, Finite (X j)]
    (A : ∀ x, Algebra (signature n) (D x)) (I : TableInstance D)
    (U : ∀ x, Set (D x)) (z : V) (σ : Congruence (A z))
    (p : ∀ j, X j → V) (K : ∀ j, TableInstance (fun x => D (p j x))),
    (U z).Nonempty → (∀ j, ExpandedCoverSpec.expandedCover I (p j) (K j)) →
    let J := tiedUnion p K σ
    let q := unionParent p
    ExpandedCoverSpec.expandedCover I q J ∧
    ((∀ j, (K j).CompatibleSpec (fun i => A (p j i))) →
      J.CompatibleSpec (fun y => A (q y))) ∧
    (∀ a : ∀ y, D (q y), a ∈ cappedSolutions J (fun y => U (q y)) ↔
      ∃ b : Block U σ, ∀ j, (fun x => a ⟨j, x⟩) ∈
        cappedSolutions (K j) (fun x => blockCap U σ b (p j x))) ∧
    ((cappedSolutions J (fun y => U (q y))).Nonempty ↔
      ∃ b : Block U σ, ∀ j,
        (cappedSolutions (K j) (fun x => blockCap U σ b (p j x))).Nonempty)

end TopicsUA.CSP.BlockClosureTreesSpec
