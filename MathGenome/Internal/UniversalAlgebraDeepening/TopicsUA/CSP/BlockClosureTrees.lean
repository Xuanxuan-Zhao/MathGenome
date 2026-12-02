import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.BlockClosureTrees
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.ArcPruningTrees
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialInstanceDefinitions
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.Steps
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.StrongArcPruning
namespace TopicsUA.CSP

open UniversalAlgebra BlockClosureTreesSpec
open OperationIdentitiesSpec (signature)
open Strong
open Strong.StepsSpec (dividingStep)
open private arcConsistent_iff_support rootValues_iff from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.ArcPruningTrees

universe u v w f

section Closures

variable {V : Type v} {D : V → Type u} {n : ℕ}
variable {A : ∀ x, Algebra (signature n) (D x)} {z : V}
variable {I : TableInstance D} {U : ∀ x, Set (D x)} {σ : Congruence (A z)}

private theorem blockCap_at (b : Block U σ) : blockCap U σ b z = blockSet U σ b.val := by
  classical
  simp [blockCap]

private theorem blockCap_other (b : Block U σ) {x : V} (hx : x ≠ z) :
    blockCap U σ b x = U x := by
  classical
  simp [blockCap, hx]

private theorem blockCap_le (b : Block U σ) : blockCap U σ b ≤ U := by
  intro x
  by_cases hx : x = z
  · subst x
    rw [blockCap_at]
    exact Set.inter_subset_left
  · rw [blockCap_other b hx]

private theorem blocks_partition {a : D z} (ha : a ∈ U z) :
    ∃! b : Block U σ, a ∈ blockSet U σ b.val := by
  refine ⟨⟨σ.quotientMap a, ⟨a, ha, rfl⟩⟩, ⟨ha, rfl⟩, ?_⟩
  intro b hb
  exact Subtype.ext (show σ.quotientMap a = b.val from hb.2).symm

private theorem nonempty_along_scope {U : ∀ x, Set (D x)}
    (hc : I.ArcConsistentCapSpec U) {x' y' : {x // I.UsedSpec x}}
    (p : I.usedScopeGraph.Reachable x' y') :
    (U x'.val).Nonempty → (U y'.val).Nonempty := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at p
  induction p
  case refl => exact id
  case tail r e ih =>
    intro hx
    obtain ⟨a, ha⟩ := ih hx
    obtain ⟨_, ⟨step⟩⟩ := e
    obtain ⟨r, _, hr, _⟩ := (arcConsistent_iff_support I U).mp hc
      step.index ⟨_, step.left⟩ a ha
    exact ⟨r ⟨_, step.right⟩, hr ⟨_, step.right⟩⟩

private theorem closure_empty_or_nonempty (hsc : ∀ k : I.Index, (I.table k).scope.Nonempty)
    (hu : ∀ x, I.UsedSpec x) (hc : CrucialInstanceSpec.incidenceConnected I)
    {L : ∀ x, Set (D x)} (hl : I.ArcConsistentCapSpec L) :
    (∀ x, L x = ∅) ∨ (∀ x, (L x).Nonempty) := by
  classical
  by_cases h : ∃ x, (L x).Nonempty
  · obtain ⟨x, hx⟩ := h
    have hconn := (I.incidenceConnected_iff_usedScopeGraph_connected hsc).mp hc
    exact Or.inr fun y => nonempty_along_scope hl (hconn ⟨x, hu x⟩ ⟨y, hu y⟩) hx
  · exact Or.inl fun x => Set.not_nonempty_iff_eq_empty.mp (fun hx => h ⟨x, hx⟩)

private theorem appendStrongStep {X : Type u} [Finite X]
    {M : Algebra (signature n) X} {B C E : Set X} {T : StepType M}
    (h : IsStrongIn M () C B) (ht : StepsSpec.isChainType T)
    (hs : StepsSpec.isStep () T E C) : IsStrongIn M () E B := by
  obtain ⟨c⟩ := h
  let domain : Fin (c.length + 2) → Set X := Fin.snoc c.domain E
  let label : Fin (c.length + 1) → StepType M := Fin.snoc c.label T
  refine ⟨{ ambient := c.ambient
            length := c.length + 1
            domain := domain
            first := by simpa [domain] using c.first
            last := Fin.snoc_last _ _
            subalgebra := ?_
            label := label
            chainType := ?_
            step := ?_ }⟩
  · unfold domain
    refine Fin.lastCases ?_ (fun i => ?_)
    · rw [Fin.snoc_last]
      exact (IsStep.properSubalgebra hs).1
    · rw [Fin.snoc_castSucc]
      exact c.subalgebra i
  · unfold label
    exact Fin.lastCases (by simpa using ht) (fun i => by simpa using c.chainType i)
  · refine Fin.lastCases ?_ (fun i => ?_)
    · change StepsSpec.isStep () (label (Fin.last c.length))
        (domain (Fin.last (c.length + 1))) (domain (Fin.last c.length).castSucc)
      have hl : label (Fin.last c.length) = T := Fin.snoc_last _ _
      have hd : domain (Fin.last (c.length + 1)) = E := Fin.snoc_last _ _
      have hc : domain (Fin.last c.length).castSucc = C := (Fin.snoc_castSucc _ _ _).trans c.last
      exact hc.symm ▸ hd.symm ▸ hl.symm ▸ hs
    · have hl : label i.castSucc = c.label i := Fin.snoc_castSucc _ _ _
      have hd : domain i.castSucc.succ = c.domain i.succ := by
        rw [← Fin.castSucc_succ]
        exact Fin.snoc_castSucc _ _ _
      have hc : domain i.castSucc.castSucc = c.domain i.castSucc := Fin.snoc_castSucc _ _ _
      exact hc.symm ▸ hd.symm ▸ hl.symm ▸ c.step i

private theorem concatStrongChains {X : Type u} [Finite X]
    {M : Algebra (signature n) X} {B C E : Set X}
    (he : IsStrongIn M () E C) (hc : IsStrongIn M () C B) :
    IsStrongIn M () E B := by
  obtain ⟨c⟩ := he
  have h (j : Fin (c.length + 1)) : IsStrongIn M () (c.domain j) B := by
    induction j using Fin.induction with
    | zero => simpa only [c.first] using hc
    | succ j ih => exact appendStrongStep ih (c.chainType j) (c.step j)
  simpa only [c.last] using h (Fin.last c.length)

private theorem totalSize_lt [Finite V] [∀ x, Finite (D x)]
    {L U : ∀ x, Set (D x)} (h : L ≤ U) (hz : L z ⊂ U z) :
    totalSize L < totalSize U := by
  classical
  let _ := Fintype.ofFinite V
  unfold totalSize
  exact Finset.sum_lt_sum (fun i _ => Set.ncard_le_ncard (h i))
    ⟨z, Finset.mem_univ _, Set.ncard_lt_ncard hz⟩

end Closures

theorem blockArcClosures_conditional.{ud, vd}
    (prune : StrongArcPruningSpec.strongArcPruning.{ud, vd}) :
    BlockClosureTreesSpec.blockArcClosures.{ud, vd} := by
  intro V D n _ _ A I U z σ t C hcompat hcycle hsc hu hconn _ hstrong hstep
  refine ⟨fun _ ha => blocks_partition ha, fun b => ?_⟩
  have hb : dividingStep () t σ (blockSet U σ b.val) (U z) :=
    ⟨hstep.1, hstep.2.1, b.property, b.val, rfl⟩
  have hg := arcClosure_greatest I (blockCap U σ b)
  refine ⟨hb, hg, ?_⟩
  rcases closure_empty_or_nonempty hsc hu hconn hg.1.2 with hempty | hne
  · exact Or.inl hempty
  have hcap (x : V) : IsStrong (A x) () (blockCap U σ b x) := by
    by_cases hx : x = z
    · subst x
      rw [blockCap_at]
      exact appendStrongStep (T := .D σ) (hstrong z) trivial
        ⟨hb.1, hb.1.2.1, hb.2.2⟩
    · rw [blockCap_other b hx]
      exact hstrong x
  have hp := prune A I (blockCap U σ b) hcompat hcycle.1 hcap hne
  refine Or.inr ⟨fun x => ⟨hne x, (hp x).1, concatStrongChains (hp x).1 (hp x).2⟩, ?_⟩
  exact totalSize_lt (hg.1.1.trans (blockCap_le b))
    (lt_of_le_of_lt (hg.1.1 z) ((blockCap_at b).symm ▸ (IsDividingStep.properSubalgebra hb).2))

theorem simultaneousBlockTrees_conditional.{ud, vd}
    (_ : StrongArcPruningSpec.strongArcPruning.{ud, vd}) :
    BlockClosureTreesSpec.simultaneousBlockTrees.{ud, vd} := by
  classical
  intro V D n _ _ A I U z σ hamb hU
  have hfull : I.ArcConsistentCapSpec (fun x => (Set.univ : Set (D x))) := by
    apply (arcConsistent_iff_support I _).mpr
    intro k i a _
    obtain ⟨r, hr, he⟩ := (I.table k).subdirect_iff.mp (hamb k) i a
    exact ⟨r, hr, fun _ => Set.mem_univ _, he⟩
  have hs (x : V) := arcPruning_simultaneousTreeWitness I (blockCap U σ) x
  choose W hW p J r hr ht hroot using hs
  refine ⟨fun x => ⟨W x, hW x, p x, J x, r x, hr x⟩, fun x => ?_⟩
  let _ := hW x
  refine ⟨ht x, ?_, treeCover_capSubdirectSolutions (ht x) hU, hroot x⟩
  intro y a
  obtain ⟨s, hsol, he⟩ := treeCover_capSubdirectSolutions (ht x) hfull y
    ⟨a, Set.mem_univ _⟩
  exact ⟨_, ((J x).cap_solutions_iff _ s).mp hsol, congrArg Subtype.val he⟩

section CopyTables

variable {V : Type v} {D : V → Type u} {X : Type w} {Y : Type f}
variable {p : X → V} {q : Y → V} (e : X ↪ Y) (h : ∀ x, q (e x) = p x)

private def restrictAssignment (a : ∀ y, D (q y)) (x : X) : D (p x) :=
  cast (congrArg D (h x)) (a (e x))

private theorem copyTable_holds (T : Table (fun x => D (p x))) (a : ∀ y, D (q y)) :
    (copyTable e h T).holdsSpec a ↔ T.holdsSpec (restrictAssignment e h a) := Iff.rfl

private theorem cast_operation {n : ℕ} (A : ∀ x, Algebra (signature n) (D x))
    {x y : V} (h : x = y) (s : (signature n).Symbol)
    (a : Fin ((signature n).arity s) → D x) :
    cast (congrArg D h) ((A x).op s a) =
      (A y).op s (fun j => cast (congrArg D h) (a j)) := by
  subst y
  rfl

private theorem cast_value (a : ∀ x, D x) {x y : V} (h : x = y) :
    cast (congrArg D h) (a x) = a y := by
  subst y
  rfl

private theorem cast_row {P : Finset V} (r : ScopeTuple D P) {x y : V}
    (hx : x ∈ P) (hy : y ∈ P) (h : x = y) :
    cast (congrArg D h) (r ⟨x, hx⟩) = r ⟨y, hy⟩ := by
  subst y
  rfl

private theorem copyTable_compatible {n : ℕ} (A : ∀ x, Algebra (signature n) (D x))
    {T : Table (fun x => D (p x))} (hT : T.CompatibleSpec (fun x => A (p x))) :
    (copyTable e h T).CompatibleSpec (fun y => A (q y)) := by
  intro s a ha
  let lift (i : T.scope) : (copyTable e h T).scope :=
    ⟨e i.val, Finset.mem_map.mpr ⟨i.val, i.property, rfl⟩⟩
  let rows (j : Fin ((signature n).arity s)) : ScopeTuple (fun x => D (p x)) T.scope :=
    fun i => cast (congrArg D (h i.val)) (a j (lift i))
  change (fun i : T.scope =>
    cast (congrArg D (h i.val)) ((A (q (e i.val))).op s (fun j => a j (lift i)))) ∈ T.rows
  have he (i : T.scope) := cast_operation A (h i.val) s (fun j => a j (lift i))
  exact (funext he).symm ▸ hT s rows ha

private theorem tablesOf_mem {E : X → Type u} {K : Type f} [Finite K]
    (T : K → Table E) (S : Table E) : S ∈ tablesOf T ↔ ∃ k, T k = S := by
  let _ := Fintype.ofFinite K
  change S ∈ List.ofFn (T ∘ (Fintype.equivFin K).symm) ↔ _
  simp only [List.mem_ofFn, Function.comp_apply]
  exact ⟨fun ⟨i, hi⟩ => ⟨_, hi⟩, fun ⟨k, hk⟩ => ⟨Fintype.equivFin K k, by simp [hk]⟩⟩

private theorem compatible_iff_mem {n : ℕ} {E : X → Type u} (J : TableInstance E)
    (A : ∀ x, Algebra (signature n) (E x)) :
    J.CompatibleSpec A ↔ ∀ T ∈ J.constraints, T.CompatibleSpec A := by
  constructor
  · intro h T hT
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hT
    exact h i
  · intro h i
    exact h _ (List.get_mem _ _)

/-- Admissibility of one table for a given projection or diagonal cover. -/
private def admissible (I : TableInstance D) (p : X → V)
    (T : Table (fun x => D (p x))) : Prop :=
  (Function.Injective (fun i : T.scope => p i.val) ∧
    ∃ l : I.Index, ∃ hp : ∀ i : T.scope, p i.val ∈ (I.table l).scope,
      ∀ r ∈ (I.table l).rows, ExpandedCoverSpec.copyRow p hp r ∈ T.rows) ∨
  ((∀ i j : T.scope, p i.val = p j.val) ∧
    ∀ a : ∀ x, D x, T.holdsSpec (fun x => a (p x)))

private theorem expanded_iff_mem (I : TableInstance D) (p : X → V)
    (J : TableInstance (fun x => D (p x))) :
    ExpandedCoverSpec.expandedCover I p J ↔ ∀ T ∈ J.constraints, admissible I p T := by
  constructor
  · intro h T hT
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hT
    exact h i
  · intro h i
    exact h _ (List.get_mem _ _)

private theorem copyTable_admissible {I : TableInstance D}
    {T : Table (fun x => D (p x))} (ht : admissible I p T) :
    admissible I q (copyTable e h T) := by
  classical
  let lift (i : T.scope) : (copyTable e h T).scope :=
    ⟨e i.val, Finset.mem_map.mpr ⟨i.val, i.property, rfl⟩⟩
  have hlift : Function.Surjective lift := by
    intro y
    obtain ⟨x, hx, he⟩ := Finset.mem_map.mp y.property
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  let descend := Function.surjInv hlift
  have hd := Function.rightInverse_surjInv hlift
  have hq (i : (copyTable e h T).scope) : q i.val = p (descend i).val :=
    (congrArg (fun k : (copyTable e h T).scope => q k.val) (hd i)).symm.trans
      (h (descend i).val)
  rcases ht with ⟨hinj, l, hp, hr⟩ | ⟨heq, hall⟩
  · left
    let hparent (i : (copyTable e h T).scope) : q i.val ∈ (I.table l).scope :=
      (hq i).symm ▸ hp (descend i)
    refine ⟨?_, l, hparent, ?_⟩
    · intro i j hij
      have hs := hinj ((hq i).symm.trans (hij.trans (hq j)))
      exact (hd i).symm.trans ((congrArg lift hs).trans (hd j))
    · intro r hrow
      change (fun i : T.scope => cast (congrArg D (h i.val))
        (r ⟨q (e i.val), hparent (lift i)⟩)) ∈ T.rows
      have he (i : T.scope) := cast_row r (hparent (lift i)) (hp i) (h i.val)
      exact (funext he).symm ▸ hr r hrow
  · right
    refine ⟨fun i j => (hq i).trans ((heq (descend i) (descend j)).trans (hq j).symm), ?_⟩
    intro a
    apply (copyTable_holds e h T _).mpr
    have he : restrictAssignment e h (fun y => a (q y)) = fun x => a (p x) := by
      funext x
      exact cast_value a (h x)
    rw [he]
    exact hall a

end CopyTables

section Attach

variable {V : Type v} {D : V → Type u} {n : ℕ}
variable {A : ∀ x, Algebra (signature n) (D x)} {z : V}
variable {I : TableInstance D} {U : ∀ x, Set (D x)} {σ : Congruence (A z)}
variable {W : Type w} (p : W → V) (L : ∀ x, RootedTree D x)

private theorem cast_mem_iff (S : ∀ x, Set (D x)) {x y : V} (h : x = y) (a : D x) :
    cast (congrArg D h) a ∈ S y ↔ a ∈ S x := by
  subst y
  rfl

private theorem treeEmbedding_root (i : W) :
    treeEmbedding p L i (L (p i)).root = Sum.inl i := by
  classical
  simp [treeEmbedding]

private theorem treeEmbedding_nonroot (i : W) (x : (L (p i)).Vertex) (hx : x ≠ (L (p i)).root) :
    treeEmbedding p L i x = Sum.inr ⟨i, ⟨x, hx⟩⟩ := by
  classical
  simp [treeEmbedding, hx]

private noncomputable def treeAssignment (a : ∀ y, D (attachmentParent p L y)) (i : W) :=
  restrictAssignment (treeEmbedding p L i) (treeEmbedding_parent p L i) a

private theorem treeAssignment_at (a : ∀ y, D (attachmentParent p L y)) (i : W)
    (x : (L (p i)).Vertex) {y : Attachment p L} (h : treeEmbedding p L i x = y) :
    treeAssignment p L a i x =
      cast (congrArg D ((congrArg (attachmentParent p L) h).symm.trans
        (treeEmbedding_parent p L i x))) (a y) := by
  subst y
  rfl

private theorem treeAssignment_root (a : ∀ y, D (attachmentParent p L y)) (i : W) :
    treeAssignment p L a i (L (p i)).root =
      cast (congrArg D (L (p i)).parent_root.symm) (a (.inl i)) := by
  exact treeAssignment_at p L a i _ (treeEmbedding_root p L i)

private theorem treeAssignment_nonroot (a : ∀ y, D (attachmentParent p L y))
    (i : W) (x : (L (p i)).Vertex) (hx : x ≠ (L (p i)).root) :
    treeAssignment p L a i x = a (.inr ⟨i, ⟨x, hx⟩⟩) := by
  exact treeAssignment_at p L a i x (treeEmbedding_nonroot p L i x hx)

private def baseTable (T : Table (fun i => D (p i))) :
    Table (fun y => D (attachmentParent p L y)) :=
  copyTable (Function.Embedding.inl : W ↪ Attachment p L) (fun _ => rfl) T

private theorem attachment_holds [Finite W] (K : TableInstance (fun i => D (p i)))
    (a : ∀ y, D (attachmentParent p L y)) :
    a ∈ (attach p L K).solutionsSpec ↔
      (fun i => a (.inl i)) ∈ K.solutionsSpec ∧
      ∀ i, treeAssignment p L a i ∈ (L (p i)).tables.solutionsSpec := by
  constructor
  · intro ha
    have h := ((attach p L K).mem_solutions_iff a).mp ha
    refine ⟨(K.mem_solutions_iff (fun i => a (.inl i))).mpr (fun T hT => ?_), fun i k => ?_⟩
    · exact h (baseTable p L T) (List.mem_append_left _ (List.mem_map.mpr ⟨T, hT, rfl⟩))
    · exact h _ (List.mem_append_right _ ((tablesOf_mem _ _).mpr ⟨⟨i, k⟩, rfl⟩))
  · rintro ⟨hK, hL⟩
    apply ((attach p L K).mem_solutions_iff a).mpr
    intro T hT
    rcases List.mem_append.mp hT with hT | hT
    · obtain ⟨S, hS, hST⟩ := List.mem_map.mp (show T ∈ K.constraints.map (baseTable p L) from hT)
      exact hST ▸ (K.mem_solutions_iff (fun i => a (.inl i))).mp hK S hS
    · obtain ⟨⟨i, k⟩, rfl⟩ := (tablesOf_mem _ _).mp hT
      exact hL i k

private theorem attach_expanded [Finite W] {K : TableInstance (fun i => D (p i))}
    (hK : ExpandedCoverSpec.expandedCover I p K)
    (hL : ∀ x, ExpandedCoverSpec.treeCover I (L x).parent (L x).tables) :
    ExpandedCoverSpec.expandedCover I (attachmentParent p L) (attach p L K) := by
  apply (expanded_iff_mem _ _ _).mpr
  intro T hT
  rcases List.mem_append.mp hT with hT | hT
  · obtain ⟨S, hS, hST⟩ := List.mem_map.mp (show T ∈ K.constraints.map (baseTable p L) from hT)
    exact hST ▸ copyTable_admissible Function.Embedding.inl (fun _ => rfl)
      ((expanded_iff_mem _ _ _).mp hK S hS)
  · obtain ⟨⟨i, k⟩, rfl⟩ := (tablesOf_mem _ _).mp hT
    exact copyTable_admissible _ _ (treeCover_isExpandedCover (hL (p i)) k)

private theorem treeCover_compatible {X : Type w} {p : X → V}
    {J : TableInstance (fun x => D (p x))}
    (h : ExpandedCoverSpec.treeCover I p J) (hI : I.CompatibleSpec A) :
    J.CompatibleSpec (fun x => A (p x)) := by
  classical
  intro k
  obtain ⟨l, hp, hbij, hr⟩ := h.1 k
  let e : (J.table k).scope ≃ (I.table l).scope := Equiv.ofBijective _ hbij
  have hsurj : Function.Surjective (ExpandedCoverSpec.copyRow p hp :
      ScopeTuple D (I.table l).scope → ScopeTuple _ (J.table k).scope) := by
    intro a
    let b (i : (I.table l).scope) : D i.val :=
      cast (congrArg (fun j : (I.table l).scope => D j.val) (e.apply_symm_apply i))
        (a (e.symm i))
    refine ⟨b, ?_⟩
    funext i
    change b (e i) = a i
    exact cast_value a (e.symm_apply_apply i)
  intro s a ha
  choose b hb using fun j => hsurj (a j)
  have hrows (j : Fin ((signature n).arity s)) : b j ∈ (I.table l).rows :=
    (hr (b j)).mpr (hb j ▸ ha j)
  have hprod := (hr _).mp (hI l s b hrows)
  have he : ExpandedCoverSpec.copyRow p hp ((Algebra.pi (fun i : (I.table l).scope => A i.val)).op s b) =
      (Algebra.pi (fun i : (J.table k).scope => A (p i.val))).op s a := by
    funext i
    change (A (p i.val)).op s (fun j => b j (e i)) = (A (p i.val)).op s (fun j => a j i)
    exact congrArg ((A (p i.val)).op s) (funext fun j => congrFun (hb j) i)
  exact he ▸ hprod

private theorem attach_compatible [Finite W] {K : TableInstance (fun i => D (p i))}
    (hK : K.CompatibleSpec (fun i => A (p i))) (hI : I.CompatibleSpec A)
    (hL : ∀ x, ExpandedCoverSpec.treeCover I (L x).parent (L x).tables) :
    (attach p L K).CompatibleSpec (fun y => A (attachmentParent p L y)) := by
  apply (compatible_iff_mem _ _).mpr
  intro T hT
  rcases List.mem_append.mp hT with hT | hT
  · obtain ⟨S, hS, hST⟩ := List.mem_map.mp (show T ∈ K.constraints.map (baseTable p L) from hT)
    exact hST ▸ copyTable_compatible Function.Embedding.inl (fun _ => rfl) A
      ((compatible_iff_mem _ _).mp hK S hS)
  · obtain ⟨⟨i, k⟩, rfl⟩ := (tablesOf_mem _ _).mp hT
    exact copyTable_compatible _ _ A (treeCover_compatible (hL (p i)) hI k)

private theorem attach_projects [Finite W] (K : TableInstance (fun i => D (p i)))
    (hL : witnesses I U σ L) (b : Block U σ) :
    (fun a : ∀ y, D (attachmentParent p L y) => fun i => a (Sum.inl i)) ''
      cappedSolutions (attach p L K) (fun y => blockCap U σ b (attachmentParent p L y)) =
    cappedSolutions K (fun i => blockClosure I U σ b (p i)) := by
  classical
  ext s
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨hK, ht⟩ := (attachment_holds p L K a).mp ha.1
    refine ⟨hK, fun i => ?_⟩
    have hr : treeAssignment p L a i (L (p i)).root ∈
        ArcPruningTreesSpec.rootValues (L (p i)).tables (L (p i)).root (blockCap U σ b) :=
      rootValues_iff.mpr ⟨_, ht i, fun y => (cast_mem_iff (blockCap U σ b)
        (treeEmbedding_parent p L i y) _).mpr (ha.2 (treeEmbedding p L i y)), rfl⟩
    rw [(hL (p i)).2.2.2 b, treeAssignment_root] at hr
    exact (cast_mem_iff (blockClosure I U σ b) (L (p i)).parent_root.symm _).mp hr
  · intro hs
    have hroot (i : W) : cast (congrArg D (L (p i)).parent_root.symm) (s i) ∈
        ArcPruningTreesSpec.rootValues (L (p i)).tables (L (p i)).root (blockCap U σ b) := by
      rw [(hL (p i)).2.2.2 b]
      exact (cast_mem_iff (blockClosure I U σ b) (L (p i)).parent_root.symm _).mpr (hs.2 i)
    choose g hg₂ hg₃ hg₄ using fun i => rootValues_iff.mp (hroot i)
    let a (y : Attachment p L) : D (attachmentParent p L y) :=
      match y with
      | .inl i => s i
      | .inr ⟨i, y⟩ => g i y.val
    refine ⟨a, ⟨(attachment_holds p L K a).mpr ⟨hs.1, fun i => ?_⟩, ?_⟩, rfl⟩
    · have h_ag : treeAssignment p L a i = g i := by
        funext y
        by_cases hy : y = (L (p i)).root
        · subst y
          exact (treeAssignment_root p L a i).trans (hg₄ i).symm
        · exact treeAssignment_nonroot p L a i y hy
      exact h_ag.symm ▸ hg₂ i
    · rintro (i | ⟨i, y⟩)
      · exact (arcClosure_greatest I (blockCap U σ b)).1.1 (p i) (hs.2 i)
      · exact hg₃ i y.val

end Attach

theorem attachBlockTrees_conditional.{ud, vd, wd}
    (_ : StrongArcPruningSpec.strongArcPruning.{ud, vd}) :
    BlockClosureTreesSpec.attachBlockTrees.{ud, vd, wd} := by
  intro V D n W _ A I U z σ L p K hL hK
  refine ⟨attach_expanded p L hK (fun x => (hL x).1),
    fun hI hK => attach_compatible p L hK hI (fun x => (hL x).1), fun b => ?_⟩
  have hproj := attach_projects p L K hL b
  refine ⟨hproj, fun hempty hW => Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro a ha
  have hs := hproj ▸ (show _ ∈ _ '' _ from ⟨a, ha, rfl⟩)
  obtain ⟨i⟩ := hW
  have hv : a (.inl i) ∈ blockClosure I U σ b (p i) := hs.2 i
  exact Set.notMem_empty _ ((hempty (p i)) ▸ hv)

section Ties

variable {V : Type v} {D : V → Type u} {n : ℕ}
variable {A : ∀ x, Algebra (signature n) (D x)} {z : V}
variable {I : TableInstance D} {U : ∀ x, Set (D x)} {σ : Congruence (A z)}
variable {W : Type w} {p : W → V}

private def classAt (a : ∀ x, D (p x)) (x : {x // p x = z}) :
    Quotient σ.toSetoid :=
  σ.quotientMap (cast (congrArg D x.property) (a x.val))

private theorem transport_eq_cast {x y : V} (h : x = y) (a : D x) :
    (h ▸ a : D y) = cast (congrArg D h) a := by
  subst y
  rfl

private theorem tie_holds (x y : {x // p x = z}) (a : ∀ x, D (p x)) :
    (tieTable σ x y).holdsSpec a ↔ classAt (σ := σ) a x = classAt (σ := σ) a y := by
  change (σ.quotientMap (x.property ▸ a x.val) = σ.quotientMap (y.property ▸ a y.val)) ↔ _
  simp only [transport_eq_cast, classAt]

private theorem tie_admissible (x y : {x // p x = z}) :
    admissible I p (tieTable σ x y) := by
  classical
  have hp (i : (tieTable σ x y).scope) : p i.val = z := by
    have hm := i.property
    change i.val ∈ ({x.val, y.val} : Finset W) at hm
    rcases Finset.mem_insert.mp hm with h | h
    · exact (congrArg p h).trans x.property
    · exact (congrArg p (Finset.mem_singleton.mp h)).trans y.property
  refine Or.inr ⟨fun i j => (hp i).trans (hp j).symm, fun a => ?_⟩
  apply (tie_holds x y _).mpr
  exact congrArg σ.quotientMap ((cast_value a x.property).trans (cast_value a y.property).symm)

private theorem quotient_cast_operation {x : V} (hx : x = z) (s : (signature n).Symbol)
    (a : Fin ((signature n).arity s) → D x) :
    σ.quotientMap (cast (congrArg D hx) ((A x).op s a)) =
    σ.quotientAlgebra.op s (fun j => σ.quotientMap (cast (congrArg D hx) (a j))) :=
  (congrArg σ.quotientMap (cast_operation A hx s a)).trans (σ.quotientMap.map_op s _)

private theorem tie_compatible (x y : {x // p x = z}) :
    (tieTable σ x y).CompatibleSpec (fun i => A (p i)) := by
  classical
  let T := tieTable σ x y
  have hx : x.val ∈ T.scope := by change x.val ∈ ({x.val, y.val} : Finset W); simp
  have hy : y.val ∈ T.scope := by change y.val ∈ ({x.val, y.val} : Finset W); simp
  intro s a ha
  let ax (j : Fin ((signature n).arity s)) := a j ⟨x.val, hx⟩
  let ay (j : Fin ((signature n).arity s)) := a j ⟨y.val, hy⟩
  have hq (j : Fin ((signature n).arity s)) :
      σ.quotientMap (cast (congrArg D x.property) (ax j)) =
        σ.quotientMap (cast (congrArg D y.property) (ay j)) := by
    have hj : σ.quotientMap (x.property ▸ ax j) = σ.quotientMap (y.property ▸ ay j) := ha j
    simpa only [transport_eq_cast] using hj
  change σ.quotientMap (x.property ▸ (A (p x.val)).op s ax) =
    σ.quotientMap (y.property ▸ (A (p y.val)).op s ay)
  simpa only [transport_eq_cast] using
    (quotient_cast_operation (σ := σ) x.property s ax).trans
      ((congrArg (σ.quotientAlgebra.op s) (funext hq)).trans
        (quotient_cast_operation (σ := σ) y.property s ay).symm)

private theorem blockCap_mem_iff {x : V} (a : D x) (b : Block U σ) :
    a ∈ blockCap U σ b x ↔
      a ∈ U x ∧ ∀ h : x = z, σ.quotientMap (cast (congrArg D h) a) = b.val := by
  by_cases hx : x = z
  · subst x
    rw [blockCap_at]
    exact ⟨fun ha => ⟨ha.1, fun _ => ha.2⟩, fun ha => ⟨ha.1, ha.2 rfl⟩⟩
  · rw [blockCap_other b hx]
    exact ⟨fun ha => ⟨ha, fun h => (hx h).elim⟩, And.left⟩

private theorem common_block (hne : (U z).Nonempty) (a : ∀ x, D (p x)) :
    ((∀ x, a x ∈ U (p x)) ∧
      ∀ x y : {x // p x = z}, classAt (σ := σ) a x = classAt (σ := σ) a y) ↔
    ∃ b : Block U σ, ∀ x, a x ∈ blockCap U σ b (p x) := by
  classical
  constructor
  · rintro ⟨hU, ht⟩
    by_cases h : Nonempty {x // p x = z}
    · obtain ⟨x⟩ := h
      obtain ⟨b, hb, _⟩ := blocks_partition (σ := σ)
        ((cast_mem_iff U x.property _).mpr (hU x.val))
      refine ⟨b, fun y => (blockCap_mem_iff _ b).mpr ⟨hU y, fun hy => ?_⟩⟩
      exact (ht ⟨y, hy⟩ x).trans hb.2
    · obtain ⟨c, hc⟩ := hne
      obtain ⟨b, _, _⟩ := blocks_partition (σ := σ) hc
      exact ⟨b, fun y => (blockCap_mem_iff _ b).mpr ⟨hU y, fun hy => (h ⟨⟨y, hy⟩⟩).elim⟩⟩
  · rintro ⟨b, hb⟩
    refine ⟨fun x => blockCap_le b (p x) (hb x), fun x y => ?_⟩
    exact ((blockCap_mem_iff _ b).mp (hb x.val)).2 x.property |>.trans
      (((blockCap_mem_iff _ b).mp (hb y.val)).2 y.property).symm

variable {F : Type f} {X : F → Type w} (p' : ∀ j, X j → V)
variable [Finite F] [∀ j, Finite (X j)]
variable (K : ∀ j, TableInstance (fun x => D (p' j x)))

private def unionEmbedding (j : F) : X j ↪ (Σ i, X i) :=
  ⟨Sigma.mk j, fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩

private theorem tiedUnion_holds (a : ∀ y, D (unionParent p' y)) :
    a ∈ (tiedUnion p' K σ).solutionsSpec ↔
      (∀ j, (fun x => a ⟨j, x⟩) ∈ (K j).solutionsSpec) ∧
      (∀ (x y : {y // unionParent p' y = z}),
        classAt (σ := σ) a x = classAt (σ := σ) a y) := by
  constructor
  · intro ha
    have ht := ((tiedUnion p' K σ).mem_solutions_iff a).mp ha
    refine ⟨fun j k => ?_, fun x y => (tie_holds x y a).mp ?_⟩
    · exact ht (copyTable (unionEmbedding j) (fun _ => rfl) ((K j).table k))
        (List.mem_append_left _ ((tablesOf_mem _ _).mpr ⟨⟨j, k⟩, rfl⟩))
    · exact ht _ (List.mem_append_right _ ((tablesOf_mem _ _).mpr ⟨(x, y), rfl⟩))
  · rintro ⟨hK, hσ⟩
    apply ((tiedUnion p' K σ).mem_solutions_iff a).mpr
    intro T hT
    simp only [tiedUnion, List.mem_append, tablesOf_mem] at hT
    rcases hT with ⟨⟨j, k⟩, rfl⟩ | ⟨⟨x, y⟩, rfl⟩
    · exact hK j k
    · exact (tie_holds x y a).mpr (hσ x y)

private theorem tiedUnion_expanded (hK : ∀ j, ExpandedCoverSpec.expandedCover I (p' j) (K j)) :
    ExpandedCoverSpec.expandedCover I (unionParent p') (tiedUnion p' K σ) := by
  apply (expanded_iff_mem _ _ _).mpr
  intro T hT
  simp only [tiedUnion, List.mem_append, tablesOf_mem] at hT
  rcases hT with ⟨⟨j, k⟩, rfl⟩ | ⟨⟨x, y⟩, rfl⟩
  · exact copyTable_admissible (unionEmbedding j) (fun _ => rfl) (hK j k)
  · exact tie_admissible x y

private theorem tiedUnion_compatible (hK : ∀ j, (K j).CompatibleSpec (fun x => A (p' j x))) :
    (tiedUnion p' K σ).CompatibleSpec (fun y => A (unionParent p' y)) := by
  apply (compatible_iff_mem _ _).mpr
  intro T hT
  simp only [tiedUnion, List.mem_append, tablesOf_mem] at hT
  rcases hT with ⟨⟨j, k⟩, rfl⟩ | ⟨⟨x, y⟩, rfl⟩
  · exact copyTable_compatible (unionEmbedding j) (fun _ => rfl) A (hK j k)
  · exact tie_compatible x y

private theorem tiedUnion_block (hne : (U z).Nonempty) (a : ∀ y, D (unionParent p' y)) :
    a ∈ cappedSolutions (tiedUnion p' K σ) (fun y => U (unionParent p' y)) ↔
      ∃ b : Block U σ, ∀ j, (fun x => a ⟨j, x⟩) ∈
        cappedSolutions (K j) (fun x => blockCap U σ b (p' j x)) := by
  constructor
  · intro ha
    obtain ⟨hK, hσ⟩ := (tiedUnion_holds p' K a).mp ha.1
    obtain ⟨b, hU⟩ := (common_block hne a).mp ⟨ha.2, hσ⟩
    exact ⟨b, fun j => ⟨hK j, fun x => hU ⟨j, x⟩⟩⟩
  · rintro ⟨b, hb⟩
    obtain ⟨hU, hσ⟩ := (common_block hne a).mpr ⟨b, fun y => (hb y.1).2 y.2⟩
    exact ⟨(tiedUnion_holds p' K a).mpr ⟨fun j => (hb j).1, hσ⟩, hU⟩

end Ties

theorem tieBlockTrees_conditional.{ud, vd, wd, fd}
    (_ : StrongArcPruningSpec.strongArcPruning.{ud, vd}) :
    BlockClosureTreesSpec.tieBlockTrees.{ud, vd, wd, fd} := by
  classical
  intro V D n F X _ _ A I U z σ p K hne hK
  refine ⟨tiedUnion_expanded p K hK, tiedUnion_compatible p K, tiedUnion_block p K hne, ?_⟩
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b, hb⟩ := (tiedUnion_block p K hne a).mp ha
    exact ⟨b, fun j => ⟨_, hb j⟩⟩
  · rintro ⟨b, hb⟩
    choose s hs using hb
    let a (y : Σ j, X j) : D (unionParent p y) := s y.1 y.2
    exact ⟨a, (tiedUnion_block p K hne a).mpr ⟨b, hs⟩⟩

end TopicsUA.CSP

universe v8_closure_5b35a7bf454dc1d3_u0 v8_closure_5b35a7bf454dc1d3_u1 v8_closure_5b35a7bf454dc1d3_u2 v8_closure_5b35a7bf454dc1d3_u3
theorem _root_.«TopicsUA».«CSP».«attachBlockTrees» : _root_.«TopicsUA».«CSP».«BlockClosureTreesSpec».«attachBlockTrees».{v8_closure_5b35a7bf454dc1d3_u0, v8_closure_5b35a7bf454dc1d3_u1, v8_closure_5b35a7bf454dc1d3_u2} :=
  @_root_.«TopicsUA».«CSP».«attachBlockTrees_conditional».{v8_closure_5b35a7bf454dc1d3_u0, v8_closure_5b35a7bf454dc1d3_u1, v8_closure_5b35a7bf454dc1d3_u2} (@_root_.«TopicsUA».«CSP».«strongArcPruning».{v8_closure_5b35a7bf454dc1d3_u0, v8_closure_5b35a7bf454dc1d3_u1})
theorem _root_.«TopicsUA».«CSP».«blockArcClosures» : _root_.«TopicsUA».«CSP».«BlockClosureTreesSpec».«blockArcClosures».{v8_closure_5b35a7bf454dc1d3_u0, v8_closure_5b35a7bf454dc1d3_u1} :=
  @_root_.«TopicsUA».«CSP».«blockArcClosures_conditional».{v8_closure_5b35a7bf454dc1d3_u0, v8_closure_5b35a7bf454dc1d3_u1} (@_root_.«TopicsUA».«CSP».«strongArcPruning».{v8_closure_5b35a7bf454dc1d3_u0, v8_closure_5b35a7bf454dc1d3_u1})
theorem _root_.«TopicsUA».«CSP».«simultaneousBlockTrees» : _root_.«TopicsUA».«CSP».«BlockClosureTreesSpec».«simultaneousBlockTrees».{v8_closure_5b35a7bf454dc1d3_u0, v8_closure_5b35a7bf454dc1d3_u1} :=
  @_root_.«TopicsUA».«CSP».«simultaneousBlockTrees_conditional».{v8_closure_5b35a7bf454dc1d3_u0, v8_closure_5b35a7bf454dc1d3_u1} (@_root_.«TopicsUA».«CSP».«strongArcPruning».{v8_closure_5b35a7bf454dc1d3_u0, v8_closure_5b35a7bf454dc1d3_u1})
theorem _root_.«TopicsUA».«CSP».«tieBlockTrees» : _root_.«TopicsUA».«CSP».«BlockClosureTreesSpec».«tieBlockTrees».{v8_closure_5b35a7bf454dc1d3_u0, v8_closure_5b35a7bf454dc1d3_u1, v8_closure_5b35a7bf454dc1d3_u2, v8_closure_5b35a7bf454dc1d3_u3} :=
  @_root_.«TopicsUA».«CSP».«tieBlockTrees_conditional».{v8_closure_5b35a7bf454dc1d3_u0, v8_closure_5b35a7bf454dc1d3_u1, v8_closure_5b35a7bf454dc1d3_u2, v8_closure_5b35a7bf454dc1d3_u3} (@_root_.«TopicsUA».«CSP».«strongArcPruning».{v8_closure_5b35a7bf454dc1d3_u0, v8_closure_5b35a7bf454dc1d3_u1})
