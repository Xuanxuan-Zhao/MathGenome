import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.LinearBlockFamilyTransport
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.BlockClosureTrees
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CommonPinLinearBridges
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.BridgePaths
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.Composition
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialWeakening
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TransportFromPin
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Fintype.Powerset

namespace TopicsUA.CSP

open UniversalAlgebra
open BlockClosureTreesSpec DeficientBlockWeakeningsSpec
open FailingStrongCapsSpec (Meets)
open PinAndCrucialTableWitnessSpec (lower)

open private appendStrongStep blockCap_at blockCap_other blockCap_le blocks_partition
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.BlockClosureTrees
open private attachment_holds treeAssignment_at treeAssignment_root treeEmbedding_root
  treeEmbedding_nonroot treeAssignment treeAssignment_nonroot baseTable tablesOf_mem
  attach_projects copyTable_holds cast_mem_iff cast_value from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.BlockClosureTrees
open private TableInstance.solvableWith_caps_iff from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialWeakening
open private lower_of_ne from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.PinAndCrucialTableWitness
open private rootValues_iff from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.ArcPruningTrees
open private TableOrientation TableOrientation.attachment TableOrientation.preceding
  TableOrientation.incident TableOrientation.rank TableOrientation.drops TableOrientation.rest
  orientTables rootedRanks solveOriented
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.ArcPruningTrees
open private TableInstance.sameColumn_iff_rows from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CommonPinLinearBridges
open private Table.holds_of_weakens Table.compatible_copyRows
  TableInstance.table_mem_constraints TableInstance.compatible_iff_mem
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialWeakening
open private TableInstance.noDummy_of_properRow from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.BridgePaths
open private exists_parent_walk
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Instances.ExpandedCover

universe u v w

namespace LinearBlockFamilyTransport

section LastPin

variable {X : Type w} {E : X → Type u} {n : ℕ}
variable {A : ∀ x, Algebra (OperationIdentitiesSpec.signature n) (E x)}
variable {J : TableInstance E}

/-- Capacities obtained by imposing a prescribed reduction just on a finite set. -/
private noncomputable def selectedCaps (U H : ∀ x, Set (E x)) (s : Finset X) :
    ∀ x, Set (E x) := by
  classical
  exact fun x => if x ∈ s then H x else U x

private theorem selectedCaps_lower (U H : ∀ x, Set (E x)) (s : Finset X) {x : X}
    (hx : x ∈ s) : ∀ [DecidableEq X],
    lower (selectedCaps U H (s.erase x)) x (H x) = selectedCaps U H s := by
  classical
  intro _
  funext y
  by_cases hy : y = x
  · subst y
    simp [lower, selectedCaps, hx]
  · rw [lower_of_ne _ _ hy]
    have hm : y ∈ s.erase x ↔ y ∈ s := Finset.mem_erase.trans (and_iff_right hy)
    simp [selectedCaps, hm]

/-- Find a minimal set of coordinates whose reductions make the instance
unsatisfiable. Any member of the set can be reserved for last. -/
private theorem exists_minimal_pin_set [Finite X] (U H : ∀ x, Set (E x))
    (hU : Meets J.solutionsSpec U) (hH : ¬ Meets J.solutionsSpec H) :
    ∃ s : Finset X, s.Nonempty ∧
      (¬ Meets J.solutionsSpec (selectedCaps U H s)) ∧
      ∀ x, x ∈ s → ∀ [DecidableEq X],
        Meets J.solutionsSpec (selectedCaps U H (s.erase x)) := by
  classical
  let := Fintype.ofFinite X
  let candidates := (Finset.univ : Finset (Finset X)).filter
    (fun s => ¬ Meets J.solutionsSpec (selectedCaps U H s))
  have hne : candidates.Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have he : selectedCaps U H Finset.univ = H := funext (fun x => by simp [selectedCaps])
    simpa only [he] using hH
  obtain ⟨s, hs, hmin⟩ := candidates.exists_min_image Finset.card hne
  have hfail := (Finset.mem_filter.mp hs).2
  refine ⟨s, Finset.nonempty_iff_ne_empty.mpr ?_, hfail, ?_⟩
  · rintro rfl
    have he : selectedCaps U H ∅ = U := funext (fun x => by simp [selectedCaps])
    exact hfail (by simpa only [he] using hU)
  · intro x hx _
    by_contra hn
    have hmem : s.erase x ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
    exact (not_le_of_gt (Finset.card_erase_lt_of_mem hx)) (hmin _ hmem)

private theorem pin_set_mem_of_caps_ne [DecidableEq X] {U H : ∀ x, Set (E x)}
    {s : Finset X} (hfail : ¬ Meets J.solutionsSpec (selectedCaps U H s))
    (hrestore : ∀ x, x ∈ s → Meets J.solutionsSpec (selectedCaps U H (s.erase x)))
    {x : X} (hx : x ∈ s) : H x ≠ U x := by
  intro he
  have heq : selectedCaps U H (s.erase x) = selectedCaps U H s := by
    funext y
    by_cases hy : y = x
    · subst y
      simp [selectedCaps, hx, he]
    · simp [selectedCaps, Finset.mem_erase, hy]
  exact hfail (heq ▸ hrestore x hx)

private theorem meets_iff_cap_solvable (U : ∀ x, Set (E x)) :
    Meets J.solutionsSpec U ↔ (J.capSpec U).SolvableSpec := by
  exact ⟨fun ⟨a, ha, hc⟩ => (J.cap_solvable_iff U).2 ⟨a, ha, hc⟩,
    fun h => (J.cap_solvable_iff U).1 h⟩

private theorem crucialTable_at_last_pin [∀ x, Finite (E x)] [DecidableEq X]
    {U H : ∀ x, Set (E x)} (hHU : H ≤ U) {s : Finset X} {x : X} (hx : x ∈ s)
    (k : J.Index) (hfail : ¬ Meets J.solutionsSpec (selectedCaps U H s))
    (hrestore : ((J.replaceByWeakeningsSpec A k).capSpec H).SolvableSpec)
    (hnd : ∀ i : (J.table k).scope, ¬ (J.table k).DummySpec i) :
    CrucialInstanceSpec.crucialTable J A
      (lower (selectedCaps U H (s.erase x)) x (H x)) k := by
  rw [selectedCaps_lower U H s hx]
  refine ⟨fun h => hfail ((meets_iff_cap_solvable _).2 h), ?_, hnd⟩
  obtain ⟨a, hs, ha⟩ := (meets_iff_cap_solvable _).2 hrestore
  exact (meets_iff_cap_solvable _).1 ⟨a, hs, fun y => by
    by_cases hy : y ∈ s
    · simpa [selectedCaps, hy] using ha y
    · simpa [selectedCaps, hy] using hHU y (ha y)⟩

end LastPin

section TreePaths

variable {X : Type w} {E : X → Type u} {J : TableInstance E} {root : X}

/-- In a rooted tree, a row can be installed at a table without changing any
variable at or above its attachment variable's rank. -/
private theorem realize_row (O : TableOrientation J root) (hAC : J.ArcConsistentSpec)
    (a : ∀ x, E x) (ha : a ∈ J.solutionsSpec) (k : J.Index)
    (r : ScopeTuple E (J.table k).scope) (hr : r ∈ (J.table k).rows)
    (hat : r (TableOrientation.attachment O k) = a (TableOrientation.attachment O k).val) :
    ∃ b ∈ J.solutionsSpec,
      (∀ x, TableOrientation.rank O x ≤ TableOrientation.rank O (TableOrientation.attachment O k).val → b x = a x) ∧
      ∀ i : (J.table k).scope, b i.val = r i := by
  classical
  let rows (l : J.Index) (c : E (TableOrientation.attachment O l).val) :
      ScopeTuple E (J.table l).scope :=
    if hc : c = a (TableOrientation.attachment O l).val then
      if hkl : k = l then hkl ▸ r else fun i => a i.val
    else ((Table.subdirect_iff (J.table l)).mp (hAC l) (TableOrientation.attachment O l) c).choose
  have hrows (l : J.Index) (c : E (TableOrientation.attachment O l).val) :
      rows l c ∈ (J.table l).rows ∧ rows l c (TableOrientation.attachment O l) = c := by
    by_cases hc : c = a (TableOrientation.attachment O l).val
    · subst c
      by_cases hl : k = l
      · subst l
        simpa [rows] using And.intro hr hat
      · have hal : (fun i : (J.table l).scope => a i.val) ∈ (J.table l).rows := ha l
        simp [rows, hl, hal]
    · simpa [rows, hc] using
        ((Table.subdirect_iff (J.table l)).mp (hAC l) (TableOrientation.attachment O l) c).choose_spec
  let wf := (measure (TableOrientation.rank O)).wf
  let step (x : X) (below : ∀ y, TableOrientation.rank O y < TableOrientation.rank O x → E y) : E x :=
    if hx : x = root then hx.symm ▸ a root else
      let l := TableOrientation.preceding O x hx
      rows l (below _ (TableOrientation.drops O x hx)) ⟨x, TableOrientation.incident O x hx⟩
  let b : ∀ x, E x := wf.fix step
  have heq (x : X) : b x = step x (fun y _ => b y) := WellFounded.fix_eq wf step x
  have hpreserved (x : X) (hx : TableOrientation.rank O x ≤ TableOrientation.rank O (TableOrientation.attachment O k).val) : b x = a x := by
    induction x using wf.induction with
    | h x ih =>
      rw [heq]
      by_cases hxr : x = root
      · subst x
        simp [step]
      · have hlt := TableOrientation.drops O x hxr
        have hp := ih _ hlt (hlt.le.trans hx)
        have hne : k ≠ TableOrientation.preceding O x hxr := by
          intro he
          rw [← he] at hlt
          omega
        simp [step, hxr, rows, hp, hne]
  have hreq (l : J.Index) (i : (J.table l).scope) :
      b i.val = rows l (b (TableOrientation.attachment O l).val) i := by
    by_cases hi : i = TableOrientation.attachment O l
    · subst i
      exact (hrows l _).2.symm
    · obtain ⟨hx, hl⟩ := TableOrientation.rest O l i hi
      rw [heq i.val]
      simp only [step, dite_eq_right hx]
      generalize_proofs hi_mem
      have eqRow (j : J.Index) (hj : i.val ∈ (J.table j).scope) (hjl : j = l) :
          rows j (b (TableOrientation.attachment O j).val) ⟨i.val, hj⟩ =
            rows l (b (TableOrientation.attachment O l).val) i := by
        subst j
        rfl
      exact eqRow _ hi_mem hl
  refine ⟨b, fun l => ?_, hpreserved, fun i => ?_⟩
  · change (fun i : (J.table l).scope => b i.val) ∈ (J.table l).rows
    have hEq : (fun i : (J.table l).scope => b i.val) =
        rows l (b (TableOrientation.attachment O l).val) := funext (hreq l)
    rw [hEq]
    exact (hrows l _).1
  · rw [hreq k, hpreserved _ le_rfl]
    simp [rows]

/-- There is an incidence walk between two variables of an ambient
arc-consistent tree whose endpoint pairs all extend to solutions on the tree. -/
private theorem tree_walk_extends (ht : (ExpandedCoverSpec.incidenceGraph J).IsTree)
    (hAC : J.ArcConsistentSpec) (x y : X) :
    ∃ p : J.Walk x y, ∀ a b, p.relSpec a b → J.solutionBinarySpec x y a b := by
  classical
  let O := orientTables (rootedRanks ht (Sum.inl x))
  induction y using (measure (TableOrientation.rank O)).wf.induction with
  | h y ih =>
    by_cases hy : y = x
    · subst y
      refine ⟨.nil, fun a b h => ?_⟩
      change a = b at h
      subst b
      obtain ⟨s, hs, he⟩ := solveOriented O
        (fun k c => (Table.subdirect_iff _).mp (hAC k) (TableOrientation.attachment O k) c) a
      exact ⟨s, hs, he, he⟩
    · let k := TableOrientation.preceding O y hy
      let y₀ := (TableOrientation.attachment O k).val
      let q : J.Step y₀ y := ⟨k, (TableOrientation.attachment O k).property, TableOrientation.incident O y hy⟩
      obtain ⟨p, hp⟩ := ih y₀ (TableOrientation.drops O y hy)
      refine ⟨p.appendSpec (.cons q .nil), fun a b h => ?_⟩
      obtain ⟨c, hc, hcb⟩ := (TableInstance.Walk.rel_append p (.cons q .nil) a b).1 h
      obtain ⟨d, ⟨r, hr, hr₀, hr₁⟩, hd⟩ := hcb
      change d = b at hd
      obtain ⟨s, hs, hsx, hsy⟩ := hp a c hc
      obtain ⟨u, hu, hp', hrow⟩ := realize_row O hAC s hs k r hr (hr₀.trans hsy.symm)
      have hrank : TableOrientation.rank O x ≤ TableOrientation.rank O y₀ := by simp [O, orientTables, rootedRanks]
      exact ⟨u, hu, (hp' x hrank).trans hsx, (hrow ⟨y, q.right⟩).trans (hr₁.trans hd)⟩

end TreePaths

section Attachments

variable {V : Type v} {D : V → Type u} {n : ℕ} [Finite V] [∀ x, Finite (D x)]
variable {A : ∀ x, Algebra (OperationIdentitiesSpec.signature n) (D x)}
variable {I K : TableInstance D} {U : ∀ x, Set (D x)} {z : V} {σ : Congruence (A z)}
variable {L : ∀ x, RootedTree D x}

local notation "X" => Attachment (id : V → V) L
local notation "parent" => attachmentParent (id : V → V) L
local notation "piece" => attach (id : V → V) L K

private def glue (s : ∀ x, D x) (g : ∀ i (x : (L i).Vertex), D ((L i).parent x)) :
    ∀ x : X, D (parent x)
  | .inl i => s i
  | .inr ⟨i, x⟩ => g i x.val

omit [Finite V] [∀ x, Finite (D x)] in
private theorem glue_tree (s : ∀ x, D x)
    (g : ∀ i (x : (L i).Vertex), D ((L i).parent x)) (i : V)
    (h : g i (L i).root = cast (congrArg D (L i).parent_root.symm) (s i)) :
    treeAssignment id L (glue s g) i = g i := by
  funext y
  by_cases hy : y = (L i).root
  · subst y
    exact (treeAssignment_root id L (glue s g) i).trans h.symm
  · exact treeAssignment_nonroot id L (glue s g) i y hy

omit [Finite V] [∀ x, Finite (D x)] in
private theorem tree_subdirect_with_caps {i : V} (hL : witnesses I U σ L)
    (d : D i) (hd : d ∈ U i) :
    ∃ g ∈ cappedSolutions (L i).tables (fun x => U ((L i).parent x)),
      g (L i).root = cast (congrArg D (L i).parent_root.symm) d := by
  let e := (L i).parent_root.symm
  let u : U ((L i).parent (L i).root) :=
    ⟨cast (congrArg D e) d, (cast_mem_iff U e d).2 hd⟩
  obtain ⟨a, ha, he⟩ := (hL i).2.2.1 (L i).root u
  exact ⟨fun x => (a x).val, ⟨((L i).tables.cap_solutions_iff _ a).1 ha,
    fun x => (a x).property⟩, congrArg Subtype.val he⟩

omit [∀ x, Finite (D x)] in
private theorem attach_solvable_at_caps (hL : witnesses I U σ L)
    (hK : Meets K.solutionsSpec U) :
    Meets ((attach (id : V → V) L K).solutionsSpec) (fun x => U (parent x)) := by
  classical
  obtain ⟨s, hs, hu⟩ := hK
  choose g hg he using fun i => tree_subdirect_with_caps hL (s i) (hu i)
  refine ⟨glue s g, (attachment_holds id L K _).2 ⟨hs, fun i => ?_⟩, ?_⟩
  · rw [glue_tree s g i (he i)]
    exact (hg i).1
  · rintro (i | ⟨i, y⟩)
    · exact hu i
    · exact (hg i).2 y.val

omit [∀ x, Finite (D x)] in
private theorem attach_extend_tree (hL : witnesses I U σ L) (hK : K.SubdirectSolutionsSpec)
    (i : V) (g : ∀ x : (L i).Vertex, D ((L i).parent x)) (hg : g ∈ (L i).tables.solutionsSpec) :
    ∃ a ∈ (attach (id : V → V) L K).solutionsSpec, treeAssignment id L a i = g := by
  classical
  let e := (L i).parent_root
  obtain ⟨s, hs, hsi⟩ := hK i (cast (congrArg D e) (g (L i).root))
  have hroot : g (L i).root = cast (congrArg D e.symm) (s i) := by
    rw [hsi, cast_cast]
    rfl
  have hex (j : V) : ∃ a ∈ (L j).tables.solutionsSpec,
      a (L j).root = cast (congrArg D (L j).parent_root.symm) (s j) ∧
        ∀ hj : j = i, a = hj.symm ▸ g := by
    by_cases hj : j = i
    · subst j
      exact ⟨g, hg, hroot, fun _ => rfl⟩
    · obtain ⟨a, ha, he⟩ := (hL j).2.1 (L j).root
        (cast (congrArg D (L j).parent_root.symm) (s j))
      exact ⟨a, ha, he, fun h => (hj h).elim⟩
  choose a ha hroot' he using hex
  refine ⟨glue s a, (attachment_holds id L K _).2 ⟨hs, fun j => ?_⟩, ?_⟩
  · rw [glue_tree s a j (hroot' j)]
    exact ha j
  · rw [glue_tree s a i (hroot' i)]
    exact he i rfl

omit [∀ x, Finite (D x)] in
private theorem attach_subdirect (hL : witnesses I U σ L) (hK : K.SubdirectSolutionsSpec) :
    (attach (id : V → V) L K).SubdirectSolutionsSpec := by
  intro x d
  rcases x with i | ⟨i, y⟩
  · obtain ⟨g, hg, he⟩ := (hL i).2.1 (L i).root
      (cast (congrArg D (L i).parent_root.symm) d)
    obtain ⟨a, ha, hEq⟩ := attach_extend_tree (K := K) hL hK i g hg
    have h := congrFun hEq (L i).root
    have hcast := (treeAssignment_root id L a i).symm.trans (h.trans he)
    exact ⟨a, ha, (Equiv.cast _).injective hcast⟩
  · obtain ⟨g, hg, he⟩ := (hL i).2.1 y.val d
    obtain ⟨a, ha, hEq⟩ := attach_extend_tree (K := K) hL hK i g hg
    have h := congrFun hEq y.val
    exact ⟨a, ha, (treeAssignment_nonroot id L a i y.val y.property).symm.trans (h.trans he)⟩

end Attachments

section ExactCopies

variable {V : Type v} {D : V → Type u} {X : Type w} {p : X → V}
variable {S : UniversalAlgebra.Signature} {A : ∀ x, Algebra S (D x)}
variable {T : Table D} {Q : Table (fun x => D (p x))}

private noncomputable def copiedRows
    (e : Q.scope ≃ T.scope) (he : ∀ i, (e i).val = p i.val) :
      ScopeTuple D T.scope ≃ ScopeTuple (fun x => D (p x)) Q.scope :=
  (Equiv.piCongrLeft (fun i : T.scope => D i.val) e).symm.trans
    (Equiv.piCongrRight fun i => Equiv.cast (congrArg D (he i)))

private theorem exactCopy_holds (h : T.ExactCopy p Q) (a : ∀ x, D x) :
    Q.holdsSpec (fun x => a (p x)) ↔ T.holdsSpec a := by
  obtain ⟨h, _, hr⟩ := h
  exact (hr (fun j => a j.val)).symm

private theorem exactCopy_sameColumn (h : ∀ i : Q.scope, p i.val ∈ T.scope)
    (hbij : Function.Bijective fun i : Q.scope => (⟨p i.val, h i⟩ : T.scope))
    (hr : ∀ r, r ∈ T.rows ↔ ExpandedCoverSpec.copyRow p h r ∈ Q.rows)
    (i : Q.scope) (a b : D (p i.val)) :
    Q.sameColumnSpec i a b ↔ T.sameColumnSpec ⟨p i.val, h i⟩ a b := by
  let e : Q.scope ≃ T.scope := Equiv.ofBijective _ hbij
  let ρ := copiedRows e (fun _ => rfl)
  have hmem (r : ScopeTuple D T.scope) : ρ r ∈ Q.rows ↔ r ∈ T.rows := (hr r).symm
  change Q.sameColumn i a b ↔ T.sameColumn ⟨p i.val, h i⟩ a b
  rw [TableInstance.sameColumn_iff_rows Q i a b,
    TableInstance.sameColumn_iff_rows T ⟨p i.val, h i⟩ a b]
  constructor
  · rintro ⟨r, hr, s, hs, ha, hb, hcol⟩
    obtain ⟨r, rfl⟩ := ρ.surjective r
    obtain ⟨s, rfl⟩ := ρ.surjective s
    refine ⟨r, (hmem _).1 hr, s, (hmem _).1 hs, ha, hb, ?_⟩
    intro j hj
    obtain ⟨j, rfl⟩ := e.surjective j
    exact hcol j (fun hji => hj (congrArg e hji))
  · rintro ⟨r, hr, s, hs, ha, hb, hcol⟩
    exact ⟨ρ r, (hmem _).2 hr, ρ s, (hmem _).2 hs, ha, hb,
      fun j hj => hcol (e j) (fun hji => hj (e.injective hji))⟩

private theorem exactCopy_rowRectangular (h : ∀ i : Q.scope, p i.val ∈ T.scope)
    (hbij : Function.Bijective fun i : Q.scope => (⟨p i.val, h i⟩ : T.scope))
    (hr : ∀ r, r ∈ T.rows ↔ ExpandedCoverSpec.copyRow p h r ∈ Q.rows) (i : Q.scope)
    (hrect : T.RectangularAtSpec ⟨p i.val, h i⟩) :
    Q.RectangularAtSpec i := by
  let e : Q.scope ≃ T.scope := Equiv.ofBijective _ hbij
  let ρ := copiedRows e (fun _ => rfl)
  have hmem (r : ScopeTuple D T.scope) : ρ r ∈ Q.rows ↔ r ∈ T.rows := (hr r).symm
  intro a b hsame
  have hrow := hrect ((exactCopy_sameColumn h hbij hr i a b).1 hsame)
  ext c
  let col (j : {j : T.scope // j ≠ e i}) : D j.val.val :=
    cast (congrArg (fun j : T.scope => D j.val) (e.apply_symm_apply j.val))
      (c ⟨e.symm j.val, fun he => j.property (by simpa using congrArg e he)⟩)
  have hcol (j : {j : Q.scope // j ≠ i}) :
      col ⟨e j.val, fun he => j.property (e.injective he)⟩ = c j := by
    rcases j with ⟨j, hj⟩
    let j' : {j : Q.scope // j ≠ i} :=
      ⟨e.symm (e j), fun h => hj (by simpa using h)⟩
    have he : j' = ⟨j, hj⟩ := Subtype.ext (e.symm_apply_apply j)
    exact cast_value c he
  have hc (a : D (p i.val)) : c ∈ Q.rowSpec i a ↔ col ∈ T.rowSpec (e i) a := by
    constructor
    · rintro ⟨r, hr, ha, hrc⟩
      obtain ⟨r, rfl⟩ := ρ.surjective r
      refine ⟨r, (hmem r).1 hr, ha, ?_⟩
      rintro ⟨j, hj⟩
      obtain ⟨j, rfl⟩ := e.surjective j
      exact (hrc ⟨j, fun hji => hj (congrArg e hji)⟩).trans (hcol _).symm
    · rintro ⟨r, hr, ha, hrc⟩
      exact ⟨ρ r, (hmem r).2 hr, ha, fun j =>
        (hrc ⟨e j.val, fun he => j.property (e.injective he)⟩).trans (hcol j)⟩
  change T.rowSpec (e i) a = T.rowSpec (e i) b at hrow
  rw [hc, hc, hrow]

end ExactCopies

section BlockPins

open Strong.StepsSpec (DividingType dividingStep isStrong)

variable {V : Type v} {D : V → Type u} {n : ℕ} [∀ x, Finite (D x)]
variable {A : ∀ x, Algebra (OperationIdentitiesSpec.signature n) (D x)}
variable {U : ∀ x, Set (D x)} {z : V} {σ : Congruence (A z)} {t : DividingType}
variable {X : Type w} {p : X → V} {J : TableInstance (fun x => D (p x))}

private theorem block_dividingStep (b : Block U σ) {C : Set (D z)}
    (h : dividingStep () t σ C (U z)) :
    dividingStep () t σ (blockSet U σ b.val) (U z) :=
  ⟨h.1, h.2.1, b.property, b.val, rfl⟩

private theorem blockCaps_strong (b : Block U σ) {C : Set (D z)}
    (hU : ∀ j, isStrong (A j) () (U j)) (h : dividingStep () t σ C (U z)) :
    ∀ j, isStrong (A j) () (blockCap U σ b j) := by
  intro j
  by_cases hj : j = z
  · subst j
    rw [blockCap_at b]
    have hs := block_dividingStep b h
    exact appendStrongStep (T := .D σ) (hU z) trivial ⟨hs.1, hs.1.2.1, hs.2.2⟩
  · rw [blockCap_other b hj]
    exact hU j

private theorem selectedBlockCaps_strong (b : Block U σ) {C : Set (D z)}
    (hU : ∀ j, isStrong (A j) () (U j)) (h : dividingStep () t σ C (U z)) (s : Finset X) :
    ∀ x, isStrong (A (p x)) ()
      (selectedCaps (fun x => U (p x)) (fun x => blockCap U σ b (p x)) s x) := by
  classical
  intro x
  by_cases hx : x ∈ s
  · simpa only [selectedCaps, ite_eq_left hx] using blockCaps_strong b hU h (p x)
  · simpa only [selectedCaps, ite_eq_right hx] using hU (p x)

omit [∀ x, Finite (D x)] in
private theorem cap_at_pin [DecidableEq X] (b : Block U σ)
    {s : Finset X} {x : X} (hx : x ∈ s)
    (hfail : ¬ Meets J.solutionsSpec
      (selectedCaps (fun x => U (p x)) (fun x => blockCap U σ b (p x)) s))
    (hmin : ∀ x, x ∈ s → Meets J.solutionsSpec
      (selectedCaps (fun x => U (p x)) (fun x => blockCap U σ b (p x)) (s.erase x))) :
    p x = z := by
  by_contra he
  exact pin_set_mem_of_caps_ne hfail hmin hx (blockCap_other b he)

end BlockPins

section BaseTables

variable {V : Type v} {D : V → Type u} {n : ℕ} [Finite V] [∀ x, Finite (D x)]
variable {A : ∀ x, Algebra (OperationIdentitiesSpec.signature n) (D x)}
variable {I K : TableInstance D} {U : ∀ x, Set (D x)} {z : V} {σ : Congruence (A z)}
variable {L : ∀ x, RootedTree D x}

local notation "X" => Attachment (id : V → V) L
local notation "parent" => attachmentParent (id : V → V) L
local notation "piece" => attach (id : V → V) L K
local notation "Tcopy" => baseTable (id : V → V) L

omit [Finite V] [∀ x, Finite (D x)] in
private theorem baseTable_exact (T : Table D) :
    T.ExactCopy parent (Tcopy T) := by
  have h (i : (Tcopy T).scope) : ∃ j ∈ T.scope, Sum.inl j = i.val :=
    Finset.mem_map.mp i.property
  have hin (i : (Tcopy T).scope) : i.val = Sum.inl (parent i.val) := by
    obtain ⟨j, _, he⟩ := h i
    rw [← he]
    rfl
  have hp (i : (Tcopy T).scope) : parent i.val ∈ T.scope := by
    obtain ⟨j, hj, he⟩ := h i
    rw [← he]
    exact hj
  refine ⟨hp, ⟨?_, ?_⟩, fun r => ?_⟩
  · intro i j e
    exact Subtype.ext ((hin i).trans ((congrArg Sum.inl (congrArg Subtype.val e)).trans (hin j).symm))
  · intro i
    exact ⟨⟨Sum.inl i.val, Finset.mem_map.mpr ⟨i.val, i.property, rfl⟩⟩, rfl⟩
  · rfl

private def baseIndex (k : K.Index) : (piece).Index :=
  ⟨k.val, by
    have hk : k.val < (K.constraints.map Tcopy).length := by
      simpa only [List.length_map] using k.isLt
    exact hk.trans_le (List.length_append .. ▸ Nat.le_add_right _ _)⟩

omit [∀ x, Finite (D x)] in
private theorem baseIndex_table (k : K.Index) :
    (piece).table (baseIndex (L := L) k) = Tcopy (K.table k) := by
  have hk : k.val < (K.constraints.map Tcopy).length := by
    simpa only [List.length_map] using k.isLt
  exact (List.getElem_append_left hk).trans (List.getElem_map Tcopy)

omit [Finite V] [∀ x, Finite (D x)] in
private theorem holds_strictWeakening_copy {Q : Table (fun x : X => D (parent x))}
    {T : Table D} (h : T.ExactCopy parent Q)
    {a : ∀ x : X, D (parent x)} {s : ∀ x, D x}
    (he : ∀ i : Q.scope, a i.val = s (parent i.val))
    (hw : ∀ R, T.StrictWeakeningSpec A R → (Table.mk T.scope R).holdsSpec s)
    (R : Set (ScopeTuple (fun x : X => D (parent x)) Q.scope))
    (hR : Q.StrictWeakeningSpec (fun x => A (parent x)) R) :
    (Table.mk Q.scope R).holdsSpec a := by
  obtain ⟨hp, hbij, hrows⟩ := h
  let e : Q.scope ≃ T.scope := Equiv.ofBijective _ hbij
  let ρ := copiedRows e (fun _ => rfl)
  let R' := ρ ⁻¹' R
  have hs : T.rows ⊂ R' := by
    apply Set.ssubset_iff_exists.mpr
    refine ⟨fun r hr => hR.1.le ((hrows r).1 hr), ?_⟩
    obtain ⟨q, hq, hn⟩ := Set.exists_of_ssubset hR.1
    obtain ⟨r, rfl⟩ := ρ.surjective q
    exact ⟨r, hq, fun hr => hn ((hrows r).1 hr)⟩
  have hc : (Table.mk T.scope R').CompatibleSpec A :=
    Table.compatible_copyRows A (Q := Table.mk Q.scope R) hp hR.2
  have hm := hw R' ⟨hs, hc⟩
  have heq : (fun i : Q.scope => a i.val) = ρ (fun i : T.scope => s i.val) :=
    funext he
  change (fun i : Q.scope => a i.val) ∈ R
  rw [heq]
  exact hm

private theorem block_base_restore (hL : witnesses I U σ L)
    (b : Block U σ) (k : K.Index)
    (hrestore : ((K.replaceByWeakeningsSpec A k).capSpec (blockClosure I U σ b)).SolvableSpec) :
    (((piece).replaceByWeakeningsSpec (fun x => A (parent x)) (baseIndex (L := L) k)).capSpec
      (fun x => blockCap U σ b (parent x))).SolvableSpec := by
  classical
  let K' := K.replaceByWeakeningsSpec A k
  obtain ⟨s, hs, hcap⟩ := (K'.cap_solvable_iff _).1 hrestore
  have hm : s ∈ cappedSolutions K' (fun i => blockClosure I U σ b (id i)) := ⟨hs, hcap⟩
  rw [← attach_projects id L K' hL b] at hm
  obtain ⟨a, ha, hroot⟩ := hm
  obtain ⟨hother, hweak⟩ := (K.replaceByWeakenings_solutions_iff A k s).1 hs
  have htrees := ((attachment_holds id L K' a).1 ha.1).2
  apply (TableInstance.cap_solvable_iff _ _).2
  refine ⟨a, ((piece).replaceByWeakenings_solutions_iff
    (fun y => A (parent y)) (baseIndex (L := L) k) a).2 ⟨?_, ?_⟩, ha.2⟩
  · intro l hl
    by_cases hlt : l.val < K.constraints.length
    · let l' : K.Index := ⟨l.val, hlt⟩
      have hl' : l' ≠ k := fun h => hl (Fin.ext (congrArg (fun i : K.Index => i.val) h))
      have ht : (piece).table l = Tcopy (K.table l') :=
        (congrArg (piece).table (Fin.ext rfl : l = baseIndex (L := L) l')).trans
          (baseIndex_table l')
      rw [ht]
      exact (copyTable_holds Function.Embedding.inl (fun _ => rfl) (K.table l') a).2
        ((congrArg (K.table l').holdsSpec hroot).symm ▸ hother l' hl')
    · have hmem : (piece).table l ∈ tablesOf (fun k : Σ i : V, (L i).tables.Index =>
          copyTable (treeEmbedding id L k.1) (treeEmbedding_parent id L k.1)
            ((L k.1).tables.table k.2)) := by
        have hp : (K.constraints.map Tcopy).length ≤ l.val := by
          simpa only [List.length_map] using Nat.le_of_not_gt hlt
        have he := List.getElem_append_right (bs := tablesOf
          (fun k : Σ i : V, (L i).tables.Index =>
            copyTable (treeEmbedding id L k.1) (treeEmbedding_parent id L k.1)
              ((L k.1).tables.table k.2))) hp (h₂ := l.isLt)
        exact Eq.mp (congrArg (fun T => T ∈ _) he.symm) (List.getElem_mem _)
      obtain ⟨⟨i, j⟩, hj⟩ := (tablesOf_mem _ _).1 hmem
      rw [← hj]
      exact htrees i j
  · rw [baseIndex_table]
    intro R hR
    apply holds_strictWeakening_copy (baseTable_exact (K.table k)) _ hweak R hR
    intro i
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp i.property
    rw [← hj]
    exact congrFun hroot j

end BaseTables

section PinBridge

open Strong.StepsSpec (DividingType dividingStep dividingType)

variable {V : Type v} {D : V → Type u} {n : ℕ} [∀ x, Finite (D x)] [∀ x, Nonempty (D x)]
variable {A : ∀ x, Algebra (OperationIdentitiesSpec.signature n) (D x)}
variable {U : ∀ x, Set (D x)} {z : V} {σ : Congruence (A z)} {t : DividingType}
variable {X : Type w} [Finite X] [DecidableEq X] {p : X → V}
variable {J : TableInstance (fun x => D (p x))}

/-- Apply V212 to any last member of a minimal set of pins at a block. -/
private theorem bridge_at_pin (b : Block U σ) {C : Set (D z)}
    (hU : CrucialInstanceSpec.strongCaps A () U) (hstep : dividingStep () t σ C (U z))
    (ht : t = .PC ∨ t = .L)
    (hcmp : J.CompatibleSpec (fun x => A (p x))) (hsub : J.SubdirectSolutionsSpec)
    {s : Finset X} {x : X} (hx : x ∈ s) (hz : p x = z)
    (hf : ¬ Meets J.solutionsSpec
      (selectedCaps (fun x => U (p x)) (fun x => blockCap U σ b (p x)) s))
    (hmin : Meets J.solutionsSpec
      (selectedCaps (fun x => U (p x)) (fun x => blockCap U σ b (p x)) (s.erase x)))
    (k : J.Index)
    (hrestore : ((J.replaceByWeakeningsSpec (fun x => A (p x)) k).capSpec
      (fun x => blockCap U σ b (p x))).SolvableSpec)
    (hnd : ∀ j : (J.table k).scope, ¬ (J.table k).DummySpec j)
    (hrect : ∀ j : (J.table k).scope, (J.table k).RectangularAtSpec j)
    (hirr : ∀ j : (J.table k).scope, ∃ ω : Congruence (A (p j.val)),
      CrucialInstanceSpec.isRowCongruence (J.table k) (fun x => A (p x)) j ω ∧
        Bridges.Spec.IsIrreducible ω) :
    ∀ j : (J.table k).scope, ∃ ω : Congruence (A (p j.val)),
      CrucialInstanceSpec.isRowCongruence (J.table k) (fun x => A (p x)) j ω ∧
      dividingType t ω ∧
      ∃ R, Bridges.Spec.IsBridge σ ω R ∧
        ∀ a d, (∃ v ∈ J.solutionsSpec, cast (congrArg D hz) (v x) = a ∧ v j.val = d) →
          (a, d) ∈ Bridges.Spec.diagonal R := by
  subst z
  let U' := selectedCaps (fun y => U (p y)) (fun y => blockCap U σ b (p y)) (s.erase x)
  let B := blockCap U σ b (p x)
  have hb : dividingStep () t σ B (U' x) := by
    have he : U' x = U (p x) := by simp [U', selectedCaps]
    rw [he]
    change dividingStep () t σ (blockCap U σ b (p x)) (U (p x))
    rw [blockCap_at]
    exact block_dividingStep b hstep
  have hk := crucialTable_at_last_pin (A := fun x => A (p x)) (fun y => blockCap_le b (p y))
    hx k hf hrestore hnd
  have hproper := (TableInstance.CrucialTable.critical J (fun x => A (p x)) _ k (hcmp k) hk).2.1
  intro j
  obtain ⟨ω, hω, htyp, R, hR, hdiag⟩ := TransportFromPin.transportDividingPin J (fun y => A (p y)) k U' x B t σ
    hcmp hsub (selectedBlockCaps_strong b hU hstep _) hmin ht hb hk hproper hrect hirr j
  exact ⟨ω, hω, htyp, R, hR, fun a d ⟨v, hv, ha, hd⟩ =>
    hdiag ⟨v, hv, Prod.ext ha hd⟩⟩

end PinBridge

section StructuralHelpers

open CrucialInstanceSpec (bridgeConnected linearType)
open private TableInstance.map_reachable from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialInstanceDefinitions

variable {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature}
variable {A : ∀ x, Algebra S (D x)} {I K : TableInstance D}

private theorem rowCongruence_of_eq {T Q : Table D} (h : T = Q) {x : V}
    {hx : x ∈ T.scope} {hy : x ∈ Q.scope} {σ : Congruence (A x)}
    (hrow : T.IsRowCongruence A ⟨x, hx⟩ σ) :
    Q.IsRowCongruence A ⟨x, hy⟩ σ := by
  subst Q
  exact hrow

private theorem linear_of_permutation (hp : K.constraints.Perm I.constraints)
    (hn : I.constraints.Nodup) (hb : bridgeConnected K A) (hl : linearType K A)
    (hs : K.SubdirectSolutionsSpec) :
    bridgeConnected I A ∧ linearType I A ∧ I.SubdirectSolutionsSpec := by
  have lifts (k : K.Index) : ∃ i : I.Index, I.table i = K.table k :=
    List.mem_iff_get.mp (hp.mem_iff.mp (TableInstance.table_mem_constraints K k))
  choose f hf using lifts
  have onto (i : I.Index) : ∃ k : K.Index, f k = i := by
    obtain ⟨k, hki⟩ := List.mem_iff_get.mp (hp.mem_iff.mpr (TableInstance.table_mem_constraints I i))
    exact ⟨k, hn.injective_get ((hf k).trans hki)⟩
  let : Nonempty I.Index := ⟨f hb.2.nonempty.some⟩
  refine ⟨⟨?_, ⟨?_⟩⟩, ?_, ?_⟩
  · intro i
    obtain ⟨k, rfl⟩ := onto i
    rw [hf]
    exact hb.1 k
  · intro i j
    obtain ⟨k, rfl⟩ := onto i
    obtain ⟨l, rfl⟩ := onto j
    apply TableInstance.map_reachable f _ (hb.2.preconnected k l)
    intro k l hadj
    by_cases e : f k = f l
    · rw [e]
    · apply SimpleGraph.Adj.reachable
      obtain ⟨_, x, hx, hy, hr⟩ := hadj
      have hfx : x ∈ (I.table (f k)).scope := by rwa [hf]
      have hfy : x ∈ (I.table (f l)).scope := by rwa [hf]
      refine ⟨e, x, hfx, hfy, ?_⟩
      change ∃ σ τ : Congruence (A x),
        (I.table (f k)).IsRowCongruence A ⟨x, hfx⟩ σ ∧
        (I.table (f l)).IsRowCongruence A ⟨x, hfy⟩ τ ∧ _
      obtain ⟨σ, τ, hσ, hτ, R, hR, href⟩ := hr
      exact ⟨σ, τ, rowCongruence_of_eq (hf k).symm hσ, rowCongruence_of_eq (hf l).symm hτ, R, hR, href⟩
  · intro i
    obtain ⟨k, rfl⟩ := onto i
    rw [hf]
    exact hl k
  · intro x a
    obtain ⟨s, hsol, he⟩ := hs x a
    exact ⟨s, fun i => by
      obtain ⟨k, rfl⟩ := onto i
      rw [hf]
      exact hsol k, he⟩

private theorem base_walk (h : bridgeConnected K A) {k l : K.Index}
    {x y : V} (hx : x ∈ (K.table k).scope) (hy : y ∈ (K.table l).scope) :
    Nonempty (K.Walk x y) := by
  obtain ⟨p⟩ := h.2.preconnected k l
  induction p generalizing x with
  | nil => exact ⟨.cons ⟨_, hx, hy⟩ .nil⟩
  | cons hadj p ih =>
    obtain ⟨_, z, hz, hz', _⟩ := hadj
    obtain ⟨q⟩ := ih hz' hy
    exact ⟨.cons ⟨_, hx, hz⟩ q⟩

private theorem subdirectTables_of_subdirectSolutions (hs : I.SubdirectSolutionsSpec) :
    I.ArcConsistentSpec := by
  intro k
  apply (Table.subdirect_iff _).2
  intro i a
  obtain ⟨s, hsol, hval⟩ := hs i.val a
  exact ⟨fun j => s j.val, hsol k, hval⟩

private theorem scope_nonempty_of_properTable {k : K.Index}
    (hs : K.SolvableSpec) (hproper : (K.table k).rows ≠ Set.univ) :
    (K.table k).scope.Nonempty := by
  obtain ⟨s, hs⟩ := hs
  by_contra hn
  apply hproper
  apply Set.eq_univ_of_forall
  intro r
  have he : r = fun i : (K.table k).scope => s i.val := by
    funext i
    exact (hn ⟨i.val, i.property⟩).elim
  rw [he]
  exact hs k

end StructuralHelpers

section ParentWalks

variable {V : Type v} {D : V → Type u} {n : ℕ} [Finite V] [∀ x, Finite (D x)]
variable {A : ∀ x, Algebra (OperationIdentitiesSpec.signature n) (D x)}
variable {I K : TableInstance D} {U : ∀ x, Set (D x)} {z : V} {σ : Congruence (A z)}
variable {L : ∀ x, RootedTree D x}

local notation "X" => Attachment (id : V → V) L
local notation "parent" => attachmentParent (id : V → V) L
local notation "piece" => attach (id : V → V) L K

omit [Finite V] [∀ x, Finite (D x)] in
private theorem every_vertex_in_tree (x : X) :
    ∃ i : V, ∃ y : (L i).Vertex, treeEmbedding id L i y = x := by
  rcases x with i | ⟨i, y⟩
  · exact ⟨i, (L i).root, treeEmbedding_root id L i⟩
  · exact ⟨i, y.val, treeEmbedding_nonroot id L i _ y.property⟩

omit [Finite V] [∀ x, Finite (D x)] in
private theorem walk_cast {x x' y y' : V} (hx : x = x') (hy : y = y')
    (p : I.Walk x' y') :
    ∃ q : I.Walk x y, ∀ a b, q.relSpec a b →
      p.relSpec (cast (congrArg D hx) a) (cast (congrArg D hy) b) := by
  subst x'
  subst y'
  exact ⟨p, fun _ _ h => h⟩

omit [Finite V] [∀ x, Finite (D x)] in
private theorem cast_eq_iff_eq_cast {x y : V} (h : x = y) {a : D x} {b : D y} :
    cast (congrArg D h) a = b ↔ a = cast (congrArg D h.symm) b := by
  subst y
  rfl

omit [∀ x, Finite (D x)] in
private theorem attached_walk (hL : witnesses I U σ L) (hK : K.SubdirectSolutionsSpec)
    (hne : ∀ x, Nonempty (D x)) (i : V) (x y : (L i).Vertex) :
    let e := treeEmbedding (id : V → V) L i
    ∃ p : I.Walk (parent (e x)) (parent (e y)),
      ∀ a b, p.relSpec a b → (piece).solutionBinarySpec (e x) (e y) a b := by
  dsimp only
  let e := treeEmbedding (id : V → V) L i
  let hx := treeEmbedding_parent id L i x
  let hy := treeEmbedding_parent id L i y
  obtain ⟨p, hp⟩ := tree_walk_extends (hL i).1.2
    (subdirectTables_of_subdirectSolutions (hL i).2.1) x y
  obtain ⟨q, hq⟩ := exists_parent_walk hne (treeCover_isExpandedCover (hL i).1) p
  obtain ⟨q', hq'⟩ := walk_cast hx hy q
  refine ⟨q', fun a b hab => ?_⟩
  obtain ⟨g, hg, hga, hgb⟩ := hp _ _ (hq _ _ (hq' _ _ hab))
  obtain ⟨s, hs, he⟩ := attach_extend_tree (K := K) hL hK i g hg
  refine ⟨s, hs, ?_, ?_⟩
  · apply (Equiv.cast (congrArg D hx)).injective
    exact (treeAssignment_at id L s i x rfl).symm.trans ((congrFun he x).trans hga)
  · apply (Equiv.cast (congrArg D hy)).injective
    exact (treeAssignment_at id L s i y rfl).symm.trans ((congrFun he y).trans hgb)

end ParentWalks

section Parts

open Strong.StepsSpec (DividingType dividingStep dividingType)

variable {V : Type v} {D : V → Type u} {n : ℕ} [Finite V]
variable [∀ x, Finite (D x)] [∀ x, Nonempty (D x)]
variable {A : ∀ x, Algebra (OperationIdentitiesSpec.signature n) (D x)}
variable {I K : TableInstance D} {U : ∀ x, Set (D x)} {z : V} {σ : Congruence (A z)}
variable {L : ∀ x, RootedTree D x} {t : DividingType}

local notation "X" => Attachment (id : V → V) L
local notation "parent" => attachmentParent (id : V → V) L
local notation "piece" => attach (id : V → V) L K

omit [∀ x, Finite (D x)] [∀ x, Nonempty (D x)] in
private theorem part_cap_iff (hL : witnesses I U σ L) (b : Block U σ) :
    Meets (piece).solutionsSpec (fun x => blockCap U σ b (parent x)) ↔
      (K.capSpec (blockClosure I U σ b)).SolvableSpec := by
  have h := attach_projects id L K hL b
  constructor
  · rintro ⟨a, has, hac⟩
    have hm : (fun i => a (Sum.inl i)) ∈
        cappedSolutions K (blockClosure I U σ b) :=
      h ▸ Set.mem_image_of_mem _ (show a ∈ cappedSolutions (piece) _ from ⟨has, hac⟩)
    exact (K.cap_solvable_iff _).2 ⟨_, hm.1, hm.2⟩
  · intro hs
    obtain ⟨s, hsol, hcap⟩ := (K.cap_solvable_iff _).1 hs
    have hm : s ∈ cappedSolutions K (fun x => blockClosure I U σ b (id x)) :=
      ⟨hsol, hcap⟩
    rw [← h] at hm
    obtain ⟨a, ha, _⟩ := hm
    exact ⟨a, ha.1, ha.2⟩

private theorem descendant_solution {Y : Type*} {E : Y → Type*} {J M : TableInstance E}
    (h : J.Descendant M) {a : ∀ x, E x} (ha : a ∈ J.solutionsSpec) :
    a ∈ M.solutionsSpec := by
  apply (M.mem_solutions_iff a).2
  intro T hT
  obtain ⟨Q, hQ, hQT⟩ := h T hT
  exact Table.holds_of_weakens hQT ((J.mem_solutions_iff a).1 ha Q hQ)

private theorem subdirect_of_descendant {Y : Type w} {E : Y → Type u}
    {J M : TableInstance E} (h : J.Descendant M) (hs : J.SubdirectSolutionsSpec) :
    M.SubdirectSolutionsSpec := by
  intro x a
  obtain ⟨s, hsol, he⟩ := hs x a
  exact ⟨s, descendant_solution h hsol, he⟩

private theorem base_piece_bridge (hL : witnesses I U σ L)
    (hcmp : (piece).CompatibleSpec (fun x => A (parent x)))
    (hsub : (piece).SubdirectSolutionsSpec)
    (hBridge : K.BridgeConnected A)
    (b : Block U σ) {C : Set (D z)} (hU : CrucialInstanceSpec.strongCaps A () U)
    (hs : dividingStep () t σ C (U z)) (ht : t = .PC ∨ t = .L)
    {s : Finset X} [DecidableEq X] {x : X} (hx : x ∈ s) (hz : parent x = z)
    (hf : ¬ Meets (piece).solutionsSpec
      (selectedCaps (fun x => U (parent x)) (fun x => blockCap U σ b (parent x)) s))
    (hmin : Meets (piece).solutionsSpec
      (selectedCaps (fun x => U (parent x)) (fun x => blockCap U σ b (parent x)) (s.erase x)))
    (k : K.Index)
    (hk : CrucialInstanceSpec.crucialTable K A (blockClosure I U σ b) k)
    (i : (K.table k).scope) :
    ∃ ω : Congruence (A i.val), (K.table k).IsRowCongruence A i ω ∧
      dividingType t ω ∧ ∃ R, Bridges.Spec.IsBridge σ ω R ∧
        ∀ a d, (∃ v ∈ (piece).solutionsSpec,
          cast (congrArg D hz) (v x) = a ∧ v (Sum.inl i.val) = d) →
            (a, d) ∈ Bridges.Spec.diagonal R := by
  let l := baseIndex (L := L) k
  let Q := (piece).table l
  have hQ : Q = baseTable id L (K.table k) := baseIndex_table k
  have hcopy : (K.table k).ExactCopy parent Q := hQ.symm ▸ baseTable_exact (K.table k)
  obtain ⟨hp, hbij, hrows⟩ := hcopy
  have hqRect (j : Q.scope) : Q.RectangularAtSpec j :=
    exactCopy_rowRectangular hp hbij hrows j
      (Table.Rectangular.rectangularAt (hBridge.1 k).1 _)
  have hqIrr (j : Q.scope) :
      ∃ ω : Congruence (A (parent j.val)),
        Q.IsRowCongruence (fun x => A (parent x)) j ω ∧ Bridges.Spec.IsIrreducible ω := by
    obtain ⟨ω, hω, hirr⟩ := (hBridge.1 k).2 ⟨parent j.val, hp j⟩
    exact ⟨ω, fun a d => (hω a d).trans (exactCopy_sameColumn hp hbij hrows j a d).symm, hirr⟩
  have hqNoDummy (j : Q.scope) : ¬ Q.DummySpec j := by
    obtain ⟨θ, hθ, hθIrr⟩ := hqIrr j
    exact TableInstance.noDummy_of_properRow hθ hθIrr.1 (subdirectTables_of_subdirectSolutions hsub l)
  have hi : Sum.inl i.val ∈ Q.scope := by
    rw [hQ]
    exact Finset.mem_map.mpr ⟨i.val, i.property, rfl⟩
  let j : Q.scope := ⟨Sum.inl i.val, hi⟩
  obtain ⟨ω, hω, htyp, R, hR, hdiag⟩ := bridge_at_pin b hU hs ht hcmp hsub hx hz hf hmin
    l (block_base_restore hL b k hk.2.1) hqNoDummy hqRect hqIrr j
  exact ⟨ω, fun a d => (hω a d).trans (exactCopy_sameColumn hp hbij hrows j a d),
    htyp, R, hR, hdiag⟩

end Parts

section Splicing

variable {V : Type v} {D : V → Type u} {n : ℕ} [Finite V] [∀ x, Finite (D x)]
variable {A : ∀ x, Algebra (OperationIdentitiesSpec.signature n) (D x)}
variable {I K : TableInstance D} {U : ∀ x, Set (D x)} {z : V} {σ : Congruence (A z)}
variable {L : ∀ x, RootedTree D x}

local notation "X" => Attachment (id : V → V) L
local notation "parent" => attachmentParent (id : V → V) L
local notation "piece" => attach (id : V → V) L K

private abbrev treeRegion (i : V) : Set X :=
  Set.range (treeEmbedding (id : V → V) L i)

private noncomputable def splice (a : ∀ x : X, D (parent x)) (i : V)
    (g : ∀ x : (L i).Vertex, D ((L i).parent x)) : ∀ x : X, D (parent x) := by
  classical
  exact glue
    (Function.update (fun j => a (Sum.inl j)) i
      (cast (congrArg D (L i).parent_root) (g (L i).root)))
    (fun j => if h : j = i then h.symm ▸ g else treeAssignment id L a j)

omit [Finite V] [∀ x, Finite (D x)] in
private theorem splice_inl_ne (a : ∀ x : X, D (parent x)) {i j : V}
    (g : ∀ x : (L i).Vertex, D ((L i).parent x)) (h : j ≠ i) :
    splice a i g (Sum.inl j) = a (Sum.inl j) := by
  classical
  exact @Function.update_of_ne V D _ j i h
    (cast (congrArg D (L i).parent_root) (g (L i).root)) (fun j => a (Sum.inl j))

omit [Finite V] [∀ x, Finite (D x)] in
private theorem splice_inl_eq (a : ∀ x : X, D (parent x)) (i : V)
    (g : ∀ x : (L i).Vertex, D ((L i).parent x)) :
    splice a i g (Sum.inl i) = cast (congrArg D (L i).parent_root) (g (L i).root) := by
  classical
  exact @Function.update_self V D _ i
    (cast (congrArg D (L i).parent_root) (g (L i).root)) (fun j => a (Sum.inl j))

omit [Finite V] [∀ x, Finite (D x)] in
private theorem splice_tree (a : ∀ x : X, D (parent x)) (i : V)
    (g : ∀ x : (L i).Vertex, D ((L i).parent x)) :
    treeAssignment id L (splice a i g) i = g := by
  have hroot (s : ∀ x : X, D (parent x)) :
      treeAssignment id L s i (L i).root =
        cast (congrArg D (L i).parent_root.symm) (s (Sum.inl i)) :=
    treeAssignment_root id L s i
  funext y
  by_cases hy : y = (L i).root
  · subst y
    rw [hroot, splice_inl_eq, cast_cast]
    rfl
  · exact (treeAssignment_nonroot id L _ i _ hy).trans (by simp [splice, glue])

omit [Finite V] [∀ x, Finite (D x)] in
private theorem splice_tree_ne (a : ∀ x : X, D (parent x)) {i j : V}
    (g : ∀ x : (L i).Vertex, D ((L i).parent x)) (h : j ≠ i) :
    treeAssignment id L (splice a i g) j = treeAssignment id L a j := by
  have hroot (s : ∀ x : X, D (parent x)) :
      treeAssignment id L s j (L j).root =
        cast (congrArg D (L j).parent_root.symm) (s (Sum.inl j)) :=
    treeAssignment_root id L s j
  funext y
  by_cases hy : y = (L j).root
  · subst y
    rw [hroot, hroot, splice_inl_ne _ _ h]
  · exact (treeAssignment_nonroot id L _ j _ hy).trans (by
      simp [splice, glue, h, treeAssignment_nonroot id L a j _ hy]
      rfl)

private theorem splice_eq_outside (a : ∀ x : X, D (parent x)) (i : V)
    (g : ∀ x : (L i).Vertex, D ((L i).parent x)) {x : X} (hx : x ∉ treeRegion (L := L) i) :
    splice a i g x = a x := by
  rcases every_vertex_in_tree x with ⟨j, y, rfl⟩
  have hne : j ≠ i := fun he => hx ⟨he ▸ y, by subst j; rfl⟩
  apply (Equiv.cast (congrArg D (treeEmbedding_parent id L j y))).injective
  exact (treeAssignment_at id L _ j y rfl).symm.trans
    ((congrFun (splice_tree_ne a g hne) y).trans (treeAssignment_at id L a j y rfl))

omit [Finite V] [∀ x, Finite (D x)] in
private theorem splice_caps_at_tree (a : ∀ x : X, D (parent x)) (i : V)
    (g : ∀ x : (L i).Vertex, D ((L i).parent x)) (H : ∀ x, Set (D x))
    (hg : ∀ y, g y ∈ H ((L i).parent y)) {x : X} (hx : x ∈ treeRegion (L := L) i) :
    splice a i g x ∈ H (parent x) := by
  obtain ⟨y, rfl⟩ := hx
  apply (cast_mem_iff H (treeEmbedding_parent id L i y) _).mp
  rw [← treeAssignment_at id L (splice a i g) i y rfl, splice_tree]
  exact hg y

private theorem holds_of_agree {Y : Type*} {E : Y → Type u} (Q : Table E) {a b : ∀ x, E x}
    (h : ∀ x : Q.scope, a x.val = b x.val) (ha : Q.holdsSpec a) :
    Q.holdsSpec b := by
  exact Eq.mp (congrArg (· ∈ Q.rows) (funext h)) ha

private theorem splice_preserves_piece (a : ∀ x : X, D (parent x))
    (ha : a ∈ (piece).solutionsSpec) {i : V}
    (g : ∀ x : (L i).Vertex, D ((L i).parent x)) (hg : g ∈ (L i).tables.solutionsSpec)
    (hi : ¬ K.UsedSpec i) :
    splice a i g ∈ (piece).solutionsSpec := by
  classical
  have ha' := (attachment_holds id L K a).1 ha
  refine (attachment_holds id L K _).2 ⟨?_, fun j => ?_⟩
  · intro k
    apply holds_of_agree _ _ (ha'.1 k)
    intro x
    exact (splice_inl_ne a g (fun h => hi ⟨k, h ▸ x.property⟩)).symm
  · by_cases h : j = i
    · subst j
      rw [splice_tree]
      exact hg
    · rw [splice_tree_ne _ _ h]
      exact ha'.2 j

omit [Finite V] [∀ x, Finite (D x)] in
private theorem live_tree_has_solution (hL : witnesses I U σ L)
    (b : LiveBlock I U σ) (i : V) :
    ∃ g ∈ (L i).tables.solutionsSpec, ∀ j, g j ∈ blockCap U σ b.val ((L i).parent j) := by
  obtain ⟨a, ha⟩ := b.property ((L i).parent (L i).root)
  rw [← (hL i).2.2.2 b.val] at ha
  obtain ⟨g, hg, hc, _⟩ := rootValues_iff.mp ha
  exact ⟨g, hg, hc⟩

private theorem last_pin_has_used_root [DecidableEq X]
    (hL : witnesses I U σ L) (b : LiveBlock I U σ)
    {s : Finset X} {x : X}
    (hf : ¬ Meets (piece).solutionsSpec
      (selectedCaps (fun x => U (parent x)) (fun x => blockCap U σ b.val (parent x)) s))
    (hbefore : Meets (piece).solutionsSpec
      (selectedCaps (fun x => U (parent x)) (fun x => blockCap U σ b.val (parent x)) (s.erase x)))
    (i : V) (htree : x ∈ treeRegion (L := L) i) : K.UsedSpec i := by
  by_contra hi
  obtain ⟨a, ha, hcap⟩ := hbefore
  obtain ⟨g, hg, hgc⟩ := live_tree_has_solution hL b i
  refine hf ⟨splice a i g, splice_preserves_piece a ha g hg hi, fun y => ?_⟩
  by_cases hy : y ∈ treeRegion (L := L) i
  · have hm := splice_caps_at_tree a i g (blockCap U σ b.val) hgc hy
    by_cases hs : y ∈ s
    · simpa [selectedCaps, hs] using hm
    · simpa [selectedCaps, hs] using blockCap_le b.val (parent y) hm
  · have hne : y ≠ x := fun he => hy (he.symm ▸ htree)
    have he : y ∈ s.erase x ↔ y ∈ s := Finset.mem_erase.trans (and_iff_right hne)
    rw [splice_eq_outside a i g hy]
    simpa only [selectedCaps, he] using hcap y

end Splicing

section BaseTransport

open Strong.StepsSpec (DividingType dividingStep dividingType linear)
open WalksSpec (domainAlgebras specialWNUFamily)

variable {V : Type v} {D : V → Type u} {n : ℕ} [Finite V]
variable [∀ x, Finite (D x)] [∀ x, Nonempty (D x)]
variable {f : DomainOperations D n} {I K : TableInstance D}
variable {U : ∀ x, Set (D x)} {z : V} {σ : Congruence (domainAlgebras f z)}
variable {L : ∀ x, RootedTree D x} {t : DividingType} {C : Set (D z)}

local notation "A" => domainAlgebras f
local notation "X" => Attachment (id : V → V) L
local notation "parent" => attachmentParent (id : V → V) L
local notation "piece" => attach (id : V → V) L K

private theorem solution_in_walk {Y : Type*} {E : Y → Type*} {J : TableInstance E}
    {x y : Y} (p : J.Walk x y) {a : ∀ x, E x} (ha : a ∈ J.solutionsSpec) :
    p.relSpec (a x) (a y) := by
  induction p with
  | nil => rfl
  | @cons x b y e p ih =>
    exact ⟨a b, ⟨fun i => a i.val, ha e.index, rfl, rfl⟩, ih⟩

omit [Finite V] [∀ x, Finite (D x)] [∀ x, Nonempty (D x)] in
private theorem cycleConsistent_of_subdirect (hK : K.SubdirectSolutionsSpec) :
    K.CycleConsistentSpec := by
  refine ⟨subdirectTables_of_subdirectSolutions hK, fun y p a => ?_⟩
  obtain ⟨s, hs, he⟩ := hK y a
  rw [← he]
  exact solution_in_walk p hs

omit [Finite V] [∀ x, Finite (D x)] [∀ x, Nonempty (D x)] in
private theorem rowCongruence_unique {S : UniversalAlgebra.Signature} {B : ∀ x, Algebra S (D x)}
    {T : Table D} {i : T.scope} {σ θ : Congruence (B i.val)}
    (hσ : T.IsRowCongruence B i σ) (hθ : T.IsRowCongruence B i θ) : σ = θ := by
  ext a b
  exact (hσ a b).trans (hθ a b).symm

private theorem base_pin_type_linear (hL : witnesses I U σ L)
    (hcmp : (piece).CompatibleSpec (fun x => A (parent x)))
    (hKK : K.CompatibleSpec A) (hKsub : K.SubdirectSolutionsSpec)
    (hBridge : K.BridgeConnected A) (hLinear : K.LinearType A)
    (b : LiveBlock I U σ) (hcr : K.Crucial A (blockClosure I U σ b.val))
    (hU : CrucialInstanceSpec.strongCaps A () U)
    (hstep : dividingStep () t σ C (U z)) (ht : t = .PC ∨ t = .L)
    (hUyes : Meets (piece).solutionsSpec (fun x => U (parent x))) :
    t = .L := by
  classical
  have hf := fun h => hcr.2 hcr.1.some |>.1 ((part_cap_iff hL b.val).1 h)
  obtain ⟨s, hne, hfail, hmin⟩ := exists_minimal_pin_set _ _ hUyes hf
  obtain ⟨x, hx⟩ := hne
  have hz := cap_at_pin b.val hx hfail (fun x hx => hmin x hx)
  let k := hcr.1.some
  have hcritical := TableInstance.CrucialTable.critical K A _ k (hKK k) (hcr.2 k)
  obtain ⟨a, ha, _⟩ := hKsub z (Classical.choice (inferInstance : Nonempty (D z)))
  have hsol : K.SolvableSpec := ⟨a, ha⟩
  obtain ⟨j, hj⟩ := scope_nonempty_of_properTable hsol hcritical.2.1
  obtain ⟨ω, hω, htyp, _⟩ := base_piece_bridge hL hcmp (attach_subdirect hL hKsub) hBridge
    b.val hU hstep ht hx hz hfail (hmin x hx) k (hcr.2 k) ⟨j, hj⟩
  obtain ⟨θ, hθ, hlin⟩ := (hLinear k ⟨j, hj⟩).2
  have he := rowCongruence_unique hω hθ
  rcases ht with rfl | rfl
  · exact (htyp.2 (he.symm ▸ hlin).2).elim
  · rfl

private theorem base_row_transport (hL : witnesses I U σ L) (hWNU : specialWNUFamily f)
    (hcmp : (piece).CompatibleSpec (fun x => A (parent x)))
    (hKsub : K.SubdirectSolutionsSpec) (hBridge : K.BridgeConnected A)
    (hKK : K.CompatibleSpec A) (hLinear : K.LinearType A) (hcov : I.Descendant K) (b : LiveBlock I U σ)
    (hcr : K.Crucial A (blockClosure I U σ b.val)) (hU : CrucialInstanceSpec.strongCaps A () U)
    (hstep : dividingStep () .L σ C (U z))
    (hUyes : Meets (piece).solutionsSpec (fun x => U (parent x)))
    (k : K.Index) (j : (K.table k).scope) :
    ∃ θ : Congruence (A j.val), (K.table k).IsRowCongruence A j θ ∧ linear θ ∧
      ∃ (R : Set ((D z × D z) × (D j.val × D j.val))) (p : I.Walk z j.val),
        Bridges.Spec.IsBridge σ θ R ∧
        ∀ a d, p.relSpec a d → (a, d) ∈ Bridges.Spec.diagonal R := by
  classical
  have hf := fun h => (hcr.2 k).1 ((part_cap_iff hL b.val).1 h)
  obtain ⟨s, hne, hfail, hmin⟩ := exists_minimal_pin_set _ _ hUyes hf
  obtain ⟨x, hx⟩ := hne
  have hz := cap_at_pin b.val hx hfail (fun x hx => hmin x hx)
  obtain ⟨i, y, he⟩ := every_vertex_in_tree x
  have hi := last_pin_has_used_root hL b hfail (hmin x hx) i ⟨y, he⟩
  obtain ⟨l, hl⟩ := hi
  obtain ⟨ω, hω, _, R, hR, hdiag⟩ := base_piece_bridge hL hcmp
    (attach_subdirect hL hKsub) hBridge b.val hU hstep (.inr rfl) hx hz hfail (hmin x hx)
    l (hcr.2 l) ⟨i, hl⟩
  obtain ⟨p⟩ := base_walk hBridge hl j.property
  have hcritical (l : K.Index) := TableInstance.CrucialTable.critical K A _ l
    (hKK l) (hcr.2 l)
  obtain ⟨ω', θ, T, hω', hθ, hT, hpT⟩ :=
    TableInstance.exists_bridge_containing_walk f K hWNU (cycleConsistent_of_subdirect hKsub)
      hBridge hcritical l k i j.val hl j.property p
  have hEq := rowCongruence_unique hω' hω
  subst ω'
  obtain ⟨p', hp'⟩ := exists_parent_walk (fun _ => inferInstance) hcov.isExpandedCover p
  obtain ⟨q, hq⟩ := attached_walk hL hKsub (fun _ => inferInstance) i y (L i).root
  have hq' : ∃ q : I.Walk z i, ∀ a d, q.relSpec a d →
      ∃ v ∈ (piece).solutionsSpec, cast (congrArg D hz) (v x) = a ∧ v (Sum.inl i) = d := by
    subst x
    have hroot := treeEmbedding_root (id : V → V) L i
    obtain ⟨q', hq'⟩ := walk_cast hz.symm
      (congrArg (attachmentParent (id : V → V) L) hroot.symm) q
    refine ⟨q', fun a d hd => ?_⟩
    obtain ⟨v, hv, ha, hb⟩ := hq _ _ (hq' _ _ hd)
    refine ⟨v, hv, (cast_eq_iff_eq_cast hz).2 ha, ?_⟩
    exact (Equiv.cast _).injective ((cast_value v hroot.symm).trans hb)
  obtain ⟨q', hq'⟩ := hq'
  obtain ⟨ξ, hξ, hξIrr⟩ := (hBridge.1 l).2 ⟨i, hl⟩
  have hωIrr := rowCongruence_unique hξ hω ▸ hξIrr
  obtain ⟨E, hE⟩ := hωIrr.2
  obtain ⟨θ', hθ', hθ'lin⟩ := (hLinear k j).2
  have hθlin := rowCongruence_unique hθ' hθ ▸ hθ'lin
  refine ⟨θ, hθ, hθlin, SetRel.comp R T, q'.appendSpec p', Bridges.IsBridge.comp hR hT hE, ?_⟩
  intro a d hpq
  obtain ⟨c, hc, hd⟩ := (TableInstance.Walk.rel_append q' p' a d).1 hpq
  exact ⟨(c, c), hdiag a c (hq' a c hc), hpT c d (hp' c d hd)⟩

end BaseTransport

section TreeTransport

open Strong.StepsSpec (dividingStep linear)

variable {V : Type v} {D : V → Type u} {n : ℕ} [Finite V]
variable [∀ x, Finite (D x)] [∀ x, Nonempty (D x)]
variable {A : ∀ x, Algebra (OperationIdentitiesSpec.signature n) (D x)}
variable {I K : TableInstance D} {U : ∀ x, Set (D x)} {z : V} {σ : Congruence (A z)}
variable {L : ∀ x, RootedTree D x} {C : Set (D z)}

local notation "X" => Attachment (id : V → V) L
local notation "parent" => attachmentParent (id : V → V) L
local notation "piece" => attach (id : V → V) L K
local notation "Tcopy" => baseTable (id : V → V) L

private noncomputable abbrev treeTable (i : V) (k : (L i).tables.Index) :
    Table (fun x : X => D (parent x)) :=
  copyTable (treeEmbedding id L i) (treeEmbedding_parent id L i) ((L i).tables.table k)

omit [Finite V] [∀ x, Finite (D x)] [∀ x, Nonempty (D x)] in
private theorem treeTable_scope (i : V) (k : (L i).tables.Index)
    (x : (treeTable (L := L) i k).scope) : x.val ∈ treeRegion (L := L) i := by
  obtain ⟨y, _, he⟩ := Finset.mem_map.mp x.property
  exact ⟨y, he⟩

omit [∀ x, Finite (D x)] [∀ x, Nonempty (D x)] in
private theorem piece_member_cases {T : Table (fun x : X => D (parent x))}
    (hT : T ∈ (piece).constraints) :
    (∃ Q ∈ K.constraints, Tcopy Q = T) ∨
      ∃ i : V, ∃ k : (L i).tables.Index, treeTable i k = T := by
  rcases List.mem_append.mp hT with hT | hT
  · exact Or.inl (List.mem_map.mp hT)
  · obtain ⟨⟨i, k⟩, he⟩ := (tablesOf_mem _ _).1 hT
    exact Or.inr ⟨i, k, he⟩

omit [∀ x, Nonempty (D x)] in
/-- Replacing one attached tree by a solution at the same root value restores
a descendant if the designated failed table descends from that tree. -/
private theorem splice_restores_descendant {J : TableInstance (fun x : X => D (parent x))}
    (hdesc : (piece).Descendant J) (l : J.Index) (i : V) (k : (L i).tables.Index)
    (hl : (treeTable i k).weakens (J.table l))
    (a : ∀ x : X, D (parent x)) (ha : ∀ j : J.Index, j ≠ l → (J.table j).holdsSpec a)
    (g : ∀ y : (L i).Vertex, D ((L i).parent y)) (hg : g ∈ (L i).tables.solutionsSpec)
    (hgroot : g (L i).root = cast (congrArg D (L i).parent_root.symm) (a (Sum.inl i))) :
    splice a i g ∈ J.solutionsSpec := by
  classical
  have ht : ∀ k : (L i).tables.Index, (treeTable i k).holdsSpec (splice a i g) := by
    intro k
    change (L i).tables.table k |>.holdsSpec (treeAssignment id L (splice a i g) i)
    rw [splice_tree]
    exact hg k
  have hb : ∀ j : V, splice a i g (Sum.inl j) = a (Sum.inl j) := by
    intro j
    by_cases hj : j = i
    · subst j
      rw [splice_inl_eq, hgroot]
      exact (cast_eq_iff_eq_cast (L i).parent_root).2 rfl
    · exact splice_inl_ne a g hj
  intro j
  by_cases hj : j = l
  · subst j
    exact Table.holds_of_weakens hl (ht k)
  · obtain ⟨T, hT, hTj⟩ := hdesc _ (TableInstance.table_mem_constraints J j)
    rcases piece_member_cases hT with ⟨Q, hQ, rfl⟩ | ⟨y, k', rfl⟩
    · apply holds_of_agree _ _ (ha j hj)
      intro x
      obtain ⟨u, _, he⟩ := Finset.mem_map.mp (hTj.1 x.property)
      rw [← he]
      exact (hb u).symm
    · by_cases he : y = i
      · subst y
        exact Table.holds_of_weakens hTj (ht k')
      · apply holds_of_agree _ _ (ha j hj)
        intro x
        obtain ⟨u, _, he'⟩ := Finset.mem_map.mp (hTj.1 x.property)
        rw [← he']
        apply (Equiv.cast (congrArg D (treeEmbedding_parent id L y u))).injective
        exact (treeAssignment_at id L a y u rfl).symm.trans
          ((congrFun (splice_tree_ne a g he) u).symm.trans (treeAssignment_at id L _ y u rfl))

omit [∀ x, Nonempty (D x)] in
private theorem tree_pin_exists {J : TableInstance (fun x : X => D (parent x))}
    (hL : witnesses I U σ L) (hdesc : (piece).Descendant J)
    (b : Block U σ) (l : J.Index) (i : V) (k : (L i).tables.Index)
    (hl : (treeTable i k).weakens (J.table l))
    (hrestore : ((J.replaceByWeakeningsSpec (fun x => A (parent x)) l).capSpec
      (fun x => blockCap U σ b (parent x))).SolvableSpec)
    {s : Finset X}
    (hf : ¬ Meets J.solutionsSpec
      (selectedCaps (fun x => U (parent x)) (fun x => blockCap U σ b (parent x)) s)) :
    ∃ x ∈ s, x ∈ treeRegion (L := L) i := by
  classical
  by_contra hn
  obtain ⟨a, ha, hac⟩ := ((J.replaceByWeakeningsSpec _ l).cap_solvable_iff _).1 hrestore
  have ha' := ((J.replaceByWeakenings_solutions_iff (fun x => A (parent x)) l a).1 ha).1
  obtain ⟨g, hg, hgroot⟩ := tree_subdirect_with_caps hL (a (Sum.inl i))
    (blockCap_le b i (hac (Sum.inl i)))
  refine hf ⟨splice a i g, splice_restores_descendant hdesc l i k hl a ha' g hg.1 hgroot, ?_⟩
  intro x
  by_cases hx : x ∈ treeRegion (L := L) i
  · have hxs : x ∉ s := fun hs => hn ⟨x, hs, hx⟩
    simpa [selectedCaps, hxs] using splice_caps_at_tree a i g U hg.2 hx
  · rw [splice_eq_outside a i g hx]
    by_cases hxs : x ∈ s
    · simpa [selectedCaps, hxs] using hac x
    · simpa [selectedCaps, hxs] using blockCap_le b (parent x) (hac x)

private theorem attached_walk_in_region (hL : witnesses I U σ L) (hK : K.SubdirectSolutionsSpec)
    (i : V) {x y : X}
    (hx : x ∈ treeRegion (L := L) i) (hy : y ∈ treeRegion (L := L) i) :
    ∃ p : I.Walk (parent x) (parent y),
      ∀ a b, p.relSpec a b → (piece).solutionBinarySpec x y a b := by
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := hy
  exact attached_walk hL hK (fun _ => inferInstance) i x y

private theorem tree_row_transport
    (hL : witnesses I U σ L) (hIcmp : I.CompatibleSpec A)
    (hKcmp : K.CompatibleSpec A) (hKsub : K.SubdirectSolutionsSpec)
    (hdesc : I.Descendant K)
    (b : Block U σ) (hU : CrucialInstanceSpec.strongCaps A () U)
    (hstep : dividingStep () .L σ C (U z))
    (hUyes : Meets (piece).solutionsSpec (fun x => U (parent x)))
    (hf : ¬ Meets (piece).solutionsSpec (fun x => blockCap U σ b (parent x)))
    (k : I.Index)
    (hbase : ∃ a ∈ (I.replaceByWeakeningsSpec A k).solutionsSpec,
      (∀ x, a x ∈ blockCap U σ b x) ∧ (∀ x, a x ∈ U x) ∧ a ∈ K.solutionsSpec)
    (hcr : I.Crucial A U)
    (hrect : (I.table k).Rectangular)
    (hirr : ∀ j : (I.table k).scope, ∃ ω : Congruence (A j.val),
      (I.table k).IsRowCongruence A j ω ∧ Bridges.Spec.IsIrreducible ω)
    (j : (I.table k).scope) :
    ∃ θ : Congruence (A j.val), (I.table k).IsRowCongruence A j θ ∧ linear θ ∧
      ∃ (R : Set ((D z × D z) × (D j.val × D j.val))) (p : I.Walk z j.val),
        Bridges.Spec.IsBridge σ θ R ∧
        ∀ a d, p.relSpec a d → (a, d) ∈ Bridges.Spec.diagonal R := by
  classical
  have hattach := attachBlockTrees A I U z σ L id K hL hdesc.isExpandedCover
  have hcmp := hattach.2.1 hIcmp hKcmp
  let H := fun x : X => blockCap U σ b (parent x)
  have hne : ∀ x, (H x).Nonempty := by
    intro x
    by_cases he : parent x = z
    · have he' : blockCap U σ b (parent x) = he.symm ▸ blockSet U σ b.val := by
        simp [blockCap, he]
      change (blockCap U σ b (parent x)).Nonempty
      rw [he']
      exact Eq.recOn he.symm b.property
    · change (blockCap U σ b (parent x)).Nonempty
      rw [blockCap_other b he]
      obtain ⟨p⟩ := hU (parent x)
      rw [← p.last]
      exact (p.subalgebra _).2
  obtain ⟨J, _, _, hJcmp, hJdesc, hJcr⟩ := TableInstance.exists_crucial_descendant
    (piece) (fun x => A (parent x)) H hne hcmp
    (fun hf' => hf ((meets_iff_cap_solvable _).2 hf'))
  obtain ⟨a, ha, haB, haU, haK⟩ := hbase
  let P := {a : ∀ x, D x | ∀ x, a x ∈ blockCap U σ b x}
  have hcov := expandedCover_trans hattach.1 hJdesc.isExpandedCover
  obtain ⟨l, hcopy⟩ := I.exists_exactCopy_of_admissible_replacement A k P
    {a | ∀ x, a x ∈ H x} (fun _ h x => h (parent x)) (hcr.2 k).2.2 hJcmp hcov
    ⟨a, haB, ha⟩ (fun h => (hJcr.2 (hJcr.1.some)).1
      ((TableInstance.solvableWith_caps_iff H).1 h))
  have hnotQ : ¬ (I.table k).holdsSpec a :=
    fun h => (hcr.2 k).1 ((I.cap_solvable_iff U).2 ⟨a,
      fun l => by
        by_cases he : l = k
        · subst l
          exact h
        · exact ((I.replaceByWeakenings_solutions_iff A k a).1 ha).1 l he,
      haU⟩)
  obtain ⟨T, hT, hTQ⟩ := hJdesc _ (TableInstance.table_mem_constraints J l)
  have hparent : ∃ i : V, ∃ k' : (L i).tables.Index, (treeTable i k').weakens (J.table l) := by
    rcases piece_member_cases hT with ⟨Q, hQ, rfl⟩ | ⟨i, k', rfl⟩
    · exact (hnotQ ((exactCopy_holds hcopy a).1
        (Table.holds_of_weakens hTQ ((K.mem_solutions_iff a).1 haK Q hQ)))).elim
    · exact ⟨i, k', hTQ⟩
  obtain ⟨i, k', hk'⟩ := hparent
  have hsol : Meets J.solutionsSpec (fun x => U (parent x)) := by
    obtain ⟨v, hv, hvU⟩ := hUyes
    exact ⟨v, descendant_solution hJdesc hv, hvU⟩
  have hno : ¬ Meets J.solutionsSpec H :=
    fun h => (hJcr.2 l).1 ((meets_iff_cap_solvable _).1 h)
  obtain ⟨s, _, hfail, hmin⟩ := exists_minimal_pin_set _ _ hsol hno
  obtain ⟨x, hx, hxR⟩ := tree_pin_exists hL hJdesc b l i k' hk' (hJcr.2 l).2.1 hfail
  have hz := cap_at_pin b hx hfail (fun x hx => hmin x hx)
  obtain ⟨hp, hbij, hrows⟩ := hcopy
  obtain ⟨j', hj⟩ := hbij.surjective j
  subst j
  have hsub := subdirect_of_descendant hJdesc (attach_subdirect hL hKsub)
  have hqrect (j : (J.table l).scope) := exactCopy_rowRectangular hp hbij hrows j
    (Table.Rectangular.rectangularAt hrect ⟨parent j.val, hp j⟩)
  have hqirr (j : (J.table l).scope) : ∃ θ : Congruence (A (parent j.val)),
      (J.table l).IsRowCongruence (fun x => A (parent x)) j θ ∧ Bridges.Spec.IsIrreducible θ := by
    obtain ⟨θ, hθ, ht⟩ := hirr ⟨parent j.val, hp j⟩
    exact ⟨θ, fun a d => (hθ a d).trans (exactCopy_sameColumn hp hbij hrows j a d).symm, ht⟩
  obtain ⟨θ, hθ, hlin, R, hR, hdiag⟩ := bridge_at_pin b hU hstep (.inr rfl)
    hJcmp hsub hx hz hfail (hmin x hx) l (hJcr.2 l).2.1 (hJcr.2 l).2.2 hqrect hqirr j'
  have hjR := treeTable_scope i k' ⟨j'.val, hk'.1 j'.property⟩
  obtain ⟨p, hp'⟩ := attached_walk_in_region hL hKsub i hxR hjR
  obtain ⟨q, hq⟩ := walk_cast hz.symm rfl p
  refine ⟨θ, fun a d => (hθ a d).trans (exactCopy_sameColumn hp hbij hrows j' a d),
    hlin, R, q, hR, fun a d had => ?_⟩
  obtain ⟨v, hv, hva, hvd⟩ := hp' _ _ (hq _ _ had)
  exact hdiag a d ⟨v, descendant_solution hJdesc hv, (cast_eq_iff_eq_cast hz).2 hva, hvd⟩

end TreeTransport

end LinearBlockFamilyTransport

open LinearBlockFamilyTransport

/-- In the linear case each original row receives a bridge from a common pin.
A table present in a base member uses that member's witness block. Otherwise
the original table's weakening witness selects a block and a failing piece
in which to find a crucial tree copy. -/
theorem linearBlockFamilyTransport :
    LinearBlockFamilyTransportSpec.linearBlockFamilyTransport.{u, v} := by
  classical
  intro V D n _ _ _ f I U z σ t C A hWNU hcmp hcycle hscope _ _ hir hcr hU hArc ht hstep
    hrows _ _ L hL K₀ hperm F hF hlinear
  let p : Attachment (id : V → V) L → V := attachmentParent (id : V → V) L
  let X := Attachment (id : V → V) L
  let P (K : NormalizedInstance A) := attach (id : V → V) L K.toInstance
  by_cases heq : F = {K₀}
  · have hK₀ : K₀ ∈ F := heq.symm ▸ Set.mem_singleton K₀
    obtain ⟨hb, hl, hs⟩ := hlinear K₀ hK₀
    have hn : K₀.toInstance.constraints.Nodup := K₀.tables.nodup_toList
    exact Or.inl (linear_of_permutation hperm (hperm.nodup hn) hb hl hs)
  have hKcmp (K : NormalizedInstance A) : K.toInstance.CompatibleSpec A :=
    (TableInstance.compatible_iff_mem A).2
      (fun Q hQ => K.compatible Q (by simpa [NormalizedInstance.toInstance] using hQ))
  have hPcmp (K : NormalizedInstance A) (hK : K ∈ F) :
      (P K).CompatibleSpec (fun x : X => A (p x)) := by
    have hcover := TableInstance.Descendant.isExpandedCover (hF.weakenings K hK)
    exact (attachBlockTrees A I U z σ L id K.toInstance hL hcover).2.1 hcmp (hKcmp K)
  have hPyes (K : NormalizedInstance A) (hK : K ∈ F) :
      Meets (P K).solutionsSpec (fun x : X => U (p x)) :=
    attach_solvable_at_caps hL
      ((meets_iff_cap_solvable _).2 (hF.solvableAtOriginalCaps heq K hK))
  have hPinType : t = .L := by
    obtain ⟨K, hK⟩ := hF.nonempty
    obtain ⟨b, hb⟩ := hF.witnesses K hK
    obtain ⟨hBridge, hLin, hSub⟩ := hlinear K hK
    exact base_pin_type_linear hL (hPcmp K hK) (hKcmp K) hSub hBridge hLin
      b (hF.crucial K hK b hb) hU hstep ht (hPyes K hK)
  subst t
  have hfail (b : Block U σ) :
      ∃ K ∈ F, ¬ Meets (P K).solutionsSpec (fun x : X => blockCap U σ b (p x)) := by
    by_cases hb : ∀ x, (blockClosure I U σ b x).Nonempty
    · by_contra! hall
      exact hF.deficient ⟨⟨b, hb⟩, fun K hK => (part_cap_iff hL b).1 (hall K hK)⟩
    · obtain ⟨K, hK⟩ := hF.nonempty
      refine ⟨K, hK, fun hs => hb (fun x => ?_)⟩
      obtain ⟨a, _, ha⟩ := (K.toInstance.cap_solvable_iff _).1 ((part_cap_iff hL b).1 hs)
      exact ⟨a x, ha x⟩
  apply commonPinLinearAssembly I A () U hcmp hcr hir hcycle hscope hU hArc
    (fun k => (hrows k).1) z σ hstep.1 hstep.2.1
  intro k j
  by_cases hBase : ∃ K ∈ F, ∃ l : K.toInstance.Index, K.toInstance.table l = I.table k
  · obtain ⟨K, hK, l, hl⟩ := hBase
    obtain ⟨b, hb⟩ := hF.witnesses K hK
    obtain ⟨hBridge, hLin, hSub⟩ := hlinear K hK
    have hj : j.val ∈ (K.toInstance.table l).scope := by
      rw [hl]
      exact j.property
    obtain ⟨θ, hθ, hθLin, R, q, hR, hq⟩ := base_row_transport hL hWNU (hPcmp K hK)
      hSub hBridge (hKcmp K) hLin (hF.weakenings K hK) b (hF.crucial K hK b hb) hU hstep
      (hPyes K hK) l ⟨j.val, hj⟩
    refine ⟨θ, ?_, hθLin, R, q, hR, hq⟩
    exact rowCongruence_of_eq hl hθ
  · obtain ⟨a, ha, haU⟩ := ((I.replaceByWeakeningsSpec A k).cap_solvable_iff _).1 (hcr.2 k).2.1
    obtain ⟨b, hb, _⟩ := blocks_partition (σ := σ) (haU z)
    have haB (x : V) : a x ∈ blockCap U σ b x := by
      by_cases he : x = z
      · subst x
        rw [blockCap_at]
        exact hb
      · rw [blockCap_other b he]
        exact haU x
    obtain ⟨K, hK, hKfail⟩ := hfail b
    have hbase : a ∈ K.toInstance.solutionsSpec := by
      by_contra hn
      let P₀ : Set (∀ x, D x) := {a}
      have hmem := TableInstance.mem_of_replacement_solvable A P₀ k (hcr.2 k).2.2
        (hKcmp K) (hF.weakenings K hK) ⟨a, rfl, ha⟩
        (fun ⟨a', he, hsol⟩ => hn ((Set.mem_singleton_iff.mp he) ▸ hsol))
      obtain ⟨l, hl⟩ := List.mem_iff_get.mp hmem
      exact hBase ⟨K, hK, l, hl⟩
    exact tree_row_transport hL hcmp (hKcmp K) (hlinear K hK).2.2 (hF.weakenings K hK)
      b hU hstep (hPyes K hK) hKfail k ⟨a, ha, haB, haU, hbase⟩ hcr
      (hrows k).1 (hrows k).2 j

end TopicsUA.CSP
