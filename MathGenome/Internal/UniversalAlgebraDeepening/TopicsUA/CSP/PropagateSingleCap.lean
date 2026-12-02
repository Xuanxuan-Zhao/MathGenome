import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.PropagateSingleCap
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.FailingStrongCaps
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.StrongArcPruning
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.MultipleRestrictions
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Instances.ExpandedCover

namespace TopicsUA.CSP

open UniversalAlgebra
open OperationIdentitiesSpec (signature)
open Strong.StepsSpec FailingStrongCapsSpec
open Strong.SurjectivePreimagesSpec (relationProjection relationRestriction)
open private arcConsistent_iff_support rootValues_iff TableOrientation orientTables rootedRanks
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.ArcPruningTrees
open private TableOrientation.attachment TableOrientation.preceding TableOrientation.incident
  TableOrientation.rank TableOrientation.drops TableOrientation.rest from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.ArcPruningTrees
open private treeCover_solutionClosed treeCover_subdirect from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.StrongArcPruning
open private chainDomain_mono from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ChainSaturation
open private strongIn_appendWeakStep from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ChainIntersection

universe u v w

section Paths

variable {W : Type w} {E : W → Type u} {J : TableInstance E} {root : W} [DecidableEq W]

/-- The parent edge, viewed as a binary constraint step between variables. -/
private def precedingStep (O : TableOrientation J root) (x : W) (hx : x ≠ root) :
    J.Step (TableOrientation.attachment O (TableOrientation.preceding O x hx)).val x :=
  ⟨TableOrientation.preceding O x hx, (TableOrientation.attachment O _).property, TableOrientation.incident O x hx⟩

private noncomputable def fromRoot (O : TableOrientation J root) (x : W) : J.Walk root x :=
  if hx : x = root then hx.symm ▸ (TableInstance.Walk.nil : J.Walk root root)
  else (fromRoot O (TableOrientation.attachment O (TableOrientation.preceding O x hx)).val).append
    (.cons (precedingStep O x hx) .nil)
termination_by TableOrientation.rank O x
decreasing_by exact TableOrientation.drops O x hx

private theorem fromRoot_at_root (O : TableOrientation J root) :
    fromRoot O root = .nil := by
  rw [fromRoot]
  simp

private theorem fromRoot_at_child (O : TableOrientation J root)
    (k : J.Index) (i : (J.table k).scope) (hi : i ≠ TableOrientation.attachment O k)
    (a : E root) (b : E i.val) :
    (fromRoot O i.val).rel a b ↔
      ∃ r ∈ (J.table k).rows, (fromRoot O (TableOrientation.attachment O k).val).rel a
        (r (TableOrientation.attachment O k)) ∧ r i = b := by
  obtain ⟨hx, hk⟩ := TableOrientation.rest O k i hi
  rw [fromRoot, dite_eq_right hx, TableInstance.Walk.rel_append]
  change (∃ c, (fromRoot O (TableOrientation.attachment O (TableOrientation.preceding O i.val hx)).val).rel a c ∧
    ∃ d, (J.table (TableOrientation.preceding O i.val hx)).binarySpec (TableOrientation.attachment O _) ⟨i.val, TableOrientation.incident O _ _⟩ c d ∧
      d = b) ↔ _
  simp only [exists_eq_right]
  have aux (l : J.Index) (h : l = k) (hm : i.val ∈ (J.table l).scope) :
      (∃ c, (fromRoot O (TableOrientation.attachment O l).val).rel a c ∧
        (J.table l).binarySpec (TableOrientation.attachment O l) ⟨i.val, hm⟩ c b) ↔
        ∃ r ∈ (J.table k).rows, (fromRoot O (TableOrientation.attachment O k).val).rel a
          (r (TableOrientation.attachment O k)) ∧ r i = b := by
    subst l
    constructor
    · rintro ⟨_, hc, r, hr, rfl, he⟩
      exact ⟨r, hr, hc, he⟩
    · rintro ⟨r, hr, hc, he⟩
      exact ⟨_, hc, r, hr, rfl, he⟩
  exact aux _ hk _

/-- Reachability along the oriented tree gives arc-consistent caps. -/
private theorem fromRoot_arcConsistent (O : TableOrientation J root)
    (hJ : J.ArcConsistentSpec) (a : E root) :
    J.ArcConsistentCapSpec (fun x => {b | (fromRoot O x).rel a b}) := by
  apply (arcConsistent_iff_support J _).mpr
  intro k i b hb
  have support (r : ScopeTuple E (J.table k).scope) (hr : r ∈ (J.table k).rows)
      (ha : (fromRoot O (TableOrientation.attachment O k).val).rel a (r (TableOrientation.attachment O k))) :
      ∀ j : (J.table k).scope, (fromRoot O j.val).rel a (r j) := by
    intro j
    by_cases hj : j = TableOrientation.attachment O k
    · subst j
      exact ha
    · exact (fromRoot_at_child O k j hj a (r j)).mpr ⟨r, hr, ha, rfl⟩
  by_cases hi : i = TableOrientation.attachment O k
  · subst i
    obtain ⟨r, hr, he⟩ := (Table.subdirect_iff _).mp (hJ k) (TableOrientation.attachment O k) b
    exact ⟨r, hr, support r hr (he.symm ▸ hb), he⟩
  · obtain ⟨r, hr, ha, he⟩ := (fromRoot_at_child O k i hi a b).mp hb
    exact ⟨r, hr, support r hr ha, he⟩

end Paths

private theorem treeCover_sameParent_solution
    {V : Type v} {D : V → Type u} {W : Type w} [Finite W]
    {I : TableInstance D} {parent : W → V} {J : TableInstance (fun i => D (parent i))}
    (ht : ExpandedCoverSpec.treeCover I parent J) (hi : I.CycleConsistentSpec)
    (hne : ∀ x, Nonempty (D x)) {x y : W} (hxy : parent x = parent y) (a : D (parent x)) :
    ∃ r ∈ J.solutionsSpec, r x = a ∧ r y = cast (congrArg D hxy) a := by
  classical
  let O := orientTables (rootedRanks ht.2 (.inl x))
  let Q i : Set (D (parent i)) := {b | (fromRoot O i).rel a b}
  have hex := treeCover_isExpandedCover ht
  have harc := fromRoot_arcConsistent O (expandedCover_cycleConsistent hne hex hi).1 a
  have sameCast {p q : V} (h : p = q) (b : D p) :
      cast (congrArg D h) b = (h ▸ b : D q) := by cases h; rfl
  have hy : cast (congrArg D hxy) a ∈ Q y := by
    change (fromRoot O y).rel a _
    rw [sameCast]
    exact expandedCover_sameParent_walk hne hex hi (fromRoot O y) hxy a
  obtain ⟨r, hr, he⟩ := tree_capSubdirectSolutions J Q ht.2 harc y ⟨_, hy⟩
  refine ⟨fun i => (r i).val, (J.cap_solutions_iff Q r).mp hr, ?_, congrArg Subtype.val he⟩
  have hx := (r x).property
  change (fromRoot O x).rel a (r x).val at hx
  rw [fromRoot_at_root] at hx
  exact hx.symm

section Caps

variable {X : Type v} {D : X → Type u} {n : ℕ} [∀ x, Finite (D x)]
  {A : ∀ x, Algebra (signature n) (D x)}

private noncomputable def capped (U : ∀ x, Set (D x)) (z : X) (B : Set (D z)) :
    ∀ x, Set (D x) := by
  classical
  exact Function.update U z B

omit [∀ x, Finite (D x)] in
private theorem capped_mem_at {U : ∀ x, Set (D x)} {z x : X} {B : Set (D z)}
    (h : x = z) (a : D x) : a ∈ capped U z B x ↔ cast (congrArg D h) a ∈ B := by
  subst x
  simp [capped]

omit [∀ x, Finite (D x)] in
private theorem capped_eq_away (U : ∀ x, Set (D x)) {z x : X} (B : Set (D z))
    (h : x ≠ z) : capped U z B x = U x := by
  classical
  simp [capped, Function.update_of_ne h]

omit [∀ x, Finite (D x)] in
private theorem capped_subset {U : ∀ x, Set (D x)} {z : X} {B : Set (D z)}
    (hB : B ⊆ U z) : capped U z B ≤ U := by
  intro x
  by_cases h : x = z
  · subst x
    simpa [capped] using hB
  · rw [capped_eq_away U B h]

private theorem strong_cap_subalgebra {x : X} {U : Set (D x)}
    (h : isStrong (A x) () U) : nonemptySubalgebra (A x) U :=
  h.some.last ▸ h.some.subalgebra (Fin.last h.some.length)

private def appendCap {E : Type u} [Finite E] {M : Algebra (signature n) E}
    {B C : Set E} (c : Chain M () B Set.univ) {T : StepType M}
    (ht : isChainType T) (hs : isStep () T C B) :
    Chain M () C Set.univ where
  ambient := c.ambient
  length := c.length + 1
  domain := Fin.snoc c.domain C
  first := (Fin.snoc_castSucc _ _ 0).trans c.first
  last := Fin.snoc_last _ _
  subalgebra := fun j => Fin.lastCases
    (by simpa only [Fin.snoc_last] using (show nonemptySubalgebra M C from (Strong.IsStep.properSubalgebra hs).1))
    (fun i => by simpa only [Fin.snoc_castSucc] using c.subalgebra i) j
  label := Fin.snoc c.label T
  chainType := fun j => Fin.lastCases
    (by simpa only [Fin.snoc_last] using ht)
    (fun i => by simpa only [Fin.snoc_castSucc] using c.chainType i) j
  step := fun j => Fin.lastCases
    (by simpa only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, c.last] using hs)
    (fun i => by simpa only [← Fin.castSucc_succ, Fin.snoc_castSucc] using c.step i) j

private theorem appendCap_nonterminal {E : Type u} [Finite E] {M : Algebra (signature n) E}
    {B C : Set E} (c : Chain M () B Set.univ) {T : StepType M}
    (ht : isChainType T) (hs : isStep () T C B)
    (j : Fin ((appendCap c ht hs).length + 1)) (hj : j ≠ Fin.last _) :
    B ⊆ (appendCap c ht hs).domain j := by
  revert hj
  refine Fin.lastCases (by simp) (fun i _ => ?_) j
  intro a ha
  have hi : (appendCap c ht hs).domain i.castSucc = c.domain i :=
    @Fin.snoc_castSucc (c.length + 1) (fun _ => Set E) C c.domain i
  exact hi.symm ▸ chainDomain_mono c (Fin.le_last i) (c.last.symm ▸ ha)

private theorem appendCap_terminal_label {E : Type u} [Finite E]
    {M : Algebra (signature n) E} {B C : Set E} (c : Chain M () B Set.univ)
    {T : StepType M} (ht : isChainType T) (hs : isStep () T C B)
    (j : Fin ((appendCap c ht hs).length + 1)) (hj : j = Fin.last _)
    (q : Fin (appendCap c ht hs).length) (hq : q.val = j.val - 1) :
    (appendCap c ht hs).label q = T := by
  subst j
  have eq : q = Fin.last c.length := Fin.ext (by simpa [appendCap] using hq)
  subst q
  simp only [appendCap, Fin.snoc_last]

omit [∀ x, Finite (D x)] in
private theorem capped_tree_subdirect {W : Type w} [Finite W] {I : TableInstance D}
    {parent : W → X} {J : TableInstance (fun i => D (parent i))}
    {U : ∀ x, Set (D x)} (ht : ExpandedCoverSpec.treeCover I parent J)
    (hU : I.ArcConsistentCapSpec U) (i : W) {a : D (parent i)} (ha : a ∈ U (parent i)) :
    ∃ r ∈ J.solutionsSpec, (∀ j, r j ∈ U (parent j)) ∧ r i = a := by
  obtain ⟨s, hs, he⟩ := treeCover_capSubdirectSolutions ht hU i ⟨a, ha⟩
  exact ⟨fun j => (s j).val, (J.cap_solutions_iff _ s).mp hs,
    fun j => (s j).property, congrArg Subtype.val he⟩

private theorem resolve_terminal_not_BA_or_L {E : Type u} [Finite E]
    {M : Algebra (signature n) E} {B C : Set E} {s t : StepType M}
    (hs : s = .C ∨ ∃ σ, s = .D σ ∧ polynomialType σ)
    (ht : Resolves s t) (hstep : isStep () t C B) :
    t ≠ .BA ∧ ∀ τ, t ≠ .L τ := by
  rcases hs with rfl | ⟨σ, rfl, hσ⟩
  · change t = .C at ht
    subst t
    simp
  · change t = .L σ ∨ t = .PC σ at ht
    rcases ht with rfl | rfl
    · exact (hσ.2 hstep.2.1.2).elim
    · simp

private structure TerminalChain (U : ∀ x, Set (D x)) (z x : X)
    (C : Set (D x)) where
  chain : Chain (A x) () C Set.univ
  nonterminal : ∀ (j : Fin (chain.length + 1)), ¬ (x = z ∧ j = Fin.last _) →
    U x ⊆ chain.domain j
  terminalLabel : ∀ (j : Fin (chain.length + 1)), x = z → j = Fin.last _ →
    ∀ (q : Fin chain.length), q.val = j.val - 1 →
      chain.label q = .C ∨ ∃ σ, chain.label q = .D σ ∧ polynomialType σ

private noncomputable def buildTerminalChain {U : ∀ x, Set (D x)}
    (hstrong : ∀ x, isStrong (A x) () (U x)) (z : X)
    {B : Set (D z)} {s : StepType (A z)}
    (hs : s = .C ∨ ∃ σ, s = .D σ ∧ polynomialType σ)
    (hstep : isStep () s B (U z)) (x : X) :
    TerminalChain (A := A) U z x (capped U z B x) := by
  classical
  by_cases hx : x = z
  · subst x
    have he : capped U z B z = B := by simp [capped]
    rw [he]
    have hsChain : isChainType s := by
      rcases hs with rfl | ⟨σ, rfl, _⟩ <;> trivial
    let c := (hstrong z).some
    refine ⟨appendCap c hsChain hstep, ?_, ?_⟩
    · exact fun j hj => appendCap_nonterminal c hsChain hstep j (fun e => hj ⟨rfl, e⟩)
    · intro j _ hj q hq
      rw [appendCap_terminal_label c hsChain hstep j hj q hq]
      exact hs
  · rw [capped_eq_away U B hx]
    let c := (hstrong x).some
    refine ⟨c, fun j _ => ?_, fun _ e => (hx e).elim⟩
    intro a ha
    exact chainDomain_mono c (Fin.le_last j) (c.last.symm ▸ ha)

private theorem tree_meets_center_or_pc [Finite X] {W : Type w} [Finite W]
    {I : TableInstance D} {parent : W → X} {J : TableInstance (fun i => D (parent i))}
    (root : W) (ht : ExpandedCoverSpec.treeCover I parent J)
    (hcompat : I.CompatibleSpec A) (hcycle : I.CycleConsistentSpec)
    {U : ∀ x, Set (D x)} (hstrong : ∀ x, isStrong (A x) () (U x))
    (harc : I.ArcConsistentCapSpec U) (z : X) {B : Set (D z)} {s : StepType (A z)}
    (hs : s = .C ∨ ∃ σ, s = .D σ ∧ polynomialType σ)
    (hstep : isStep () s B (U z)) :
    Meets J.solutionsSpec (fun i => capped U z B (parent i)) := by
  classical
  have hB := Strong.IsStep.properSubalgebra hstep
  let ch (i : W) := (buildTerminalChain hstrong z hs hstep (parent i)).chain
  let R := J.solutionsSpec
  have hR := treeCover_solutionClosed ht hcompat
  have hsub := treeCover_subdirect ht hcycle.1
  by_contra hfail
  have hinit : ¬ Meets R (caps ch (initialStages ch ∅ (fun _ => 0))) := by
    intro h
    obtain ⟨r, hr, hc⟩ := h
    refine hfail ⟨r, hr, fun i => ?_⟩
    have e : initialStages ch ∅ (fun _ => 0) i = Fin.last (ch i).length := by
      delta initialStages
      exact ite_eq_right (Set.notMem_empty i)
    have hi := hc i
    change r i ∈ (ch i).domain (initialStages ch ∅ (fun _ => 0) i) at hi
    rwa [e, (ch i).last] at hi
  obtain ⟨k, _, hn, _, hrestore⟩ :=
    FailingStrongCaps.maximalFailingStages R ch ∅ (fun _ => 0)
      (by simp) hinit (by simp)
  -- Only the last stage at a copy of z adds a cap beyond the original U.
  let terminal (i : W) := parent i = z ∧ k i = Fin.last _
  have hnoterminal {i : W} (hi : ¬terminal i) : U (parent i) ⊆ caps ch k i :=
    (buildTerminalChain hstrong z hs hstep (parent i)).nonterminal _ hi
  have hlast {i : W} (hi : terminal i) : caps ch k i = capped U z B (parent i) := by
    change (ch i).domain (k i) = _
    rw [hi.2]
    exact (ch i).last
  have hactive {i : W} (hi : terminal i) : k i ≠ 0 := by
    intro he
    have e := hlast hi
    change (ch i).domain (k i) = _ at e
    rw [he, (ch i).first] at e
    have heq := hi.1
    have hmem (b : D z) : b ∈ B := by
      simpa using (capped_mem_at (U := U) (B := B) heq (cast (congrArg D heq.symm) b)).mp
        (e ▸ Set.mem_univ _)
    exact hB.2.not_ge (fun b _ => hmem b)
  obtain ⟨i, hit⟩ : ∃ i, terminal i := by
    by_contra! h
    obtain ⟨a, ha⟩ := (strong_cap_subalgebra (hstrong (parent root))).2
    obtain ⟨r, hr, hrU, _⟩ := capped_tree_subdirect ht harc root ha
    exact hn ⟨r, hr, fun j => hnoterminal (h j) (hrU j)⟩
  obtain ⟨j, hjt, hji⟩ : ∃ j, terminal j ∧ j ≠ i := by
    by_contra! h
    obtain ⟨b, hb⟩ := hB.1.2
    let a : D (parent i) := cast (congrArg D hit.1.symm) b
    have ha : a ∈ U (parent i) := by
      exact capped_subset hB.2.le _ ((capped_mem_at hit.1 a).mpr (by simpa [a] using hb))
    obtain ⟨r, hr, hrU, he⟩ := capped_tree_subdirect ht harc i ha
    refine hn ⟨r, hr, fun l => ?_⟩
    by_cases hl : terminal l
    · have e := h l hl
      subst l
      rw [hlast hit, he]
      exact (capped_mem_at hit.1 a).mpr (by simpa [a] using hb)
    · exact hnoterminal hl (hrU l)
  -- Two terminal caps are necessary for failure. The obstruction bound
  -- then forces them to be the entire active set.
  let i' : Active ch k := ⟨i, hactive hit⟩
  let j' : Active ch k := ⟨j, hactive hjt⟩
  obtain ⟨_, _, _, _, T, href, hsteps, hcases⟩ :=
    FailingStrongCaps.activeStrongObstruction R ch k hR hsub hn hrestore
  have hlabel : activeLabel ch k i' = .C ∨
      ∃ σ, activeLabel ch k i' = .D σ ∧ polynomialType σ :=
    (buildTerminalChain hstrong z hs hstep (parent i)).terminalLabel _ hit.1 hit.2 _ rfl
  have htype := resolve_terminal_not_BA_or_L hlabel (href i') (hsteps i').2
  have htwo : Nat.card (Active ch k) = 2 := by
    rcases hcases with h | ⟨σ, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact (htype.1 (h i')).elim
    · exact (htype.2 (σ i') (h i')).elim
    · exact h
    · exact h
  have hall (l : Active ch k) : l = i' ∨ l = j' := by
    obtain ⟨a, ha, huniq⟩ := (Nat.card_eq_two_iff' i').mp htwo
    by_cases h : l = i'
    · exact Or.inl h
    · exact Or.inr ((huniq l h).trans (huniq j' (fun e => hji (congrArg Subtype.val e))).symm)
  obtain ⟨b, hb⟩ := hB.1.2
  let a : D (parent i) := cast (congrArg D hit.1.symm) b
  obtain ⟨r, hr, hre, hre'⟩ := treeCover_sameParent_solution ht hcycle
    (fun x => ⟨(strong_cap_subalgebra (hstrong x)).2.choose⟩) (hit.1.trans hjt.1.symm) a
  refine hn ⟨r, hr, fun l => ?_⟩
  by_cases he : k l = 0
  · change r l ∈ (ch l).domain (k l)
    rw [he, (ch l).first]
    trivial
  · rcases hall ⟨l, he⟩ with e | e
    · have eq : l = i := congrArg Subtype.val e
      subst l
      rw [hlast hit, hre]
      exact (capped_mem_at hit.1 a).mpr (by simpa [a] using hb)
    · have eq : l = j := congrArg Subtype.val e
      subst l
      rw [hlast hjt, hre']
      exact (capped_mem_at hjt.1 _).mpr (by simpa [a] using hb)

end Caps

section CappedRelation

variable {X : Type v} {D : X → Type u} {n : ℕ} [∀ x, Finite (D x)]
  {A : ∀ x, Algebra (signature n) (D x)}
  {W : Type w} [Finite W] {I : TableInstance D} {parent : W → X}
  {J : TableInstance (fun i => D (parent i))} {U : ∀ x, Set (D x)}
  {z : X} {B : Set (D z)}

omit [∀ x, Finite (D x)] [Finite W] in
private theorem capped_tree_closed (ht : ExpandedCoverSpec.treeCover I parent J)
    (hI : I.CompatibleSpec A) (hU : ∀ x, IsSubuniverse (A x) (U x)) :
    IsSubuniverse (Algebra.pi (fun i : W => (hU (parent i)).algebra))
      (J.capSpec (fun i => U (parent i))).solutionsSpec := by
  intro f a ha
  apply (J.cap_solutions_iff _ _).mpr
  apply treeCover_solutionClosed ht hI f (fun j i => (a j i).val)
  exact fun j => (J.cap_solutions_iff _ _).mp (ha j)

omit [∀ x, Finite (D x)] [Finite W] in
private theorem capped_tree_meets_iff (hB : B ⊆ U z) :
    (∃ r ∈ J.solutionsSpec, ∀ i, r i ∈ capped U z B (parent i)) ↔
      ((J.capSpec (fun i => U (parent i))).solutionsSpec ∩
        {i | parent i = z}.pi (fun i => subsetIn (capped U z B (parent i)) (U (parent i)))).Nonempty
    := by
  constructor
  · intro h
    obtain ⟨r, hr, hc⟩ := h
    let s (i : W) : U (parent i) := ⟨r i, capped_subset hB _ (hc i)⟩
    exact ⟨s, (J.cap_solutions_iff _ s).mpr hr, fun i _ => hc i⟩
  · rintro ⟨r, hr, hc⟩
    refine ⟨fun i => (r i).val, (J.cap_solutions_iff _ r).mp hr, fun i => ?_⟩
    by_cases hi : parent i = z
    · exact hc i hi
    · rw [capped_eq_away U B hi]
      exact (r i).property

omit [∀ x, Finite (D x)] [Finite W] in
private theorem capped_tree_project {root : W} (hB : B ⊆ U z) :
    ((fun r : ∀ i, U (parent i) => r root) ''
      ((J.capSpec (fun i => U (parent i))).solutionsSpec ∩
        {i | parent i = z}.pi (fun i => subsetIn (capped U z B (parent i)) (U (parent i))))) =
      subsetIn (treeRootValues J root (capped U z B)) (U (parent root)) := by
  ext a
  change _ ↔ a.val ∈ treeRootValues J root (capped U z B)
  rw [rootValues_iff]
  constructor
  · rintro ⟨r, ⟨hr, hc⟩, he⟩
    refine ⟨fun i => (r i).val, (J.cap_solutions_iff _ r).mp hr, ?_, congrArg Subtype.val he⟩
    intro i
    by_cases hi : parent i = z
    · exact hc i hi
    · rw [capped_eq_away U B hi]
      exact (r i).property
  · rintro ⟨r, hr, hc, he⟩
    let s (i : W) : U (parent i) := ⟨r i, capped_subset hB _ (hc i)⟩
    exact ⟨s, ⟨(J.cap_solutions_iff _ s).mpr hr, fun i _ => hc i⟩, Subtype.ext he⟩

omit [∀ x, Finite (D x)] in
private theorem tree_meets_ba (root : W)
    (ht : ExpandedCoverSpec.treeCover I parent J) (hcompat : I.CompatibleSpec A)
    (harc : I.ArcConsistentCapSpec U) (hU : ∀ x, nonemptySubalgebra (A x) (U x))
    (hB : B ⊆ U z) (hBne : B.Nonempty)
    (t : Term (signature n) (Fin 2))
    (habs : AbsorptionSpec.absorbsWith (hU z).1.algebra (subsetIn B (U z)) t) :
    Meets J.solutionsSpec (fun i => capped U z B (parent i)) := by
  classical
  let E (i : W) := U (parent i)
  let P (i : W) := (hU (parent i)).1.algebra
  let R : Set (∀ i, E i) := (J.capSpec (fun i => U (parent i))).solutionsSpec
  let C (i : W) : Set (E i) := subsetIn (capped U z B (parent i)) (U (parent i))
  have hR : IsSubuniverse (Algebra.pi P) R := capped_tree_closed ht hcompat (fun x => (hU x).1)
  have hsub : ∀ i (a : E i), ∃ r ∈ R, r i = a := treeCover_capSubdirectSolutions (I := I) (parent := parent) (J := J) (U := U) ht harc
  have hEach (i : W) : (C i).Nonempty := by
    by_cases hi : parent i = z
    · obtain ⟨b, hb⟩ := hBne
      let a := cast (congrArg D hi.symm) b
      have ha : a ∈ capped U z B (parent i) :=
        (capped_mem_at hi a).mpr (by simpa [a] using hb)
      exact ⟨⟨a, capped_subset hB _ ha⟩, ha⟩
    · obtain ⟨a, ha⟩ := (hU (parent i)).2
      refine ⟨⟨a, ha⟩, ?_⟩
      change a ∈ capped U z B (parent i)
      rwa [capped_eq_away U B hi]
  have hAbs (i : W) (hi : parent i = z) :
      AbsorptionSpec.absorbsWith (P i) (C i) t := by
    have h (x : X) (hx : x = z) :
        AbsorptionSpec.absorbsWith (hU x).1.algebra (subsetIn (capped U z B x) (U x)) t := by
      subst x
      simpa [capped] using habs
    exact h (parent i) hi
  have hmeet (s : Finset W) : ∃ r ∈ R, ∀ i ∈ s, r i ∈ C i := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨a, ha⟩ := (hU (parent root)).2
      obtain ⟨r, hr, _⟩ := hsub root ⟨a, ha⟩
      exact ⟨r, hr, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨r, hr, hrs⟩ := ih
      obtain ⟨a, ha⟩ := hEach i
      obtain ⟨q, hq, he⟩ := hsub i a
      let args : Fin 2 → ∀ j, E j := ![r, q]
      refine ⟨t.eval (Algebra.pi P) args, hR.eval_mem t args ?_, ?_⟩
      · intro k
        fin_cases k
        · exact hr
        · exact hq
      · intro j hj
        by_cases hz : parent j = z
        · change (Hom.piProj P j) (t.eval (Algebra.pi P) args) ∈ C j
          rw [(Hom.piProj P j).map_eval args t]
          rcases Finset.mem_insert.mp hj with rfl | hj
          · apply (hAbs j hz).2 0
            intro k hk
            have ke : k = 1 := by fin_cases k <;> simp_all
            subst k
            change q j ∈ C j
            exact he.symm ▸ ha
          · apply (hAbs j hz).2 1
            intro k hk
            have ke : k = 0 := by fin_cases k <;> simp_all
            subst k
            change r j ∈ C j
            exact hrs j hj
        · change (t.eval (Algebra.pi P) args j).val ∈ capped U z B (parent j)
          rw [capped_eq_away U B hz]
          exact (t.eval (Algebra.pi P) args j).property
  let : Fintype W := Fintype.ofFinite W
  obtain ⟨r, hr, hc⟩ := hmeet Finset.univ
  exact (capped_tree_meets_iff (J := J) (U := U) (B := B) hB).mpr
    ⟨r, hr, fun i _ => hc i (Finset.mem_univ i)⟩

end CappedRelation

section Projection

variable {X : Type v} {D : X → Type u} {n : ℕ} [∀ x, Finite (D x)]
  {A : ∀ x, Algebra (signature n) (D x)}
  {W : Type w} [Finite W] {I : TableInstance D} {parent : W → X}
  {J : TableInstance (fun i => D (parent i))} {U : ∀ x, Set (D x)}
  {z : X} {B : Set (D z)} {root : W}

private theorem tree_relative_projection
    (ht : ExpandedCoverSpec.treeCover I parent J) (hcompat : I.CompatibleSpec A)
    (harc : I.ArcConsistentCapSpec U) (hstrong : ∀ x, isStrong (A x) () (U x))
    (hU : ∀ x, IsSubuniverse (A x) (U x)) (hB : B ⊆ U z)
    (hmeet : Meets J.solutionsSpec (fun i => capped U z B (parent i))) :
    (∀ t : Term (signature n) (Fin 2),
      IsSubuniverse (hU z).algebra (subsetIn B (U z)) →
      AbsorptionSpec.absorbsWith (hU z).algebra (subsetIn B (U z)) t →
      AbsorptionSpec.absorbsWith (hU (parent root)).algebra
        (subsetIn (treeRootValues J root (capped U z B)) (U (parent root))) t) ∧
    (CentersSpec.center (hU z).algebra () (subsetIn B (U z)) →
      CentersSpec.center (hU (parent root)).algebra ()
        (subsetIn (treeRootValues J root (capped U z B)) (U (parent root)))) := by
  let P i := (hU (parent i)).algebra
  let f (i : W) := (P i).op ()
  let R := (J.capSpec (fun i => U (parent i))).solutionsSpec
  let K : Set W := {i | parent i = z}
  let C (i : W) := subsetIn (capped U z B (parent i)) (U (parent i))
  have hP (i : W) : Strong.IsStrongAmbient (P i) () :=
    Strong.IsStrongAmbient.subuniverse (hstrong (parent i)).some.ambient _
  have hR : IsSubuniverse (Algebra.pi P) R := capped_tree_closed ht hcompat hU
  have hsub : (J.capSpec (fun i => U (parent i))).SubdirectSolutionsSpec :=
    treeCover_capSubdirectSolutions (I := I) (parent := parent) (J := J) (U := U) ht harc
  have hne : (R ∩ K.pi C).Nonempty := (capped_tree_meets_iff (J := J) hB).mp hmeet
  have hproj := capped_tree_project (J := J) (root := root) hB
  constructor
  · intro t hBC hbt
    have lift (x : X) (hx : x = z) :
        IsSubuniverse (hU x).algebra (subsetIn (capped U z B x) (U x)) ∧
        AbsorptionSpec.absorbsWith (hU x).algebra (subsetIn (capped U z B x) (U x)) t := by
      subst x
      simpa [capped] using And.intro hBC hbt
    have hh := restrictedProjection_absorbsWith f R K C root t
      (fun i => (hP i).2.1.2.1) hR (hsub root) hne
      (fun i hi => (lift (parent i) hi).1) (fun i hi => (lift (parent i) hi).2)
    change AbsorptionSpec.absorbsWith (P root) _ t
    rw [← hproj]
    exact hh.2.2
  · intro hBC
    have lift (x : X) (hx : x = z) :
        CentersSpec.center (hU x).algebra () (subsetIn (capped U z B x) (U x)) := by
      subst x
      have he : capped U z B z = B := by simp [capped]
      rwa [he]
    rw [← hproj]
    exact restrictedProjection_isCenter f R K C root (fun i => (hP i).2)
      hR (hsub root) hne (fun i hi => lift (parent i) hi)

omit [∀ x, Finite (D x)] [Finite W] in
private theorem tree_projection_restriction (V : ∀ x, Set (D x))
    (hR : IsSubuniverse (Algebra.pi (fun i => A (parent i))) J.solutionsSpec) :
    relationProjection hR root '' relationRestriction (fun i => V (parent i)) =
      treeRootValues J root V := by
  ext a
  rw [rootValues_iff]
  exact ⟨fun ⟨r, hr, he⟩ => ⟨r.val, r.property, hr, he⟩,
    fun ⟨r, hr, hv, he⟩ => ⟨⟨r, hr⟩, hv, he⟩⟩

private theorem tree_pc_projection
    (ht : ExpandedCoverSpec.treeCover I parent J) (hcompat : I.CompatibleSpec A)
    (hcycle : I.CycleConsistentSpec) (harc : I.ArcConsistentCapSpec U)
    (hstrong : ∀ x, isStrong (A x) () (U x))
    (hFree : ∀ x (hU : IsSubuniverse (A x) (U x)), sFree () hU)
    (hB : B ⊆ U z) (hcap : ∀ x,
      isWeakStep (M := A x) () (.multiple .PC) (capped U z B x) (U x))
    (hmeet : Meets J.solutionsSpec (fun i => capped U z B (parent i))) :
    isWeakStep (M := A (parent root)) () (.multiple .PC)
      (treeRootValues J root (capped U z B)) (U (parent root)) := by
  let R := J.solutionsSpec
  let P i := A (parent i)
  have hR : IsSubuniverse (Algebra.pi P) R := treeCover_solutionClosed ht hcompat
  have hs := treeCover_subdirect ht hcycle.1
  have honto (i : W) : Function.Surjective (relationProjection hR i) := by
    intro a
    obtain ⟨r, hr, he⟩ := hs i a
    exact ⟨⟨r, hr⟩, he⟩
  obtain ⟨r, hr, hc⟩ := hmeet
  have hneC : (relationRestriction (R := R) (fun i => capped U z B (parent i))).Nonempty :=
    ⟨⟨r, hr⟩, hc⟩
  have hneU : (relationRestriction (R := R) (fun i => U (parent i))).Nonempty :=
    ⟨⟨r, hr⟩, fun i => capped_subset hB _ (hc i)⟩
  have hV := tree_projection_restriction (root := root) (capped U z B) hR
  have hU : relationProjection hR root '' relationRestriction (fun i => U (parent i)) =
      U (parent root) := by
    ext a
    constructor
    · rintro ⟨s, hu, rfl⟩
      exact hu root
    · intro ha
      obtain ⟨s, hs, hu, he⟩ := capped_tree_subdirect ht harc root ha
      exact ⟨⟨s, hs⟩, hu, he⟩
  have hFree' (h : IsSubuniverse (P root)
      (relationProjection hR root '' relationRestriction (fun i => U (parent i)))) :
      sFree () h := by
    have aux (H : Set (D (parent root))) (e : H = U (parent root))
        (hH : IsSubuniverse (P root) H) : sFree () hH := by
      subst H
      exact hFree (parent root) hH
    exact aux _ hU h
  have hn : 2 ≤ n := (hstrong (parent root)).some.ambient.2.1.1
  have hout := (Strong.relation_multiple_steps hR (fun i => U (parent i))
    (fun i => capped U z B (parent i)) hn honto
    (fun i => hstrong (parent i)) (fun i => hcap (parent i)) hneU hneC).2 root hFree'
  rwa [hV, hU] at hout

end Projection

/-- Propagate a single non-affine cap through a cycle-consistent instance. -/
theorem propagateSingleCap : PropagateSingleCapSpec.propagateSingleCap.{u, v} := by
  classical
  intro n X D _ _ A I U z B T hcompat hcycle hstrong harc hT hstep
  let C := capped U z B
  let L := arcClosure I C
  have hB := Strong.IsStep.properSubalgebra hstep
  have hCU : C ≤ U := capped_subset hB.2.le
  have hgreat := arcClosure_greatest I C
  have hLU : L ≤ U := le_trans hgreat.1.1 hCU
  have hUP (x : X) := strong_cap_subalgebra (hstrong x)
  have hBAt (he : T = .BA) :
      CentersSpec.binaryAbsorber (hUP z).1.algebra (subsetIn B (U z)) := by
    cases he
    obtain ⟨_, _, _, _, h⟩ := hstep
    exact h
  have hCAt (he : T = .C) :
      CentersSpec.center (hUP z).1.algebra () (subsetIn B (U z)) := by
    cases he
    obtain ⟨_, _, _, _, h⟩ := hstep
    exact h
  have hPC (σ : Congruence (A z)) (he : T = .PC σ) : dividingStep () .PC σ B (U z) := by
    cases he
    exact hstep
  have hCapStrong (x : X) : isStrongIn (A x) () (C x) (U x) := by
    have hstart := Strong.IsStrongIn.refl (hstrong x).some.ambient (hUP x)
    by_cases hx : x = z
    · subst x
      rw [show C z = B by simp [C, capped]]
      rcases hT with e | e | ⟨σ, e⟩
      · exact strongIn_appendWeakStep (T := .BA) hstart trivial (Or.inr (e ▸ hstep))
      · exact strongIn_appendWeakStep (T := .C) hstart trivial (Or.inr (e ▸ hstep))
      · have hp := hPC σ e
        exact strongIn_appendWeakStep (T := .D σ) hstart trivial
          (Or.inr ⟨hp.1, hp.1.2.1, hp.2.2⟩)
    · rw [show C x = U x from capped_eq_away U B hx]
      exact hstart
  have hCStrong (x : X) : isStrong (A x) () (C x) :=
    Strong.IsStrongIn.trans (hCapStrong x) (hstrong x)
  have meets {W : Type v} [Finite W] {parent : W → X}
      {J : TableInstance (fun i => D (parent i))}
      (root : W) (ht : ExpandedCoverSpec.treeCover I parent J) :
      Meets J.solutionsSpec (fun i => C (parent i)) := by
    rcases hT with e | e | ⟨σ, e⟩
    · obtain ⟨_, _, t, ht'⟩ := hBAt e
      exact tree_meets_ba root ht hcompat harc hUP hB.2.le hB.1.2 t ht'
    · exact tree_meets_center_or_pc root ht hcompat hcycle hstrong harc z
        (s := .C) (Or.inl rfl) (e ▸ hstep)
    · have hp := hPC σ e
      exact tree_meets_center_or_pc root ht hcompat hcycle hstrong harc z
        (s := .D σ) (Or.inr ⟨σ, rfl, hp.2.1⟩) ⟨hp.1, hp.1.2.1, hp.2.2⟩
  have hne (x : X) : (L x).Nonempty := by
    obtain ⟨W, hW, parent, J, root, hx, ht, hvalues⟩ := arcPruning_treeWitness I C x
    let : Finite W := hW
    subst x
    obtain ⟨r, hr, hc⟩ := meets root ht
    have hv : treeRootValues J root C = L (parent root) := hvalues
    refine ⟨r root, ?_⟩
    rw [← hv, rootValues_iff]
    exact ⟨r, hr, hc, rfl⟩
  have hLStrong (x : X) : isStrongIn (A x) () (L x) (U x) :=
    Strong.IsStrongIn.trans (strongArcPruning A I C hcompat hcycle.1 hCStrong hne x).1
      (hCapStrong x)
  have hLUp (x : X) : nonemptySubalgebra (A x) (L x) :=
    (hLStrong x).some.last ▸ (hLStrong x).some.subalgebra (Fin.last (hLStrong x).some.length)
  have hproj (x : X) :
      (∀ t : Term (signature n) (Fin 2),
        IsSubuniverse (hUP z).1.algebra (subsetIn B (U z)) →
        AbsorptionSpec.absorbsWith (hUP z).1.algebra (subsetIn B (U z)) t →
        AbsorptionSpec.absorbsWith (hUP x).1.algebra (subsetIn (L x) (U x)) t) ∧
      (CentersSpec.center (hUP z).1.algebra () (subsetIn B (U z)) →
        CentersSpec.center (hUP x).1.algebra () (subsetIn (L x) (U x))) := by
    obtain ⟨W, hW, parent, J, root, hx, ht, hvalues⟩ := arcPruning_treeWitness I C x
    let : Finite W := hW
    subst x
    have hp := tree_relative_projection (root := root) ht hcompat harc hstrong
      (fun x => (hUP x).1) hB.2.le (meets root ht)
    have hv : treeRootValues J root (capped U z B) = L (parent root) := hvalues
    rwa [hv] at hp
  refine ⟨L, hgreat.1.2, hne, hLStrong, ?_, ?_, ?_, ?_⟩
  · have he : C z = B := by simp [C, capped]
    exact he ▸ (show L z ⊆ C z from hgreat.1.1 z)
  · intro e
    obtain ⟨hc, _, t, hbt⟩ := hBAt e
    have hh (x : X) := (hproj x).1 t hc hbt
    refine ⟨?_, ⟨t, fun x _ _ => hh x⟩⟩
    intro x
    by_cases h : L x = U x
    · exact Or.inl ⟨h, (hstrong x).some.ambient, hUP x⟩
    · have hprop : properSubalgebra (A x) (L x) (U x) :=
        ⟨hLUp x, lt_of_le_of_ne (hLU x) h⟩
      have hcl : IsSubuniverse (hUP x).1.algebra (subsetIn (L x) (U x)) :=
        (hUP x).1.inclusion.isSubuniverse_preimage (hLUp x).1
      have hne' : (subsetIn (L x) (U x)).Nonempty := by
        obtain ⟨a, ha⟩ := hne x
        exact ⟨⟨a, hLU x ha⟩, ha⟩
      exact Or.inr ⟨(hstrong x).some.ambient, hprop, (hUP x).1, hLU x, hcl, hne', t, hh x⟩
  · intro e x
    by_cases h : L x = U x
    · exact Or.inl ⟨h, (hstrong x).some.ambient, hUP x⟩
    · have hprop : properSubalgebra (A x) (L x) (U x) :=
        ⟨hLUp x, lt_of_le_of_ne (hLU x) h⟩
      exact Or.inr ⟨(hstrong x).some.ambient, hprop, (hUP x).1, hLU x,
        (hproj x).2 (hCAt e)⟩
  · intro σ e hFree x
    have hCaps (y : X) :
        isWeakStep (M := A y) () (.multiple .PC) (C y) (U y) := by
      by_cases hy : y = z
      · subst y
        have he : C z = B := by simp [C, capped]
        rw [he]
        refine Or.inr ⟨(hstrong z).some.ambient, (hUP z).1, hB, 1,
          fun _ => σ, fun _ => B, fun _ => hPC σ e, ?_⟩
        have hi : (⋂ _ : Fin 1, B) = B := by
          ext a
          simp
        rw [hi, Set.inter_eq_right.mpr hB.2.le]
      · exact Or.inl ⟨capped_eq_away U B hy, (hstrong y).some.ambient, hUP y⟩
    obtain ⟨W, hW, parent, J, root, hx, ht, hvalues⟩ := arcPruning_treeWitness I C x
    let : Finite W := hW
    subst x
    have hp := tree_pc_projection (root := root) ht hcompat hcycle harc hstrong hFree
      hB.2.le hCaps (meets root ht)
    have hv : treeRootValues J root (capped U z B) = L (parent root) := hvalues
    rwa [hv] at hp

end TopicsUA.CSP
