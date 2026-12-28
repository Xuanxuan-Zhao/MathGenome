import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ScottRepresentatives
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Filters
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Scott Core.ClassRec
open private extSet two unionSet memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open HierarchyProof
open private HierarchyProof.closedApp HierarchyProof.closedReal HierarchyProof.successorOrd
  HierarchyProof.witnessRank HierarchyProof.witnessReal HierarchyProof.leastCode
  HierarchyProof.leastReal HierarchyProof.leastUnique from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05

namespace ScottProof
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}
  {I U f g A B : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "up" x:max => some (some x)
local notation "up3" x:max => some (some (some x))

def agreeF (f g i : α) : Form α :=
  exist (Core.eval (some f) (some i) v0 ⊓ Core.eval (some g) (some i) v0)
def belongsF (f g i : α) : Form α :=
  exist (exist (Core.eval (up f) (up i) v1 ⊓
    (Core.eval (up g) (up i) v0 ⊓ mem v1 v0)))

theorem agreeReal (f g i : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (agreeF f g i) s ↔ agree E (s f) (s g) (s i) := by
  let _ := interpret E
  simp only [agreeF, agree, existClause, Formula.realize_inf, realEval, Option.elim]

theorem belongsReal (f g i : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (belongsF f g i) s ↔ belongs E (s f) (s g) (s i) := by
  let _ := interpret E
  simp only [belongsF, belongs, existClause, Formula.realize_inf, realEval, memReal, Option.elim]

def eqTest (I U f g : α) : Form α :=
  bex U (univ ((mem v0 v1).iff (mem v0 (up I) ⊓ agreeF (up f) (up g) v0)))
def memTest (I U f g : α) : Form α :=
  bex U (univ ((mem v0 v1).iff (mem v0 (up I) ⊓ belongsF (up f) (up g) v0)))

theorem eqTestReal (I U f g : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (eqTest I U f g) s ↔
    test E (s I) (s U) (agree E (s f) (s g)) := by
  let _ := interpret E
  simp only [eqTest, Core.bex, test, existClause, univClause, Formula.realize_inf,
    Formula.realize_iff, agreeReal, memReal, Option.elim]

theorem memTestReal (I U f g : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (memTest I U f g) s ↔
    test E (s I) (s U) (belongs E (s f) (s g)) := by
  let _ := interpret E
  simp only [memTest, Core.bex, test, existClause, univClause, Formula.realize_inf,
    Formula.realize_iff, belongsReal, memReal, Option.elim]

def equivF (I U f g : α) := Core.functionGraph g I ⊓ eqTest I U f g

theorem equivReal (I U f g : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (equivF I U f g) s ↔
    equivFn E (s I) (s U) (s f) (s g) := by
  let _ := interpret E
  simp only [equivF, equivFn, Formula.realize_inf, realGraph, eqTestReal]

def equivCode : Rel 2 := equivF (up 0) (up 1) v1 v0
abbrev rankOf (E : M → M → Prop) (r : Rel 0) := instanceRel E r Fin.elim0

def atRank (r : Rel 0) (I U f z : α) :=
  exist (equivF (some I) (some U) (some f) v0 ⊓ HierarchyProof.closedApp r v0 (some z))

theorem rankReal (r : Rel 0) (I U f z : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (atRank r I U f z) s ↔
    ∃ g, equivFn E (s I) (s U) (s f) g ∧ rankOf E r g (s z) := by
  let _ := interpret E
  simp only [atRank, existClause, Formula.realize_inf, equivReal, HierarchyProof.closedReal, Option.elim, rankOf]

def repF (r : Rel 0) (I U f A : α) :=
  Core.functionGraph f I ⊓ exist (atRank r (some I) (some U) (some f) v0 ⊓
    (ball v0 (atRank r (up I) (up U) (up f) v0).not ⊓
    univ ((mem v0 (up A)).iff (equivF (up I) (up U) (up f) v0 ⊓ HierarchyProof.closedApp r v0 v1))))

theorem repReal (r : Rel 0) (I U f A : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (repF r I U f A) s ↔
    representative E (s I) (s U) (rankOf E r) (s f) (s A) := by
  let _ := interpret E
  simp only [repF, Core.ball, representative, existClause, univClause, Formula.realize_inf,
    Formula.realize_iff, Formula.realize_imp, Formula.realize_not, realGraph, rankReal,
    memReal, equivReal, HierarchyProof.closedReal, Option.elim, rankOf]

def repCode (r : Rel 0) : Rel 2 := repF r (up 0) (up 1) v1 v0
def edgeF (r : Rel 0) (I U A B : α) :=
  exist (exist (repF r (up I) (up U) v1 (up A) ⊓
    (repF r (up I) (up U) v0 (up B) ⊓ memTest (up I) (up U) v1 v0)))
def edgeCode (r : Rel 0) : Rel 2 := edgeF r (up 0) (up 1) v1 v0

abbrev sc (E : M → M → Prop) (I U : M) (r : Rel 0) :=
  instanceRel E (repCode r) (params I U)

theorem scReal (r : Rel 0) (f A : M) :
    sc E I U r f A ↔ representative E I U (rankOf E r) f A :=
  repReal r _ _ _ _ (fun i : Option (Option (Fin 2)) => i.elim A (fun j => j.elim f (params I U)))

theorem edgeReal (r : Rel 0) (A B : M) :
    instanceRel E (edgeCode r) (params I U) A B ↔
    ∃ f g, sc E I U r f A ∧ sc E I U r g B ∧ test E I U (belongs E f g) := by
  let _ := interpret E
  simp only [scReal, instanceRel, Core.satisfies, edgeCode, edgeF, existClause,
    Formula.realize_inf, repReal, memTestReal, Option.elim]
  rfl

variable {r q : Rel 0}

omit [Nonempty M] in
theorem eqRefl (hU : Core.powerUltrafilter E I U) (hf : graphOn E f I) :
    test E I U (agree E f f) := by
  refine ⟨I,hU.1.1.2.1,fun i => ⟨fun hi => ⟨hi,?_⟩,And.left⟩⟩
  obtain ⟨x,hx⟩ := (hf.1.2 i hi).exists
  exact ⟨x,hx,hx⟩

theorem witness (r : Rel 0) (f z : M) :
    instanceRel E (HierarchyProof.witnessRank r equivCode) (params I U) f z ↔
    ∃ g, equivFn E I U f g ∧ rankOf E r g z := by
  rw [HierarchyProof.witnessReal]
  have h (g : M) : instanceRel E equivCode (params I U) f g ↔ equivFn E I U f g :=
    equivReal (up (0 : Fin 2)) (up 1) v1 v0
      (fun i => i.elim g (fun j => j.elim f (params I U)))
  simp only [h]

theorem minRank (H : modelsZF E) (hr : Rank.ranks E (rankOf E r))
    (hU : Core.powerUltrafilter E I U) (hf : graphOn E f I) :
    ∃! z, (∃ g, equivFn E I U f g ∧ rankOf E r g z) ∧
      ∀ t, E t z → ¬ ∃ g, equivFn E I U f g ∧ rankOf E r g t := by
  obtain ⟨z,hz⟩ := (hr.1 f).exists
  have h := HierarchyProof.leastUnique H (HierarchyProof.witnessRank r equivCode) (params I U) f
    (fun t ht => by
      obtain ⟨g,_,hg⟩ := (witness r f t).mp ht
      exact (hr.2 g t hg).1)
    ⟨z,(witness r f z).mpr ⟨f,⟨hf,eqRefl hU hf⟩,hz⟩⟩
  simpa only [ExistsUnique, HierarchyProof.leastReal, witness] using h

theorem repUnique (H : modelsZF E) (hr : Rank.ranks E (rankOf E r))
    (hU : Core.powerUltrafilter E I U) (ha : representative E I U (rankOf E r) f A)
    (hb : representative E I U (rankOf E r) f B) : A = B := by
  obtain ⟨hf,z,hz,mz,hA⟩ := ha
  obtain ⟨_,t,ht,mt,hB⟩ := hb
  obtain rfl := (minRank H hr hU hf).unique (y₁ := z) (y₂ := t) ⟨hz,mz⟩ ⟨ht,mt⟩
  exact extSet H fun g => (hA g).trans (hB g).symm

def four (a b c d : M) : Fin 4 → M := fun i =>
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

theorem total (H : modelsZF E) (hh : hierarchy E (rankOf E r) (rankOf E q))
    (hU : Core.powerUltrafilter E I U) (hf : graphOn E f I) : ∃! A, sc E I U r f A := by
  obtain ⟨z,⟨hz,mz⟩,_⟩ := minRank H hh.1 hU hf
  obtain ⟨g,eg,hg⟩ := hz
  obtain ⟨a,oa,hn⟩ := HierarchyProof.successorOrd H (hh.1.2 g z hg).1
  obtain ⟨V,hV⟩ := (hh.2.2.1 a oa).exists
  obtain ⟨A,hA⟩ := cut H V (fun t => equivFn E I U f t ∧ rankOf E r t z)
    (equivF (some 0) (some 1) (some 2) v0 ⊓ HierarchyProof.closedApp r v0 (some 3))
    (four I U f z) (by
      intro t
      let _ := interpret E
      unfold JointFoundations.FND02.satisfies Core.satisfies
      rw [Formula.realize_inf, equivReal, HierarchyProof.closedReal]
      rfl)
  have ha : representative E I U (rankOf E r) f A := by
    refine ⟨hf,z,⟨g,eg,hg⟩,mz,fun t => ?_⟩
    rw [hA]
    exact and_iff_right_of_imp fun h =>
      ((hh.2.2.2.1 a V hV).2.2.2.2.2 t z h.2).mpr ((hn z).mpr (.inr rfl))
  exact ⟨A,(scReal r f A).mpr ha,fun B hb => repUnique H hh.1 hU ((scReal r f B).mp hb) ha⟩

omit [Nonempty M] in
theorem meetTest (hU : Core.powerUltrafilter E I U) {P Q R : M → Prop}
    (hp : test E I U P) (hq : test E I U Q)
    (hr : ∃ a, ∀ i, E i a ↔ E i I ∧ R i)
    (imp : ∀ i, E i I → P i → Q i → R i) : test E I U R := by
  obtain ⟨a,ha,pa⟩ := hp
  obtain ⟨b,hb,qb⟩ := hq
  obtain ⟨c,hc,pc⟩ := hU.1.1.2.2.2 a b ha hb
  obtain ⟨d,hd⟩ := hr
  refine ⟨d,hU.1.1.2.2.1 c d hc (fun i hi => ((hd i).mp hi).1) ?_,hd⟩
  intro i hi
  obtain ⟨ia,ib⟩ := (pc i).mp hi
  obtain ⟨ii,p⟩ := (pa i).mp ia
  exact (hd i).mpr ⟨ii,imp i ii p ((qb i).mp ib).2⟩

omit [Nonempty M] in
theorem symmTest (h : test E I U (agree E f g)) : test E I U (agree E g f) := by
  obtain ⟨a,ha,pa⟩ := h
  refine ⟨a,ha,fun i => (pa i).trans (and_congr_right' ?_)⟩
  exact exists_congr fun _ => and_comm

variable {k l : M}

theorem transTest (H : modelsZF E) (hU : Core.powerUltrafilter E I U)
    (hg : graphOn E g I) (h : test E I U (agree E f g)) (h' : test E I U (agree E g k)) :
    test E I U (agree E f k) := by
  apply meetTest hU h h' (cut H I _ (agreeF (some 0) (some 1) v0) (params f k)
    (fun _ => agreeReal _ _ _ _))
  rintro i hi ⟨x,hx,gx⟩ ⟨y,gy,hy⟩
  obtain rfl := (hg.1.2 i hi).unique gx gy
  exact ⟨x,hx,hy⟩

theorem equality (H : modelsZF E) (hr : Rank.ranks E (rankOf E r))
    (hU : Core.powerUltrafilter E I U) (ha : sc E I U r f A) (hb : sc E I U r g B) :
    A = B ↔ test E I U (agree E f g) := by
  obtain ⟨hf,z,⟨t,ht,rt⟩,mz,hA⟩ := (scReal r f A).mp ha
  obtain ⟨hg,w,hw,mw,hB⟩ := (scReal r g B).mp hb
  constructor
  · rintro rfl
    have gt := ((hB t).mp ((hA t).mpr ⟨ht,rt⟩)).1
    exact transTest H hU ht.1 ht.2 (symmTest gt.2)
  · intro h
    have e (x : M) : equivFn E I U f x ↔ equivFn E I U g x :=
      ⟨fun p => ⟨p.1,transTest H hU hf (symmTest h) p.2⟩,
       fun p => ⟨p.1,transTest H hU hg h p.2⟩⟩
    apply repUnique H hr hU _ ((scReal r g B).mp hb)
    simp only [representative, ← e]
    exact ⟨hg,z,⟨t,ht,rt⟩,mz,hA⟩

theorem moveTest (H : modelsZF E) (hU : Core.powerUltrafilter E I U)
    (hf : graphOn E f I) (hg : graphOn E g I)
    (p : test E I U (agree E f k)) (q : test E I U (agree E g l))
    (m : test E I U (belongs E f g)) : test E I U (belongs E k l) := by
  have sep (a b : M) := cut H I (belongs E a b) (belongsF (some 0) (some 1) v0)
    (params a b) (fun _ => belongsReal _ _ _ _)
  have mid : test E I U (belongs E k g) := by
    apply meetTest hU p m (sep k g)
    rintro i hi ⟨x,fx,kx⟩ ⟨u,y,fu,gy,h⟩
    obtain rfl := (hf.1.2 i hi).unique fx fu
    exact ⟨x,y,kx,gy,h⟩
  apply meetTest hU q mid (sep k l)
  rintro i hi ⟨y,gy,ly⟩ ⟨x,v,kx,gv,h⟩
  obtain rfl := (hg.1.2 i hi).unique gy gv
  exact ⟨x,y,kx,ly,h⟩

theorem membership (H : modelsZF E) (hr : Rank.ranks E (rankOf E r))
    (hU : Core.powerUltrafilter E I U) (ha : sc E I U r f A) (hb : sc E I U r g B) :
    instanceRel E (edgeCode r) (params I U) A B ↔ test E I U (belongs E f g) := by
  rw [edgeReal]
  constructor
  · rintro ⟨k,l,hk,hl,h⟩
    exact moveTest H hU ((scReal r k A).mp hk).1 ((scReal r l B).mp hl).1
      ((equality H hr hU hk ha).mp rfl) ((equality H hr hU hl hb).mp rfl) h
  · exact fun h => ⟨f,g,ha,hb,h⟩

def alterCode : Rel 4 :=
  (mem v1 (up 0) ⊓ Core.eval (up 1) v1 v0) ⊔
  ((mem v1 (up 0)).not ⊓ Core.eq v0 (up 2))

theorem alterReal (a f e i y : M) :
    instanceRel E alterCode (four a f e e) i y ↔
      (E i a ∧ graphValue E f i y) ∨ (¬ E i a ∧ y = e) := by
  let _ := interpret E
  simp only [instanceRel, Core.satisfies, alterCode, Formula.realize_sup, Formula.realize_inf,
    Formula.realize_not, memReal, realEval, eqReal, Option.elim]
  rfl

theorem alter (H : modelsZF E) (hf : graphOn E f I) (a e : M) :
    ∃ k, graphOn E k I ∧ ∀ i y, graphValue E k i y ↔ E i I ∧
      ((E i a ∧ graphValue E f i y) ∨ (¬ E i a ∧ y = e)) := by
  have h (i : M) (hi : E i I) : ∃! y, instanceRel E alterCode (four a f e e) i y := by
    by_cases h : E i a
    · simpa only [ExistsUnique, alterReal, h, true_and, not_true_eq_false, false_and,
        or_false] using (show ∃! y, graphValue E f i y from hf.1.2 i hi)
    · simp only [alterReal, h, false_and, not_false_eq_true, true_and, false_or]
      exact ⟨e,rfl,fun _ hy => hy⟩
  obtain ⟨k,hk,hv⟩ := (exactGraph E H alterCode (four a f e e) I h).exists
  exact ⟨k,hk,fun i y => (hv i y).trans (and_congr_right' (alterReal a f e i y))⟩

/-- All functions needed below can be chosen with values in {∅} ∪ ⋃ran(g). -/
theorem bound (H : modelsZF E) (g : M) :
    ∃ e b, Omega.voidSet E e ∧ ∀ x, E x b ↔ x = e ∨ ∃ i y, graphValue E g i y ∧ E x y := by
  obtain ⟨e,he⟩ := (emptySetSemantics E).mp (H _ ((memZF _).mpr (.inr (.inl rfl))))
  obtain ⟨s,hs⟩ := two H e e
  obtain ⟨d,hd⟩ := (existsRange E H g).exists
  obtain ⟨u,hu⟩ := unionSet H d
  obtain ⟨p,hp⟩ := two H s u
  obtain ⟨b,hb⟩ := unionSet H p
  refine ⟨e,b,he,fun x => ?_⟩
  rw [hb]
  constructor
  · rintro ⟨t,ht,hx⟩
    rcases (hp t).mp ht with rfl | rfl
    · exact .inl (((hs x).mp hx).elim id id)
    · obtain ⟨y,hy,xy⟩ := (hu x).mp hx
      obtain ⟨i,iy⟩ := (hd y).mp hy
      exact .inr ⟨i,y,iy,xy⟩
  · rintro (rfl | ⟨i,y,iy,xy⟩)
    · exact ⟨s,(hp s).mpr (.inl rfl),(hs _).mpr (.inl rfl)⟩
    · exact ⟨u,(hp u).mpr (.inr rfl),(hu _).mpr ⟨y,(hd y).mpr ⟨i,iy⟩,xy⟩⟩

theorem bounded (H : modelsZF E) (hU : Core.powerUltrafilter E I U)
    (hf : graphOn E f I) (h : test E I U (belongs E f g))
    {e b d : M} (hb : ∀ x, E x b ↔ x = e ∨ ∃ i y, graphValue E g i y ∧ E x y)
    (hd : isMaps E I b d) :
    ∃ k, E k d ∧ test E I U (agree E f k) := by
  obtain ⟨a,ha,pa⟩ := h
  obtain ⟨k,hk,hv⟩ := alter H hf a e
  refine ⟨k,(hd k).mpr ⟨hk,?_⟩,?_⟩
  · intro z hz
    obtain ⟨i,hi,x,hx⟩ := hk.2 z hz
    refine ⟨i,hi,x,(hb x).mpr ?_,hx⟩
    rcases ((hv i x).mp ⟨z,hz,hx⟩).2 with ⟨ia,fx⟩ | ⟨_,xe⟩
    · obtain ⟨u,y,fu,gy,uy⟩ := ((pa i).mp ia).2
      obtain rfl := (hf.1.2 i hi).unique fx fu
      exact .inr ⟨i,y,gy,uy⟩
    · exact .inl xe
  · obtain ⟨c,hc⟩ := cut H I (agree E f k) (agreeF (some 0) (some 1) v0)
      (params f k) (fun _ => agreeReal _ _ _ _)
    refine ⟨c,hU.1.1.2.2.1 a c ha (fun i hi => ((hc i).mp hi).1) ?_,hc⟩
    intro i ia
    have hi := ((pa i).mp ia).1
    obtain ⟨x,fx⟩ := (hf.1.2 i hi).exists
    exact (hc i).mpr ⟨hi,x,fx,(hv i x).mpr ⟨hi,.inl ⟨ia,fx⟩⟩⟩

theorem predecessors (H : modelsZF E) (hh : hierarchy E (rankOf E r) (rankOf E q))
    (hU : Core.powerUltrafilter E I U) (hg : sc E I U r g B) :
    ∃ p, ∀ A, E A p ↔ instanceRel E (edgeCode r) (params I U) A B := by
  obtain ⟨e,b,_,hb⟩ := bound H g
  obtain ⟨d,hd⟩ := (existsMaps E H I b).exists
  obtain ⟨c,hc⟩ := cut H d (fun k => test E I U (belongs E k g))
    (memTest (some 0) (some 1) v0 (some 2)) (four I U g g)
    (fun _ => memTestReal _ _ _ _ _)
  have func (k : M) (hk : E k c) := total H hh hU ((hd k).mp ((hc k).mp hk).1).1
  obtain ⟨p,hp⟩ := (exactImage E H (repCode r) (params I U) c func).exists
  refine ⟨p,fun A => ?_⟩
  rw [hp]
  constructor
  · rintro ⟨k,hk,sk⟩
    exact (membership H hh.1 hU sk hg).mpr ((hc k).mp hk).2
  · intro edge
    obtain ⟨f,_,sf,_,_⟩ := (edgeReal r A B).mp edge
    obtain ⟨k,hk,eqk⟩ := bounded H hU ((scReal r f A).mp sf).1
      ((membership H hh.1 hU sf hg).mp edge) hb hd
    obtain ⟨C,sk⟩ := (total H hh hU ((hd k).mp hk).1).exists
    obtain rfl := (equality H hh.1 hU sf sk).mpr eqk
    exact ⟨k,(hc k).mpr ⟨hk,(membership H hh.1 hU sk hg).mp edge⟩,sk⟩

end ScottProof
open ScottProof

theorem scottRepresentatives : Specs.JointFoundations.FND02.scottRepresentatives_type.{w} := by
  obtain ⟨r,q,h⟩ := cumulativeHierarchy.{w}
  refine ⟨r,repCode r,edgeCode r,?_⟩
  intro M _ E H
  have hh := h E H Fin.elim0
  refine ⟨hh.1,?_⟩
  intro I U hU
  refine ⟨scReal r,fun _ hf => ScottProof.total H hh hU hf,?_,edgeReal r,?_,
    fun _ _ hg => predecessors H hh hU hg⟩
  · intro f A ha
    obtain ⟨_,z,⟨g,hg,rz⟩,_,memA⟩ := (scReal r f A).mp ha
    exact ⟨g,(memA g).mpr ⟨hg,rz⟩⟩
  · intro f g A B ha hb
    exact ⟨equality H hh.1 hU ha hb,membership H hh.1 hU ha hb⟩

end JointFoundations.FND02
