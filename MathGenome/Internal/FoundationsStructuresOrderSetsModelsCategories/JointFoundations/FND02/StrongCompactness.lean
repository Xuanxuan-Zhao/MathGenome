import Mathlib.Tactic.FinCases
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.StrongCompactness
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CompleteFilters
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.InfinitaryLos
import Batteries.Tactic.OpenPrivate

/-!
# Strong compactness in the membership language

For FND02-D02-05 we relate filter extension directly to unrestricted theory
compactness. The upstream theorem completeFilters relates the first condition
to fine measures on the small subsets of each sufficiently large cardinal.

The cone filter is available on the small subsets of any theory, regardless
of its size. Collection and Choice yield graphs of models in the common
signature. The sparse structures of Core.Inf give default interpretations
to unused symbols. At a sentence root we use the block lemma for the entire
variable alphabet to transfer existence of a satisfying assignment.

For the converse, index nullary predicates by subsets of the filter domain.
For each small family form both a disjunction and a negated conjunction.
Keep the sentences true at every point of some filter member. This includes
singleton demands, decisions between complements, and prohibitions on
families with empty intersection. The latter force closure under small
intersections by adjoining the complement of the intersection.
-/

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02.SC
open Core Core.Los Core.Omega Core.Inf Truth IL Classical
open private memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private Hartogs.rp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
open private Arithmetic.uniform from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
open private Complete.Context Complete.Context.mk Complete.cone Complete.sm from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CompleteFilters
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}
variable {k I U D C H J S Q π f p m s u y x a r v o l n b T W h j d c z t e : M}

theorem select (Z : modelsZF E) (ac : AC E) (I : M) (R : M → M → Prop)
    (defR : Binary E R) (ex : ∀ x, E x I → ∃ y, R x y) :
    ∃ g, graphOn E g I ∧ ∀ x, E x I → R x (atG E g x) := by
  obtain ⟨ι,fi,b,φ,h⟩ := defR
  let e := Fintype.equivFin ι
  let r : Bool ⊕ ι → Option (Option (Fin (Fintype.card ι))) :=
    Sum.elim (fun j => if j then none else some none) (some ∘ some ∘ e)
  have law (x y : M) : instanceRel E (Formula.relabel r φ) (b ∘ e.symm) x y ↔ R x y := by
    let _ := interpret E
    refine Iff.trans ?_ (h (fun j => if j then y else x))
    simp only [instanceRel,Core.satisfies,Formula.realize_relabel]
    apply Iff.of_eq
    apply congrArg (Formula.Realize _)
    funext j
    rcases j with ((_ | _) | _) <;> simp [r]
  obtain ⟨B,hB⟩ := collectionScheme E Z (Formula.relabel r φ) (b ∘ e.symm) I (by
    intro x hx
    exact (exists_congr (law x)).mpr (ex x hx))
  obtain ⟨g,hg,sel⟩ := Arithmetic.uniform Z ac I B R _ _ law (by
    intro x hx
    obtain ⟨y,hy,hr⟩ := hB x hx
    exact ⟨y,hy,(law x y).mp hr⟩)
  exact ⟨g,hg,fun x hx => (sel _ _ (readG hg hx)).2⟩

def Enc (E : M → M → Prop) (a r t v o l n b e z : M) :=
  ∃ w, kuratowski E a w z ∧ ∃ x, kuratowski E r x w ∧ ∃ y, kuratowski E t y x ∧
  ∃ q, kuratowski E v q y ∧ ∃ i, kuratowski E o i q ∧ ∃ j, kuratowski E l j i ∧
  ∃ g, kuratowski E n g j ∧ kuratowski E b e g

theorem rEnc (a r t v o l n b e z : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (codeTree a r t v o l n b e z) s ↔
      Enc E (s a) (s r) (s t) (s v) (s o) (s l) (s n) (s b) (s e) (s z) := by
  let _ := interpret E
  simp only [codeTree,Enc,existClause,Formula.realize_inf,Hartogs.rp,Option.elim]

def TrueAt (E : M → M → Prop) (z d c h j : M) :=
  ∃ a r t v o l n b e T, Enc E a r t v o l n b e z ∧
    Sevaluation E a r o l n v d c h j T ∧ ∃ u, SholdsAt E T t u

theorem rTrue (z d c h j : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (trueIn z d c h j) s ↔
      TrueAt E (s z) (s d) (s c) (s h) (s j) := by
  let _ := interpret E
  simp only [trueIn,TrueAt,existClause,Formula.realize_inf,rEnc,revaluation,rholdsAt,and_assoc,Option.elim]

def Models (E : M → M → Prop) (f p T d c h j : M) :=
  SstructureOn E f p d c h j ∧ ∀ z, E z T → TrueAt E z d c h j

theorem rSat (f p T : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (satisfiable f p T) s ↔
      ∃ d c h j, Models E (s f) (s p) (s T) d c h j := by
  let _ := interpret E
  simp only [satisfiable,Models,existClause,univClause,Formula.realize_imp,Formula.realize_inf,
    rstructureOn,rTrue,memReal,Option.elim]

theorem modelDef (f p : M) {i d c h j : (α → M) → M}
    (hi : DT E i) (hd : DT E d) (hc : DT E c) (hh : DT E h) (hj : DT E j) :
    DP E fun w => Models E f p (i w) (d w) (c w) (h w) (j w) := by
  apply hi.bind (R := fun w x => Models E f p x (d w) (c w) (h w) (j w))
  apply (hd.ren some).bind (R := fun w x => Models E f p (w none) x
    (c (w ∘ some)) (h (w ∘ some)) (j (w ∘ some)))
  apply (hc.ren (some ∘ some)).bind (R := fun w x => Models E f p (w (some none))
    (w none) x (h (w ∘ some ∘ some)) (j (w ∘ some ∘ some)))
  apply (hh.ren (some ∘ some ∘ some)).bind (R := fun w x => Models E f p (w (some (some none)))
    (w (some none)) (w none) x (j (w ∘ some ∘ some ∘ some)))
  apply (hj.ren (some ∘ some ∘ some ∘ some)).bind (R := fun w x => Models E f p
    (w (some (some (some none)))) (w (some (some none))) (w (some none)) (w none) x)
  let i' : Option (Option (Option (Option (Option α)))) ⊕ Bool := .inl (some (some (some (some none))))
  let d' : Option (Option (Option (Option (Option α)))) ⊕ Bool := .inl (some (some (some none)))
  let c' : Option (Option (Option (Option (Option α)))) ⊕ Bool := .inl (some (some none))
  let h' : Option (Option (Option (Option (Option α)))) ⊕ Bool := .inl (some none)
  let j' : Option (Option (Option (Option (Option α)))) ⊕ Bool := .inl none
  refine ⟨Bool,inferInstance,(fun b => if b then p else f),
    structureOn (.inr false) (.inr true) d' c' h' j' ⊓
    univ ((Core.mem none (some i')).imp (trueIn none (some d') (some c') (some h') (some j'))),?_⟩
  intro w
  let _ := interpret E
  simp only [Core.satisfies,Models,Formula.realize_inf,univClause,Formula.realize_imp,
    rstructureOn,memReal,rTrue,Option.elim]
  rfl

local macro "scdef" : tactic =>
  `(tactic| (repeat' first | apply modelDef | apply valD | apply onD | apply seqD | apply DP.both | apply DP.impD | apply DP.notD | apply exD | apply allD | apply memD | apply constD | apply atD | apply varD | apply falseD | apply tabD | assumption))
theorem chooseModels (Z : modelsZF E) (ac : AC E)
    (ex : ∀ i, E i I → ∃ d c h j, Models E f p i d c h j) :
    ∃ D C H J, graphOn E D I ∧ graphOn E C I ∧ ∀ i, E i I →
      Models E f p i (atG E D i) (atG E C i) (atG E H i) (atG E J i) := by
  obtain ⟨D,gD,eD⟩ := select Z ac I (fun i d => ∃ c h j, Models E f p i d c h j)
    (by unfold Binary; scdef) ex
  obtain ⟨C,gC,eC⟩ := select Z ac I (fun i c => ∃ h j, Models E f p i (atG E D i) c h j)
    (by unfold Binary; scdef) eD
  obtain ⟨H,_,eH⟩ := select Z ac I (fun i h => ∃ j, Models E f p i (atG E D i) (atG E C i) h j)
    (by unfold Binary; scdef) eC
  obtain ⟨J,_,eJ⟩ := select Z ac I (fun i j => Models E f p i (atG E D i) (atG E C i) (atG E H i) j)
    (by unfold Binary; scdef) eH
  exact ⟨D,C,H,J,gD,gC,eJ⟩

theorem witnessAt (Z : modelsZF E) (hw : Swf E a r) (enc : Enc E a r t v o l n b e z)
    (ev : Sevaluation E a r o l n v d c h j T) (tr : TrueAt E z d c h j) :
    ∃ u, finiteSeq E d v u ∧ SholdsAt E T t u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,F,enc',ev',u,hu⟩ := tr
  obtain ⟨_,p1,_,p2,_,p3,_,p4,_,p5,_,p6,_,p7,p8⟩ := enc
  obtain ⟨_,q1,_,q2,_,q3,_,q4,_,q5,_,q6,_,q7,q8⟩ := enc'
  obtain ⟨rfl,rfl⟩ := (pairEquality E Z _ _ _ _ _ _ q1 p1).mp rfl
  obtain ⟨rfl,rfl⟩ := (pairEquality E Z _ _ _ _ _ _ q2 p2).mp rfl
  obtain ⟨rfl,rfl⟩ := (pairEquality E Z _ _ _ _ _ _ q3 p3).mp rfl
  obtain ⟨rfl,rfl⟩ := (pairEquality E Z _ _ _ _ _ _ q4 p4).mp rfl
  obtain ⟨rfl,rfl⟩ := (pairEquality E Z _ _ _ _ _ _ q5 p5).mp rfl
  obtain ⟨rfl,rfl⟩ := (pairEquality E Z _ _ _ _ _ _ q6 p6).mp rfl
  obtain ⟨rfl,rfl⟩ := (pairEquality E Z _ _ _ _ _ _ q7 p7).mp rfl
  cases (evalExists Z hw _ _ _ _ _ _ _ _).unique ev' ev
  refine ⟨u,?_,hu⟩
  obtain ⟨_,_,hb,rect,tb⟩ := ev
  obtain ⟨_,_,hg,_,hz,hp⟩ := hu
  obtain ⟨_,_,_,_,_,hv,step⟩ := tb.2 _ (dom tb.1 hg)
  cases uniq tb.1 hg hv
  obtain ⟨_,hia,_,_,hq⟩ := (rect _).mp ((step _).mp hz).1
  exact (hb u).mp (((pairEquality E Z _ _ _ _ _ _ hq hp).mp rfl).1 ▸ hia)

theorem rootTransfer (Z : modelsZF E)
    (ctx : IL.Context E k I U D C H J S Q π f p a r v o l n b h j T W)
    (cs : E C S) (ht : E t a) (nt : ¬ E t b)
    (enc : Enc E a r t v o l n b e z)
    (hc : E c U) (pos : ∀ i, E i c → TrueAt E z (atG E D i) (atG E C i)
      (atG E H i) (atG E J i)) : TrueAt E z Q (atG E π C) h j := by
  have ct := tabSpec Z v (fun _ => C) (constD C)
  have tu := seqOf ct.1 (a := S) (fun x hx => by rw [ct.2 x hx]; exact cs)
  let P := fun i u => SholdsAt E (atG E W i) t u
  have law := IL.block Z ctx.base ctx.quot tu v (SholdsAt E T t) P
    (by unfold Binary P SholdsAt SreadAt; scdef)
    (fun w tw => (IL.transfer Z ctx t ht w tw).2 nt)
  have large : Large E I U (fun i => ∃ u, Witness E D v (tab E v (fun _ => C)) v P i u) := by
    refine enlarge Z ctx.base.ultra ?_ hc ?_
    · unfold Unary Witness SagreeOff P SholdsAt SreadAt Los.row
      scdef
    · intro i hi
      have im := ctx.base.ultra.1.1.1 c hc i hi
      obtain ⟨u,hu,holds⟩ := witnessAt Z ctx.tree.wf enc (ctx.each i im) (pos i hi)
      exact ⟨u,hu,fun x _ p => (p.1 (dom (rowTab Z _ _ _).1 p.2)).elim,holds⟩
  obtain ⟨u,_,_,hu⟩ := law.mpr large
  exact ⟨a,r,t,v,o,l,n,b,e,T,enc,ctx.top,u,hu⟩

theorem unpack (Z : modelsZF E) (ac : AC E) (env : α → M) (k f p a r t v o l n b e : α)
    (hk : satisfies E (Core.uncountableRegular ()) (fun _ => env k))
    (he : @Formula.Realize L M (interpret E) α (expression k f p a r t v o l n b e) env) :
    E (env t) (env a) ∧ IL.Tree E (env k) (env f) (env p) (env a) (env r)
      (env v) (env o) (env l) (env n) (env b) := by
  have small := infinitarySize E Z ac env k f p a r t v o l n b e
    (regularChange env k hk).2 he
  refine ⟨?_,IL.parse Z env k f p a r t v o l n b e ((rshort k a env).mp small) he⟩
  let _ := interpret E
  simp only [expression,Formula.realize_inf,memReal,and_assoc] at he
  exact he.2.2.1

def Extend (E : M → M → Prop) (k : M) := ∀ X F, properPowerFilter E X F →
  kappaComplete E k X F → ∃ U, powerUltrafilter E X U ∧ kappaComplete E k X U ∧ boolSubset E F U

def Compact (E : M → M → Prop) (k : M) :=
  ∀ f p T, satisfies E (theory 0 1 2 3) ![k,f,p,T] →
    satisfies E (localModels 0 1 2 3) ![k,f,p,T] →
    satisfies E (satisfiable 0 1 2) ![f,p,T]

theorem ctxOf (Z : modelsZF E) (ac : AC E)
    (hk : satisfies E (Core.uncountableRegular ()) (fun _ => k)) :
    ∃ w, leastInductive E w ∧ E w k ∧ isInitial E k ∧ isCofinality E k k ∧ Complete.Context E k w := by
  let _ := interpret E
  have init := (regularChange (fun _ => k) () hk).1
  simp only [Core.satisfies,Core.uncountableRegular,Core.bex,existClause,Formula.realize_inf,
    memReal,rOmega,Option.elim] at hk
  obtain ⟨reg,w,hw,ow⟩ := hk
  have cf := ((cofinalRealize E (fun _ => k) () ()).2.2.mp reg).2
  exact ⟨w,ow,hw,init,cf,Complete.Context.mk Z ac init ow hw cf⟩

theorem forward (Z : modelsZF E) (ac : AC E)
    (hk : satisfies E (Core.uncountableRegular ()) (fun _ => k)) (ext : Extend E k) :
    Compact E k := by
  intro f p T th lm
  let _ := interpret E
  obtain ⟨_,_,_,init,_,ctx⟩ := ctxOf Z ac hk
  obtain ⟨I,F,sp,pr,comp,cones⟩ := Complete.cone ctx T
  obtain ⟨U,ul,cu,sub⟩ := ext _ _ pr comp
  have base : IL.Base E k I U := ⟨ac,init,ul,cu⟩
  simp only [Core.satisfies,localModels,Core.subset,Core.ball,univClause,Formula.realize_imp,
    Formula.realize_inf,memReal,rshort,rSat,Option.elim] at lm
  obtain ⟨D,C,H,J,gd,gc,mods⟩ := chooseModels Z ac (I := I) (f := f) (p := p) (by
    intro i hi
    obtain ⟨si,sm⟩ := (sp i).mp hi
    exact lm i ⟨si,Complete.sm.mp sm⟩)
  have fac : Factors E I f p D C H J := fun i hi => (mods i hi).1
  obtain ⟨S,Q,π,q⟩ := quotientExists Z ac U gd (fun i hi no => no _ (fac i hi).1)
  have cs := (q.1 C).mpr ⟨gc,fun i hi => (fac i hi).1⟩
  simp only [Core.satisfies,theory,Formula.realize_inf,rsignature,univClause,Formula.realize_imp,
    memReal,Option.elim] at th
  have sg : Ssignature E k f p := th.1
  obtain ⟨h,j,prod⟩ := productExists Z base q fac sg cs
  refine (rSat 0 1 2 ![f,p,T]).mpr ⟨Q,atG E π C,h,j,prod.model,?_⟩
  intro z hz
  have sent := th.2 z hz
  simp only [sentence,existClause,Formula.realize_inf,rEnc,Formula.realize_not,memReal,
    Option.elim,and_assoc] at sent
  obtain ⟨a,r,t,v,o,l,n,b,e,_,enc,he,nt,_⟩ := sent
  obtain ⟨ht,tr⟩ := unpack Z ac _ _ _ _ _ _ _ _ _ _ _ _ _ hk he
  obtain ⟨R,ev,_⟩ := evalExists Z tr.wf o l n v Q (atG E π C) h j
  obtain ⟨W,_,each⟩ := familyTables Z tr.wf I o l n v D C H J
  have context : IL.Context E k I U D C H J S Q π f p a r v o l n b h j R W :=
    ⟨base,q,prod,fac,tr,ev,each⟩
  obtain ⟨A,ha,cone⟩ := cones z hz
  refine rootTransfer Z context cs ht nt enc (sub A ha) ?_
  intro i hi
  have hi' := (cone i).mp hi
  exact (mods i hi'.1).2 z hi'.2

open private two power extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private noLoop realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private Complete.smallPair Complete.smaller Complete.smallRange from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CompleteFilters

variable {X F A B P R : M}

theorem insertSmall (Z : modelsZF E) (ac : AC E)
    (hk : satisfies E (Core.uncountableRegular ()) (fun _ => k))
    (ha : sizeBelow E A k) (x : M) :
    ∃ B, sizeBelow E B k ∧ ∀ y, E y B ↔ E y A ∨ y = x := by
  obtain ⟨w,ow,hw,init,cf,ctx⟩ := ctxOf Z ac hk
  obtain ⟨s,hs⟩ := two Z x x
  obtain ⟨i,hi⟩ := two Z A s
  have idt := tabSpec Z i id (varD ())
  have law j a (g : graphValue E (tab E i id) j a) : a = A ∨ a = s := by
    rw [← readEq idt.1 g,idt.2 j (dom idt.1 g)]
    exact (hi j).mp (dom idt.1 g)
  obtain ⟨u,hu,su⟩ := (smallUnions E Z ac k w init ow (init.1.1 w hw) cf i _ idt.1
    (Complete.sm.mp (Complete.smallPair ctx A s hi)) (by
      intro j a g
      rcases law j a g with rfl|rfl
      · exact Complete.sm.mp ha
      · exact Complete.sm.mp (Complete.smallPair ctx x x hs))).2
  refine ⟨u,Complete.sm.mpr su,fun y => (hu y).trans ?_⟩
  have into (a) (h : a = A ∨ a = s) (hy : E y a) :
      ∃ j b, graphValue E (tab E i id) j b ∧ E y b := by
    have ai := (hi a).mpr h
    exact ⟨a,_,readG idt.1 ai,by rw [idt.2 a ai]; exact hy⟩
  constructor
  · rintro ⟨j,a,g,h⟩
    rcases law j a g with rfl|rfl
    · exact .inl h
    · exact .inr (or_self_iff.mp ((hs y).mp h))
  · rintro (h|rfl)
    · exact into A (.inl rfl) h
    · exact into _ (.inr rfl) ((hs _).mpr (.inl rfl))

-- A point in every small positive intersection, and a decision for each complement pair.
theorem extractUltra (Z : modelsZF E) (ac : AC E)
    (hk : satisfies E (Core.uncountableRegular ()) (fun _ => k))
    (sub : ∀ a, E a U → boolSubset E a X) (top : E X U)
    (dec : ∀ a b, boolSubset E a X → (∀ i, E i b ↔ E i X ∧ ¬ E i a) → E a U ∨ E b U)
    (meet : ∀ A, boolSubset E A U → sizeBelow E A k →
      ∃ i, E i X ∧ ∀ a, E a A → E i a) :
    powerUltrafilter E X U ∧ kappaComplete E k X U := by
  obtain ⟨_,_,_,_,_,ctx⟩ := ctxOf Z ac hk
  have pair (a b) (ha : E a U) (hb : E b U) : ∃ i, E i a ∧ E i b := by
    obtain ⟨s,hs⟩ := two Z a b
    obtain ⟨i,_,hi⟩ := meet s (fun t ht => ((hs t).mp ht).elim
      (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)) (Complete.smallPair ctx a b hs)
    exact ⟨i,hi a ((hs a).mpr (.inl rfl)),hi b ((hs b).mpr (.inr rfl))⟩
  have test (a) (ha : boolSubset E a X) (ok : ∀ b, E b U → ∃ i, E i a ∧ E i b) : E a U := by
    obtain ⟨b,hb⟩ := sep Z X (fun i => ¬ E i a) (by unfold Unary; scdef)
    rcases dec a b ha hb with h|h
    · exact h
    obtain ⟨i,ia,ib⟩ := ok b h
    exact (((hb i).mp ib).2 ia).elim
  have complete : kappaComplete E k X U := by
    intro A hA sm
    obtain ⟨a,ha⟩ := sep Z X (fun i => ∀ y, E y A → E i y) (by unfold Unary; scdef)
    refine ⟨a,test a (fun i hi => ((ha i).mp hi).1) ?_,ha⟩
    intro b hb
    obtain ⟨B,sB,hB⟩ := insertSmall Z ac hk sm b
    obtain ⟨i,ix,hi⟩ := meet B (fun y hy => ((hB y).mp hy).elim
      (hA y) (fun e => e.symm ▸ hb)) sB
    exact ⟨i,(ha i).mpr ⟨ix,fun y h => hi y ((hB y).mpr (.inl h))⟩,
      hi b ((hB b).mpr (.inr rfl))⟩
  refine ⟨⟨⟨⟨sub,top,?_,?_⟩,?_⟩,?_⟩,complete⟩
  · intro a b ha hb ab
    apply test b hb
    intro d hd
    obtain ⟨i,ia,id'⟩ := pair a d ha hd
    exact ⟨i,ab i ia,id'⟩
  · intro a b ha hb
    obtain ⟨s,hs⟩ := two Z a b
    obtain ⟨c,hc,law⟩ := complete s (fun t ht => ((hs t).mp ht).elim
      (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)) (Complete.smallPair ctx a b hs)
    refine ⟨c,hc,fun i => (law i).trans ⟨fun h => ⟨h.2 a ((hs a).mpr (.inl rfl)),
      h.2 b ((hs b).mpr (.inr rfl))⟩,fun h => ⟨sub a ha i h.1,fun t ht => ?_⟩⟩⟩
    rcases (hs t).mp ht with rfl|rfl
    · exact h.1
    · exact h.2
  · intro a ha
    obtain ⟨i,h,_⟩ := pair a a ha ha
    exact ⟨i,h⟩
  · intro G pr inc
    apply extSet Z
    intro a
    refine ⟨fun ha => test a (pr.1.1 a ha) ?_,inc a⟩
    intro b hb
    obtain ⟨c,hc,h⟩ := pr.1.2.2.2 a b ha (inc b hb)
    obtain ⟨i,hi⟩ := pr.2 c hc
    exact ⟨i,(h i).mp hi⟩

open private nextEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private Truth.tagNe from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Infinitary

theorem succCancel (Z : modelsZF E) {a b c : M} (ha : nextSet E a c) (hb : nextSet E b c) : a = b := by
  rcases (hb a).mp ((ha a).mpr (.inr rfl)) with ab|eq
  · rcases (ha b).mp ((hb b).mpr (.inr rfl)) with ba|eq
    · obtain ⟨s,hs⟩ := two Z a b
      obtain ⟨i,hi,dis⟩ := (foundationSemantics E).mp (Z _ (by simp [memZF])) s
        ⟨a,(hs a).mpr (.inl rfl)⟩
      rcases (hs i).mp hi with rfl|rfl
      · exact (dis b ba ((hs b).mpr (.inr rfl))).elim
      · exact (dis a ab ((hs a).mpr (.inl rfl))).elim
    · exact eq.symm
  · exact eq

theorem singleton (Z : modelsZF E) (x : M) : ∃ s, ∀ y, E y s ↔ y = x := by
  obtain ⟨s,h⟩ := two Z x x
  exact ⟨s,fun y => (h y).trans or_self_iff⟩

theorem layers (Z : modelsZF E) {w L B : M}
    (ow : leastInductive E w) (hw : E z w) (hz : voidSet E z)
    (lt : ∀ x, E x L ↔ x = t) (bm : ∀ x, E x B ↔ x = m)
    (ha : ∀ x, E x a ↔ x = t ∨ x = m ∨ E x A)
    (kt : Skids E a r t B) (km : Skids E a r m A)
    (kl : ∀ x, E x A → Skids E a r x z)
    (sB : Sshort E k B) (sA : Sshort E k A) (sz : Sshort E k z) :
    ∃ g, Slayered E k a r t w g := by
  obtain ⟨u,hu,su⟩ := ow.1.2 z hw
  obtain ⟨v,hv,sv⟩ := ow.1.2 u hu
  have uz : u ≠ z := fun e => hz z (e ▸ (su z).mpr (.inr rfl))
  have vz : v ≠ z := fun e => hz u (e ▸ (sv u).mpr (.inr rfl))
  have vu : v ≠ u := fun e => noLoop Z u (e ▸ (sv u).mpr (.inr rfl))
  let lev := fun i => if i = z then L else if i = u then B else if i = v then A else z
  have ht := tabSpec Z w lev (by
    unfold MapDef lev
    repeat' first | apply iteD | apply eqD | apply varD | apply constD)
  have read i y (h : graphValue E (tab E w lev) i y) : y = lev i :=
    (readEq ht.1 h).symm.trans (ht.2 i (dom ht.1 h))
  have get i (h : E i w) : graphValue E (tab E w lev) i (lev i) :=
    (ht.2 i h) ▸ readG ht.1 h
  have l0 : lev z = L := by simp [lev]
  have l1 : lev u = B := by simp [lev,uz]
  have l2 : lev v = A := by simp [lev,vz,vu]
  have tier (i y : M) (h : ∀ x, E x i → Skids E a r x y ∧ Sshort E k y)
      (ne : (∃ x, E x i) ∨ voidSet E y) : Stier E k a r i y := by
    have tt := tabSpec Z i (fun _ => y) (constD y)
    refine ⟨_,⟨tt.1,fun x => ⟨fun hx => ?_,?_⟩⟩,?_⟩
    · rcases ne with ⟨j,hj⟩|no
      · exact ⟨j,_,readG tt.1 hj,by rw [tt.2 j hj]; exact hx⟩
      exact (no x hx).elim
    · rintro ⟨j,s,g,hs⟩
      rw [← readEq tt.1 g,tt.2 j (dom tt.1 g)] at hs
      exact hs
    · intro j s g
      rw [← readEq tt.1 g,tt.2 j (dom tt.1 g)]
      exact h j (dom tt.1 g)
  refine ⟨_,ht.1,?_,?_,ht.1,?_⟩
  · intro i hi
    have eq := extSet Z (a := i) (b := z) fun x => iff_of_false (hi x) (hz x)
    subst i
    exact ⟨_,get z hw,l0.symm ▸ lt⟩
  · rintro i j p q ⟨_,s,hp,hq⟩
    rw [read _ _ hp,read _ _ hq]
    have jz : j ≠ z := fun e => hz i (e ▸ (s i).mpr (.inr rfl))
    by_cases ix : i = z
    · subst i
      rw [nextEq Z s su,l0,l1]
      exact tier L B (fun x hx => ⟨((lt x).mp hx).symm ▸ kt,sB⟩) (.inl ⟨t,(lt t).mpr rfl⟩)
    have ju : j ≠ u := fun e => ix (succCancel Z s (e.symm ▸ su))
    by_cases iy : i = u
    · subst i
      rw [nextEq Z s sv,l1,l2]
      exact tier B A (fun x hx => ⟨((bm x).mp hx).symm ▸ km,sA⟩) (.inl ⟨m,(bm m).mpr rfl⟩)
    have jv : j ≠ v := fun e => iy (succCancel Z s (e.symm ▸ sv))
    simp only [lev,jz,ju,jv,ix,iy,ite_false]
    split
    · exact tier A z (fun x hx => ⟨kl x hx,sz⟩) (.inr hz)
    · exact tier z z (fun x hx => (hz x hx).elim) (.inr hz)
  · intro x
    rw [ha]
    constructor
    · rintro (rfl|rfl|h)
      · exact ⟨_,_,get z hw,l0.symm ▸ (lt _).mpr rfl⟩
      · exact ⟨_,_,get u hu,l1.symm ▸ (bm _).mpr rfl⟩
      · exact ⟨_,_,get v hv,l2.symm ▸ h⟩
    · rintro ⟨i,y,g,h⟩
      rw [read i y g] at h
      unfold lev at h
      split at h
      · exact .inl ((lt x).mp h)
      split at h
      · exact .inr (.inl ((bm x).mp h))
      split at h
      · exact .inr (.inr h)
      exact (hz x h).elim

structure Shape (E : M → M → Prop) (k z A a r t m B : M) : Prop where
  nodes : ∀ x, E x a ↔ x = t ∨ x = m ∨ E x A
  mid : ∀ x, E x B ↔ x = m
  topKids : Skids E a r t B
  midKids : Skids E a r m A
  leaves : ∀ x, E x A → Skids E a r x z
  rel : ∀ y, E y r → ∃ i, E i a ∧ ∃ j, E j a ∧ kuratowski E i j y
  wf : Swf E a r
  unique : ∀ x y u, graphValue E r x y ∧ graphValue E r x u → y = u
  depth : ∃ w g, leastInductive E w ∧ Slayered E k a r t w g

theorem shapeExists (Z : modelsZF E) (ac : AC E)
    (hk : satisfies E (Core.uncountableRegular ()) (fun _ => k))
    (hz : voidSet E z) (sa : sizeBelow E A k) (nt : ¬ E t A) (nm : ¬ E m A) (ne : t ≠ m) :
    ∃ a r B, Shape E k z A a r t m B := by
  obtain ⟨w,ow,hw,init,cf,ctx⟩ := ctxOf Z ac hk
  obtain ⟨z',zw,ez⟩ := ow.1.1
  have ze : z' = z := extSet Z fun x => iff_of_false (ez x) (hz x)
  subst z'
  obtain ⟨D,sd,hd⟩ := insertSmall Z ac hk sa m
  obtain ⟨a,_,ha⟩ := insertSmall Z ac hk sd t
  have nodes (x) : E x a ↔ x = t ∨ x = m ∨ E x A := by rw [ha,hd]; tauto
  obtain ⟨L,lt⟩ := singleton Z t
  obtain ⟨B,bm⟩ := singleton Z m
  let par := fun x => if x = m then t else m
  let r := tab E D par
  have g : Tabulates E D par r := tabSpec Z D par (by unfold MapDef par; repeat' first | apply iteD | apply eqD | apply varD | apply constD)
  have edge x y : graphValue E r x y ↔ (x = m ∧ y = t) ∨ (E x A ∧ y = m) := by
    constructor
    · intro h
      have hx := dom g.1 h
      rw [← readEq g.1 h,g.2 x hx]
      unfold par
      split
      · exact .inl ⟨by assumption,rfl⟩
      · exact .inr ⟨((hd x).mp hx).resolve_right (by assumption),rfl⟩
    · intro h
      have hx := (hd x).mpr (h.elim (fun e => .inr e.1) (fun e => .inl e.1))
      have eq : y = par x := by
        rcases h with ⟨e,ey⟩|⟨i,ey⟩
        · simp [par,e,ey]
        · simp [par,ey,show x ≠ m from fun e => nm (e ▸ i)]
      rw [eq,← g.2 x hx]
      exact readG g.1 hx
  have kt : Skids E a r t B := by
    intro y
    rw [bm,nodes,edge]
    tauto
  have km : Skids E a r m A := by
    intro y
    rw [nodes,edge]
    have := Ne.symm ne
    tauto
  have kl (x) (hx : E x A) : Skids E a r x z := by
    intro y
    rw [edge]
    have xt : x ≠ t := fun e => nt (e ▸ hx)
    have xm : x ≠ m := fun e => nm (e ▸ hx)
    have := hz y
    tauto
  refine ⟨a,r,B,nodes,bm,kt,km,kl,?_,?_,fun _ _ _ e => uniq g.1 e.1 e.2,?_⟩
  · intro y hy
    obtain ⟨i,hi,j,hj⟩ := g.1.2 y hy
    refine ⟨i,(ha i).mpr (.inl hi),j,(nodes j).mpr ?_,hj⟩
    rcases (edge i j).mp ⟨y,hy,hj⟩ with h|h
    · exact .inl h.2
    · exact .inr (.inl h.2)
  · rintro s ⟨inc,x,hx⟩
    by_cases leaf : ∃ y, E y s ∧ E y A
    · obtain ⟨y,hy,h⟩ := leaf
      exact ⟨y,hy,fun u hu e => hz u ((kl y h u).mpr ⟨inc u hu,e⟩)⟩
    by_cases mid : E m s
    · exact ⟨m,mid,fun u hu e => leaf ⟨u,hu,(km u).mpr ⟨inc u hu,e⟩⟩⟩
    have xt := (nodes x).mp (inc x hx)
    have eq : x = t := xt.resolve_right fun h => h.elim (fun e => mid (e ▸ hx)) (fun h => leaf ⟨x,hx,h⟩)
    subst x
    exact ⟨t,hx,fun u hu e => mid (((bm u).mp ((kt u).mpr ⟨inc u hu,e⟩)) ▸ hu)⟩
  · obtain ⟨g,hg⟩ := (layers Z ow zw hz lt bm nodes kt km kl
      (Complete.sm.mp (Complete.smallPair ctx m m (fun y => (bm y).trans or_self_iff.symm)))
      (Complete.sm.mp sa) (Complete.sm.mp (Complete.smaller ctx
        (inclusionInjection Z (fun x h => (hz x h).elim)) sa)))
    exact ⟨w,g,ow,hg⟩

omit [Nonempty M] in
theorem zeroGraph (hz : voidSet E z) : graphOn E z z :=
  ⟨⟨fun x => iff_of_false (hz x) (by rintro ⟨_,y,h,_⟩; exact hz y h),
    fun x h => (hz x h).elim⟩,fun x h => (hz x h).elim⟩

omit [Nonempty M] in
theorem zeroSeq (hz : voidSet E z) (d : M) : finiteSeq E d z z :=
  ⟨zeroGraph hz,fun x _ h => (hz x (dom (zeroGraph hz) h)).elim⟩

structure Labels (E : M → M → Prop) (z A a t m p o l n e : M) (pos : Bool) : Prop where
  tags : graphOn E o a
  args : graphOn E l a
  names : graphOn E n a
  scopes : graphOn E e a
  closed : ∀ x, E x a → graphValue E e x z
  root : if pos then Sop6 E o t else Sop4 E o t
  mid : if pos then Sop6 E o m else Sop5 E o m
  leaf : ∀ x, E x A → Sop2 E o x ∧ graphValue E n x x ∧ graphValue E p x z ∧ Sargs E l x z z

theorem expr (Z : modelsZF E) {pos : Bool}
    (hz : voidSet E z) (sz : Sshort E k z) (sg : Ssignature E k z p)
    (sh : Shape E k z A a r t m B) (lab : Labels E z A a t m p o l n e pos)
    (env : α → M) (K F P A' R T V O L' N B' E' : α)
    (eqs : env K = k ∧ env F = z ∧ env P = p ∧ env A' = a ∧ env R = r ∧ env T = t ∧
      env V = z ∧ env O = o ∧ env L' = l ∧ env N = n ∧ env B' = z ∧ env E' = e) :
    @Formula.Realize L M (interpret E) α (expression K F P A' R T V O L' N B' E') env := by
  let _ := interpret E
  obtain ⟨k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11,k12⟩ := eqs
  simp only [expression,Formula.realize_inf,Formula.realize_sup,Core.Inf.node,
    atomicNode,Core.bijectionOn,Core.subset,Core.ball,Core.bex,realGraph,realEval,memReal,
    Formula.realize_not,Formula.realize_imp,Formula.realize_iff,univClause,existClause,
    rargs,rkids,rwf,rop0,rop1,rop2,rop3,rop4,rop5,rop6,rop7,rop8,oneChild,Core.unordered,
    eqReal,Option.elim,and_assoc,or_assoc,or_self,rsignature,rshort,Core.relationOn,Hartogs.rp,
    rOmega,rlayered,scopeAt,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11,k12]
  refine ⟨sg,sz,(sh.nodes t).mpr (.inl rfl),sh.rel,sh.wf,sh.unique,sh.depth,
    lab.tags,lab.args,lab.names,lab.scopes,fun x h => (hz x h).elim,?_⟩
  intro x hx
  have nd : ∃ s, Skids E a r x s ∧
      ((Sop2 E o x ∧ graphValue E n x x ∧ graphValue E p x z ∧ Sargs E l x z z ∧ s = z) ∨
      (Sop4 E o x ∧ (∃ y, ∀ i, E i s ↔ i = y)) ∨ Sop5 E o x ∨ Sop6 E o x) := by
    rcases (sh.nodes x).mp hx with e|e|h
    · subst x
      refine ⟨B,sh.topKids,.inr ?_⟩
      cases pos
      · exact .inl ⟨lab.root,m,sh.mid⟩
      · exact .inr (.inr lab.root)
    · subst x
      refine ⟨A,sh.midKids,.inr (.inr ?_)⟩
      cases pos
      · exact .inl lab.mid
      · exact .inr lab.mid
    · obtain ⟨tag,name,ar,arg⟩ := lab.leaf x h
      exact ⟨z,sh.leaves x h,.inl ⟨tag,name,ar,arg,rfl⟩⟩
  obtain ⟨s,hs,nd⟩ := nd
  refine ⟨s,z,hs,.inr (.inr ⟨hz x,?_⟩),lab.closed x hx,fun _ h => h,?_,?_⟩
  · rcases nd with ⟨tag,name,ar,arg,rfl⟩|h
    · exact .inl ⟨tag,x,s,s,name,ar,arg,zeroGraph hz,
        fun i => iff_of_false (hz i) (fun ⟨y,hy,_⟩ => hz y hy),
        fun i hi => (hz i hi).elim,fun _ h => h⟩
    · refine .inr (.inr ⟨fun y _ => hz y,?_⟩)
      rcases h with h|h|h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
  · intro tag
    rcases nd with h|h|h|h
    · exact (Truth.tagNe Z lab.tags (by decide : 0 < 2) tag h.1).elim
    · exact (Truth.tagNe Z lab.tags (by decide : 0 < 4) tag h.1).elim
    · exact (Truth.tagNe Z lab.tags (by decide : 0 < 5) tag h).elim
    · exact (Truth.tagNe Z lab.tags (by decide : 0 < 6) tag h).elim
  · rintro y u ⟨_,g⟩ i hi
    exact .inl (uniq lab.scopes g (lab.closed y (dom lab.scopes g)) ▸ hi)

def Sent (E : M → M → Prop) (k f p y : M) :=
  ∀ T, satisfies E (sentence (some 0) (some 1) (some 2) none)
    (fun i : Option (Fin 4) => i.elim y ![k,f,p,T])

def Clause (E : M → M → Prop) (A : M) (pos : Bool) (j z : M) :=
  if pos then ∃ x, E x A ∧ Spredicate E j x z else ¬ ∀ x, E x A → Spredicate E j x z

def Represents (E : M → M → Prop) (k z p A : M) (pos : Bool) (y : M) :=
  Sent E k z p y ∧ ∀ d c h j, SstructureOn E z p d c h j →
    (TrueAt E y d c h j ↔ Clause E A pos j z)

theorem encode (Z : modelsZF E) (a r t v o l n b e : M) : ∃ y, Enc E a r t v o l n b e y := by
  obtain ⟨g,hg,_⟩ := pairExists E Z b e
  obtain ⟨i,hi,_⟩ := pairExists E Z n g
  obtain ⟨j,hj,_⟩ := pairExists E Z l i
  obtain ⟨u,hu,_⟩ := pairExists E Z o j
  obtain ⟨x,hx,_⟩ := pairExists E Z v u
  obtain ⟨q,hq,_⟩ := pairExists E Z t x
  obtain ⟨w,hw,_⟩ := pairExists E Z r q
  obtain ⟨y,hy,_⟩ := pairExists E Z a w
  exact ⟨y,w,hy,q,hw,x,hq,u,hx,j,hu,i,hj,g,hi,hg⟩

theorem represents (Z : modelsZF E) (ac : AC E)
    (hk : satisfies E (Core.uncountableRegular ()) (fun _ => k))
    {pos : Bool} (hz : voidSet E z) (sz : Sshort E k z) (sg : Ssignature E k z p)
    (sh : Shape E k z A a r t m B) (lab : Labels E z A a t m p o l n e pos) :
    ∃ y, Represents E k z p A pos y := by
  have ht := (sh.nodes t).mpr (.inl rfl)
  have hm := (sh.nodes m).mpr (.inr (.inl rfl))
  obtain ⟨y,enc⟩ := encode Z a r t z o l n z e
  refine ⟨y,?_,?_⟩
  · intro T
    let _ := interpret E
    simp only [Core.satisfies,sentence,existClause,Formula.realize_inf,rEnc,Formula.realize_not,
      memReal,realEval,Core.empty,univClause,Option.elim,and_assoc]
    refine ⟨a,r,t,z,o,l,n,z,e,z,enc,?_,hz t,lab.closed t ht,hz⟩
    apply expr Z hz sz sg sh lab
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  intro d c h j model
  let env : Fin 12 → M := ![k,z,p,a,r,t,z,o,l,n,z,e]
  have tr : IL.Tree E k z p a r z o l n z := (unpack Z ac env 0 1 2 3 4 5 6 7 8 9 10 11 hk
    (expr Z hz sz sg sh lab _ _ _ _ _ _ _ _ _ _ _ _ _
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩)).2
  obtain ⟨T,ev,_⟩ := evalExists Z sh.wf o l n z d c h j
  have value (u) (tu : finiteSeq E d z u) : SholdsAt E T t u ↔ Clause E A pos j z := by
    have leaf x (hx : E x A) : SholdsAt E T x u ↔ Spredicate E j x z := by
      obtain ⟨tag,name,_,arg⟩ := lab.leaf x hx
      exact relLaw Z tr model ev ((sh.nodes x).mpr (.inr (.inr hx))) (sh.leaves x hx)
        tu tag name arg (zeroGraph hz) (fun i _ g => (hz i (dom (zeroGraph hz) g)).elim)
        ⟨zeroSeq hz d,fun i _ g => (hz i (dom (zeroGraph hz) g)).elim⟩
    cases pos
    · rw [negLaw Z tr model ev ht sh.topKids tu lab.root sh.mid,
        conjLaw Z tr model ev hm sh.midKids tu lab.mid]
      exact not_congr (forall_congr' fun x => forall_congr' (leaf x))
    · rw [disjLaw Z tr model ev ht sh.topKids tu lab.root]
      simp only [sh.mid,exists_eq_left]
      rw [disjLaw Z tr model ev hm sh.midKids tu lab.mid]
      exact exists_congr fun x => and_congr_right (leaf x)
  constructor
  · intro h
    obtain ⟨u,tu,hu⟩ := witnessAt Z sh.wf enc ev h
    exact (value u tu).mp hu
  · exact fun ok => ⟨a,r,t,z,o,l,n,z,e,T,enc,ev,z,(value z (zeroSeq hz d)).mpr ok⟩

omit [Nonempty M] in
theorem numExists {w : M} (ow : leastInductive E w) (i : ℕ) : ∃ x, E x w ∧ Num E i x := by
  induction i with
  | zero => exact ow.1.1
  | succ i ih =>
    obtain ⟨x,hx,nx⟩ := ih
    obtain ⟨y,hy,sy⟩ := ow.1.2 x hx
    exact ⟨y,hy,x,nx,sy⟩

theorem clauseExists (Z : modelsZF E) (ac : AC E)
    (hk : satisfies E (Core.uncountableRegular ()) (fun _ => k))
    (hz : voidSet E z) (sg : Ssignature E k z p)
    (ar : ∀ x, E x A → graphValue E p x z)
    (sa : sizeBelow E A k) (nt : ¬ E t A) (nm : ¬ E m A) (ne : t ≠ m) (pos : Bool) :
    ∃ y, Represents E k z p A pos y := by
  obtain ⟨w,ow,_,_,_,ctx⟩ := ctxOf Z ac hk
  have sz := Complete.sm.mp (Complete.smaller ctx
    (inclusionInjection Z (fun x h => (hz x h).elim)) sa)
  obtain ⟨a,r,B,sh⟩ := shapeExists Z ac hk hz sa nt nm ne
  obtain ⟨v2,_,n2⟩ := numExists ow 2
  obtain ⟨v4,_,n4⟩ := numExists ow 4
  obtain ⟨v5,_,n5⟩ := numExists ow 5
  obtain ⟨v6,_,n6⟩ := numExists ow 6
  let f := fun x => if x = t then (if pos then v6 else v4)
    else if x = m then (if pos then v6 else v5) else v2
  have tags := tabSpec Z a f (by
    unfold MapDef f
    repeat' first | apply eqD | apply varD | apply constD | apply iteD)
  have tag x (hx : E x a) : graphValue E (tab E a f) x (f x) :=
    (tags.2 x hx) ▸ readG tags.1 hx
  obtain ⟨q,hq,_⟩ := pairExists E Z z z
  have args := tabSpec Z a (fun _ => q) (constD q)
  have names := tabSpec Z a id (varD ())
  have scopes := tabSpec Z a (fun _ => z) (constD z)
  apply represents Z ac hk hz sz sg sh (o := tab E a f) (l := tab E a (fun _ => q))
    (n := tab E a id) (e := tab E a (fun _ => z))
  refine ⟨tags.1,args.1,names.1,scopes.1,fun x hx => by have h := readG scopes.1 hx; rw [scopes.2 x hx] at h; exact h,?_,?_,?_⟩
  · have h := tag t ((sh.nodes t).mpr (.inl rfl))
    cases pos
    · exact ⟨v4,n4,by simpa [Stag,f] using h⟩
    · exact ⟨v6,n6,by simpa [Stag,f] using h⟩
  · have h := tag m ((sh.nodes m).mpr (.inr (.inl rfl)))
    cases pos
    · exact ⟨v5,n5,by simpa [Stag,f,ne.symm] using h⟩
    · exact ⟨v6,n6,by simpa [Stag,f,ne.symm] using h⟩
  · intro x hx
    have xa := (sh.nodes x).mpr (.inr (.inr hx))
    have xt : x ≠ t := fun e => nt (e ▸ hx)
    have xm : x ≠ m := fun e => nm (e ▸ hx)
    exact ⟨⟨v2,n2,by simpa [Stag,f,xt,xm] using tag x xa⟩,
      by have h := readG names.1 xa; rw [names.2 x xa] at h; exact h,ar x hx, q,
      by have h := readG args.1 xa; rw [args.2 x xa] at h; exact h,hq⟩

theorem repDef (k z p : M) (pos : Bool) :
    Binary E (fun A y => Represents E k z p A pos y) := by
  unfold Binary Represents Sent
  apply DP.both
  · apply allD
    let r : Option (Fin 4) → Option Bool ⊕ Fin 3 :=
      fun i => i.elim (.inl (some true)) ![.inr 0,.inr 1,.inr 2,.inl none]
    refine ⟨Fin 3,inferInstance,![k,z,p], Formula.relabel r
      (sentence (some 0) (some 1) (some 2) none),?_⟩
    intro w
    let _ := interpret E
    simp only [Core.satisfies,Formula.realize_relabel]
    apply Iff.of_eq
    apply congrArg (Formula.Realize _)
    funext i
    cases i with
    | none => rfl
    | some i => fin_cases i <;> rfl
  apply allD
  apply allD
  apply allD
  apply allD
  apply DP.impD
  · refine ⟨Bool,inferInstance,(fun b => if b then p else z),
      structureOn (.inr false) (.inr true) (.inl (some (some (some none))))
        (.inl (some (some none))) (.inl (some none)) (.inl none),?_⟩
    intro w
    exact rstructureOn _ _ _ _ _ _ _
  apply DP.iffD
  · refine ⟨Empty,inferInstance,Empty.elim,trueIn (.inl (some (some (some (some true)))))
      (.inl (some (some (some none)))) (.inl (some (some none))) (.inl (some none)) (.inl none),?_⟩
    intro w
    exact rTrue _ _ _ _ _ _
  cases pos <;> simp only [Clause,Bool.false_eq_true,ite_false,ite_true,Spredicate] <;> scdef

theorem trueDef (d c h : M) : Binary E (fun y j => TrueAt E y d c h j) := by
  refine ⟨Fin 3,inferInstance,![d,c,h],trueIn (.inl false) (.inr 0) (.inr 1) (.inr 2) (.inl true),?_⟩
  intro w
  exact rTrue _ _ _ _ _ _

open private unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

theorem libraryOfClauses (Z : modelsZF E) (ac : AC E)
    (hk : satisfies E (Core.uncountableRegular ()) (fun _ => k))
    (hz : voidSet E z) (sg : Ssignature E k z p)
    (ar : ∀ x, E x P → graphValue E p x z)
    (pw : ∀ x, E x P ↔ boolSubset E x X) (nx : ∃ i, E i X) :
    ∃ R, (∀ y, E y R → Sent E k z p y) ∧
    ∀ A, boolSubset E A P → sizeBelow E A k → ∀ pos, ∃ y, E y R ∧ Represents E k z p A pos y := by
  obtain ⟨_,_,_,_,_,ctx⟩ := ctxOf Z ac hk
  obtain ⟨I,_,space,_⟩ := Complete.cone ctx P
  obtain ⟨t,ht⟩ := singleton Z X
  have nt : ¬ E t P := fun h => noLoop Z X ((pw t).mp h X ((ht X).mpr rfl))
  have ne : t ≠ P := by
    intro eq
    obtain ⟨i,hi⟩ := nx
    have zp := (pw z).mpr (fun y h => (hz y h).elim)
    exact hz i (((ht z).mp (eq.symm ▸ zp)).symm ▸ hi)
  have one (pos : Bool) : ∃ R, (∀ y, E y R → Sent E k z p y) ∧
      ∀ A, E A I → ∃ y, E y R ∧ Represents E k z p A pos y := by
    obtain ⟨g,hg,h⟩ := select Z ac I (fun A y => Represents E k z p A pos y)
      (repDef k z p pos) (by
        intro A ha
        obtain ⟨sub,sm⟩ := (space A).mp ha
        exact clauseExists Z ac hk hz sg (fun x hx => ar x (sub x hx)) sm
          (fun i => nt (sub t i)) (fun i => noLoop Z P (sub P i)) ne pos)
    obtain ⟨R,hr,_⟩ := existsRange E Z g
    refine ⟨R,?_,fun A ha => ⟨_,(hr _).mpr ⟨A,readG hg ha⟩,h A ha⟩⟩
    intro y hy
    obtain ⟨x,e⟩ := (hr y).mp hy
    rw [← readEq hg e]
    exact (h x (dom hg e)).1
  obtain ⟨L,sl,hl⟩ := one false
  obtain ⟨R,sr,hr⟩ := one true
  obtain ⟨u,hu⟩ := two Z L R
  obtain ⟨v,hv⟩ := unionSet Z u
  refine ⟨v,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,h⟩ := (hv y).mp hy
    rcases (hu x).mp hx with e|e
    · exact sl y (e ▸ h)
    · exact sr y (e ▸ h)
  · intro A sub sm pos
    have ai := (space A).mpr ⟨sub,sm⟩
    cases pos
    · obtain ⟨y,hy,h⟩ := hl A ai
      exact ⟨y,(hv y).mpr ⟨L,(hu L).mpr (.inl rfl),hy⟩,h⟩
    · obtain ⟨y,hy,h⟩ := hr A ai
      exact ⟨y,(hv y).mpr ⟨R,(hu R).mpr (.inr rfl),hy⟩,h⟩

theorem points (Z : modelsZF E) (hz : voidSet E z) (hd : ∀ x, E x d ↔ x = z)
    (ar : Tabulates E P (fun _ => z) p) (X : M) :
    ∃ J, ∀ i, E i X → SstructureOn E z p d z z (atG E J i) ∧
      ∀ x, E x P → (Spredicate E (atG E J i) x z ↔ E i x) := by
  let f := fun i x => if E i x then d else z
  have jt := tabSpec Z X (fun i => tab E P (f i)) (by
    unfold MapDef f
    apply tabD Z (constD P)
    apply iteD (memD (varD (some ())) (varD none)) (constD d) (constD z))
  refine ⟨tab E X (fun i => tab E P (f i)),fun i hi => ?_⟩
  rw [jt.2 i hi]
  have g := tabSpec Z P (f i) (by
    unfold MapDef f
    apply iteD (memD (constD i) (varD ())) (constD d) (constD z))
  have read x y (h : graphValue E (tab E P (f i)) x y) : y = f i x :=
    (readEq g.1 h).symm.trans (g.2 x (dom g.1 h))
  refine ⟨⟨(hd z).mpr rfl,⟨z,zeroGraph hz,fun x h => (hz x h).elim⟩,
    ⟨P,g.1,fun x h => ⟨_,readG ar.1 h⟩⟩,fun x _ _ h => (hz x (dom (zeroGraph hz) h.1)).elim,
    ?_⟩,?_⟩
  · rintro x l y ⟨h,h'⟩ u hu
    rw [read _ _ h'] at hu
    rw [← readEq ar.1 h,ar.2 x (dom ar.1 h)]
    unfold f at hu
    split at hu
    · rw [(hd u).mp hu]
      exact zeroSeq hz d
    · exact (hz u hu).elim
  · intro x hx
    constructor
    · rintro ⟨y,h,hy⟩
      rw [read _ _ h] at hy
      unfold f at hy
      split at hy
      · assumption
      exact (hz z hy).elim
    · intro h
      refine ⟨_,readG g.1 hx,?_⟩
      rw [g.2 x hx]
      simpa [f,h] using (hd z).mpr rfl

def Supported (E : M → M → Prop) (J d z y b : M) :=
  ∀ i, E i b → TrueAt E y d z z (atG E J i)

theorem supportDef (J d z : M) {a b : (α → M) → M} (ha : DT E a) (hb : DT E b) :
    DP E fun v => Supported E J d z (a v) (b v) := by
  unfold Supported
  apply allD
  apply DP.impD (memD (varD none) (hb.ren some))
  exact substBinary (trueDef d z z) (ha.ren some) (atD (constD J) (varD none))

theorem combine (Z : modelsZF E) (ac : AC E)
    (hk : satisfies E (Core.uncountableRegular ()) (fun _ => k))
    (compact : Compact E k) (sg : Ssignature E k z p)
    (pr : properPowerFilter E X F) (cf : kappaComplete E k X F)
    (pt : ∀ i, E i X → SstructureOn E z p d z z (atG E J i))
    (sent : ∀ y, E y R → Sent E k z p y) :
    ∃ D C H j, SstructureOn E z p D C H j ∧
      ∀ y, E y R → ∀ b, E b F → Supported E J d z y b → TrueAt E y D C H j := by
  obtain ⟨T,hT⟩ := sep Z R (fun y => ∃ b, E b F ∧ Supported E J d z y b) (by
    unfold Unary
    apply exD
    exact (memD (varD none) (constD F)).both (supportDef J d z (varD (some ())) (varD none)))
  let _ := interpret E
  have th : satisfies E (theory 0 1 2 3) ![k,z,p,T] := by
    simp only [Core.satisfies,theory,Formula.realize_inf,rsignature,univClause,Formula.realize_imp,
      memReal,Option.elim]
    exact ⟨sg,fun y hy => sent y ((hT y).mp hy).1 T⟩
  have lm : satisfies E (localModels 0 1 2 3) ![k,z,p,T] := by
    simp only [Core.satisfies,localModels,Core.subset,Core.ball,univClause,Formula.realize_imp,
      Formula.realize_inf,memReal,rshort,rSat,Option.elim]
    rintro A ⟨sub,sm⟩
    obtain ⟨g,hg,sel⟩ := select Z ac A (fun y b => E b F ∧ Supported E J d z y b)
      ((memD (varD true) (constD F)).both (supportDef J d z (varD false) (varD true)))
      (fun y hy => ((hT y).mp (sub y hy)).2)
    obtain ⟨B,hB,_⟩ := existsRange E Z g
    obtain ⟨_,_,_,_,_,ctx⟩ := ctxOf Z ac hk
    have inc : boolSubset E B F := by
      intro b hb
      obtain ⟨y,h⟩ := (hB b).mp hb
      rw [← readEq hg h]
      exact (sel y (dom hg h)).1
    obtain ⟨b,hb,meet⟩ := cf B inc (Complete.smallRange ctx hg (Complete.sm.mpr sm) hB)
    obtain ⟨i,hi⟩ := pr.2 b hb
    obtain ⟨ix,ok⟩ := (meet i).mp hi
    exact ⟨d,z,z,_,pt i ix,fun y hy => (sel y hy).2 i (ok _ ((hB _).mpr ⟨y,readG hg hy⟩))⟩
  obtain ⟨D,C,H,j,model,all⟩ := (rSat 0 1 2 ![z,p,T]).mp (compact z p T th lm)
  exact ⟨D,C,H,j,model,fun y hy b hb law => all y ((hT y).mpr ⟨hy,b,hb,law⟩)⟩

theorem backward (Z : modelsZF E) (ac : AC E)
    (hk : satisfies E (Core.uncountableRegular ()) (fun _ => k))
    (compact : Compact E k) : Extend E k := by
  intro X F pr cf
  obtain ⟨w,ow,hw,init,_,ctx⟩ := ctxOf Z ac hk
  obtain ⟨z,zw,hz⟩ := ow.1.1
  obtain ⟨d,hd⟩ := singleton Z z
  obtain ⟨P,hP⟩ := power Z X
  let p := tab E P (fun _ => z)
  have ar : Tabulates E P (fun _ => z) p := tabSpec Z P _ (constD z)
  have sg : Ssignature E k z p := by
    refine ⟨⟨z,zeroGraph hz,fun x _ h => (hz x (dom (zeroGraph hz) h)).elim⟩,P,ar.1,?_⟩
    intro x y e
    rw [← readEq ar.1 e,ar.2 x (dom ar.1 e)]
    exact init.1.1 w hw z zw
  have arity x (hx : E x P) : graphValue E p x z := by
    have e := readG ar.1 hx
    rw [ar.2 x hx] at e
    exact e
  obtain ⟨R,sent,lib⟩ := libraryOfClauses Z ac hk hz sg arity hP (pr.2 X pr.1.2.1)
  obtain ⟨J,pt⟩ := points Z hz hd ar X
  obtain ⟨D,C,H,j,model,all⟩ := combine Z ac hk compact sg pr cf (J := J) (d := d)
    (fun i hi => (pt i hi).1) sent
  have transferClause (A) (sub : boolSubset E A P) (sm : sizeBelow E A k) (pos : Bool)
      (b) (hb : E b F) (ok : ∀ i, E i b → Clause E A pos (atG E J i) z) :
      Clause E A pos j z := by
    obtain ⟨y,hy,rep⟩ := lib A sub sm pos
    apply (rep.2 D C H j model).mp
    exact all y hy b hb (fun i hi =>
      (rep.2 d z z _ (pt i (pr.1.1 b hb i hi)).1).mpr (ok i hi))
  obtain ⟨U,hu⟩ := sep Z P (fun x => Spredicate E j x z) (by unfold Unary Spredicate; scdef)
  have inc : boolSubset E F U := by
    intro a ha
    have ap := (hP a).mpr (pr.1.1 a ha)
    obtain ⟨s,hs⟩ := two Z a a
    have eq x (hx : E x s) := or_self_iff.mp ((hs x).mp hx)
    have sub : boolSubset E s P := fun x hx => (eq x hx).symm ▸ ap
    have h := transferClause s sub (Complete.smallPair ctx a a hs) true a ha
      (fun i hi => ⟨a,(hs a).mpr (.inl rfl),((pt i (pr.1.1 a ha i hi)).2 a ap).mpr hi⟩)
    change ∃ x, E x s ∧ Spredicate E j x z at h
    obtain ⟨x,hx,h⟩ := h
    exact (hu a).mpr ⟨ap,eq x hx ▸ h⟩
  have subU : boolSubset E U P := fun a ha => ((hu a).mp ha).1
  suffices h : powerUltrafilter E X U ∧ kappaComplete E k X U from ⟨U,h.1,h.2,inc⟩
  refine extractUltra Z ac hk (fun a ha => (hP a).mp (subU a ha)) (inc X pr.1.2.1) ?_ ?_
  · intro a b ha hb
    have ap := (hP a).mpr ha
    have bp := (hP b).mpr (fun i hi => ((hb i).mp hi).1)
    obtain ⟨s,hs⟩ := two Z a b
    have sub : boolSubset E s P := fun x hx => ((hs x).mp hx).elim
      (fun e => e.symm ▸ ap) (fun e => e.symm ▸ bp)
    have h := transferClause s sub (Complete.smallPair ctx a b hs) true X pr.1.2.1 (by
      intro i hi
      by_cases ia : E i a
      · exact ⟨a,(hs a).mpr (.inl rfl),((pt i hi).2 a ap).mpr ia⟩
      exact ⟨b,(hs b).mpr (.inr rfl),((pt i hi).2 b bp).mpr ((hb i).mpr ⟨hi,ia⟩)⟩)
    change ∃ x, E x s ∧ Spredicate E j x z at h
    obtain ⟨x,hx,h⟩ := h
    have xu := (hu x).mpr ⟨sub x hx,h⟩
    exact ((hs x).mp hx).elim (fun e => .inl (e ▸ xu)) (fun e => .inr (e ▸ xu))
  · intro A au sm
    have sub : boolSubset E A P := fun x hx => subU x (au x hx)
    by_contra no
    have h := transferClause A sub sm false X pr.1.2.1 (by
      intro i hi
      change ¬ ∀ x, E x A → Spredicate E (atG E J i) x z
      exact fun ok => no ⟨i,hi,fun x hx => ((pt i hi).2 x (sub x hx)).mp (ok x hx)⟩)
    exact h (fun x hx => ((hu x).mp (au x hx)).2)

end
end JointFoundations.FND02.SC

namespace JointFoundations.FND02
open Core
theorem strongCompactness : Specs.JointFoundations.FND02.strongCompactness_type.{w} := by
  intro M _ E zfc k hk
  have Z : modelsZF E := fun σ h => zfc σ ((memZFC _).mpr (.inr h))
  have ac : Los.AC E := zfc _ ((memZFC _).mpr (.inl rfl))
  exact ⟨SC.forward Z ac hk,SC.backward Z ac hk⟩
end JointFoundations.FND02
