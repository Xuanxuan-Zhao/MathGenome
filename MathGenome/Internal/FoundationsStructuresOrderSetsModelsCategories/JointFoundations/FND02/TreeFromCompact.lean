import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.TreeFromCompact
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Infinitary
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Recursion Truth
open private cut realEval realGraph restrOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private memReal eqReal extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private Hartogs.ro Hartogs.rp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
open private realCard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private subsetBound from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SmallUnions
namespace Branch
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}

def Pred (E : M → M → Prop) (t r x p : M) :=
  E x t ∧ ∀ y, E y p ↔ E y t ∧ graphValue E r y x

def Level (E : M → M → Prop) (t r x a : M) :=
  isOrdSet E a ∧ ∃ p, Pred E t r x p ∧ ∃ f,
    graphOn E f p ∧
    (∀ u, E u a ↔ ∃ y, E y p ∧ graphValue E f y u) ∧
    (∀ u, E u a → ∀ y, E y p → ∀ z, E z p →
      graphValue E f y u → graphValue E f z u → y = z) ∧
    ∀ y, E y p → ∀ z, E z p → ∀ u, E u a → ∀ v, E v a →
      graphValue E f y u → graphValue E f z v → (graphValue E r y z ↔ E u v)

theorem rLevel (t r x a : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (Core.nodeLevel t r x a) s ↔
    Level E (s t) (s r) (s x) (s a) := by
  let _ := interpret E
  simp only [Core.nodeLevel, Core.treePredecessors, Core.relIso, Core.bijectionOn,
    Core.graphRel, Core.memRel, Core.relAt, Core.ball, Core.bex, univClause, existClause,
    Formula.realize_imp, Formula.realize_relabel, Formula.realize_inf, Formula.realize_iff,
    memReal, eqReal, realEval, realGraph, Hartogs.ro, Function.comp_def, Option.elim,
    Level, Pred, and_assoc, and_imp]

def Tree (E : M → M → Prop) (t r : M) :=
  (∀ p, E p r → ∃ x, E x t ∧ ∃ y, E y t ∧ kuratowski E x y p) ∧
  (∀ x, E x t → ¬graphValue E r x x) ∧
  (∀ x, E x t → ∀ y, E y t → ∀ z, E z t →
    graphValue E r x y → graphValue E r y z → graphValue E r x z) ∧
  ∀ x, E x t → ∃ p, Pred E t r x p ∧ minimalProperty E p r ∧
    (∀ y, E y p → ¬graphValue E r y y) ∧
    (∀ y, E y p → ∀ z, E z p → y = z ∨ graphValue E r y z ∨ graphValue E r z y) ∧
    ∀ y, E y p → ∀ z, E z p → ∀ w, E w p →
      graphValue E r y z → graphValue E r z w → graphValue E r y w

theorem rTree (t r : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (Core.isTree t r) s ↔ Tree E (s t) (s r) := by
  let _ := interpret E
  simp only [Core.isTree,Core.treeOrder,Core.treePredecessors,Core.relationOn,
    Core.strictWellOrderOn,Core.wellFoundedOn,Core.graphRel,Core.relAt,Core.empty,
    Core.subset,Core.ball,Core.bex,univClause,existClause,Formula.realize_imp,
    Formula.realize_relabel,Formula.realize_inf,Formula.realize_sup,Formula.realize_iff,
    Formula.realize_not,memReal,eqReal,Hartogs.rp,realEval,Function.comp_def,Option.elim,
    not_forall,Classical.not_not,Tree,Pred,minimalProperty,Omega.incl,and_assoc,or_assoc,and_imp]

def Height (E : M → M → Prop) (t r k : M) :=
  isOrdSet E k ∧ ∀ i, E i k ↔ ∃ x, E x t ∧ ∃ a, Level E t r x a ∧ (E i a ∨ i = a)

theorem rHeight (t r k : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (Core.treeHeight t r k) s ↔
    Height E (s t) (s r) (s k) := by
  let _ := interpret E
  simp only [Core.treeHeight,Core.ordinalLt,Core.bex,univClause,existClause,
    Formula.realize_inf,Formula.realize_sup,Formula.realize_iff,memReal,eqReal,Hartogs.ro,rLevel,
    Option.elim,Height]

variable {t r k x a i p : M}

theorem predLevel (H : modelsZF E) (tr : Tree E t r)
    (hp : Pred E t r x p) (hx : Level E t r x a) (hi : E i a) :
    ∃ y, E y p ∧ Level E t r y i := by
  obtain ⟨oa,q,hq,f,hf,ran,inj,iso⟩ := hx
  have : q = p := extSet H fun z => (hq.2 z).trans (hp.2 z).symm
  subst q
  obtain ⟨y,hy,fy⟩ := (ran i).mp hi
  obtain ⟨yt,yx⟩ := (hp.2 y).mp hy
  obtain ⟨b,hb,_⟩ := tr.2.2.2 y yt
  have sub (z) (hz : E z b) : E z p := by
    obtain ⟨zt,zy⟩ := (hb.2 z).mp hz
    exact (hp.2 z).mpr ⟨zt,tr.2.2.1 z zt y yt x hp.1 zy yx⟩
  obtain ⟨g,hg,_⟩ := existsRestriction E H f b
  have val := restrictedValue H hg
  refine ⟨y,hy,ordMember oa hi,b,hb,g,restrOn H hf sub hg,?_,?_,?_⟩
  · intro u
    constructor
    · intro hu
      have ua := oa.1 i hi u hu
      obtain ⟨z,hz,fz⟩ := (ran u).mp ua
      have zb := (hb.2 z).mpr ⟨((hp.2 z).mp hz).1,(iso z hz y hy u ua i hi fz fy).mpr hu⟩
      exact ⟨z,zb,(val z u).mpr ⟨zb,fz⟩⟩
    · rintro ⟨z,hz,gz⟩
      have fz := ((val z u).mp gz).2
      have ua := (ran u).mpr ⟨z,sub z hz,fz⟩
      exact (iso z (sub z hz) y hy u ua i hi fz fy).mp ((hb.2 z).mp hz).2
  · intro u hu z hz w hw gz gw
    exact inj u (oa.1 i hi u hu) z (sub z hz) w (sub w hw)
      ((val z u).mp gz).2 ((val w u).mp gw).2
  · intro z hz w hw u hu v hv gz gw
    exact iso z (sub z hz) w (sub w hw) u (oa.1 i hi u hu) v (oa.1 i hi v hv)
      ((val z u).mp gz).2 ((val w v).mp gw).2

def Layers (E : M → M → Prop) (t r k : M) :=
  ∀ i, E i k → ∃ l, (isOrdSet E i ∧ ∀ x, E x l ↔ Level E t r x i) ∧
    (∃ x, E x l) ∧ ∃ j, E j k ∧ isCardOf E l j

def Chain (E : M → M → Prop) (t r b : M) :=
  (∀ x, E x b → E x t) ∧ ∀ x, E x b → ∀ y, E y b →
    x = y ∨ graphValue E r x y ∨ graphValue E r y x

def Meets (E : M → M → Prop) (t r b s : M) :=
  ∀ i, E i s → ∃ x, E x b ∧ Level E t r x i

theorem localChain (H : modelsZF E) (ac : satisfies E choiceAx default)
    (tr : Tree E t r) (ok : isOrdSet E k) (reg : isCofinality E k k)
    (levels : Layers E t r k) {s : M} (sub : setIncl E s k) (small : Sshort E k s) :
    ∃ b, Chain E t r b ∧ Meets E t r b s := by
  obtain ⟨j,⟨_,⟨f,hf,ran,inj⟩,_⟩,hj⟩ := small
  obtain ⟨a,ha,bound⟩ := subsetBound H ac ok reg sub hj
    ⟨f,hf,fun u v h => (ran v).mpr ⟨u,h⟩,inj⟩
  obtain ⟨l,⟨_,hl⟩,⟨x,hx⟩,_⟩ := levels a ha
  have lev := (hl x).mp hx
  obtain ⟨p,hp,_,_,lin,_⟩ := tr.2.2.2 x lev.2.choose_spec.1.1
  exact ⟨p,⟨fun y hy => ((hp.2 y).mp hy).1,lin⟩,
    fun i hi => predLevel H tr hp lev (bound i hi)⟩

open Core.Inf
open private realSize from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison
open private Truth.countableSmall from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Infinitary

def Atom (E : M → M → Prop) (p n l x s b : M) :=
  ∃ z h q, graphValue E n x z ∧ graphValue E p z h ∧ Sargs E l x h q ∧
    (graphOn E q h ∧ (∀ y, E y s ↔ ∃ u, E u h ∧ graphValue E q u y) ∧
    ∀ y, E y s → ∀ u, E u h → ∀ v, E v h → graphValue E q u y ∧ graphValue E q v y → u = v) ∧
    setIncl E s b

theorem rAtom (p n l x s b : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (atomicNode p n l x s b) v ↔
    Atom E (v p) (v n) (v l) (v x) (v s) (v b) := by
  let _ := interpret E
  simp only [atomicNode,Atom,Core.bijectionOn,Core.subset,Core.ball,Core.bex,existClause,
    univClause, Formula.realize_inf,Formula.realize_iff,Formula.realize_imp,memReal,eqReal,
    realGraph,realEval,rargs,Option.elim,and_assoc,setIncl]

def Node (E : M → M → Prop) (f p v o l n b x s : M) :=
  (Sop0 E o x ∧ E x b ∧ (∀ y, ¬ E y s) ∧ ∃ z, graphValue E n x z ∧ E z v) ∨
  (Sop1 E o x ∧ E x b ∧ Atom E f n l x s b) ∨
  (¬ E x b ∧ ((Sop2 E o x ∧ Atom E p n l x s b) ∨
    (Sop3 E o x ∧ setIncl E s b ∧ ∃ y z, Sargs E l x y z ∧ ¬ y = z ∧
      ∀ u, E u s ↔ u = y ∨ u = z) ∨
    ((∀ y, E y s → ¬ E y b) ∧
      ((Sop4 E o x ∧ ∃ y, ∀ u, E u s ↔ u = y) ∨ Sop5 E o x ∨ Sop6 E o x ∨
      ((Sop7 E o x ∨ Sop8 E o x) ∧ (∃ y, ∀ u, E u s ↔ u = y) ∧
        ∃ z, graphValue E n x z ∧ setIncl E z v)))))

theorem rNode (f p v o l n b x s : α) (w : α → M) :
    @Formula.Realize L M (interpret E) α (node f p v o l n b x s) w ↔
    Node E (w f) (w p) (w v) (w o) (w l) (w n) (w b) (w x) (w s) := by
  let _ := interpret E
  simp only [node,Node,oneChild,Core.ball,Core.unordered,Core.empty,Core.subset,setIncl,existClause,
    univClause,Formula.realize_inf,Formula.realize_iff,Formula.realize_imp,Formula.realize_not,
    Formula.realize_sup,memReal,eqReal,realEval,rAtom,rargs,rop0,rop1,rop2,rop3,rop4,
    rop5,rop6,rop7,rop8,Option.elim,and_assoc,or_assoc,or_self]

def Expr (E : M → M → Prop) (k f p a r t v o l n b e : M) :=
  Ssignature E k f p ∧ Sshort E k v ∧ E t a ∧
  (∀ z, E z r → ∃ x, E x a ∧ ∃ y, E y a ∧ kuratowski E x y z) ∧
  Swf E a r ∧ (∀ x y z, graphValue E r x y ∧ graphValue E r x z → y = z) ∧
  (∃ w h, Omega.leastInductive E w ∧ Slayered E k a r t w h) ∧
  graphOn E o a ∧ graphOn E l a ∧ graphOn E n a ∧ graphOn E e a ∧ setIncl E b a ∧
  ∀ x, E x a → ∃ s u, Skids E a r x s ∧ Node E f p v o l n b x s ∧ graphValue E e x u ∧
    setIncl E u v ∧ (Sop0 E o x → ∀ z, graphValue E n x z → E z u) ∧
    ∀ y w, graphValue E r y x ∧ graphValue E e y w → ∀ z, E z w → E z u ∨
      ((Sop7 E o x ∨ Sop8 E o x) ∧ ∃ d, graphValue E n x d ∧ E z d)

set_option maxHeartbeats 800000 in
theorem rExpr (k f p a r t v o l n b e : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (expression k f p a r t v o l n b e) s ↔
    Expr E (s k) (s f) (s p) (s a) (s r) (s t) (s v) (s o) (s l) (s n) (s b) (s e) := by
  let _ := interpret E
  simp only [expression,Expr,scopeAt,Core.relationOn,Core.ball,Core.bex,Core.subset,setIncl,
    existClause,univClause,Formula.realize_inf,Formula.realize_imp,Formula.realize_sup,
    memReal,eqReal,Hartogs.rp,realEval,realGraph,rsignature,rshort,rwf,rOmega,rlayered,
    rkids,rNode,rop0,rop7,rop8,Option.elim,and_assoc]

def Code (E : M → M → Prop) (a r t v o l n b e z : M) :=
  ∃ z₁, kuratowski E a z₁ z ∧ ∃ z₂, kuratowski E r z₂ z₁ ∧
  ∃ z₃, kuratowski E t z₃ z₂ ∧ ∃ z₄, kuratowski E v z₄ z₃ ∧
  ∃ z₅, kuratowski E o z₅ z₄ ∧ ∃ z₆, kuratowski E l z₆ z₅ ∧
  ∃ z₇, kuratowski E n z₇ z₆ ∧ kuratowski E b e z₇

theorem rCode (a r t v o l n b e z : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (codeTree a r t v o l n b e z) s ↔
    Code E (s a) (s r) (s t) (s v) (s o) (s l) (s n) (s b) (s e) (s z) := by
  let _ := interpret E
  simp only [codeTree,Code,existClause,Formula.realize_inf,Hartogs.rp,Option.elim]

def Sentence (E : M → M → Prop) (k f p z : M) :=
  ∃ a r t v o l n b e u, Code E a r t v o l n b e z ∧ Expr E k f p a r t v o l n b e ∧
    ¬ E t b ∧ graphValue E e t u ∧ Omega.voidSet E u

def Holds (E : M → M → Prop) (z d c i j : M) :=
  ∃ a r t v o l n b e g, Code E a r t v o l n b e z ∧ Sevaluation E a r o l n v d c i j g ∧
    ∃ u, SholdsAt E g t u

set_option maxHeartbeats 800000 in
theorem rSentence (k f p z : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (sentence k f p z) s ↔
    Sentence E (s k) (s f) (s p) (s z) := by
  let _ := interpret E
  simp only [sentence,Sentence,Core.empty,Omega.voidSet,existClause,univClause,Formula.realize_inf,
    Formula.realize_not,memReal,rCode,rExpr,realEval,Option.elim,and_assoc]

set_option maxHeartbeats 800000 in
theorem rHolds (z d c i j : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (trueIn z d c i j) s ↔
    Holds E (s z) (s d) (s c) (s i) (s j) := by
  let _ := interpret E
  simp only [trueIn,Holds,existClause,Formula.realize_inf,rCode,revaluation,rholdsAt,
    Option.elim,and_assoc]

def Model (E : M → M → Prop) (f p h : M) :=
  ∃ d c i j, SstructureOn E f p d c i j ∧ ∀ z, E z h → Holds E z d c i j

theorem rModel (f p h : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (satisfiable f p h) s ↔
    Model E (s f) (s p) (s h) := by
  let _ := interpret E
  simp only [Model,satisfiable,existClause,univClause,Formula.realize_inf,
    Formula.realize_imp,memReal,rstructureOn,rHolds,Option.elim]

def Compact (E : M → M → Prop) (k : M) :=
  ∀ f p h, ((Ssignature E k f p ∧ ∀ z, E z h → Sentence E k f p z) ∧
    (Sshort E k h ∨ sameSize E h k) ∧
    (∀ u, setIncl E u h ∧ Sshort E k u → Model E f p u)) → Model E f p h

theorem compactOf (s : α → M) (k : α) (h : satisfies E (weaklyCompact k) s) :
    isInitial E (s k) ∧ (∃ w, E w (s k) ∧ Omega.leastInductive E w) ∧
    isCofinality E (s k) (s k) ∧ Compact E (s k) := by
  let _ := interpret E
  simp only [Core.satisfies,weaklyCompact,Core.stronglyInaccessible,Core.uncountableRegular,
    Core.bex,localModels,theory,Core.subset,Core.ball,existClause,univClause,Formula.realize_inf,
    Formula.realize_sup,Formula.realize_imp,memReal,rOmega,rsignature,rSentence,rModel,rshort,
    realSize,Option.elim] at h
  obtain ⟨⟨⟨reg,w⟩,_⟩,comp⟩ := h
  obtain ⟨ic,cf⟩ := (cofinalRealize E s k k).2.2.mp reg
  exact ⟨((sizeRealize E s k k).2.2.2.mp ic).1,w,cf,fun f p h a => comp f p h ⟨⟨a.1,a.2.1⟩,a.2.2⟩⟩

theorem treePropertyOf (s : α → M) (k : α)
    (get : ∀ t r, Tree E t r → Height E t r (s k) → Layers E t r (s k) →
      ∃ b, Chain E t r b ∧ Meets E t r b (s k)) :
    satisfies E (Core.treeProperty k) s := by
  let _ := interpret E
  simp only [Core.satisfies,Core.treeProperty,Core.kappaTree,Core.treeLevel,Core.empty,
    Core.cofinalBranch,Core.treeChain,Core.subset,Core.ball,Core.bex,existClause,univClause,
    Formula.realize_inf,Formula.realize_sup,Formula.realize_imp,Formula.realize_not,
    Formula.realize_iff,memReal,eqReal,realEval,rHeight,rTree,rLevel,realCard,Hartogs.ro,
    Option.elim,not_forall,Classical.not_not,and_assoc,or_assoc]
  rintro t r ⟨_,tr,ht,levels⟩
  simp only [Layers,and_assoc] at get
  obtain ⟨b,⟨sub,lin⟩,meet⟩ := get t r tr ht levels
  exact ⟨b,tr,sub,lin,s k,ht,meet⟩

open private two from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

theorem constantGraph (H : modelsZF E) (a y : M) :
    ∃ f, graphOn E f a ∧ ∀ x z, graphValue E f x z ↔ E x a ∧ z = y := by
  let q : Form (Option (Option (Fin 1))) := Core.eq none (some (some 0))
  have h (x z) : instanceRel E q (fun _ => y) x z ↔ z = y := Iff.rfl
  obtain ⟨f,hf,_⟩ := exactGraph E H q (fun _ => y) a
    (fun x _ => ⟨y,(h x y).mpr rfl,fun z hz => (h x z).mp hz⟩)
  exact ⟨f,hf.1,fun x z => (hf.2 x z).trans (and_congr_right fun _ => h x z)⟩

variable {b u h z f : M}

omit [Nonempty M] in
theorem blank (he : Omega.voidSet E z) : graphOn E z z := by
  have no (x y) : ¬graphValue E z x y := fun ⟨w,hw,_⟩ => he w hw
  exact ⟨⟨fun x => iff_of_false (he x) (fun ⟨y,hy⟩ => no x y hy),
    fun x hx => (he x hx).elim⟩,fun x hx => (he x hx).elim⟩

def Alphabet (E : M → M → Prop) (t z p : M) :=
  graphOn E p t ∧ ∀ x y, graphValue E p x y ↔ E x t ∧ y = z

theorem interpretSubset (H : modelsZF E) (he : Omega.voidSet E z)
    (ap : Alphabet E t z p) (sub : setIncl E b t) :
    ∃ d j, SstructureOn E z p d z z j ∧ ∀ x, Spredicate E j x z ↔ E x b := by
  obtain ⟨d,hd⟩ := two H z z
  have zd := (hd z).mpr (.inl rfl)
  obtain ⟨j,hj,val⟩ := constantGraph H b d
  refine ⟨d,j,⟨zd,⟨z,blank he,fun x hx => (he x hx).elim⟩,
    ⟨b,hj,fun x hx => ⟨z,(ap.2 x z).mpr ⟨sub x hx,rfl⟩⟩⟩,?_,?_⟩,?_⟩
  · rintro x l g ⟨hxl,_⟩
    exact (he x (dom (blank he) hxl)).elim
  · rintro x l g ⟨hxl,hxg⟩ v hv
    have el := ((ap.2 x l).mp hxl).2
    subst l
    have eg := ((val x g).mp hxg).2
    subst g
    have : v = z := ((hd v).mp hv).elim id id
    subst v
    exact ⟨blank he,fun x y xy => (he x (dom (blank he) xy)).elim⟩
  · intro x
    exact ⟨fun ⟨_,hx,_⟩ => dom hj hx,fun hx => ⟨d,(val x d).mpr ⟨hx,rfl⟩,zd⟩⟩

open private selfCard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences

def Apart (E : M → M → Prop) (t r x y : M) :=
  E x t ∧ E y t ∧ ¬ (x = y ∨ graphValue E r x y ∨ graphValue E r y x)

def Positive (E : M → M → Prop) (t r z p a q : M) :=
  ∀ d c i j, SstructureOn E z p d c i j →
    (Holds E q d c i j ↔ ∃ x, Level E t r x a ∧ Spredicate E j x z)

def Negative (E : M → M → Prop) (z p x y q : M) :=
  ∀ d c i j, SstructureOn E z p d c i j →
    (Holds E q d c i j ↔ ¬ (Spredicate E j x z ∧ Spredicate E j y z))

/-- f indexes the positive sentences by level. The negative sentences
need no indexing in the small-subtheory argument. -/
structure Encoding (E : M → M → Prop) (t r k z p h f : M) : Prop where
  sentences : ∀ q, E q h → Sentence E k z p q
  bound : injectsInto E h k
  index : graphOn E f k
  distinct : ∀ a b q, graphValue E f a q → graphValue E f b q → a = b
  pos : ∀ a q, graphValue E f a q → E q h ∧ Positive E t r z p a q
  neg : ∀ x y, Apart E t r x y → ∃ q, E q h ∧ Negative E z p x y q
  cases : ∀ q, E q h → (∃ a, graphValue E f a q) ∨
    ∃ x y, Apart E t r x y ∧ Negative E z p x y q

theorem smallLevels (H : modelsZF E) (ac : satisfies E choiceAx default)
    (hk : isInitial E k) (enc : Encoding E t r k z p h f) (sm : Sshort E k u) :
    ∃ s, setIncl E s k ∧ Sshort E k s ∧ ∀ a q, graphValue E f a q → E q u → E a s := by
  obtain ⟨s,hs⟩ := cut H k (fun a => ∃ q, E q u ∧ graphValue E f a q) (k := 2)
    (Core.bex (some 0) (Core.eval (some (some 1)) (some none) none)) ![u,f] (by
      intro x
      let _ := interpret E
      simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal,realEval,Option.elim]
      exact Iff.rfl)
  have sub : setIncl E s k := fun x hx => ((hs x).mp hx).1
  obtain ⟨g,hg,_⟩ := existsRestriction E H f s
  have val := restrictedValue H hg
  have inj : injectsInto E s u := by
    refine ⟨g,restrOn H enc.index sub hg,?_,fun x y q hx hy =>
      enc.distinct _ _ _ ((val x q).mp hx).2 ((val y q).mp hy).2⟩
    intro a q ha
    obtain ⟨as',aq⟩ := (val a q).mp ha
    obtain ⟨w,wu,aw⟩ := ((hs a).mp as').2
    exact uniq enc.index aw aq ▸ wu
  obtain ⟨l,hl,lk⟩ := sm
  exact ⟨s,sub,Truth.countableSmall H ac hk lk (injectionTrans H inj (sizeInjections H hl.2.1).1),
    fun a q aq qu => (hs a).mpr ⟨dom enc.index aq,q,qu,aq⟩⟩

theorem smallModel (H : modelsZF E) (ac : satisfies E choiceAx default)
    (hk : isInitial E k) (reg : isCofinality E k k)
    (tr : Tree E t r) (levels : Layers E t r k)
    (he : Omega.voidSet E z) (ap : Alphabet E t z p) (enc : Encoding E t r k z p h f)
    (sub : setIncl E u h) (sm : Sshort E k u) : Model E z p u := by
  obtain ⟨s,sk,ss,keep⟩ := smallLevels H ac hk enc sm
  obtain ⟨b,ch,meet⟩ := localChain H ac tr hk.1 reg levels sk ss
  obtain ⟨d,j,str,truth⟩ := interpretSubset H he ap ch.1
  refine ⟨d,z,z,j,str,fun q qu => ?_⟩
  rcases enc.cases q (sub q qu) with ⟨a,aq⟩ | ⟨x,y,apart,neg⟩
  · obtain ⟨x,xb,xl⟩ := meet a (keep a q aq qu)
    exact ((enc.pos a q aq).2 d z z j str).mpr ⟨x,xl,(truth x).mpr xb⟩
  · exact (neg d z z j str).mpr fun hxy =>
      apart.2.2 (ch.2 x ((truth x).mp hxy.1) y ((truth y).mp hxy.2))

theorem extract (H : modelsZF E) (enc : Encoding E t r k z p h f) (m : Model E z p h) :
    ∃ b, Chain E t r b ∧ Meets E t r b k := by
  obtain ⟨d,c,i,j,str,all⟩ := m
  obtain ⟨b,hb⟩ := cut H t (fun x => Spredicate E j x z) (k := 2)
    (predicate (some 0) none (some 1)) ![j,z] (by
      intro x
      simp only [Core.satisfies,rpredicate]
      exact Iff.rfl)
  refine ⟨b,⟨fun x hx => ((hb x).mp hx).1,?_⟩,?_⟩
  · intro x hx y hy
    obtain ⟨xt,tx⟩ := (hb x).mp hx
    obtain ⟨yt,ty⟩ := (hb y).mp hy
    by_contra bad
    obtain ⟨q,qh,neg⟩ := enc.neg x y ⟨xt,yt,bad⟩
    exact (neg d c i j str).mp (all q qh) ⟨tx,ty⟩
  · intro a ha
    obtain ⟨q,aq,_⟩ := enc.index.1.2 a ha
    obtain ⟨qh,pos⟩ := enc.pos a q aq
    obtain ⟨x,xl,tx⟩ := (pos d c i j str).mp (all q qh)
    exact ⟨x,(hb x).mpr ⟨xl.2.choose_spec.1.1,tx⟩,xl⟩

theorem branchOfEncoding (H : modelsZF E) (ac : satisfies E choiceAx default)
    (hk : isInitial E k) (reg : isCofinality E k k) (comp : Compact E k)
    (tr : Tree E t r) (levels : Layers E t r k)
    (he : Omega.voidSet E z) (zk : E z k) (ap : Alphabet E t z p)
    (enc : Encoding E t r k z p h f) :
    ∃ b, Chain E t r b ∧ Meets E t r b k := by
  have sig : Ssignature E k z p :=
    ⟨⟨z,blank he,fun x _ hx => (he x (dom (blank he) hx)).elim⟩,
     ⟨t,ap.1,fun x y hxy => ((ap.2 x y).mp hxy).2.symm ▸ zk⟩⟩
  obtain ⟨l,⟨hl,_⟩,_⟩ := cardinalExists E H ac h
  have cmp := cardinalComparison E H h k l k hl (selfCard H hk)
  refine extract H enc (comp z p h ⟨⟨sig,enc.sentences⟩,?_,fun _ hu =>
    smallModel H ac hk reg tr levels he ap enc hu.1 hu.2⟩)
  rcases cmp.1.mp enc.bound with lt|eq
  · exact .inl ⟨l,hl,lt⟩
  · exact .inr (cmp.2.mpr eq)

theorem hasLevel (H : modelsZF E) (tr : Tree E t r) (ht : Height E t r k)
    (hx : E x t) : ∃ a, E a k ∧ Level E t r x a := by
  obtain ⟨p,hp,wf,irr,lin,trans⟩ := tr.2.2.2 x hx
  obtain ⟨a,f,oa,⟨hf,_,_,_,ran,inj,iso⟩,_⟩ := ordinalOrderType E H p r wf irr lin trans
  have lev : Level E t r x a := by
    refine ⟨oa,p,hp,f,hf,fun u => (ran u).trans ?_,
      fun u _ y _ z _ h g => inj y z u h g,fun y _ z _ u _ v _ => iso y z u v⟩
    exact exists_congr fun _ => ⟨fun h => ⟨dom hf h,h⟩,And.right⟩
  exact ⟨a,(ht.2 a).mpr ⟨x,hx,a,lev,.inr rfl⟩,lev⟩

theorem levelGraph (H : modelsZF E) (levels : Layers E t r k) :
    ∃ g, graphOn E g k ∧ ∀ a l, graphValue E g a l ↔
      E a k ∧ ∀ x, E x l ↔ Level E t r x a := by
  let q : Form (Option (Option (Fin 2))) :=
    univ ((Core.mem none (some none)).iff
      (Core.nodeLevel (some (some (some 0))) (some (some (some 1))) none (some (some none))))
  have val (a l) : instanceRel E q ![t,r] a l ↔ ∀ x, E x l ↔ Level E t r x a := by
    let _ := interpret E
    simp only [instanceRel,q,Core.satisfies,univClause,Formula.realize_iff,memReal,rLevel,Option.elim]
    exact Iff.rfl
  have tot (a) (ha : E a k) : ∃! l, instanceRel E q ![t,r] a l := by
    obtain ⟨l,⟨_,hl⟩,_⟩ := levels a ha
    exact ⟨l,(val a l).mpr hl,fun m hm =>
      extSet H fun x => ((val a m).mp hm x).trans (hl x).symm⟩
  obtain ⟨g,⟨hg,h⟩,_⟩ := exactGraph E H q ![t,r] k tot
  exact ⟨g,hg,fun a l => (h a l).trans (and_congr_right fun _ => val a l)⟩

variable {w : M}

theorem treeBound (H : modelsZF E) (ac : satisfies E choiceAx default)
    (hk : isInitial E k) (ow : Omega.leastInductive E w) (wk : E w k)
    (tr : Tree E t r) (ht : Height E t r k) (levels : Layers E t r k) :
    injectsInto E t k := by
  obtain ⟨g,hg,val⟩ := levelGraph H levels
  have each (a l) (ag : graphValue E g a l) : injectsInto E l k := by
    obtain ⟨ak,hl⟩ := (val a l).mp ag
    obtain ⟨m,⟨_,hm⟩,_,j,jk,mc⟩ := levels a ak
    have : m = l := extSet H fun x => (hm x).trans (hl x).symm
    subst m
    exact injectionTrans H (sizeInjections H mc.2.1).1 (inclusionInjection H (hk.1.1 j jk))
  obtain ⟨u,hu,inj⟩ := boundedUnion E H ac k w hk ow (hk.1.1 w wk) k g hg
    (inclusionInjection H (fun _ h => h)) each
  apply injectionTrans H _ inj
  apply inclusionInjection H
  intro x hx
  obtain ⟨a,ha,lev⟩ := hasLevel H tr ht hx
  obtain ⟨l,al,_⟩ := hg.1.2 a ha
  exact (hu x).mpr ⟨a,l,al,(((val a l).mp al).2 x).mpr lev⟩

open private Arithmetic.uniform from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02

theorem rangeBound (H : modelsZF E) (ac : satisfies E choiceAx default)
    (hf : graphOn E f a) (ran : isRange E f b) : injectsInto E b a := by
  obtain ⟨g,hg,h⟩ := Arithmetic.uniform H ac b a (fun y x => graphValue E f x y)
    (n := 1) (Core.eval (some (some 0)) none (some none)) (fun _ => f)
    (fun _ _ => realEval _ _ _ _) (by
      intro y hy
      obtain ⟨x,hx⟩ := (ran y).mp hy
      exact ⟨x,dom hf hx,hx⟩)
  exact ⟨g,hg,fun y x h' => (h y x h').1,
    fun y z x hy hz => uniq hf (h y x hy).2 (h z x hz).2⟩

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))

theorem binaryBound (H : modelsZF E) (ac : satisfies E choiceAx default)
    (hk : isInitial E k) (ow : Omega.leastInductive E w) (wk : E w k)
    (ia : injectsInto E a k) (ib : injectsInto E b k) :
    ∃ h, (∀ q, E q h ↔ E q a ∨ E q b) ∧ injectsInto E h k := by
  obtain ⟨z,zw,hz⟩ := ow.1.1
  obtain ⟨y,yw,hy⟩ := ow.1.2 z zw
  have zy : z ≠ y := fun e => hz z (e.symm ▸ (hy z).mpr (.inr rfl))
  obtain ⟨s,hs⟩ := two H z y
  have sub : setIncl E s k := by
    intro x hx
    apply hk.1.1 w wk
    rcases (hs x).mp hx with rfl|rfl
    · exact zw
    · exact yw
  let R (x u : M) := (x = z ∧ u = a) ∨ (x = y ∧ u = b)
  let q : Form (Option (Option (Fin 4))) :=
    (Core.eq v1 (↑₂ 0) ⊓ Core.eq v0 (↑₂ 1)) ⊔ (Core.eq v1 (↑₂ 2) ⊓ Core.eq v0 (↑₂ 3))
  have val (x u) : instanceRel E q ![z,a,y,b] x u ↔ R x u := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,q,Formula.realize_sup,Formula.realize_inf,eqReal]
    exact Iff.rfl
  have tot (x) (hx : E x s) : ∃! u, instanceRel E q ![z,a,y,b] x u := by
    simp only [val,R]
    rcases (hs x).mp hx with e|e
    · simp [e,zy]
    · simp [e,Ne.symm zy]
  obtain ⟨g,⟨hg,gv⟩,_⟩ := exactGraph E H q ![z,a,y,b] s tot
  have each (x u) (h : graphValue E g x u) : injectsInto E u k := by
    rcases (val x u).mp ((gv x u).mp h).2 with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact ia
    · exact ib
  obtain ⟨h,hh,bnd⟩ := boundedUnion E H ac k w hk ow (hk.1.1 w wk) s g hg
    (inclusionInjection H sub) each
  refine ⟨h,fun u => (hh u).trans ?_,bnd⟩
  constructor
  · rintro ⟨x,l,xl,ul⟩
    rcases (val x l).mp ((gv x l).mp xl).2 with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact .inl ul
    · exact .inr ul
  · rintro (ua|ub)
    · exact ⟨z,a,(gv z a).mpr ⟨(hs z).mpr (.inl rfl),(val z a).mpr (.inl ⟨rfl,rfl⟩)⟩,ua⟩
    · exact ⟨y,b,(gv y b).mpr ⟨(hs y).mpr (.inr rfl),(val y b).mpr (.inr ⟨rfl,rfl⟩)⟩,ub⟩

def Pairs (E : M → M → Prop) (t r s : M) :=
  ∀ q, E q s ↔ ∃ x y, Apart E t r x y ∧ kuratowski E x y q

theorem apartPairs (H : modelsZF E) (ac : satisfies E choiceAx default)
    (hk : isInitial E k) (ow : Omega.leastInductive E w) (wk : E w k)
    (it : injectsInto E t k) : ∃ s, Pairs E t r s ∧ injectsInto E s k := by
  obtain ⟨u,hu,_⟩ := existsProduct E H t t
  obtain ⟨v,hv,cv⟩ := infiniteSquare E H ac k w hk ow (hk.1.1 w wk)
  have iu := injectionTrans H (Arithmetic.squareMap H hu hv it) (sizeInjections H cv.2.1).1
  obtain ⟨s,hs⟩ := cut H u (fun q => ∃ x y, kuratowski E x y q ∧
    ¬ (x = y ∨ graphValue E r x y ∨ graphValue E r y x)) (k := 1)
    (exist (exist (Core.pair v1 v0 v2 ⊓
      (Core.eq v1 v0 ⊔ Core.eval (↑₃ 0) v1 v0 ⊔ Core.eval (↑₃ 0) v0 v1).not))) (fun _ => r)
    (by
      intro q
      let _ := interpret E
      simp only [Core.satisfies,existClause,Formula.realize_inf,Formula.realize_sup,
        Formula.realize_not,eqReal,realEval,Hartogs.rp,Option.elim,or_assoc])
  refine ⟨s,fun q => (hs q).trans ?_,injectionTrans H
    (inclusionInjection H (fun x hx => ((hs x).mp hx).1)) iu⟩
  constructor
  · rintro ⟨qu,x,y,xy,no⟩
    obtain ⟨a,haT,b,bt,ab⟩ := (hu q).mp qu
    obtain ⟨rfl,rfl⟩ := Arithmetic.coords H ab xy
    exact ⟨a,b,⟨haT,bt,no⟩,ab⟩
  · rintro ⟨x,y,⟨xt,yt,no⟩,xy⟩
    exact ⟨(hu q).mpr ⟨x,xt,y,yt,xy⟩,x,y,xy,no⟩

def LevelCodes (E : M → M → Prop) (t r k z p f : M) :=
  graphOn E f k ∧ (∀ a b q, graphValue E f a q → graphValue E f b q → a = b) ∧
  ∀ a q, graphValue E f a q → Sentence E k z p q ∧ Positive E t r z p a q

def PairCodes (E : M → M → Prop) (k z p s g : M) :=
  graphOn E g s ∧ ∀ u q x y, graphValue E g u q → kuratowski E x y u →
    Sentence E k z p q ∧ Negative E z p x y q

theorem assemble (H : modelsZF E) (ac : satisfies E choiceAx default)
    (hk : isInitial E k) (ow : Omega.leastInductive E w) (wk : E w k)
    {s g : M} (pairs : Pairs E t r s) (si : injectsInto E s k)
    (pos : LevelCodes E t r k z p f) (neg : PairCodes E k z p s g) :
    ∃ h, Encoding E t r k z p h f := by
  obtain ⟨a,ha,_⟩ := existsRange E H f
  obtain ⟨b,hb,_⟩ := existsRange E H g
  obtain ⟨h,hh,bnd⟩ := binaryBound H ac hk ow wk (rangeBound H ac pos.1 ha)
    (injectionTrans H (rangeBound H ac neg.1 hb) si)
  have pair (q) (qb : E q b) : Sentence E k z p q ∧
      ∃ x y, Apart E t r x y ∧ Negative E z p x y q := by
    obtain ⟨u,uq⟩ := (hb q).mp qb
    obtain ⟨x,y,ap,xy⟩ := (pairs u).mp (dom neg.1 uq)
    obtain ⟨sent,sem⟩ := neg.2 u q x y uq xy
    exact ⟨sent,x,y,ap,sem⟩
  refine ⟨h,?_,bnd,pos.1,pos.2.1,?_,?_,?_⟩
  · intro q qh
    rcases (hh q).mp qh with qa|qb
    · obtain ⟨i,iq⟩ := (ha q).mp qa
      exact (pos.2.2 i q iq).1
    · exact (pair q qb).1
  · exact fun i q iq => ⟨(hh q).mpr (.inl ((ha q).mpr ⟨i,iq⟩)),(pos.2.2 i q iq).2⟩
  · intro x y ap
    obtain ⟨u,xy,_⟩ := pairExists E H x y
    obtain ⟨q,uq,_⟩ := neg.1.1.2 u ((pairs u).mpr ⟨x,y,ap,xy⟩)
    exact ⟨q,(hh q).mpr (.inr ((hb q).mpr ⟨u,uq⟩)),(neg.2 u q x y uq xy).2⟩
  · exact fun q qh => ((hh q).mp qh).imp (ha q).mp (fun qb => (pair q qb).2)

open private Truth.tagNe Truth.numUnique Truth.numLess from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Infinitary
open private graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

variable {o l n d c j g y v e q : M}

theorem excludeTag (H : modelsZF E) (ho : graphOn E o a) {i j : ℕ} (ne : i ≠ j)
    (op : ∃ z, Num E i z ∧ Stag E o x z) :
    ¬ ∃ z, Num E j z ∧ Stag E o x z := by
  intro other
  rcases Nat.lt_or_gt_of_ne ne with lt|gt
  · exact Truth.tagNe H ho lt op other
  · exact Truth.tagNe H ho gt other op

theorem clause2 (H : modelsZF E) (ho : graphOn E o a) (op : Sop2 E o x) :
    Sclause E o l n d c i j b x g u y ↔ SrelCase E l n d j g x u := by
  simp only [Sclause,Sop0,Sop1,Sop2,Sop3,Sop4,Sop5,Sop6,Sop7,Sop8] at *
  simp only [excludeTag H ho (i := 2) (j := 0) (by decide) op,
    excludeTag H ho (i := 2) (j := 1) (by decide) op,
    op,
    excludeTag H ho (i := 2) (j := 3) (by decide) op,
    excludeTag H ho (i := 2) (j := 4) (by decide) op,
    excludeTag H ho (i := 2) (j := 5) (by decide) op,
    excludeTag H ho (i := 2) (j := 6) (by decide) op,
    excludeTag H ho (i := 2) (j := 7) (by decide) op,
    excludeTag H ho (i := 2) (j := 8) (by decide) op,false_and,false_or,or_false,true_and]

theorem clause4 (H : modelsZF E) (ho : graphOn E o a) (op : Sop4 E o x) :
    Sclause E o l n d c i j b x g u y ↔ ¬ ∃ v, SholdsAt E g v u := by
  simp only [Sclause,Sop0,Sop1,Sop2,Sop3,Sop4,Sop5,Sop6,Sop7,Sop8] at *
  simp only [excludeTag H ho (i := 4) (j := 0) (by decide) op,
    excludeTag H ho (i := 4) (j := 1) (by decide) op,
    excludeTag H ho (i := 4) (j := 2) (by decide) op,
    excludeTag H ho (i := 4) (j := 3) (by decide) op,
    op,
    excludeTag H ho (i := 4) (j := 5) (by decide) op,
    excludeTag H ho (i := 4) (j := 6) (by decide) op,
    excludeTag H ho (i := 4) (j := 7) (by decide) op,
    excludeTag H ho (i := 4) (j := 8) (by decide) op,false_and,false_or,or_false,true_and]

theorem clause5 (H : modelsZF E) (ho : graphOn E o a) (op : Sop5 E o x) :
    Sclause E o l n d c i j b x g u y ↔ ∀ v, (∃ m, graphValue E g v m) → SholdsAt E g v u := by
  simp only [Sclause,Sop0,Sop1,Sop2,Sop3,Sop4,Sop5,Sop6,Sop7,Sop8] at *
  simp only [excludeTag H ho (i := 5) (j := 0) (by decide) op,
    excludeTag H ho (i := 5) (j := 1) (by decide) op,
    excludeTag H ho (i := 5) (j := 2) (by decide) op,
    excludeTag H ho (i := 5) (j := 3) (by decide) op,
    excludeTag H ho (i := 5) (j := 4) (by decide) op,
    op,
    excludeTag H ho (i := 5) (j := 6) (by decide) op,
    excludeTag H ho (i := 5) (j := 7) (by decide) op,
    excludeTag H ho (i := 5) (j := 8) (by decide) op,false_and,false_or,or_false,true_and]

theorem clause6 (H : modelsZF E) (ho : graphOn E o a) (op : Sop6 E o x) :
    Sclause E o l n d c i j b x g u y ↔ ∃ v, SholdsAt E g v u := by
  simp only [Sclause,Sop0,Sop1,Sop2,Sop3,Sop4,Sop5,Sop6,Sop7,Sop8] at *
  simp only [excludeTag H ho (i := 6) (j := 0) (by decide) op,
    excludeTag H ho (i := 6) (j := 1) (by decide) op,
    excludeTag H ho (i := 6) (j := 2) (by decide) op,
    excludeTag H ho (i := 6) (j := 3) (by decide) op,
    excludeTag H ho (i := 6) (j := 4) (by decide) op,
    excludeTag H ho (i := 6) (j := 5) (by decide) op,
    op,
    excludeTag H ho (i := 6) (j := 7) (by decide) op,
    excludeTag H ho (i := 6) (j := 8) (by decide) op,false_and,false_or,or_false,true_and]

theorem zeroGraph (H : modelsZF E) (hz : Omega.voidSet E z) (hf : graphOn E f z) :
    f = z := graphExt H hf (blank hz) fun x _ =>
  iff_of_false (fun h => hz x (dom hf h)) (fun h => hz x (dom (blank hz) h))

omit [Nonempty M] in
theorem emptyTuple (hz : Omega.voidSet E z) : Stuple E z d z :=
  ⟨blank hz,fun x _ h => (hz x (dom (blank hz) h)).elim⟩

theorem atomTruth (H : modelsZF E) (hz : Omega.voidSet E z) (hl : graphOn E l a)
    (hn : graphOn E n a) (args0 : Sargs E l x z z) (name : graphValue E n x y) :
    SrelCase E l n d j g x u ↔ Spredicate E j y z := by
  constructor
  · rintro ⟨h,q',v',y',⟨m,hm,pm⟩,inp,nm,pr⟩
    obtain ⟨m',hm',pm'⟩ := args0
    have hh := ((pairEquality E H _ _ _ _ _ _ pm pm').mp (uniq hl hm hm')).1
    subst h
    cases zeroGraph H hz inp.1.1
    cases uniq hn nm name
    exact pr
  · intro pr
    exact ⟨z,z,z,y,args0,⟨emptyTuple hz,fun t _ _ h => (hz t (dom (blank hz) h.1)).elim⟩,name,pr⟩

theorem evalAt (H : modelsZF E) (_hc : E c d) (ev : Sevaluation E a r o l n v d c i j f)
    (hx : E x a) (hu : Stuple E v d u) :
    ∃ s g b, Skids E a r x s ∧ isRestriction E f s g ∧
      (SholdsAt E f x u ↔ ∃ y, E y d ∧ Sclause E o l n d c i j b x g u y) := by
  obtain ⟨b,w,hb,rect,tab⟩ := ev
  obtain ⟨s,g,m,hs,hg,hm,step⟩ := tab.2 x hx
  refine ⟨s,g,b,hs,hg,?_⟩
  have read := fun y (hy : E y d) => computation H rect tab.1 hm step ((hb u).mpr hu) hy
  constructor
  · rintro ⟨y,hy⟩
    have yd := bounded H rect tab x u y hy
    exact ⟨y,yd,(read y yd).mp hy⟩
  · rintro ⟨y,yd,cl⟩
    exact ⟨y,(read y yd).mpr cl⟩

theorem restrictedHolds (H : modelsZF E) (hr : isRestriction E f b g) :
    SholdsAt E g x u ↔ E x b ∧ SholdsAt E f x u := by
  simp only [SholdsAt,restrictedRead H hr,exists_and_left]

theorem rootTruth (H : modelsZF E) (hc : E c d) (ev : Sevaluation E a r o l n v d c i j f)
    (hx : E x a) (hu : Stuple E v d u) (ho : graphOn E o a) (op : Sop6 E o x) :
    SholdsAt E f x u ↔ ∃ y, (E y a ∧ graphValue E r y x) ∧ SholdsAt E f y u := by
  obtain ⟨s,g,b,hs,hg,iff⟩ := evalAt H hc ev hx hu
  rw [iff]
  unfold Skids at hs
  simp only [clause6 H ho op, restrictedHolds H hg,hs]
  exact ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨c,hc,h⟩⟩

theorem unaryTruth (H : modelsZF E) (hc : E c d) (ev : Sevaluation E a r o l n v d c i j f)
    (hx : E x a) (hu : Stuple E v d u) (ho : graphOn E o a)
    (onlyChild : ∀ t, E t a ∧ graphValue E r t x ↔ t = y) :
    (Sop4 E o x → (SholdsAt E f x u ↔ ¬ SholdsAt E f y u)) ∧
    (Sop5 E o x → (SholdsAt E f x u ↔ SholdsAt E f y u)) := by
  have hf := ev.choose_spec.choose_spec.2.2.1
  obtain ⟨s,g,b,hs,hg,iff⟩ := evalAt H hc ev hx hu
  have ys := (hs y).mpr ((onlyChild y).mpr rfl)
  rw [iff]
  constructor
  · intro op
    unfold Skids at hs
    simp only [clause4 H ho op,restrictedHolds H hg,hs,onlyChild,exists_eq_left]
    exact ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨c,hc,h⟩⟩
  · intro op
    simp only [clause5 H ho op]
    constructor
    · rintro ⟨_,_,all⟩
      obtain ⟨m,hm,_⟩ := hf.1.2 y ((onlyChild y).mpr rfl).1
      exact ((restrictedHolds H hg).mp (all y ⟨m,(restrictedValue H hg y m).mpr ⟨ys,hm⟩⟩)).2
    · intro h
      refine ⟨c,hc,?_⟩
      rintro t ⟨m,hm⟩
      have ts := ((restrictedValue H hg t m).mp hm).1
      have ty := (onlyChild t).mp ((hs t).mp ts)
      exact (restrictedHolds H hg).mpr ⟨ts,ty.symm ▸ h⟩

theorem holdsCode (H : modelsZF E) (hz : Omega.voidSet E z)
    (code : Code E a r t z o l n z e q) (wf : Swf E a r)
    (P : Prop) (sem : ∀ f, Sevaluation E a r o l n z d c i j f → (SholdsAt E f t z ↔ P)) :
    Holds E q d c i j ↔ P := by
  constructor
  · rintro ⟨A,R,T,V,O,L',N,B,D,F,cod,ev,u,hu⟩
    obtain ⟨z₁,h₁,z₂,h₂,z₃,h₃,z₄,h₄,z₅,h₅,z₆,h₆,z₇,h₇,h₈⟩ := code
    obtain ⟨w₁,g₁,w₂,g₂,w₃,g₃,w₄,g₄,w₅,g₅,w₆,g₆,w₇,g₇,g₈⟩ := cod
    obtain ⟨rfl,rfl⟩ := Arithmetic.coords H h₁ g₁
    obtain ⟨rfl,rfl⟩ := Arithmetic.coords H h₂ g₂
    obtain ⟨rfl,rfl⟩ := Arithmetic.coords H h₃ g₃
    obtain ⟨rfl,rfl⟩ := Arithmetic.coords H h₄ g₄
    obtain ⟨rfl,rfl⟩ := Arithmetic.coords H h₅ g₅
    obtain ⟨rfl,rfl⟩ := Arithmetic.coords H h₆ g₆
    obtain ⟨rfl,rfl⟩ := Arithmetic.coords H h₇ g₇
    obtain ⟨rfl,rfl⟩ := Arithmetic.coords H h₈ g₈
    apply (sem F ev).mp
    obtain ⟨b,w,hb,rect,tab⟩ := ev
    obtain ⟨y,m,hm,v,hv,hp⟩ := hu
    obtain ⟨s,g,m',_,_,hm',step⟩ := tab.2 t (dom tab.1 hm)
    cases uniq tab.1 hm hm'
    obtain ⟨u',ub,y',_,hp'⟩ := (rect v).mp ((step v).mp hv).1
    obtain ⟨rfl,rfl⟩ := Arithmetic.coords H hp hp'
    have h := zeroGraph H hz ((hb u).mp ub).1
    subst u
    exact ⟨y,m,hm,v,hv,hp⟩
  · intro h
    obtain ⟨f,ev,_⟩ := evalExists H wf o l n z d c i j
    exact ⟨a,r,t,z,o,l,n,z,e,f,code,ev,z,(sem f ev).mpr h⟩

theorem leafTruth (H : modelsZF E) (hc : E c d) (hz : Omega.voidSet E z)
    (ev : Sevaluation E a r o l n z d c i j f)
    (hx : E x a) (ho : graphOn E o a) (op : Sop2 E o x)
    (hl : graphOn E l a) (hn : graphOn E n a) (args0 : Sargs E l x z z)
    (name : graphValue E n x y) : SholdsAt E f x z ↔ Spredicate E j y z := by
  obtain ⟨s,g,b,_,_,iff⟩ := evalAt H hc ev hx (emptyTuple hz)
  rw [iff]
  simp only [clause2 H ho op,atomTruth H hz hl hn args0 name]
  exact ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨c,hc,h⟩⟩

/-- A disjunction of literals. Each intermediate node negates its atom
or takes the conjunction of the singleton containing it. -/
def Literal (neg : Bool) (P : Prop) := if neg then ¬P else P

theorem disjTruth (H : modelsZF E) (hc : E c d) (hz : Omega.voidSet E z)
    (code : Code E a r t z o l n z e q) (wf : Swf E a r)
    (ht : E t a) (ho : graphOn E o a) (hl : graphOn E l a) (hn : graphOn E n a)
    (op : Sop6 E o t) (neg : Bool) (s : M) (mid leaf : M → M)
    (kids : ∀ y, E y a ∧ graphValue E r y t ↔ ∃ x, E x s ∧ y = mid x)
    (child : ∀ x, E x s → ∀ y, E y a ∧ graphValue E r y (mid x) ↔ y = leaf x)
    (unary : ∀ x, E x s → if neg then Sop4 E o (mid x) else Sop5 E o (mid x))
    (atom : ∀ x, E x s → Sop2 E o (leaf x) ∧ Sargs E l (leaf x) z z ∧
      graphValue E n (leaf x) x) :
    Holds E q d c i j ↔ ∃ x, E x s ∧ Literal neg (Spredicate E j x z) := by
  apply holdsCode H hz code wf
  intro f ev
  have value (x) (xs : E x s) : SholdsAt E f (mid x) z ↔ Literal neg (Spredicate E j x z) := by
    have ma := ((kids (mid x)).mpr ⟨x,xs,rfl⟩).1
    have la := ((child x xs (leaf x)).mpr rfl).1
    have un := unaryTruth H hc ev ma (emptyTuple hz) ho (child x xs)
    obtain ⟨op2',args0,name⟩ := atom x xs
    have lf := leafTruth H hc hz ev la ho op2' hl hn args0 name
    have tag' := unary x xs
    cases neg
    · exact (un.2 tag').trans lf
    · exact (un.1 tag').trans (not_congr lf)
  rw [rootTruth H hc ev ht (emptyTuple hz) ho op]
  constructor
  · rintro ⟨y,hy,truth⟩
    obtain ⟨x,xs,rfl⟩ := (kids y).mp hy
    exact ⟨x,xs,(value x xs).mp truth⟩
  · rintro ⟨x,xs,truth⟩
    exact ⟨mid x,(kids _).mpr ⟨x,xs,rfl⟩,(value x xs).mpr truth⟩

open private unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder

noncomputable def pr (H : modelsZF E) (x y : M) := (pairExists E H x y).choose
theorem pairPr (H : modelsZF E) (x y : M) : kuratowski E x y (pr H x y) :=
  (pairExists E H x y).choose_spec.1

theorem pairIff (H : modelsZF E) (x y z : M) : kuratowski E x y z ↔ z = pr H x y :=
  ⟨fun h => Arithmetic.peq H h (pairPr H x y),fun e => e.symm ▸ pairPr H x y⟩

theorem prEq (H : modelsZF E) (x y u v : M) :
    pr H x y = pr H u v ↔ x = u ∧ y = v :=
  pairEquality E H _ _ _ _ _ _ (pairPr H x y) (pairPr H u v)

omit [Nonempty M] in
theorem numExists (ow : Omega.leastInductive E w) (m : ℕ) :
    ∃ y, E y w ∧ Num E m y := by
  induction m with
  | zero => exact ow.1.1
  | succ m ih =>
    obtain ⟨x,xw,xm⟩ := ih
    obtain ⟨y,yw,xy⟩ := ow.1.2 x xw
    exact ⟨y,yw,x,xm,xy⟩

theorem digitNe (H : modelsZF E) {m n : ℕ} (hx : Num E m x) (hy : Num E n y)
    (lt : m < n) : x ≠ y := by
  intro e
  subst y
  exact noSelf H x (Truth.numLess H hx hy lt)

theorem merge (H : modelsZF E) (a b : M) : ∃ u, ∀ x, E x u ↔ E x a ∨ E x b := by
  obtain ⟨s,hs⟩ := two H a b
  obtain ⟨u,hu⟩ := unionSet H s
  refine ⟨u,fun x => (hu x).trans ?_⟩
  constructor
  · rintro ⟨l,hl,xl⟩
    rcases (hs l).mp hl with rfl|rfl
    · exact .inl xl
    · exact .inr xl
  · exact Or.rec (fun h => ⟨a,(hs a).mpr (.inl rfl),h⟩) (fun h => ⟨b,(hs b).mpr (.inr rfl),h⟩)

variable {I J D U R s m : M}

def Copy (H : modelsZF E) (I s m : M) := ∀ y, E y m ↔ ∃ x, E x s ∧ y = pr H I x

theorem makeCopy (H : modelsZF E) (I s : M) :
    ∃ m, Copy H I s m ∧ injectsInto E m s := by
  have hi := (show ∀ x, E x s → ∃! y, instanceRel E
      (Core.pair (↑₂ 0) v1 v0) (fun _ : Fin 1 => I) x y from fun x _ => by
        simp only [instanceRel,Core.satisfies,Hartogs.rp,Option.elim]
        exact pairExists E H I x)
  obtain ⟨g,⟨hg,gv⟩,_⟩ := exactGraph E H _ _ _ hi
  obtain ⟨m,hm,_⟩ := existsRange E H g
  have spec (x y) : graphValue E g x y ↔ E x s ∧ y = pr H I x := by
    rw [gv]
    simp only [instanceRel,Core.satisfies,Hartogs.rp,Option.elim,pairIff H]
  have iso : SisoMap E g s m := by
    refine ⟨hg,hm,?_⟩
    rintro x y z ⟨h₁,h₂⟩
    exact ((prEq H I x I y).mp (((spec x z).mp h₁).2.symm.trans ((spec y z).mp h₂).2)).2
  obtain ⟨f,hf,_⟩ := invert H iso
  exact ⟨m,fun y => (hm y).trans (exists_congr fun x => spec x y),
    f,hf.1,fun _ _ h => hf.into h,fun _ _ _ h k => hf.left h k⟩

def MapOn (E : M → M → Prop) (g a : M) (P : M → M → Prop) :=
  graphOn E g a ∧ ∀ x y, graphValue E g x y ↔ E x a ∧ P x y

theorem mapExists (H : modelsZF E) (a : M) (P : M → M → Prop)
    {k : ℕ} (F : Form (Option (Option (Fin k)))) (ρ : Fin k → M)
    (val : ∀ x y, instanceRel E F ρ x y ↔ P x y)
    (tot : ∀ x, E x a → ∃! y, P x y) : ∃ g, MapOn E g a P := by
  obtain ⟨g,⟨hg,gv⟩,_⟩ := exactGraph E H F ρ a (fun x hx => (existsUnique_congr (val x)).mpr (tot x hx))
  exact ⟨g,hg,fun x y => (gv x y).trans (and_congr_right fun _ => val x y)⟩

theorem mapUnique (H : modelsZF E) {P : M → M → Prop}
    (hf : MapOn E f a P) (hg : MapOn E g a P) : f = g :=
  graphExt H hf.1 hg.1 fun x y => (hf.2 x y).trans (hg.2 x y).symm

def Edge (H : modelsZF E) (I J t x y : M) :=
  (∃ v, x = pr H I v ∧ y = t) ∨ (∃ v, x = pr H J v ∧ y = pr H I v)
def Label (H : modelsZF E) (I J t U R x y : M) :=
  (x = t ∧ y = R) ∨ (∃ v, x = pr H I v ∧ y = U) ∨ (∃ v, x = pr H J v ∧ y = J)
def Name (H : modelsZF E) (I J t x y : M) :=
  (x = t ∧ y = t) ∨ (∃ v, x = pr H I v ∧ y = t) ∨ x = pr H J y

def edgeF (I J t x y : α) : Form α :=
  exist (Core.pair (some I) v0 (some x) ⊓ Core.eq (some y) (some t)) ⊔
  exist (Core.pair (some J) v0 (some x) ⊓ Core.pair (some I) v0 (some y))
def labelF (I J t U R x y : α) : Form α :=
  (Core.eq x t ⊓ Core.eq y R) ⊔
  exist (Core.pair (some I) v0 (some x) ⊓ Core.eq (some y) (some U)) ⊔
  exist (Core.pair (some J) v0 (some x) ⊓ Core.eq (some y) (some J))
def nameF (I J t x y : α) : Form α :=
  (Core.eq x t ⊓ Core.eq y t) ⊔
  exist (Core.pair (some I) v0 (some x) ⊓ Core.eq (some y) (some t)) ⊔
  Core.pair J y x

theorem rEdge (H : modelsZF E) (I J t x y : α) (ρ : α → M) :
    @Formula.Realize L M (interpret E) α (edgeF I J t x y) ρ ↔
    Edge H (ρ I) (ρ J) (ρ t) (ρ x) (ρ y) := by
  let _ := interpret E
  simp only [edgeF,Edge,existClause,Formula.realize_sup,Formula.realize_inf,
    eqReal,Hartogs.rp,Option.elim,pairIff H]

theorem rLabel (H : modelsZF E) (I J t U R x y : α) (ρ : α → M) :
    @Formula.Realize L M (interpret E) α (labelF I J t U R x y) ρ ↔
    Label H (ρ I) (ρ J) (ρ t) (ρ U) (ρ R) (ρ x) (ρ y) := by
  let _ := interpret E
  simp only [labelF,Label,existClause,Formula.realize_sup,Formula.realize_inf,
    eqReal,Hartogs.rp,Option.elim,pairIff H,or_assoc]

theorem rName (H : modelsZF E) (I J t x y : α) (ρ : α → M) :
    @Formula.Realize L M (interpret E) α (nameF I J t x y) ρ ↔
    Name H (ρ I) (ρ J) (ρ t) (ρ x) (ρ y) := by
  let _ := interpret E
  simp only [nameF,Name,existClause,Formula.realize_sup,Formula.realize_inf,
    eqReal,Hartogs.rp,Option.elim,pairIff H,or_assoc]

def Fields (H : modelsZF E) (z I J D U R s h t b a r o l n e : M) :=
  t = pr H z h ∧
  (∀ x, E x b ↔ (∃ y, E y s ∧ x = pr H I y) ∨ ∃ y, E y s ∧ x = pr H J y) ∧
  (∀ x, E x a ↔ x = t ∨ E x b) ∧
  MapOn E r b (Edge H I J t) ∧ MapOn E o a (Label H I J t U R) ∧
  MapOn E l a (fun _ y => y = D) ∧ MapOn E n a (Name H I J t) ∧
  MapOn E e a (fun _ y => y = z)

def writeMap (g a : α) (p : Form (Option (Option α))) : Form α :=
  Core.functionGraph g a ⊓ univ (univ ((Core.eval (↑₂ g) v1 v0).iff (Core.mem v1 (↑₂ a) ⊓ p)))

def fieldsF (z I J D U R s h t b a r o l n e : α) : Form α :=
  Core.pair z h t ⊓
  univ ((Core.mem v0 (some b)).iff
    (Core.bex (some s) (Core.pair (↑₂ I) v0 v1) ⊔ Core.bex (some s) (Core.pair (↑₂ J) v0 v1))) ⊓
  univ ((Core.mem v0 (some a)).iff (Core.eq v0 (some t) ⊔ Core.mem v0 (some b))) ⊓
  writeMap r b (edgeF (↑₂ I) (↑₂ J) (↑₂ t) v1 v0) ⊓
  writeMap o a (labelF (↑₂ I) (↑₂ J) (↑₂ t) (↑₂ U) (↑₂ R) v1 v0) ⊓
  writeMap l a (Core.eq v0 (↑₂ D)) ⊓
  writeMap n a (nameF (↑₂ I) (↑₂ J) (↑₂ t) v1 v0) ⊓
  writeMap e a (Core.eq v0 (↑₂ z))

set_option maxHeartbeats 800000 in
theorem rFields (H : modelsZF E) (z I J D U R s h t b a r o l n e : α) (ρ : α → M) :
    @Formula.Realize L M (interpret E) α (fieldsF z I J D U R s h t b a r o l n e) ρ ↔
    Fields H (ρ z) (ρ I) (ρ J) (ρ D) (ρ U) (ρ R) (ρ s) (ρ h)
      (ρ t) (ρ b) (ρ a) (ρ r) (ρ o) (ρ l) (ρ n) (ρ e) := by
  let _ := interpret E
  simp only [fieldsF,writeMap,Fields,MapOn,Core.bex,existClause,univClause,
    Formula.realize_sup,Formula.realize_inf,Formula.realize_iff,eqReal,memReal,
    Hartogs.rp,pairIff H,rEdge H,rLabel H,rName H,realGraph,realEval,Option.elim,and_assoc]

def Packed (H : modelsZF E) (z I J D U R s h q : M) :=
  ∃ t b a r o l n e, Fields H z I J D U R s h t b a r o l n e ∧ Code E a r t z o l n z e q

def packF (z I J D U R s h q : α) : Form α :=
  exist (exist (exist (exist (exist (exist (exist (exist (fieldsF
    (some (some (some (some (some (some (some (some (z)))))))))
    (some (some (some (some (some (some (some (some (I)))))))))
    (some (some (some (some (some (some (some (some (J)))))))))
    (some (some (some (some (some (some (some (some (D)))))))))
    (some (some (some (some (some (some (some (some (U)))))))))
    (some (some (some (some (some (some (some (some (R)))))))))
    (some (some (some (some (some (some (some (some (s)))))))))
    (some (some (some (some (some (some (some (some (h)))))))))
    (some (some (some (some (some (some (some (none))))))))
    (some (some (some (some (some (some (none)))))))
    (some (some (some (some (some (none))))))
    (some (some (some (some (none)))))
    (some (some (some (none))))
    (some (some (none)))
    (some (none))
    (none) ⊓
    codeTree (some (some (some (some (some (none))))))
    (some (some (some (some (none)))))
    (some (some (some (some (some (some (some (none))))))))
    (some (some (some (some (some (some (some (some (z)))))))))
    (some (some (some (none))))
    (some (some (none)))
    (some (none))
    (some (some (some (some (some (some (some (some (z)))))))))
    (none)
    (some (some (some (some (some (some (some (some (q)))))))))))))))))

set_option maxHeartbeats 1200000 in
theorem rPack (H : modelsZF E) (z I J D U R s h q : α) (ρ : α → M) :
    @Formula.Realize L M (interpret E) α (packF z I J D U R s h q) ρ ↔
    Packed H (ρ z) (ρ I) (ρ J) (ρ D) (ρ U) (ρ R) (ρ s) (ρ h) (ρ q) := by
  let _ := interpret E
  simp only [packF,Packed,existClause,Formula.realize_inf,rFields H,rCode,Option.elim]

theorem codeExists (H : modelsZF E) (a r t z o l n e : M) : ∃ q, Code E a r t z o l n z e q := by
  simp only [Code,pairIff H]
  let p₇ := pr H z e
  let p₆ := pr H n p₇
  let p₅ := pr H l p₆
  let p₄ := pr H o p₅
  let p₃ := pr H z p₄
  let p₂ := pr H t p₃
  let p₁ := pr H r p₂
  let p₀ := pr H a p₁
  exact ⟨p₀,p₁,rfl,p₂,rfl,p₃,rfl,p₄,rfl,p₅,rfl,p₆,rfl,p₇,rfl,rfl⟩

theorem packedIndex (H : modelsZF E) {h' s' : M} (p₁ : Packed H z I J D U R s h q)
    (p₂ : Packed H z I J D U R s' h' q) : h = h' := by
  obtain ⟨t,_,_,_,_,_,_,_,⟨ht,_⟩,u,hu,v,hv,w,hw,_⟩ := p₁
  obtain ⟨t',_,_,_,_,_,_,_,⟨ht',_⟩,u',hu',v',hv',w',hw',_⟩ := p₂
  have eu := (Arithmetic.coords H hu hu').2
  subst u'
  have ev := (Arithmetic.coords H hv hv').2
  subst v'
  exact ((prEq H z h z h').mp (ht.symm.trans ((Arithmetic.coords H hw hw').1.trans ht'))).2

theorem packedUnique (H : modelsZF E) {q' : M} (p₁ : Packed H z I J D U R s h q)
    (p₂ : Packed H z I J D U R s h q') : q = q' := by
  obtain ⟨t,b,a,r,o,l,n,e,⟨ht,hb,ha,hr,ho,hl,hn,he⟩,c₁⟩ := p₁
  obtain ⟨T,B,A,V,O,L',N,F,⟨hT,hB,hA,hV,hO,hL,hN,hF⟩,c₂⟩ := p₂
  cases ht.trans hT.symm
  have eb : b = B := extSet H fun x => (hb x).trans (hB x).symm
  subst B
  have ea : a = A := extSet H fun x => (ha x).trans (hA x).symm
  subst A
  cases mapUnique H hr hV
  cases mapUnique H ho hO
  cases mapUnique H hl hL
  cases mapUnique H hn hN
  cases mapUnique H he hF
  simp only [Code,pairIff H] at c₁ c₂
  obtain ⟨_,rfl,_,rfl,_,rfl,_,rfl,_,rfl,_,rfl,_,rfl,rfl⟩ := c₁
  obtain ⟨_,rfl,_,rfl,_,rfl,_,rfl,_,rfl,_,rfl,_,rfl,rfl⟩ := c₂
  rfl

theorem packedExists (H : modelsZF E) (zi : z ≠ I) (zj : z ≠ J) (ij : I ≠ J)
    (D U R s h : M) : ∃! q, Packed H z I J D U R s h q := by
  obtain ⟨m,hm,_⟩ := makeCopy H I s
  obtain ⟨v,hv,_⟩ := makeCopy H J s
  obtain ⟨b,hb⟩ := merge H m v
  let t := pr H z h
  obtain ⟨u,hu⟩ := two H t t
  obtain ⟨a,ha⟩ := merge H u b
  have aa (x) : E x a ↔ x = t ∨ E x b := by rw [ha,hu,or_self]
  have bb (x) := (hb x).trans (or_congr (hm x) (hv x))
  obtain ⟨r,hr⟩ := mapExists H b (Edge H I J t)
    (edgeF (↑₂ 0) (↑₂ 1) (↑₂ 2) v1 v0) ![I,J,t] (fun _ _ => rEdge H _ _ _ _ _ _) (by
      intro x hx
      rcases (bb x).mp hx with ⟨y,_,rfl⟩|⟨y,_,rfl⟩ <;>
        simp [Edge,prEq H,ij,Ne.symm ij])
  obtain ⟨o,ho⟩ := mapExists H a (Label H I J t U R)
    (labelF (↑₂ 0) (↑₂ 1) (↑₂ 2) (↑₂ 3) (↑₂ 4) v1 v0) ![I,J,t,U,R]
    (fun _ _ => rLabel H _ _ _ _ _ _ _ _) (by
      intro x hx
      rw [aa,bb] at hx
      rcases hx with rfl|⟨y,_,rfl⟩|⟨y,_,rfl⟩ <;>
        simp [Label,t,prEq H,ij,Ne.symm ij,zi,zj,Ne.symm zi,Ne.symm zj])
  obtain ⟨n,hn⟩ := mapExists H a (Name H I J t)
    (nameF (↑₂ 0) (↑₂ 1) (↑₂ 2) v1 v0) ![I,J,t] (fun _ _ => rName H _ _ _ _ _ _) (by
      intro x hx
      rw [aa,bb] at hx
      rcases hx with rfl|⟨y,_,rfl⟩|⟨y,_,rfl⟩ <;>
        simp [Name,t,prEq H,ij,Ne.symm ij,zi,zj,Ne.symm zi,Ne.symm zj])
  obtain ⟨l,gl,vl⟩ := constantGraph H a D
  obtain ⟨e,ge,ve⟩ := constantGraph H a z
  obtain ⟨q,cod⟩ := codeExists H a r t z o l n e
  have pack : Packed H z I J D U R s h q :=
    ⟨t,b,a,r,o,l,n,e,⟨rfl,bb,aa,hr,ho,⟨gl,vl⟩,hn,⟨ge,ve⟩⟩,cod⟩
  exact ⟨q,pack,fun _ alt => packedUnique H alt pack⟩

theorem makeTier (H : modelsZF E)
    (small : ∀ x, E x i → ∀ s, Skids E a r x s → Sshort E k s)
    (next : ∀ y, E y u ↔ ∃ x, E x i ∧ E y a ∧ graphValue E r y x) : Stier E k a r i u := by
  obtain ⟨g,hg,gv⟩ := mapExists H i (Skids E a r) (kids (↑₂ 0) (↑₂ 1) v1 v0) ![a,r]
    (fun _ _ => rkids _ _ _ _ _) (by
      intro x _
      obtain ⟨s,hs⟩ := cut H a (fun y => graphValue E r y x)
        (Core.eval (some 0) v0 (some 1)) ![r,x] (fun _ => realEval _ _ _ _)
      exact ⟨s,hs,fun b hb => extSet H fun y => (hb y).trans (hs y).symm⟩)
  refine ⟨g,⟨hg,fun y => (next y).trans ?_⟩,fun x s h =>
    ⟨((gv x s).mp h).2,small x (dom hg h) s ((gv x s).mp h).2⟩⟩
  constructor
  · rintro ⟨x,hx,hy⟩
    obtain ⟨s,hs,_⟩ := hg.1.2 x hx
    exact ⟨x,s,hs,(((gv x s).mp hs).2 y).mpr hy⟩
  · rintro ⟨x,s,hs,hy⟩
    exact ⟨x,dom hg hs,(((gv x s).mp hs).2 y).mp hy⟩

def Depth (z I J b m v x y : M) :=
  (x = z ∧ y = b) ∨ (x = I ∧ y = m) ∨ (x = J ∧ y = v) ∨ (x ≠ z ∧ x ≠ I ∧ x ≠ J ∧ y = z)

open private nextEq voidEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

theorem previous (H : modelsZF E) {x y u : M} (hx : Omega.nextSet E x u)
    (hy : Omega.nextSet E y u) : x = y := by
  rcases (hy x).mp ((hx x).mpr (.inr rfl)) with xy|eq
  · rcases (hx y).mp ((hy y).mpr (.inr rfl)) with yx|eq
    · obtain ⟨p,hp⟩ := two H x y
      have xp := (hp x).mpr (.inl rfl)
      have yp := (hp y).mpr (.inr rfl)
      obtain ⟨t,ht,mi⟩ := (foundationSemantics E).mp (H _ ((memZF _).mpr (by simp))) p ⟨x,xp⟩
      rcases (hp t).mp ht with rfl|rfl
      · exact (mi y yx yp).elim
      · exact (mi x xy xp).elim
    · exact eq.symm
  · exact eq

theorem layerExist (H : modelsZF E) (_ow : Omega.leastInductive E w)
    (hz : Omega.voidSet E z) (zw : E z w) (hi : Omega.nextSet E z I) (iw : E I w)
    (hj : Omega.nextSet E I J) (jw : E J w)
    (root : ∀ y, E y b ↔ y = t) (all : ∀ y, E y a ↔ y = t ∨ E y m ∨ E y v)
    (t₀ : Stier E k a r b m) (t₁ : Stier E k a r m v) (t₂ : Stier E k a r v z) :
    ∃ g, Slayered E k a r t w g := by
  have zi : z ≠ I := digitNe H (m := 0) (n := 1) hz ⟨z,hz,hi⟩ (by decide)
  have ij : I ≠ J := digitNe H (m := 1) (n := 2) ⟨z,hz,hi⟩ ⟨I,⟨z,hz,hi⟩,hj⟩ (by decide)
  have zj : z ≠ J := digitNe H (m := 0) (n := 2) hz ⟨I,⟨z,hz,hi⟩,hj⟩ (by decide)
  let F : Form (Option (Option (Fin 6))) :=
    (Core.eq v1 (↑₂ 0) ⊓ Core.eq v0 (↑₂ 3)) ⊔
    (Core.eq v1 (↑₂ 1) ⊓ Core.eq v0 (↑₂ 4)) ⊔
    (Core.eq v1 (↑₂ 2) ⊓ Core.eq v0 (↑₂ 5)) ⊔
    ((Core.eq v1 (↑₂ 0)).not ⊓ (Core.eq v1 (↑₂ 1)).not ⊓ (Core.eq v1 (↑₂ 2)).not ⊓ Core.eq v0 (↑₂ 0))
  obtain ⟨g,hg,gv⟩ := mapExists H w (Depth z I J b m v) F ![z,I,J,b,m,v] (by
    intro x y
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,F,Formula.realize_sup,Formula.realize_inf,
      Formula.realize_not,eqReal,or_assoc,and_assoc]
    exact Iff.rfl) (by
      intro x _
      by_cases e : x = z
      · simp [Depth,e,zi,zj]
      by_cases f : x = I
      · simp [Depth,f,Ne.symm zi,ij]
      by_cases h : x = J
      · simp [Depth,h,Ne.symm zj,Ne.symm ij]
      simp [Depth,e,f,h])
  have gz := (gv z b).mpr ⟨zw,.inl ⟨rfl,rfl⟩⟩
  have gi := (gv I m).mpr ⟨iw,.inr (.inl ⟨rfl,rfl⟩)⟩
  have gj := (gv J v).mpr ⟨jw,.inr (.inr (.inl ⟨rfl,rfl⟩))⟩
  refine ⟨g,hg,fun y hy => ⟨b,?_,root⟩,?_,hg,fun y => (all y).trans ?_⟩
  · exact (voidEq H hz hy) ▸ gz
  · rintro x y l u ⟨_,nxy,xl,yu⟩
    have yz : y ≠ z := fun e => hz x (e ▸ (nxy x).mpr (.inr rfl))
    rcases ((gv y u).mp yu).2 with ⟨e,_⟩|⟨e,rfl⟩|⟨e,rfl⟩|⟨_,yi,yj,rfl⟩
    · exact (yz e).elim
    · subst y
      cases previous H nxy hi
      cases uniq hg xl gz
      exact t₀
    · subst y
      cases previous H nxy hj
      cases uniq hg xl gi
      exact t₁
    · rcases ((gv x l).mp xl).2 with ⟨e,_⟩|⟨e,_⟩|⟨_,rfl⟩|⟨_,_,_,rfl⟩
      · subst x
        exact (yi (nextEq H nxy hi)).elim
      · subst x
        exact (yj (nextEq H nxy hj)).elim
      · exact t₂
      · exact makeTier H (fun x hx => (hz x hx).elim)
          (fun y => iff_of_false (hz y) (fun ⟨x,hx,_⟩ => hz x hx))
  · constructor
    · rintro (e|h|h)
      · exact ⟨z,b,gz,(root y).mpr e⟩
      · exact ⟨I,m,gi,h⟩
      · exact ⟨J,v,gj,h⟩
    · rintro ⟨x,l,xl,yl⟩
      rcases ((gv x l).mp xl).2 with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,_,_,rfl⟩
      · exact .inl ((root y).mp yl)
      · exact .inr (.inl yl)
      · exact .inr (.inr yl)
      · exact (hz y yl).elim

structure Digits (E : M → M → Prop) (w z I J D U R : M) (neg : Bool) : Prop where
  ow : Omega.leastInductive E w
  hz : Omega.voidSet E z
  zw : E z w
  hi : Omega.nextSet E z I
  iw : E I w
  hj : Omega.nextSet E I J
  jw : E J w
  pd : kuratowski E z z D
  nu : Num E (if neg then 4 else 5) U
  nr : Num E 6 R

variable {neg : Bool}

theorem digitsExist (H : modelsZF E) (ow : Omega.leastInductive E w)
    (hz : Omega.voidSet E z) (zw : E z w) (neg : Bool) :
    ∃ I J D U R, Digits E w z I J D U R neg := by
  obtain ⟨I,iw,hi⟩ := ow.1.2 z zw
  obtain ⟨J,jw,hj⟩ := ow.1.2 I iw
  obtain ⟨U,_,nu⟩ := numExists ow (if neg then 4 else 5)
  obtain ⟨R,_,nr⟩ := numExists ow 6
  exact ⟨I,J,pr H z z,U,R,ow,hz,zw,hi,iw,hj,jw,pairPr H z z,nu,nr⟩

omit [Nonempty M] in
theorem Digits.j2 (dt : Digits E w z I J D U R neg) : Num E 2 J :=
  ⟨I,⟨z,dt.hz,dt.hi⟩,dt.hj⟩

theorem Digits.distinct (dt : Digits E w z I J D U R neg) (H : modelsZF E) :
    z ≠ I ∧ z ≠ J ∧ I ≠ J := by
  have nz : Num E 0 z := dt.hz
  have ni : Num E 1 I := ⟨z,dt.hz,dt.hi⟩
  exact ⟨digitNe H nz ni (by decide),digitNe H nz dt.j2 (by decide),digitNe H ni dt.j2 (by decide)⟩

structure Layout (H : modelsZF E) (s I J a r t : M) : Prop where
  all : ∀ y, E y a ↔ y = t ∨ (∃ x, E x s ∧ y = pr H I x) ∨ ∃ x, E x s ∧ y = pr H J x
  kids : ∀ y, E y a ∧ graphValue E r y t ↔ ∃ x, E x s ∧ y = pr H I x
  child : ∀ x, E x s → ∀ y, E y a ∧ graphValue E r y (pr H I x) ↔ y = pr H J x
  last : ∀ x y, ¬ (E y a ∧ graphValue E r y (pr H J x))
  rel : ∀ v, E v r → ∃ x, E x a ∧ ∃ y, E y a ∧ kuratowski E x y v
  single : ∀ x y z, graphValue E r x y ∧ graphValue E r x z → y = z

theorem layoutOf (H : modelsZF E) (dt : Digits E w z I J D U R neg)
    (fs : Fields H z I J D U R s h t b a r o l n e) : Layout H s I J a r t := by
  obtain ⟨zi,zj,ij⟩ := dt.distinct H
  obtain ⟨ht,hb,ha,hr,_⟩ := fs
  subst t
  have edges (x y) : graphValue E r x y ↔
      (∃ v, E v s ∧ x = pr H I v ∧ y = pr H z h) ∨
      (∃ v, E v s ∧ x = pr H J v ∧ y = pr H I v) := by
    rw [hr.2,hb]
    constructor
    · rintro ⟨(⟨v,vs,rfl⟩|⟨v,vs,rfl⟩),hy⟩
      · simp [Edge,prEq H,ij] at hy
        exact .inl ⟨v,vs,rfl,hy⟩
      · simp [Edge,prEq H,Ne.symm ij] at hy
        exact .inr ⟨v,vs,rfl,hy⟩
    · rintro (⟨v,vs,rfl,rfl⟩|⟨v,vs,rfl,rfl⟩)
      · exact ⟨.inl ⟨v,vs,rfl⟩,.inl ⟨v,rfl,rfl⟩⟩
      · exact ⟨.inr ⟨v,vs,rfl⟩,.inr ⟨v,rfl,rfl⟩⟩
  have sub (x y) (xy : graphValue E r x y) : E x a := (ha x).mpr (.inr (dom hr.1 xy))
  refine ⟨fun x => (ha x).trans (or_congr Iff.rfl (hb x)),?_,?_,?_,?_,
    fun _ _ _ h => uniq hr.1 h.1 h.2⟩
  · intro y
    rw [and_iff_right_of_imp (sub y _),edges]
    simp [prEq H,zi]
  · intro x xs y
    rw [and_iff_right_of_imp (sub y _),edges]
    simp [prEq H,Ne.symm zi,xs]
  · intro x y hy
    have bad := (edges _ _).mp hy.2
    simp [prEq H,Ne.symm zj,Ne.symm ij] at bad
  · intro v vr
    obtain ⟨x,xb,y,xy⟩ := hr.1.2 v vr
    refine ⟨x,(ha x).mpr (.inr xb),y,?_,xy⟩
    rcases (edges x y).mp ⟨v,vr,xy⟩ with ⟨_,_,_,rfl⟩|⟨u,us,_,rfl⟩
    · exact (ha _).mpr (.inl rfl)
    · exact (ha _).mpr (.inr ((hb _).mpr (.inl ⟨u,us,rfl⟩)))

theorem Layout.wf {H : modelsZF E} (ly : Layout H s I J a r t) : Swf E a r := by
  rintro b ⟨sub,x,xb⟩
  by_cases leaf : ∃ u, E u s ∧ E (pr H J u) b
  · obtain ⟨u,_,ub⟩ := leaf
    exact ⟨_,ub,fun y yb h => ly.last u y ⟨sub y yb,h⟩⟩
  by_cases mid : ∃ u, E u s ∧ E (pr H I u) b
  · obtain ⟨u,us,ub⟩ := mid
    refine ⟨_,ub,fun y yb h => leaf ⟨u,us,?_⟩⟩
    exact (ly.child u us y).mp ⟨sub y yb,h⟩ ▸ yb
  rcases (ly.all x).mp (sub x xb) with rfl|⟨u,us,rfl⟩|⟨u,us,rfl⟩
  · refine ⟨_,xb,fun y yb h => ?_⟩
    obtain ⟨u,us,rfl⟩ := (ly.kids y).mp ⟨sub y yb,h⟩
    exact mid ⟨u,us,yb⟩
  · exact (mid ⟨_,us,xb⟩).elim
  · exact (leaf ⟨_,us,xb⟩).elim

open private buildInjection from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison

theorem twoSmall (H : modelsZF E) (ac : satisfies E choiceAx default)
    (hk : isInitial E k) (wk : E w k) (dt : Digits E w z I J D U R neg)
    (cover : ∀ v, E v b → v = x ∨ v = y) : Sshort E k b := by
  apply Truth.countableSmall H ac hk wk
  let P (u v : M) := (u = x ∧ v = z) ∨ (u ≠ x ∧ v = I)
  let F : Form (Option (Option (Fin 3))) :=
    (Core.eq v1 (↑₂ 0) ⊓ Core.eq v0 (↑₂ 1)) ⊔
    ((Core.eq v1 (↑₂ 0)).not ⊓ Core.eq v0 (↑₂ 2))
  refine (buildInjection H b w P F ![x,z,I] ?_ ?_ ?_ ?_).1
  · intro u v
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,F,Formula.realize_inf,Formula.realize_sup,
      Formula.realize_not,eqReal]
    exact Iff.rfl
  · intro u _
    by_cases h : u = x <;> simp [P,h]
  · rintro u v _ (⟨_,rfl⟩|⟨_,rfl⟩)
    · exact dt.zw
    · exact dt.iw
  · intro u v q hu hv pu pv
    have zi := (dt.distinct H).1
    rcases pu with ⟨e,rfl⟩|⟨ne,rfl⟩ <;> rcases pv with ⟨f,g⟩|⟨nf,g⟩
    · exact e.trans f.symm
    · exact (zi g).elim
    · exact (zi g.symm).elim
    · exact ((cover u hu).resolve_left ne).trans ((cover v hv).resolve_left nf).symm

theorem layering (H : modelsZF E) (ac : satisfies E choiceAx default)
    (hk : isInitial E k) (wk : E w k) (dt : Digits E w z I J D U R neg)
    (ly : Layout H s I J a r t) (ss : Sshort E k s) :
    ∃ w g, Omega.leastInductive E w ∧ Slayered E k a r t w g := by
  obtain ⟨m,hm,inj⟩ := makeCopy H I s
  obtain ⟨v,hv,_⟩ := makeCopy H J s
  obtain ⟨p,hp⟩ := two H t t
  have root (y) := (hp y).trans (iff_of_eq (or_self _))
  obtain ⟨l,hl,lk⟩ := ss
  have sm := Truth.countableSmall H ac hk lk (injectionTrans H inj (sizeInjections H hl.2.1).1)
  suffices ∃ g, Slayered E k a r t w g from ⟨w,this.choose,dt.ow,this.choose_spec⟩
  refine layerExist H dt.ow dt.hz dt.zw dt.hi dt.iw dt.hj dt.jw root
    (fun y => (ly.all y).trans (or_congr Iff.rfl (or_congr (hm y).symm (hv y).symm))) ?_ ?_ ?_
  · apply makeTier H
    · intro x hx l' hl'
      have xt := (root x).mp hx
      subst x
      have eq : l' = m := extSet H fun y =>
        (hl' y).trans ((ly.kids y).trans (hm y).symm)
      exact eq.symm ▸ sm
    · intro y
      rw [hm,← ly.kids]
      exact ⟨fun h => ⟨t,(root _).mpr rfl,h⟩,fun ⟨x,hx,h⟩ => (root x).mp hx ▸ h⟩
  · apply makeTier H
    · intro y hy l' hl'
      obtain ⟨x,xs,rfl⟩ := (hm y).mp hy
      exact twoSmall H ac hk wk dt (x := pr H J x) (y := pr H J x)
        fun u hu => .inl ((ly.child x xs u).mp ((hl' u).mp hu))
    · intro y
      rw [hv]
      constructor
      · rintro ⟨x,xs,rfl⟩
        exact ⟨_,(hm _).mpr ⟨x,xs,rfl⟩,(ly.child x xs _).mpr rfl⟩
      · rintro ⟨u,um,h⟩
        obtain ⟨x,xs,rfl⟩ := (hm u).mp um
        exact ⟨x,xs,(ly.child x xs y).mp h⟩
  · apply makeTier H
    · intro y hy l' hl'
      obtain ⟨x,_,rfl⟩ := (hv y).mp hy
      exact twoSmall H ac hk wk dt (x := z) (y := z)
        fun u hu => (ly.last x u ((hl' u).mp hu)).elim
    · intro y
      refine iff_of_false (dt.hz y) ?_
      rintro ⟨u,uv,h⟩
      obtain ⟨x,_,rfl⟩ := (hv u).mp uv
      exact ly.last x y h

set_option maxHeartbeats 1200000 in
theorem packedCorrect (H : modelsZF E) (ac : satisfies E choiceAx default)
    (hk : isInitial E k) (wk : E w k) (dt : Digits E w z I J D U R neg)
    (ap : Alphabet E u z p) (sub : setIncl E s u) (ss : Sshort E k s)
    (pack : Packed H z I J D U R s h q) :
    Sentence E k z p q ∧ ∀ d c i j, SstructureOn E z p d c i j →
      (Holds E q d c i j ↔ ∃ x, E x s ∧ Literal neg (Spredicate E j x z)) := by
  obtain ⟨t,b,a,r,o,l,n,e,fs,cod⟩ := pack
  have ly := layoutOf H dt fs
  obtain ⟨_,_,_,_,ho,hl,hn,he⟩ := fs
  have ta := (ly.all t).mpr (.inl rfl)
  have top : Sop6 E o t := ⟨R,dt.nr,(ho.2 t R).mpr ⟨ta,.inl ⟨rfl,rfl⟩⟩⟩
  have unary (x) (xs : E x s) : if neg then Sop4 E o (pr H I x) else Sop5 E o (pr H I x) := by
    have ma := ((ly.kids _).mpr ⟨x,xs,rfl⟩).1
    have tag' := (ho.2 _ U).mpr ⟨ma,.inr (.inl ⟨x,rfl,rfl⟩)⟩
    cases neg <;> exact ⟨U,dt.nu,tag'⟩
  have atom (x) (xs : E x s) : Sop2 E o (pr H J x) ∧ Sargs E l (pr H J x) z z ∧
      graphValue E n (pr H J x) x := by
    have la := ((ly.child x xs _).mpr rfl).1
    exact ⟨⟨J,dt.j2,(ho.2 _ J).mpr ⟨la,.inr (.inr ⟨x,rfl,rfl⟩)⟩⟩,
      ⟨D,(hl.2 _ D).mpr ⟨la,rfl⟩,dt.pd⟩,(hn.2 _ x).mpr ⟨la,.inr (.inr rfl)⟩⟩
  refine ⟨?_,fun d c i j str => disjTruth H str.1 dt.hz cod ly.wf ta ho.1 hl.1 hn.1
    top neg s (pr H I) (pr H J) ly.kids ly.child unary atom⟩
  have zk := hk.1.1 w wk z dt.zw
  have sig : Ssignature E k z p :=
    ⟨⟨z,blank dt.hz,fun x _ hx => (dt.hz x (dom (blank dt.hz) hx)).elim⟩,
     ⟨u,ap.1,fun x y hxy => ((ap.2 x y).mp hxy).2.symm ▸ zk⟩⟩
  have sz : Sshort E k z := twoSmall H ac hk wk dt (x := z) (y := z)
    fun v hv => (dt.hz v hv).elim
  refine ⟨a,r,t,z,o,l,n,z,e,z,cod,?_,dt.hz t,(he.2 _ _).mpr ⟨ta,rfl⟩,dt.hz⟩
  refine ⟨sig,sz,ta,ly.rel,ly.wf,ly.single,layering H ac hk wk dt ly ss,
    ho.1,hl.1,hn.1,he.1,fun y hy => (dt.hz y hy).elim,?_⟩
  intro x xa
  obtain ⟨v,hv⟩ := cut H a (fun y => graphValue E r y x)
    (Core.eval (some 0) v0 (some 1)) ![r,x] (fun _ => realEval _ _ _ _)
  have notVar : ¬ Sop0 E o x := by
    intro var
    rcases (ly.all x).mp xa with eq|⟨y,ys,eq⟩|⟨y,ys,eq⟩
    · subst x
      exact Truth.tagNe H ho.1 (k := 0) (j := 6) (by decide) var top
    · subst x
      have op := unary y ys
      cases neg
      · exact Truth.tagNe H ho.1 (k := 0) (j := 5) (by decide) var op
      · exact Truth.tagNe H ho.1 (k := 0) (j := 4) (by decide) var op
    · subst x
      exact Truth.tagNe H ho.1 (k := 0) (j := 2) (by decide) var (atom y ys).1
  refine ⟨v,z,hv,.inr (.inr ⟨dt.hz x,?_⟩),(he.2 _ _).mpr ⟨xa,rfl⟩,
    fun _ h => h,fun h => (notVar h).elim,?_⟩
  · rcases (ly.all x).mp xa with eq|⟨y,ys,eq⟩|⟨y,ys,eq⟩
    · subst x
      exact .inr (.inr ⟨fun y _ => dt.hz y,.inr (.inr (.inl top))⟩)
    · subst x
      refine .inr (.inr ⟨fun y _ => dt.hz y,?_⟩)
      have op := unary y ys
      cases neg
      · exact .inr (.inl op)
      · exact .inl ⟨op,pr H J y,fun t => (hv t).trans (ly.child y ys t)⟩
    · subst x
      have vz : v = z := extSet H fun t =>
        iff_of_false (fun h => ly.last y t ((hv t).mp h)) (dt.hz t)
      subst v
      obtain ⟨op,args0,name⟩ := atom y ys
      refine .inl ⟨op,y,z,z,name,(ap.2 _ _).mpr ⟨sub y ys,rfl⟩,args0,
        ⟨blank dt.hz,?_,fun t ht => (dt.hz t ht).elim⟩,fun _ h => h⟩
      exact fun t => iff_of_false (dt.hz t) (fun ⟨u,hu,_⟩ => dt.hz u hu)
  · rintro y v' ⟨_,ey⟩ y' hy'
    exact .inl (((he.2 y v').mp ey).2 ▸ hy')

theorem levelSentences (H : modelsZF E) (ac : satisfies E choiceAx default)
    (hk : isInitial E k) (wk : E w k) (dt : Digits E w z I J D U R false)
    (ap : Alphabet E t z p) (levels : Layers E t r k) :
    ∃ f, LevelCodes E t r k z p f := by
  obtain ⟨zi,zj,ij⟩ := dt.distinct H
  obtain ⟨g,hg,gv⟩ := levelGraph H levels
  let P (h q : M) := ∃ s, graphValue E g h s ∧ Packed H z I J D U R s h q
  let F : Form (Option (Option (Fin 7))) :=
    exist (Core.eval (↑₃ 6) v2 v0 ⊓
      packF (↑₃ 0) (↑₃ 1) (↑₃ 2) (↑₃ 3) (↑₃ 4) (↑₃ 5) v0 v2 v1)
  have total (h) (hh : E h k) : ∃! q, P h q := by
    obtain ⟨s,hs,_⟩ := hg.1.2 h hh
    obtain ⟨q,pq,_⟩ := packedExists H zi zj ij D U R s h
    refine ⟨q,⟨s,hs,pq⟩,?_⟩
    rintro q' ⟨s',hs',pq'⟩
    cases uniq hg hs hs'
    exact packedUnique H pq' pq
  obtain ⟨f,hf,fv⟩ := mapExists H k P F ![z,I,J,D,U,R,g] (by
    intro x y
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,F,existClause,Formula.realize_inf,realEval,rPack H,Option.elim]
    exact Iff.rfl) total
  refine ⟨f,hf,?_,?_⟩
  · intro i j q iq jq
    obtain ⟨_,_,pi⟩ := ((fv i q).mp iq).2
    obtain ⟨_,_,pj⟩ := ((fv j q).mp jq).2
    exact packedIndex H pi pj
  · intro h q hq
    obtain ⟨hk',s,gs,pq⟩ := (fv h q).mp hq
    obtain ⟨l,⟨_,hl⟩,_,j,jk,lj⟩ := levels h hk'
    have hs := ((gv h s).mp gs).2
    have eq : l = s := extSet H fun x => (hl x).trans (hs x).symm
    subst l
    have sub : setIncl E s t := fun x hx => ((hs x).mp hx).2.choose_spec.1.1
    obtain ⟨sent,sem⟩ := packedCorrect H ac hk wk dt ap sub ⟨j,lj,jk⟩ pq
    refine ⟨sent,fun d c i j str => (sem d c i j str).trans ?_⟩
    exact exists_congr fun x => and_congr (hs x) Iff.rfl

local notation "↑₅" x:max => some (some (some (some (some x))))
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))

theorem pairSentences (H : modelsZF E) (ac : satisfies E choiceAx default)
    (hk : isInitial E k) (wk : E w k) (dt : Digits E w z I J D U R true)
    (ap : Alphabet E t z p) (pairs : Pairs E t r s) :
    ∃ g, PairCodes E k z p s g := by
  obtain ⟨zi,zj,ij⟩ := dt.distinct H
  let P (h q : M) := ∃ x y b, kuratowski E x y h ∧ twoSet E x y b ∧ Packed H z I J D U R b h q
  let F : Form (Option (Option (Fin 6))) :=
    exist (exist (exist (Core.pair v2 v1 v4 ⊓
      (Core.unordered v2 v1 v0 ⊓ packF (↑₅ 0) (↑₅ 1) (↑₅ 2) (↑₅ 3) (↑₅ 4) (↑₅ 5) v0 v4 v3))))
  have total (h) (hh : E h s) : ∃! q, P h q := by
    obtain ⟨x,y,_,xy⟩ := (pairs h).mp hh
    obtain ⟨b,hb⟩ := two H x y
    obtain ⟨q,pq,_⟩ := packedExists H zi zj ij D U R b h
    refine ⟨q,⟨x,y,b,xy,hb,pq⟩,?_⟩
    rintro q' ⟨x',y',b',xy',hb',pq'⟩
    obtain ⟨rfl,rfl⟩ := Arithmetic.coords H xy xy'
    have eq : b' = b := extSet H fun u => (hb' u).trans (hb u).symm
    subst b'
    exact packedUnique H pq' pq
  obtain ⟨g,hg,gv⟩ := mapExists H s P F ![z,I,J,D,U,R] (by
    intro x y
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,F,existClause,Formula.realize_inf,Hartogs.rp,rPack H,
      Core.unordered,univClause,Formula.realize_sup,Formula.realize_iff,eqReal,memReal,Option.elim]
    exact Iff.rfl) total
  refine ⟨g,hg,?_⟩
  intro h q x y hq xy
  obtain ⟨hs,x',y',b,xy',hb,pq⟩ := (gv h q).mp hq
  obtain ⟨rfl,rfl⟩ := Arithmetic.coords H xy xy'
  obtain ⟨u,v,⟨xt,yt,_⟩,uv⟩ := (pairs h).mp hs
  obtain ⟨rfl,rfl⟩ := Arithmetic.coords H xy uv
  have sub : setIncl E b t := by
    intro a ab
    rcases (hb a).mp ab with rfl|rfl
    · exact xt
    · exact yt
  have sm := twoSmall H ac hk wk dt (x := x) (y := y) (b := b) fun u => (hb u).mp
  obtain ⟨sent,sem⟩ := packedCorrect H ac hk wk dt ap sub sm pq
  refine ⟨sent,fun d c i j str => (sem d c i j str).trans ?_⟩
  constructor
  · rintro ⟨u,ub,bad⟩ both
    rcases (hb u).mp ub with rfl|rfl
    · exact bad both.1
    · exact bad both.2
  · intro bad
    by_cases hx : Spredicate E j x z
    · exact ⟨y,(hb y).mpr (.inr rfl),fun hy => bad ⟨hx,hy⟩⟩
    · exact ⟨x,(hb x).mpr (.inl rfl),hx⟩

end Branch

open Branch

/-- Compactness applied to one nullary symbol per node, with a disjunction
on each level and a disjunction of negations for each incomparable pair. -/
theorem treeFromCompact : Specs.JointFoundations.FND02.treeFromCompact_type.{w} := by
  intro M _ E H ac α ρ k wc
  obtain ⟨hk,⟨w,wk,ow⟩,reg,comp⟩ := compactOf ρ k wc
  apply treePropertyOf ρ k
  intro t r tr ht levels
  obtain ⟨z,zw,hz⟩ := ow.1.1
  obtain ⟨p,hp⟩ := constantGraph H t z
  have ap : Alphabet E t z p := hp
  obtain ⟨I,J,D,U,R,dt⟩ := digitsExist H ow hz zw false
  obtain ⟨f,pos⟩ := levelSentences H ac hk wk dt ap levels
  have it := treeBound H ac hk ow wk tr ht levels
  obtain ⟨s,pairs,si⟩ := apartPairs (r := r) H ac hk ow wk it
  obtain ⟨I',J',D',U',R',dt'⟩ := digitsExist H ow hz zw true
  obtain ⟨g,neg⟩ := pairSentences H ac hk wk dt' ap pairs
  obtain ⟨h,enc⟩ := assemble H ac hk ow wk pairs si pos neg
  exact branchOfEncoding H ac hk reg comp tr levels hz (hk.1.1 w wk z zw) ap enc

end JointFoundations.FND02
