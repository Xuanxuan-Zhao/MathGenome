import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.LocalFilter
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SmallUnions
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Local Core.Collapse Core.Recursion
open private extSet power memReal eqReal graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private Hartogs.inverse Hartogs.rp Hartogs.ro from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
open private noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
open private buildInjection from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison
open private realCard selfCard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private coverExists firstCover coversPre from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SmallUnions

namespace Patterns

/- The graph e enumerates in the reverse direction, taking each algebra member
to its index. A node is the Kuratowski pair (a,s) with s a subset of a,
recording the indices where the decision is positive. All cuts and maps
used to build the tree and filter are witnessed inside the model. -/
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}
variable {a b c d e f g i j k l m o p q r s t u x y z B D U : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))

def Small (E : M → M → Prop) (k a : M) := ∃ l, isCardOf E a l ∧ E l k

structure Reg (E : M → M → Prop) (k : M) : Prop where
  H : modelsZF E
  ac : Core.satisfies E choiceAx default
  hk : isInitial E k
  cf : isCofinality E k k
  om : ∃ o, Omega.leastInductive E o ∧ setIncl E o k
  ne : ∃ x, E x k
  pow : ∀ m, E m k → isInitial E m →
    ∃ S z o, z ≠ o ∧ (∀ f, graphOn E f m →
      (∀ i, E i m → ∃ y, graphValue E f i y ∧ (y = z ∨ y = o)) → E f S) ∧ Small E k S

private theorem initReal (a : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (initialOrdinal a) v ↔ isInitial E (v a) :=
  (sizeRealize E v a a).2.2.1

private theorem regReal (a : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (regularCardinal a) v ↔
    (isInitial E (v a) ∧ ∃ o, Omega.leastInductive E o ∧ setIncl E o (v a)) ∧
      isCofinality E (v a) (v a) :=
  (cofinalRealize E v a a).2.2.trans (and_congr_left' (sizeRealize E v a a).2.2.2)

theorem regularData (H : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (h : Core.satisfies E (stronglyInaccessible ()) (fun _ => k)) : Reg E k := by
  let _ := interpret E
  simp only [Core.satisfies,stronglyInaccessible,uncountableRegular,strongLimit,regReal,initReal,
    Core.ball,Core.bex,univClause,existClause,Formula.realize_inf,Formula.realize_imp,
    memReal,Option.elim,Core.twoPower,Core.cardinalPow,Core.functionSet,realCard,realGraph,realEval,
    Core.numeral,Core.empty,Core.successor,Formula.realize_iff,Formula.realize_sup,
    Formula.realize_not,eqReal,and_assoc] at h
  obtain ⟨hk,om,cf,⟨w,hw,_⟩,_,lim⟩ := h
  refine ⟨H,ac,hk,cf,om,⟨w,hw⟩,?_⟩
  intro m hm im
  obtain ⟨l,hl,d,⟨o,⟨z,hz,ho⟩,hd⟩,_,_,S,hs,card⟩ := lim m hm im
  have zo := (ho z).mpr (.inr rfl)
  refine ⟨S,z,o,fun eq => hz z (eq.symm ▸ zo),?_,l,card,hl⟩
  intro f hf vals
  refine (hs f).mpr ⟨hf,?_⟩
  intro i hi
  obtain ⟨y,hy,h⟩ := vals i hi
  exact ⟨y,(hd y).mpr (h.imp_left fun e => (ho y).mpr (.inr e)),hy⟩

theorem smallInj (R : Reg E k) (inj : injectsInto E a b) (sm : Small E k b) :
    Small E k a := by
  obtain ⟨l,hl,lt⟩ := sm
  obtain ⟨m,⟨hm,_⟩,_⟩ := cardinalExists E R.H R.ac a
  refine ⟨m,hm,?_⟩
  rcases (cardinalComparison E R.H a b m l hm hl).1.mp inj with h|h
  · exact R.hk.1.1 l lt m h
  · exact h.symm ▸ lt

theorem large (R : Reg E k) (sub : setIncl E a k) (ns : ¬ Small E k a) :
    isCardOf E a k := by
  obtain ⟨m,⟨hm,_⟩,_⟩ := cardinalExists E R.H R.ac a
  rcases (cardinalComparison E R.H a k m k hm (selfCard R.H R.hk)).1.mp
    (inclusionInjection R.H sub) with h|h
  · exact (ns ⟨m,hm,h⟩).elim
  · exact h ▸ hm

theorem enlarge (R : Reg E k) (ha : isCardOf E a k) (ab : setIncl E a b)
    (bk : setIncl E b k) : isCardOf E b k := by
  apply large R bk
  intro h
  obtain ⟨l,hl,lt⟩ := smallInj R (inclusionInjection R.H ab) h
  exact ha.2.2 l lt hl.2.1


theorem makeGraph (H : modelsZF E) (a : M) (P : M → M → Prop)
    {n : ℕ} (φ : Form (Option (Option (Fin n)))) (v : Fin n → M)
    (spec : ∀ x y, instanceRel E φ v x y ↔ P x y)
    (fn : ∀ x, E x a → ∃! y, P x y) :
    ∃ f, graphOn E f a ∧ ∀ x y, graphValue E f x y ↔ E x a ∧ P x y := by
  have tot (x) (hx : E x a) : ∃! y, instanceRel E φ v x y := by
    simp only [spec]
    exact fn x hx
  obtain ⟨f,⟨hf,h⟩,_⟩ := exactGraph E H φ v a tot
  simp only [spec] at h
  exact ⟨f,hf,h⟩

def bit (E : M → M → Prop) (e z o s i y : M) :=
  ∃ x, graphValue E e x i ∧ ((E x s ∧ y = o) ∨ (¬ E x s ∧ y = z))

def bitF (e z o s i y : α) : Form α :=
  exist (Core.eval (some e) v0 (some i) ⊓
    ((Core.mem v0 (some s) ⊓ Core.eq (some y) (some o)) ⊔
    ((Core.mem v0 (some s)).not ⊓ Core.eq (some y) (some z))))

private theorem bitReal (e z o s i y : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (bitF e z o s i y) v ↔
    bit E (v e) (v z) (v o) (v s) (v i) (v y) := by
  let _ := interpret E
  simp only [bitF,bit,existClause,realEval,memReal,eqReal,Formula.realize_inf,
    Formula.realize_sup,Formula.realize_not,Option.elim]

/-- Transport the characteristic function along an internal bijection a → |a|. -/
theorem smallPower (R : Reg E k) (ha : E a k) (hp : ∀ s, E s p ↔ setIncl E s a) :
    Small E k p := by
  let _ := interpret E
  obtain ⟨m,⟨hm,im⟩,_⟩ := cardinalExists E R.H R.ac a
  have mk : E m k := by
    rcases (cardinalComparison E R.H a k m k hm (selfCard R.H R.hk)).1.mp
      (inclusionInjection R.H (R.hk.1.1 a ha)) with h|h
    · exact h
    · subst m
      exact (R.hk.2 a ha (cantorBernstein E R.H k a (sizeInjections R.H hm.2.1).2
        (sizeInjections R.H hm.2.1).1)).elim
  obtain ⟨S,z,o,zo,into,sm⟩ := R.pow m mk im
  obtain ⟨e,he,re,ie⟩ := hm.2.1
  let P (s f : M) := graphOn E f m ∧ ∀ i y, graphValue E f i y ↔ E i m ∧ bit E e z o s i y
  let φ : Form (Option (Option (Fin 4))) :=
    Core.functionGraph v0 (↑₂ 0) ⊓ univ (univ ((Core.eval v2 v1 v0).iff
      (Core.mem v1 (↑₄ 0) ⊓ bitF (↑₄ 1) (↑₄ 2) (↑₄ 3) v3 v1 v0)))
  have spec (s f) : instanceRel E φ ![m,e,z,o] s f ↔ P s f := by
    simp only [instanceRel,Core.satisfies,φ,realGraph,Formula.realize_inf,univClause,
      Formula.realize_iff,realEval,memReal,bitReal,Option.elim]
    rfl
  apply smallInj R _ sm
  refine (buildInjection R.H p S P φ ![m,e,z,o] spec ?_ ?_ ?_).1
  · intro s _
    have total (i) (hi : E i m) : ∃! y, bit E e z o s i y := by
      obtain ⟨x,hx⟩ := (re i).mp hi
      by_cases h : E x s
      · refine ⟨o,⟨x,hx,.inl ⟨h,rfl⟩⟩,?_⟩
        rintro y ⟨t,ht,u⟩
        obtain rfl := ie x t i hx ht
        exact u.elim And.right fun v => (v.1 h).elim
      · refine ⟨z,⟨x,hx,.inr ⟨h,rfl⟩⟩,?_⟩
        rintro y ⟨t,ht,u⟩
        obtain rfl := ie x t i hx ht
        exact u.elim (fun v => (h v.1).elim) And.right
    obtain ⟨f,hf,h⟩ := makeGraph R.H m (bit E e z o s)
      (bitF (↑₂ (0 : Fin 4)) (↑₂ 1) (↑₂ 2) (↑₂ 3) v1 v0) ![e,z,o,s]
      (fun _ _ => bitReal _ _ _ _ _ _ _) total
    exact ⟨f,⟨hf,h⟩,fun g hg => graphExt R.H hg.1 hf fun i y =>
      (hg.2 i y).trans (h i y).symm⟩
  · intro s f _ hf
    apply into f hf.1
    intro i hi
    obtain ⟨y,hy,_⟩ := hf.1.1.2 i hi
    obtain ⟨_,_,_,u⟩ := (hf.2 i y).mp hy
    exact ⟨y,hy,u.elim (fun v => .inr v.2) (fun v => .inl v.2)⟩
  · have sub (s t f) (hs : E s p) (u : P s f) (v : P t f) : setIncl E s t := by
      intro x hx
      obtain ⟨i,hi,_⟩ := he.1.2 x ((hp s).mp hs x hx)
      obtain ⟨_,y,hy,h⟩ := (v.2 i o).mp ((u.2 i o).mpr
        ⟨(re i).mpr ⟨x,hi⟩,x,hi,.inl ⟨hx,rfl⟩⟩)
      obtain rfl := ie x y i hi hy
      exact h.elim And.left fun w => (zo w.2.symm).elim
    exact fun s t f hs ht u v => extSet R.H fun x => ⟨sub s t f hs u v x,sub t s f ht v u x⟩




def fits (E : M → M → Prop) (e a s x : M) :=
  ∀ A i, graphValue E e A i → E i a → (E x A ↔ E i s)

def piece (E : M → M → Prop) (k e a s c : M) :=
  ∀ x, E x c ↔ E x k ∧ fits E e a s x

def good (E : M → M → Prop) (k e a s : M) :=
  E a k ∧ setIncl E s a ∧ ∃ c, piece E k e a s c ∧ isCardOf E c k

def fitsF (e a s x : α) : Form α :=
  univ (univ ((Core.eval (↑₂ e) v1 v0).imp ((Core.mem v0 (↑₂ a)).imp
    ((Core.mem (↑₂ x) v1).iff (Core.mem v0 (↑₂ s))))))

def pieceF (k e a s c : α) : Form α :=
  univ ((Core.mem v0 (some c)).iff
    (Core.mem v0 (some k) ⊓ fitsF (some e) (some a) (some s) v0))

def goodF (k e a s : α) : Form α :=
  Core.mem a k ⊓ (Core.subset s a ⊓ exist
    (pieceF (some k) (some e) (some a) (some s) v0 ⊓ Core.cardinalOf v0 (some k)))

private theorem fitsReal (e a s x : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (fitsF e a s x) v ↔
    fits E (v e) (v a) (v s) (v x) := by
  let _ := interpret E
  simp only [fitsF,fits,univClause,realEval,memReal,Formula.realize_imp,Formula.realize_iff,Option.elim]

private theorem pieceReal (k e a s c : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (pieceF k e a s c) v ↔
    piece E (v k) (v e) (v a) (v s) (v c) := by
  let _ := interpret E
  simp only [pieceF,piece,univClause,memReal,Formula.realize_inf,Formula.realize_iff,fitsReal,Option.elim]

private theorem goodReal (k e a s : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (goodF k e a s) v ↔
    good E (v k) (v e) (v a) (v s) := by
  let _ := interpret E
  simp only [goodF,good,Core.subset,Core.ball,setIncl,univClause,memReal,Formula.realize_inf,
    Formula.realize_imp,existClause,pieceReal,realCard,Option.elim]

theorem pieceExists (H : modelsZF E) (k e a s : M) : ∃! c, piece E k e a s c := by
  obtain ⟨c,hc⟩ := cut H k (fits E e a s)
    (fitsF (some (0 : Fin 3)) (some 1) (some 2) v0) ![e,a,s] (fun _ => fitsReal _ _ _ _ _)
  exact ⟨c,hc,fun d hd => extSet H fun x => (hd x).trans (hc x).symm⟩

/-- If all pieces were small, their internal union would be small and cover k. -/
theorem inhabitedLevel (R : Reg E k)
    (ie : ∀ x y z, graphValue E e x z → graphValue E e y z → x = y)
    (ha : E a k) : ∃ s, good E k e a s := by
  let _ := interpret E
  obtain ⟨p,hp⟩ := power R.H a
  obtain ⟨f,hf,vals⟩ := makeGraph R.H p (piece E k e a)
    (pieceF (↑₂ (0 : Fin 3)) (↑₂ 1) (↑₂ 2) v1 v0) ![k,e,a]
    (fun _ _ => pieceReal _ _ _ _ _ _) (fun s _ => pieceExists R.H k e a s)
  by_contra bad
  have sm (s c) (h : graphValue E f s c) : Small E k c := by
    obtain ⟨hs,hc⟩ := (vals s c).mp h
    by_contra ns
    exact bad ⟨s,ha,(hp s).mp hs,c,hc,large R (fun x hx => ((hc x).mp hx).1) ns⟩
  obtain ⟨o,ho,ok⟩ := R.om
  obtain ⟨u,hu,su⟩ := (smallUnions E R.H R.ac k o R.hk ho ok R.cf p f hf
    (smallPower R ha hp) sm).2
  have sub : setIncl E k u := by
    intro x hx
    obtain ⟨s,hs⟩ := cut R.H a (fun i => ∃ A, graphValue E e A i ∧ E x A)
      (exist (Core.eval (↑₂ (0 : Fin 2)) v0 v1 ⊓ Core.mem (↑₂ 1) v0)) ![e,x] (by
        intro i
        simp only [Core.satisfies,existClause,realEval,memReal,Formula.realize_inf,Option.elim]
        rfl)
    obtain ⟨c,hc⟩ := (pieceExists R.H k e a s).exists
    refine (hu x).mpr ⟨s,c,(vals s c).mpr ⟨(hp s).mpr (fun i hi => ((hs i).mp hi).1),hc⟩,
      (hc x).mpr ⟨hx,?_⟩⟩
    intro A i h hi
    refine ⟨fun v => (hs i).mpr ⟨hi,A,h,v⟩,?_⟩
    intro v
    obtain ⟨_,B,hb,hx⟩ := (hs i).mp v
    exact ie B A i hb h ▸ hx
  obtain ⟨l,hl,lt⟩ := smallInj R (inclusionInjection R.H sub) su
  exact R.hk.2 l lt hl.2.1


def WO (E : M → M → Prop) (p r : M) :=
  minimalProperty E p r ∧
  (∀ x, E x p → ¬ graphValue E r x x) ∧
  (∀ x, E x p → ∀ y, E y p → x = y ∨ graphValue E r x y ∨ graphValue E r y x) ∧
  (∀ x, E x p → ∀ y, E y p → ∀ z, E z p →
    graphValue E r x y → graphValue E r y z → graphValue E r x z)

def Tree (E : M → M → Prop) (t r : M) :=
  (∀ p, E p r → ∃ x, E x t ∧ ∃ y, E y t ∧ kuratowski E x y p) ∧
  (∀ x, E x t → ¬ graphValue E r x x) ∧
  (∀ x, E x t → ∀ y, E y t → ∀ z, E z t →
    graphValue E r x y → graphValue E r y z → graphValue E r x z) ∧
  ∀ x, E x t → ∃ p, E x t ∧ predecessors E t r x p ∧ WO E p r

def Level (E : M → M → Prop) (t r x a : M) :=
  isOrdSet E a ∧ ∃ p, E x t ∧ predecessors E t r x p ∧ ∃ f, setIso E p r a f

def Height (E : M → M → Prop) (t r k : M) :=
  isOrdSet E k ∧ ∀ i, E i k ↔ ∃ x, E x t ∧ ∃ a, Level E t r x a ∧ (E i a ∨ i = a)

private theorem levelReal (t r x a : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (nodeLevel t r x a) v ↔
    Level E (v t) (v r) (v x) (v a) := by
  let _ := interpret E
  simp only [nodeLevel,treePredecessors,Core.relIso,Core.bijectionOn,Core.relAt,Core.graphRel,
    Core.memRel,Core.ball,Core.bex,univClause,existClause,Formula.realize_inf,
    Formula.realize_iff,Formula.realize_imp,Formula.realize_relabel,Function.comp_def,
    Hartogs.ro,memReal,eqReal,realGraph,realEval,Option.elim,and_assoc,Level,predecessors]
  apply and_congr_right
  intro oa
  apply exists_congr
  intro p
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply exists_congr
  intro f
  constructor
  · rintro ⟨hf,ran,inj,rel⟩
    have dom {x y} (h : graphValue E f x y) := (hf.1.1 x).mpr ⟨y,h⟩
    have rng {x y} (h : graphValue E f x y) := (ran y).mpr ⟨x,dom h,h⟩
    exact ⟨hf,oa.1,fun _ _ h => dom h,hf.1.2,fun z => (ran z).trans
      (exists_congr fun _ => ⟨And.right,fun h => ⟨dom h,h⟩⟩),
      fun x y z u w => inj z (rng u) x (dom u) y (dom w) ⟨u,w⟩,
      fun x y i j u w => rel x (dom u) y (dom w) i (rng u) j (rng w) ⟨u,w⟩⟩
  · rintro ⟨hf,_,dom,_,ran,inj,rel⟩
    exact ⟨hf,fun z => (ran z).trans (exists_congr fun x =>
      ⟨fun h => ⟨dom x z h,h⟩,And.right⟩),fun z _ x _ y _ h => inj x y z h.1 h.2,
      fun x _ y _ i _ j _ h => rel x y i j h.1 h.2⟩

private theorem treeReal (t r : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (isTree t r) v ↔ Tree E (v t) (v r) := by
  let _ := interpret E
  simp only [isTree,treeOrder,treePredecessors,Core.relationOn,Core.strictWellOrderOn,
    Core.wellFoundedOn,Core.graphRel,Core.relAt,Core.empty,Core.subset,Core.ball,Core.bex,
    univClause,existClause,Formula.realize_imp,Formula.realize_relabel,Formula.realize_inf,
    Formula.realize_sup,Formula.realize_not,Formula.realize_iff,memReal,eqReal,Hartogs.rp,
    realEval,Function.comp_def,Option.elim,not_forall,Classical.not_not,Tree,WO,predecessors,
    minimalProperty,Omega.incl,and_assoc,or_assoc,and_imp]

private theorem heightReal (t r k : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (treeHeight t r k) v ↔ Height E (v t) (v r) (v k) := by
  let _ := interpret E
  simp only [treeHeight,Core.ordinalLt,Core.bex,univClause,existClause,Formula.realize_inf,
    Formula.realize_sup,Formula.realize_iff,Hartogs.ro,memReal,eqReal,levelReal,Option.elim,Height]

def Chain (E : M → M → Prop) (r b : M) :=
  ∀ x, E x b → ∀ y, E y b → x = y ∨ graphValue E r x y ∨ graphValue E r y x

theorem getBranch (R : Reg E k) (tp : Core.satisfies E (treeProperty ()) (fun _ => k))
    (ht : Tree E t r) (hh : Height E t r k)
    (levels : ∀ a, E a k → ∃ s, (∀ x, E x s ↔ Level E t r x a) ∧
      (∃ x, E x s) ∧ Small E k s) :
    ∃ b, setIncl E b t ∧ Chain E r b ∧ ∀ a, E a k → ∃ x, E x b ∧ Level E t r x a := by
  let _ := interpret E
  simp only [Core.satisfies,treeProperty,kappaTree,treeLevel,cofinalBranch,treeChain,
    Core.subset,Core.empty,Core.ball,Core.bex,univClause,existClause,Formula.realize_inf,
    Formula.realize_sup,Formula.realize_imp,Formula.realize_iff,Formula.realize_not,
    initReal,treeReal,heightReal,levelReal,Hartogs.ro,memReal,eqReal,realEval,realCard,
    Option.elim,not_forall,Classical.not_not,and_assoc,or_assoc] at tp
  have all (a) (ha : E a k) : ∃ s, isOrdSet E a ∧ (∀ x, E x s ↔ Level E t r x a) ∧
      (∃ x, E x s) ∧ ∃ l, E l k ∧ isCardOf E s l := by
    obtain ⟨s,hs,ne,l,hl,lt⟩ := levels a ha
    exact ⟨s,ordMember R.hk.1 ha,hs,ne,l,lt,hl⟩
  obtain ⟨b,_,sub,ch,h,he,meet⟩ := tp t r ⟨R.hk,ht,hh,all⟩
  exact ⟨b,sub,ch,fun a ha => meet a ((he.2 a).mpr ((hh.2 a).mp ha))⟩


def agree (E : M → M → Prop) (a s u : M) := ∀ i, E i a → (E i s ↔ E i u)

def earlier (E : M → M → Prop) (x y : M) :=
  ∃ a s b u, kuratowski E a s x ∧ kuratowski E b u y ∧ E a b ∧ agree E a s u

structure OrderData (E : M → M → Prop) (k e t r : M) : Prop where
  node : ∀ x, E x t ↔ ∃ a s, kuratowski E a s x ∧ good E k e a s
  rel : ∀ p, E p r → ∃ x, E x t ∧ ∃ y, E y t ∧ kuratowski E x y p
  edge : ∀ x y, graphValue E r x y ↔ E x t ∧ E y t ∧ earlier E x y

def earlierF (x y : α) : Form α :=
  exist (exist (exist (exist (Core.pair v3 v2 (↑₄ x) ⊓ Core.pair v1 v0 (↑₄ y) ⊓
    Core.mem v3 v1 ⊓ Core.ball v3 ((Core.mem v0 (some v2)).iff (Core.mem v0 v1))))))

private theorem earlierReal (x y : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (earlierF x y) v ↔ earlier E (v x) (v y) := by
  let _ := interpret E
  simp only [earlierF,earlier,agree,Core.ball,existClause,univClause,Formula.realize_inf,
    Formula.realize_iff,Formula.realize_imp,Hartogs.rp,memReal,Option.elim,and_assoc]

theorem coords (H : modelsZF E) (h : kuratowski E a s x) (g : kuratowski E b u x) :
    a = b ∧ s = u := (pairEquality E H a s b u x x h g).mp rfl

theorem makeTree (R : Reg E k) (e : M) : ∃ t r, OrderData E k e t r := by
  let _ := interpret E
  obtain ⟨p,hp⟩ := power R.H k
  obtain ⟨q,hq,_⟩ := existsProduct E R.H k p
  obtain ⟨t,ht⟩ := cut R.H q (fun x => ∃ a s, kuratowski E a s x ∧ good E k e a s)
    (exist (exist (Core.pair v1 v0 v2 ⊓ goodF (↑₃ (0 : Fin 2)) (↑₃ 1) v1 v0))) ![k,e] (by
      intro x
      simp only [Core.satisfies,existClause,Hartogs.rp,goodReal,Formula.realize_inf,Option.elim]
      rfl)
  obtain ⟨d,hd,_⟩ := existsProduct E R.H t t
  obtain ⟨r,hr⟩ := cut R.H d (fun w => ∃ x y, kuratowski E x y w ∧ earlier E x y)
    (exist (exist (Core.pair v1 v0 v2 ⊓ earlierF v1 v0))) (fun _ : Fin 1 => t) (by
      intro w
      simp only [Core.satisfies,existClause,Hartogs.rp,earlierReal,Formula.realize_inf,Option.elim])
  have rel := fun w hw => (hd w).mp ((hr w).mp hw).1
  refine ⟨t,r,?_,rel,?_⟩
  · intro x
    rw [ht]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨a,s,h,g⟩ := h
    exact (hq x).mpr ⟨a,g.1,s,(hp s).mpr (fun i hi => R.hk.1.1 a g.1 i (g.2.1 i hi)),h⟩
  · intro x y
    constructor
    · rintro ⟨w,hw,h⟩
      obtain ⟨i,hi,j,hj,g⟩ := rel w hw
      obtain ⟨rfl,rfl⟩ := coords R.H h g
      obtain ⟨i,j,g,u⟩ := ((hr w).mp hw).2
      obtain ⟨rfl,rfl⟩ := coords R.H h g
      exact ⟨hi,hj,u⟩
    · rintro ⟨hx,hy,u⟩
      obtain ⟨w,h,_⟩ := pairExists E R.H x y
      exact ⟨w,(hr w).mpr ⟨(hd w).mpr ⟨x,hx,y,hy,h⟩,x,y,h,u⟩,h⟩

theorem decode (H : modelsZF E) (T : OrderData E k e t r) (hx : E x t)
    (h : kuratowski E a s x) : good E k e a s := by
  obtain ⟨b,u,g,v⟩ := (T.node x).mp hx
  obtain ⟨rfl,rfl⟩ := coords H h g
  exact v

theorem compareNodes (H : modelsZF E) (T : OrderData E k e t r)
    (h : kuratowski E a s x) (g : kuratowski E b u y) (v : graphValue E r x y) :
    E a b ∧ agree E a s u := by
  obtain ⟨_,_,i,j,m,l,hx,hy,w⟩ := (T.edge x y).mp v
  obtain ⟨rfl,rfl⟩ := coords H h hx
  obtain ⟨rfl,rfl⟩ := coords H g hy
  exact w

theorem truncate (R : Reg E k) (h : good E k e a s) (hi : E i a) :
    ∃ u, good E k e i u ∧ agree E i u s := by
  obtain ⟨u,hu⟩ := cut R.H i (fun j => E j s)
    (Core.mem v0 (some (0 : Fin 1))) (fun _ => s) (fun _ => memReal E _ _ _)
  have ag : agree E i u s := fun j hj => (hu j).trans ⟨And.right,fun w => ⟨hj,w⟩⟩
  obtain ⟨ha,_,c,hc,card⟩ := h
  obtain ⟨d,hd,_⟩ := pieceExists R.H k e i u
  refine ⟨u,⟨R.hk.1.1 a ha i hi,fun j hj => ((hu j).mp hj).1,d,hd,
    enlarge R card ?_ (fun x hx => ((hd x).mp hx).1)⟩,ag⟩
  intro x hx
  obtain ⟨hk,v⟩ := (hc x).mp hx
  exact (hd x).mpr ⟨hk,fun A j w hj =>
    (v A j w ((ordMember R.hk.1 ha).1 i hi j hj)).trans (ag j hj).symm⟩

def fstPair (E : M → M → Prop) (x i : M) := ∃ s, kuratowski E i s x

/-- Projection to length orders the predecessors exactly like a. -/
theorem predIso (R : Reg E k) (T : OrderData E k e t r) (hx : E x t)
    (h : kuratowski E a s x) (hp : predecessors E t r x p) :
    ∃ f, setIso E p r a f := by
  let _ := interpret E
  have g := decode R.H T hx h
  have oa := ordMember R.hk.1 g.1
  have total (y) (hy : E y p) : ∃! i, fstPair E y i := by
    obtain ⟨i,u,w,_⟩ := (T.node y).mp ((hp y).mp hy).1
    exact ⟨i,⟨u,w⟩,fun j v => (coords R.H v.choose_spec w).1⟩
  obtain ⟨f,hf,vals⟩ := makeGraph R.H p (fstPair E)
    (exist (Core.pair v1 v0 v2)) (fun _ : Fin 1 => t) (by
      intro y i
      simp only [instanceRel,Core.satisfies,fstPair,existClause,Hartogs.rp,Option.elim]) total
  have info (y i) (v : graphValue E f y i) :
      E y t ∧ E i a ∧ ∃ u, kuratowski E i u y ∧ setIncl E u i ∧ agree E i u s := by
    obtain ⟨hy,u,w⟩ := (vals y i).mp v
    obtain ⟨yt,rel⟩ := (hp y).mp hy
    obtain ⟨ia,ag⟩ := compareNodes R.H T w h rel
    exact ⟨yt,ia,u,w,(decode R.H T yt w).2.1,ag⟩
  refine ⟨f,hf,oa.1,fun y i v => ((vals y i).mp v).1,hf.1.2,?_,?_,?_⟩
  · intro i
    refine ⟨fun hi => ?_,fun ⟨y,v⟩ => (info y i v).2.1⟩
    obtain ⟨u,gu,ag⟩ := truncate R g hi
    obtain ⟨y,w,_⟩ := pairExists E R.H i u
    have yt := (T.node y).mpr ⟨i,u,w,gu⟩
    exact ⟨y,(vals y i).mpr ⟨(hp y).mpr ⟨yt,(T.edge y x).mpr
      ⟨yt,hx,i,u,a,s,w,h,hi,ag⟩⟩,u,w⟩⟩
  · intro y z i v w
    obtain ⟨_,_,u,uy,su,au⟩ := info y i v
    obtain ⟨_,_,b,bz,sb,ab⟩ := info z i w
    exact (pairEquality E R.H i u i b y z uy bz).mpr ⟨rfl,extSet R.H fun j =>
      ⟨fun hj => (ab j (su j hj)).mpr ((au j (su j hj)).mp hj),
       fun hj => (au j (sb j hj)).mpr ((ab j (sb j hj)).mp hj)⟩⟩
  · intro y z i j v w
    obtain ⟨yt,_,u,uy,_,au⟩ := info y i v
    obtain ⟨zt,ja,b,bz,_,ab⟩ := info z j w
    exact ⟨fun rel => (compareNodes R.H T uy bz rel).1,fun ij =>
      (T.edge y z).mpr ⟨yt,zt,i,u,j,b,uy,bz,ij,fun l hl =>
        (au l hl).trans (ab l ((ordMember oa ja).1 i ij l hl)).symm⟩⟩


theorem woIso (H : modelsZF E) (oa : isOrdSet E a) (iso : setIso E p r a f) :
    WO E p r := by
  let _ := interpret E
  obtain ⟨hf,_,_,fn,ran,inj,rel⟩ := iso
  have into {x i} (h : graphValue E f x i) := (ran i).mpr ⟨x,h⟩
  refine ⟨?_,?_,?_,?_⟩
  · rintro b sub ⟨x,hx⟩
    obtain ⟨s,hs⟩ := cut H a (fun i => ∃ y, E y b ∧ graphValue E f y i)
      (Core.bex (some (0 : Fin 2)) (Core.eval (↑₂ 1) v0 v1)) ![b,f] (by
        intro i
        simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal,realEval,Option.elim]
        rfl)
    obtain ⟨i,hi,_⟩ := fn x (sub x hx)
    obtain ⟨j,hj,mn⟩ := oa.2.1 s (fun l hl => ((hs l).mp hl).1)
      ⟨i,(hs i).mpr ⟨into hi,x,hx,hi⟩⟩
    obtain ⟨_,y,hy,v⟩ := (hs j).mp hj
    refine ⟨y,hy,?_⟩
    intro z hz h
    obtain ⟨l,hl,_⟩ := fn z (sub z hz)
    exact mn l ((hs l).mpr ⟨into hl,z,hz,hl⟩) ((rel z y l j hl v).mp h)
  · intro x hx v
    obtain ⟨i,hi,_⟩ := fn x hx
    exact noSelf H i ((rel x x i i hi hi).mp v)
  · intro x hx y hy
    obtain ⟨i,hi,_⟩ := fn x hx
    obtain ⟨j,hj,_⟩ := fn y hy
    rcases oa.2.2.2.1 i (into hi) j (into hj) with h|h|h
    · subst j
      exact .inl (inj x y i hi hj)
    · exact .inr (.inl ((rel x y i j hi hj).mpr h))
    · exact .inr (.inr ((rel y x j i hj hi).mpr h))
  · intro x hx y hy z hz u v
    obtain ⟨i,hi,_⟩ := fn x hx
    obtain ⟨j,hj,_⟩ := fn y hy
    obtain ⟨l,hl,_⟩ := fn z hz
    exact (rel x z i l hi hl).mpr (oa.2.2.2.2 i (into hi) j (into hj) l (into hl)
      ⟨(rel x y i j hi hj).mp u,(rel y z j l hj hl).mp v⟩)

theorem predSet (H : modelsZF E) (t r x : M) : ∃ p, predecessors E t r x p :=
  cut H t (fun y => graphValue E r y x) (Core.eval (some (0 : Fin 2)) v0 (some 1))
    ![r,x] (fun _ => realEval _ _ _ _)

theorem treeProof (R : Reg E k) (T : OrderData E k e t r) : Tree E t r := by
  refine ⟨T.rel,?_,?_,?_⟩
  · intro x hx v
    obtain ⟨a,s,w,_⟩ := (T.node x).mp hx
    exact noSelf R.H a (compareNodes R.H T w w v).1
  · intro x hx y hy z hz v w
    obtain ⟨a,s,px,_⟩ := (T.node x).mp hx
    obtain ⟨b,u,py,gb⟩ := (T.node y).mp hy
    obtain ⟨c,d,pz,gc⟩ := (T.node z).mp hz
    obtain ⟨ab,h⟩ := compareNodes R.H T px py v
    obtain ⟨bc,g⟩ := compareNodes R.H T py pz w
    exact (T.edge x z).mpr ⟨hx,hz,a,s,c,d,px,pz,(ordMember R.hk.1 gc.1).1 b bc a ab,
      fun i hi => (h i hi).trans (g i ((ordMember R.hk.1 gb.1).1 a ab i hi))⟩
  · intro x hx
    obtain ⟨a,s,w,g⟩ := (T.node x).mp hx
    obtain ⟨p,hp⟩ := predSet R.H t r x
    obtain ⟨f,hf⟩ := predIso R T hx w hp
    exact ⟨p,hx,hp,woIso R.H (ordMember R.hk.1 g.1) hf⟩

theorem atLevel (R : Reg E k) (T : OrderData E k e t r) (x a : M) :
    Level E t r x a ↔ E x t ∧ ∃ s, kuratowski E a s x := by
  constructor
  · rintro ⟨oa,p,hx,hp,f,hf⟩
    obtain ⟨b,s,w,g⟩ := (T.node x).mp hx
    obtain ⟨d,hd⟩ := predIso R T hx w hp
    obtain ⟨mn,ir,lin,tr⟩ := woIso R.H oa hf
    obtain ⟨l,_,_,_,uniq⟩ := ordinalOrderType E R.H p r mn ir lin tr
    have eq := ((uniq a f oa hf).1).trans (uniq b d (ordMember R.hk.1 g.1) hd).1.symm
    subst b
    exact ⟨hx,s,w⟩
  · rintro ⟨hx,s,w⟩
    obtain ⟨p,hp⟩ := predSet R.H t r x
    exact ⟨ordMember R.hk.1 (decode R.H T hx w).1,p,hx,hp,predIso R T hx w hp⟩

theorem branch (R : Reg E k) (tp : Core.satisfies E (treeProperty ()) (fun _ => k))
    (ie : ∀ x y z, graphValue E e x z → graphValue E e y z → x = y)
    (T : OrderData E k e t r) :
    ∃ b, setIncl E b t ∧ Chain E r b ∧ ∀ a, E a k → ∃ x, E x b ∧ Level E t r x a := by
  let _ := interpret E
  have nonemptyLevel (a) (ha : E a k) : ∃ x, Level E t r x a := by
    obtain ⟨s,g⟩ := inhabitedLevel R ie ha
    obtain ⟨x,w,_⟩ := pairExists E R.H a s
    exact ⟨x,(atLevel R T x a).mpr ⟨(T.node x).mpr ⟨a,s,w,g⟩,s,w⟩⟩
  apply getBranch R tp (treeProof R T)
  · refine ⟨R.hk.1,fun i => ⟨fun hi => ?_,?_⟩⟩
    · obtain ⟨x,hx⟩ := nonemptyLevel i hi
      exact ⟨x,((atLevel R T x i).mp hx).1,i,hx,.inr rfl⟩
    · rintro ⟨x,hx,a,l,h⟩
      obtain ⟨_,s,w⟩ := (atLevel R T x a).mp l
      have ak := (decode R.H T hx w).1
      exact h.elim (R.hk.1.1 a ak i) (fun eq => eq.symm ▸ ak)
  · intro a ha
    obtain ⟨d,hd⟩ := cut R.H t (fun x => ∃ s, kuratowski E a s x)
      (exist (Core.pair (↑₂ (0 : Fin 1)) v0 v1)) (fun _ => a) (by
        intro x
        simp only [Core.satisfies,existClause,Hartogs.rp,Option.elim])
    obtain ⟨x,hx⟩ := nonemptyLevel a ha
    obtain ⟨p,hp⟩ := power R.H a
    refine ⟨d,fun y => (hd y).trans (atLevel R T y a).symm,
      ⟨x,(hd x).mpr ((atLevel R T x a).mp hx)⟩,smallInj R ?_ (smallPower R ha hp)⟩
    refine (buildInjection R.H d p (fun y s => kuratowski E a s y)
      (Core.pair (↑₂ (0 : Fin 1)) v0 v1) (fun _ => a) (fun _ _ => Hartogs.rp _ _ _ _)
      ?_ ?_ ?_).1
    · intro y hy
      obtain ⟨_,s,w⟩ := (hd y).mp hy
      exact ⟨s,w,fun u h => (coords R.H h w).2⟩
    · exact fun y s hy w => (hp s).mpr (decode R.H T ((hd y).mp hy).1 w).2.1
    · exact fun _ _ _ _ _ h g => (pairEquality E R.H _ _ _ _ _ _ h g).mpr ⟨rfl,rfl⟩


def positive (E : M → M → Prop) (e b A : M) :=
  ∃ i, graphValue E e A i ∧ ∃ x, E x b ∧ ∃ a s, kuratowski E a s x ∧ E i s

/-- On a large piece at each level, evaluation realizes all decisions so far. -/
structure Samples (E : M → M → Prop) (k B e U : M) : Prop where
  sub : setIncl E U B
  fn : graphOn E e B
  ran : isRange E e k
  test : ∀ a, E a k → ∃ c, isCardOf E c k ∧
    ∀ x, E x c → E x k ∧ ∀ A i, graphValue E e A i → E i a → (E A U ↔ E x A)

theorem sampleSets (R : Reg E k) (tp : Core.satisfies E (treeProperty ()) (fun _ => k))
    (he : graphOn E e B) (re : isRange E e k)
    (ie : ∀ x y z, graphValue E e x z → graphValue E e y z → x = y) :
    ∃ U, Samples E k B e U := by
  let _ := interpret E
  obtain ⟨t,r,T⟩ := makeTree R e
  obtain ⟨b,sub,ch,meet⟩ := branch R tp ie T
  obtain ⟨U,hU⟩ := cut R.H B (positive E e b)
    (exist (Core.eval (↑₂ (0 : Fin 2)) v1 v0 ⊓ Core.bex (↑₂ 1)
      (exist (exist (Core.pair v1 v0 v2 ⊓ Core.mem v3 v0))))) ![e,b] (by
        intro A
        simp only [Core.satisfies,positive,existClause,Core.bex,Formula.realize_inf,realEval,
          memReal,Hartogs.rp,Option.elim]
        rfl)
  refine ⟨U,fun A h => ((hU A).mp h).1,he,re,?_⟩
  intro a ha
  obtain ⟨y,hy,lev⟩ := meet a ha
  obtain ⟨yt,s,w⟩ := (atLevel R T y a).mp lev
  obtain ⟨_,_,c,hc,card⟩ := decode R.H T yt w
  refine ⟨c,card,?_⟩
  intro x hx
  obtain ⟨hk,hfit⟩ := (hc x).mp hx
  refine ⟨hk,?_⟩
  intro A i v hi
  have hA := (he.1.1 A).mpr ⟨i,v⟩
  rw [hfit A i v hi]
  refine ⟨?_,fun h => (hU A).mpr ⟨hA,i,v,y,hy,a,s,w,h⟩⟩
  intro h
  obtain ⟨_,j,vj,z,hz,d,u,g,hj⟩ := (hU A).mp h
  obtain rfl := (he.1.2 A hA).unique v vj
  rcases ch y hy z hz with eq|yz|zy
  · subst z
    obtain ⟨rfl,rfl⟩ := coords R.H w g
    exact hj
  · exact ((compareNodes R.H T w g yz).2 i hi).mpr hj
  · exact ((compareNodes R.H T g w zy).2 i ((decode R.H T (sub z hz) g).2.1 i hj)).mp hj

theorem above (R : Reg E k) (hi : E i k) : ∃ a, E a k ∧ E i a := by
  obtain ⟨o,ho,ok⟩ := R.om
  by_contra bad
  refine (infiniteInitialLimit E R.H k o R.hk ho ok).2 ⟨i,fun x => ⟨fun hx => ?_,?_⟩⟩
  · rcases R.hk.1.2.2.2.1 x hx i hi with h|h|h
    · exact .inr h
    · exact .inl h
    · exact (bad ⟨x,hx,h⟩).elim
  · exact fun h => h.elim (R.hk.1.1 i hi x) (fun eq => eq.symm ▸ hi)

theorem upper (R : Reg E k) (hi : E i k) (hj : E j k) :
    ∃ a, E a k ∧ E i a ∧ E j a := by
  rcases R.hk.1.2.2.2.1 i hi j hj with h|h|h
  · obtain ⟨a,ha,ia⟩ := above R hi
    exact ⟨a,ha,ia,h ▸ ia⟩
  · obtain ⟨a,ha,ja⟩ := above R hj
    exact ⟨a,ha,(ordMember R.hk.1 ha).1 j ja i h,ja⟩
  · obtain ⟨a,ha,ia⟩ := above R hi
    exact ⟨a,ha,ia,(ordMember R.hk.1 ha).1 i ia j h⟩

theorem hasPoint (R : Reg E k) (hc : isCardOf E c k) : ∃ x, E x c := by
  obtain ⟨i,hi⟩ := R.ne
  obtain ⟨f,hf,ran,_⟩ := hc.2.1
  obtain ⟨x,hx⟩ := (ran i).mp hi
  exact ⟨x,(hf.1.1 x).mpr ⟨i,hx⟩⟩

theorem testThree (R : Reg E k) (S : Samples E k B e U)
    (ha : E a B) (hb : E b B) (hc : E c B) :
    ∃ x, E x k ∧ (E a U ↔ E x a) ∧ (E b U ↔ E x b) ∧ (E c U ↔ E x c) := by
  obtain ⟨i,hi,_⟩ := S.fn.1.2 a ha
  obtain ⟨j,hj,_⟩ := S.fn.1.2 b hb
  obtain ⟨l,hl,_⟩ := S.fn.1.2 c hc
  obtain ⟨d,hd,id',jd⟩ := upper R ((S.ran i).mpr ⟨a,hi⟩) ((S.ran j).mpr ⟨b,hj⟩)
  obtain ⟨m,hm,dm,lm⟩ := upper R hd ((S.ran l).mpr ⟨c,hl⟩)
  obtain ⟨p,hp,v⟩ := S.test m hm
  obtain ⟨x,hx⟩ := hasPoint R hp
  obtain ⟨hk,w⟩ := v x hx
  have sub := (ordMember R.hk.1 hm).1 d dm
  exact ⟨x,hk,w a i hi (sub i id'),w b j hj (sub j jd),w c l hl lm⟩

theorem maximal (R : Reg E k) (S : Samples E k B e U) (A : algebra E k B) :
    proper E k B U ∧ ∀ F, proper E k B F → setIncl E U F → F = U := by
  refine ⟨⟨S.sub,?_,?_,?_,?_⟩,?_⟩
  · obtain ⟨x,hx,h,_⟩ := testThree R S A.2.1 A.2.1 A.2.1
    exact h.mpr hx
  · intro a ha
    obtain ⟨x,_,h,_⟩ := testThree R S (S.sub a ha) A.2.1 A.2.1
    exact ⟨x,h.mp ha⟩
  · intro a b ha hb ab
    obtain ⟨x,_,u,v,_⟩ := testThree R S (S.sub a ha) hb hb
    exact v.mpr (ab x (u.mp ha))
  · intro a b ha hb
    obtain ⟨c,hc,h⟩ := A.2.2.2.2 a b (S.sub a ha) (S.sub b hb)
    obtain ⟨x,_,u,v,w⟩ := testThree R S (S.sub a ha) (S.sub b hb) hc
    exact ⟨c,w.mpr ((h x).mpr ⟨u.mp ha,v.mp hb⟩),h⟩
  · intro F hf incl
    apply extSet R.H
    intro a
    refine ⟨fun ha => ?_,incl a⟩
    by_contra bad
    obtain ⟨b,hb,h⟩ := A.2.2.2.1 a (hf.1 a ha)
    obtain ⟨x,hx,u,v,_⟩ := testThree R S (hf.1 a ha) hb hb
    have bf := incl b (v.mpr ((h x).mpr ⟨hx,fun y => bad (u.mpr y)⟩))
    obtain ⟨c,hc,w⟩ := hf.2.2.2.2 a b ha bf
    obtain ⟨z,hz⟩ := hf.2.2.1 c hc
    obtain ⟨za,zb⟩ := (w z).mp hz
    exact ((h z).mp zb).2 za


/-- Bound the indices of D, then include the index of its meet when available. -/
theorem intersections (R : Reg E k) (S : Samples E k B e U)
    (sub : setIncl E D U) (sm : Small E k D)
    (ie : ∀ x y z, graphValue E e x z → graphValue E e y z → x = y) :
    ∃ c, (∀ x, E x c ↔ E x k ∧ ∀ a, E a D → E x a) ∧
      isCardOf E c k ∧ (E c B → E c U) := by
  let _ := interpret E
  obtain ⟨g,hg,inv⟩ := Hartogs.inverse R.H S.ran ie
  have ig (i j A) (h : graphValue E g i A) (v : graphValue E g j A) : i = j := by
    have w := (inv i A).mp h
    exact (S.fn.1.2 A ((S.fn.1.1 A).mpr ⟨i,w⟩)).unique w ((inv j A).mp v)
  obtain ⟨b,⟨hb,cover,_⟩,_⟩ := coverExists R.H R.ac R.hk.1 R.cf hg ig sm
  obtain ⟨c,hc⟩ := cut R.H k (fun x => ∀ a, E a D → E x a)
    (Core.ball (some (0 : Fin 1)) (Core.mem v1 v0)) (fun _ => D) (by
      intro x
      simp only [Core.satisfies,Core.ball,univClause,Formula.realize_imp,memReal,Option.elim])
  have witness (d x) (bd : setIncl E b d) (hx : E x k)
      (v : ∀ A i, graphValue E e A i → E i d → (E A U ↔ E x A)) : E x c := by
    refine (hc x).mpr ⟨hx,?_⟩
    intro A hA
    obtain ⟨i,hi,_⟩ := S.fn.1.2 A (S.sub A (sub A hA))
    exact (v A i hi (bd i (cover i A ((inv i A).mpr hi) hA))).mp (sub A hA)
  refine ⟨c,hc,?_,?_⟩
  · obtain ⟨p,hp,v⟩ := S.test b hb
    refine enlarge R hp ?_ (fun x hx => ((hc x).mp hx).1)
    intro x hx
    exact witness b x (fun _ h => h) (v x hx).1 (v x hx).2
  · intro h
    obtain ⟨i,hi,_⟩ := S.fn.1.2 c h
    obtain ⟨d,hd,bd,id'⟩ := upper R hb ((S.ran i).mpr ⟨c,hi⟩)
    obtain ⟨p,hp,v⟩ := S.test d hd
    obtain ⟨x,hx⟩ := hasPoint R hp
    obtain ⟨hk,w⟩ := v x hx
    exact (w c i hi id').mpr (witness d x ((ordMember R.hk.1 hd).1 b bd) hk w)

theorem uniform (R : Reg E k) (S : Samples E k B e U) (A : algebra E k B)
    (ha : E a U) : isCardOf E a k ∧ ∀ l, E l k → ¬ isCardOf E a l := by
  have ab := S.sub a ha
  obtain ⟨i,hi,_⟩ := S.fn.1.2 a ab
  obtain ⟨d,hd,id'⟩ := above R ((S.ran i).mpr ⟨a,hi⟩)
  obtain ⟨p,hp,v⟩ := S.test d hd
  have card := enlarge R hp (fun x hx => ((v x hx).2 a i hi id').mp ha) (A.1 a ab)
  exact ⟨card,fun l hl h => card.2.2 l hl h.2.1⟩

end Patterns

open Patterns in
theorem localFilter : Specs.JointFoundations.FND02.localFilter_type.{w} := by
  intro M _ E H ac k B hi tp A card
  have R := regularData H ac hi
  obtain ⟨e,he,re,ie⟩ := card.2.1
  obtain ⟨U,S⟩ := sampleSets R tp he re ie
  obtain ⟨pr,mx⟩ := maximal R S A
  exact ⟨U,pr,mx,fun _ sub sm => intersections R S sub sm ie,
    fun _ ha => uniform R S A ha⟩

end JointFoundations.FND02

