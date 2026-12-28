import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MAViewChecks
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Cohen
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MAReduction
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Mixing
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02.MAViewChecks
open Core Core.Names Core.Forcing Core.Atomic Core.ForcingSyntax Core.MAIteration
open NameProof SyntaxProof Mixing
open private extSet two firstCoord coords memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut indBy realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private checkFacts inductionOn useOne oneReal pairReal unfoldName from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private atomAt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
open private Context Context.self Context.childName Context.bothEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Mixing
open private Reduction.smallImage from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MAReduction

variable {A Y : Type w} [Nonempty A] {E : A → A → Prop} {J : Y → Y → Prop}
  {C : Atomic.Codes} {N : Names.Codes} {P R p x y z a b q r o : A} {G : Set A} {v : A → Y}
local notation "IN" => test E C.member P R
local notation "EQ" => test E C.equal P R
local notation "LE" => stronger E R
local notation "ck" => check E N p
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some v1
local notation "v3" => some v2
local notation "v4" => some v3
local notation "v5" => some v4
local notation "↑₂" x:max => some (some x)
local notation "↑₅" x:max => some (some (some (some (some x))))
local notation "↑₆" x:max => some (some (some (some (some (some x)))))
local macro "realizeView" e:ident : tactic => `(tactic| (
  let _ := interpret $e
  simp only [ClassRec.point, Core.satisfies,Core.ball,Core.bex,existClause,univClause,
    Formula.realize_inf,Formula.realize_sup,Formula.realize_imp,Formula.realize_not,
    Formula.realize_iff,memReal,eqReal,realEval,oneReal,atomAt,pairReal,Option.elim]
  try rfl))

private structure Data (E : A → A → Prop) (C : Atomic.Codes) (N : Names.Codes)
    (P R p : A) (G : Set A) (J : Y → Y → Prop) (v : A → Y) : Prop where
  H : modelsZF E
  ac : satisfies E choiceAx default
  law : laws E N
  ord : isPreorder E P R
  top : greatest E P R p
  V : Core.Mixing.valid E C P R
  W : MANameViews.View E C P R G J v

namespace Data
variable (d : Data E C N P R p G J v)
include d
private theorem ctx : Context E C P R :=
  Context.mk d.H ((choiceEquivalences E d.H).2.2.mpr d.ac) d.ord d.V

private theorem topG : p ∈ G := by
  obtain ⟨i,hi⟩ := d.W.gen.1.2.1
  exact d.W.gen.1.2.2.1 _ hi _ d.top.1 (d.top.2 i (d.W.gen.1.1 i hi))

private theorem named (h : ck x a) : isName E P a :=
  (d.law.1 P a).mp (checkFacts d.H d.law P p P d.top.1 d.top.1 x a h).1

private theorem mem (ha : isName E P a) (hb : isName E P b) :
    J (v a) (v b) ↔ ∃ q ∈ G, IN a b q := by
  have h := d.W.sound ![a,b] Fin.elim0 (by intro i; fin_cases i; exact ha; exact hb)
    (fun i => Fin.elim0 i) (.member (.inl 0) (.inl 1))
  exact h

private theorem equal (ha : isName E P a) (hb : isName E P b) :
    v a = v b ↔ ∃ q ∈ G, EQ a b q := by
  exact d.W.sound ![a,b] Fin.elim0 (by intro i; fin_cases i; exact ha; exact hb)
    (fun i => Fin.elim0 i) (.equal (.inl 0) (.inl 1))

private theorem below (ha : isName E P a) (hb : isName E P b)
    (h : ∀ t, J t (v a) → J t (v b)) :
    ∃ q ∈ G, subStep E P R (test E C.member P R) a b q := by
  let φ : Tree (Fin 2) 1 := .conj (.member (.inr 0) (.inl 0)) (.neg (.member (.inr 0) (.inl 1)))
  have ht := d.W.sound ![a,b] Fin.elim0 (by intro i; fin_cases i; exact ha; exact hb)
    (fun i => Fin.elim0 i) (.neg (.ex φ))
  obtain ⟨q,hq,f⟩ := ht.mp (by
    simp only [φ,ForcingSyntax.truth,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    exact fun ⟨t,u,w⟩ => w (h _ u))
  refine ⟨q,hq,?_⟩
  intro t s g r hr rq rs
  have hs := (Context.childName d.ctx ha g).2
  apply ((d.V.2.1 t b).2.2 r hr).mp
  intro i hi ir
  by_contra no
  have tr := d.ord.2.2.2
  apply f i hi (tr i r q hi hr (d.W.gen.1.1 _ hq) ir rq)
  intro j hj ji
  refine ⟨j,hj,d.ord.2.2.1 _ hj,t,(Context.childName d.ctx ha g).1,Set.mem_univ _,?_⟩
  simp only [φ,forces,Sum.elim_inl,Sum.elim_inr,Matrix.cons_val_zero,Matrix.cons_val_one,
    show (0 : Fin 1) = Fin.last 0 from rfl,Fin.snoc_last]
  constructor
  · apply (d.V.1.1 t a j).mpr
    intro k hk kj
    exact ⟨k,hk,d.ord.2.2.1 _ hk,t,s,g,tr k r s hk hr hs
      (tr k i r hk hi hr (tr k j i hk hj hi kj ji) ir) rs,Context.self d.ctx t k hk⟩
  · exact fun k hk kj m => no ⟨k,hk,tr k j i hk hj hi kj ji,m⟩

private theorem ext (X Y' : Y) (h : ∀ t, J t X ↔ J t Y') : X = Y' := by
  obtain ⟨a,ha,rfl⟩ := d.W.onto X
  obtain ⟨b,hb,rfl⟩ := d.W.onto Y'
  obtain ⟨i,hi,u⟩ := d.below ha hb (fun t => (h t).mp)
  obtain ⟨j,hj,w⟩ := d.below hb ha (fun t => (h t).mpr)
  obtain ⟨k,hk,ki,kj⟩ := d.W.gen.1.2.2.2 _ hi _ hj
  have H := d.W.gen.1.1
  refine (d.equal ha hb).mpr ⟨k,hk,Context.bothEq d.ctx (H _ hk) ?_ ?_⟩
  · exact fun t s g r hr rk => u t s g r hr (d.ord.2.2.2 _ _ _ hr (H _ hk) (H _ hi) rk ki)
  · exact fun t s g r hr rk => w t s g r hr (d.ord.2.2.2 _ _ _ hr (H _ hk) (H _ hj) rk kj)


private theorem child (h : ck x a) (g : graphValue E a b q) :
    ∃ y, E y x ∧ ck y b := by
  obtain ⟨i,hi,k⟩ := g
  obtain ⟨t,ht,s,hs,l⟩ := ((d.law.2.2.1 p).2 _ _ h i).mp hi
  obtain ⟨rfl,_⟩ := (pairEquality E d.H _ _ _ _ _ _ k l).mp rfl
  exact ⟨t,ht,hs⟩

private theorem edge (h : ck x a) (e : E y x) (f : ck y b) : graphValue E a b p := by
  obtain ⟨i,k,_⟩ := pairExists E d.H b p
  exact ⟨i,((d.law.2.2.1 p).2 _ _ h i).mpr ⟨y,e,b,f,k⟩,k⟩

set_option maxHeartbeats 1200000 in
private theorem reflectEq (x : A) :
    ∀ y a b q, ck x a → ck y b → E q P → EQ a b q → x = y := by
  let i := ↑₅ (0 : Fin 3)
  let j := ↑₅ (1 : Fin 3)
  let k := ↑₅ (2 : Fin 3)
  refine inductionOn d.H (fun x => ∀ y a b q, ck x a → ck y b → E q P → EQ a b q → x = y)
    (univ (univ (univ (univ ((useOne N.checkF i v4 v2).imp
      ((useOne N.checkF i v3 v1).imp ((Core.mem v0 j).imp
        ((Formula.relabel ![j,k,v2,v1,v0] C.equal).imp (Core.eq v4 v3)))))))))
    ![p,P,R] ?_ ?_ x
  · intro t
    unfold i j k
    realizeView E
  intro t ih y a b q ha hb hq h
  have sub (a b : A) (u : test E C.inclusion P R a b q) (s : A)
      (g : graphValue E a s p) : ∃ r w m, E r P ∧ graphValue E b w m ∧ EQ s w r := by
    have l := d.ord.2.2.1 _ hq
    have f := (d.V.1.2.1 a b q).mp u s p g q hq l (d.top.2 _ hq)
    obtain ⟨r,hr,_,w,m,gw,_,e⟩ := (d.V.1.1 _ _ _).mp f q hq l
    exact ⟨r,w,m,hr,gw,e⟩
  obtain ⟨u,w⟩ := (d.V.1.2.2 _ _ _ hq).mp h
  apply extSet d.H
  intro s
  constructor
  · intro hs
    obtain ⟨c,hc,_⟩ := (d.law.2.2.1 p).1 s
    obtain ⟨r,m,n,hr,g,e⟩ := sub _ _ u c (d.edge ha hs hc)
    obtain ⟨l,hl,hm⟩ := d.child hb g
    exact (ih s (.inl hs) l c m r hc hm hr e).symm ▸ hl
  · intro hs
    obtain ⟨c,hc,_⟩ := (d.law.2.2.1 p).1 s
    obtain ⟨r,m,n,hr,g,e⟩ := sub _ _ w c (d.edge hb hs hc)
    obtain ⟨l,hl,hm⟩ := d.child ha g
    have e' := (d.V.1.2.2 m c r hr).mpr (And.symm ((d.V.1.2.2 c m r hr).mp e))
    exact (ih l (.inl hl) s m c r hm hc hr e') ▸ hl

private theorem pair (X Y' : Y) : ∃ B, twoSet J X Y' B := by
  obtain ⟨a,ha,rfl⟩ := d.W.onto X
  obtain ⟨b,hb,rfl⟩ := d.W.onto Y'
  obtain ⟨i,ki,_⟩ := pairExists E d.H a p
  obtain ⟨j,kj,_⟩ := pairExists E d.H b p
  obtain ⟨c,hc⟩ := two d.H i j
  have n : isName E P c := by
    apply (unfoldName d.H _ _).mpr
    intro t ht
    rcases (hc t).mp ht with rfl|rfl
    · exact ⟨a,ha,p,d.top.1,ki⟩
    · exact ⟨b,hb,p,d.top.1,kj⟩
  refine ⟨v c,fun t => (d.W.eval c n t).trans ?_⟩
  constructor
  · rintro ⟨q,_,s,⟨l,hl,k⟩,rfl⟩
    rcases (hc l).mp hl with e|e
    · exact .inl (congrArg v (((pairEquality E d.H _ _ _ _ _ _ k ki).mp e).1))
    · exact .inr (congrArg v (((pairEquality E d.H _ _ _ _ _ _ k kj).mp e).1))
  · rintro (rfl|rfl)
    · exact ⟨p,d.topG,a,⟨i,(hc i).mpr (.inl rfl),ki⟩,rfl⟩
    · exact ⟨p,d.topG,b,⟨j,(hc j).mpr (.inr rfl),kj⟩,rfl⟩

private noncomputable def nameOf (x : A) := Classical.choose ((d.law.2.2.1 p).1 x)
private noncomputable def old (x : A) := v (d.nameOf x)
private theorem spec (x : A) : ck x (d.nameOf x) :=
  (Classical.choose_spec ((d.law.2.2.1 p).1 x)).1
private theorem valEq (h : ck x a) : v a = d.old x :=
  congrArg v (((d.law.2.2.1 p).1 x).unique h (d.spec x))
private theorem inj : Function.Injective d.old := by
  intro x y e
  obtain ⟨q,hq,h⟩ := (d.equal (d.named (d.spec x)) (d.named (d.spec y))).mp e
  exact d.reflectEq x y _ _ q (d.spec x) (d.spec y) (d.W.gen.1.1 _ hq) h

private theorem members (x : A) (t : Y) :
    J t (d.old x) ↔ ∃ y, E y x ∧ d.old y = t := by
  rw [old,d.W.eval _ (d.named (d.spec x))]
  constructor
  · rintro ⟨q,_,s,g,rfl⟩
    obtain ⟨y,hy,f⟩ := d.child (d.spec x) g
    exact ⟨y,hy,(d.valEq f).symm⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨p,d.topG,_,d.edge (d.spec x) hy (d.spec y),rfl⟩

private theorem up (h : E x y) : J (d.old x) (d.old y) :=
  (d.members _ _).mpr ⟨x,h,rfl⟩
private theorem empty (h : Omega.voidSet E z) : Omega.voidSet J (d.old z) := by
  intro t ht
  obtain ⟨x,hx,_⟩ := (d.members _ _).mp ht
  exact h _ hx

private theorem next (h : Omega.nextSet E x y) : Omega.nextSet J (d.old x) (d.old y) := by
  intro t
  rw [d.members,d.members]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rcases (h i).mp hi with e|rfl
    · exact .inl ⟨i,e,rfl⟩
    · exact .inr rfl
  · rintro (⟨i,hi,rfl⟩|rfl)
    · exact ⟨i,(h i).mpr (.inl hi),rfl⟩
    · exact ⟨x,(h x).mpr (.inr rfl),rfl⟩


omit d in
private theorem negReal {α : Type} (T : Atomic.Test) (i j x y q : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α
      (Core.ball i ((Core.eval (some j) none (some q)).imp
        (Formula.relabel ![some i,some j,some x,some y,none] T).not)) s ↔
      negative E (s i) (s j) (test E T (s i) (s j) (s x) (s y)) (s q) := by
  realizeView E

set_option maxHeartbeats 1600000 in
private theorem omega (ho : Omega.leastInductive E o) :
    Omega.leastInductive J (d.old o) := by
  obtain ⟨z,hz,ez⟩ := ho.1.1
  refine ⟨⟨⟨_,d.up hz,d.empty ez⟩,?_⟩,?_⟩
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := (d.members _ _).mp ht
    obtain ⟨y,hy,n⟩ := ho.1.2 x hx
    exact ⟨_,d.up hy,d.next n⟩
  intro B hB
  obtain ⟨a,ha,rfl⟩ := d.W.onto B
  obtain ⟨Z,hZ,eZ⟩ := hB.1
  have e : Z = d.old z := d.ext _ _ fun t => iff_of_false (eZ t) (d.empty ez t)
  rw [e] at hZ
  obtain ⟨i,hi,fi⟩ := (d.mem (d.named (d.spec z)) ha).mp hZ
  let F := fun x q => IN (d.nameOf x) a q
  let bad := fun q => ∃ x y b c, ck x b ∧ ck y c ∧ Omega.nextSet E x y ∧
    IN b a q ∧ negative E P R (IN c a) q
  have no : ∀ q ∈ G, ¬ bad q := by
    rintro q hq ⟨x,y,b,c,hb,hc,n,u,w⟩
    have m := (d.mem (d.named hb) ha).mpr ⟨q,hq,u⟩
    rw [d.valEq hb] at m
    obtain ⟨T,hT,nT⟩ := hB.2 _ m
    have et : T = v c := by
      rw [d.valEq hc]
      exact d.ext _ _ fun t => (nT t).trans (d.next n t).symm
    rw [et] at hT
    obtain ⟨j,hj,fj⟩ := (d.mem (d.named hc) ha).mp hT
    obtain ⟨k,hk,kq,kj⟩ := d.W.gen.1.2.2.2 _ hq _ hj
    exact w k (d.W.gen.1.1 _ hk) kq
      ((d.V.2.1 c a).2.1 _ _ (d.W.gen.1.1 _ hj) (d.W.gen.1.1 _ hk) kj fj)
  suffices db : ∃ D, ∀ q, E q D ↔ E q P ∧ bad q from by
    obtain ⟨D,hD⟩ := db
    obtain ⟨U,hU⟩ := cut d.H P (fun q => E q D ∨ ∀ r, E r D → ¬ LE r q)
      (Core.mem v0 (some 0) ⊔ Core.ball (some 0) (Core.eval (↑₂ 1) v0 v1).not) ![D,R]
      (by intro q; realizeView E)
    have denseU : dense E P R U := by
      refine ⟨fun q h => ((hU q).mp h).1,?_⟩
      intro q hq
      by_cases h : ∃ r, E r D ∧ LE r q
      · obtain ⟨r,hr,l⟩ := h
        exact ⟨r,(hU r).mpr ⟨((hD r).mp hr).1,.inl hr⟩,l⟩
      · exact ⟨q,(hU q).mpr ⟨hq,.inr fun r hr l => h ⟨r,hr,l⟩⟩,d.ord.2.2.1 _ hq⟩
    obtain ⟨j,hj,uj⟩ := d.W.gen.2 U denseU
    have avoid := ((hU j).mp uj).2.resolve_left (fun h => no _ hj ((hD j).mp h).2)
    obtain ⟨q,hq,qi,qj⟩ := d.W.gen.1.2.2.2 _ hi _ hj
    have qp := d.W.gen.1.1 _ hq
    have allF : ∀ x, E x o → F x q := by
      refine indBy d.H ho (fun x => F x q)
        (exist (useOne N.checkF (↑₂ 0) v1 v0 ⊓
          Formula.relabel ![↑₂ 1,↑₂ 2,v0,↑₂ 3,↑₂ 4] C.member)) ![p,P,R,a,q] ?_ ?_ ?_
      · intro x
        let _ := interpret E
        simp only [Core.satisfies,existClause,Formula.realize_inf,oneReal,atomAt,Option.elim]
        change (∃ b, ck x b ∧ IN b a q) ↔ F x q
        unfold F
        exact ⟨fun ⟨b,hb,m⟩ => ((d.law.2.2.1 p).1 x).unique hb (d.spec x) ▸ m,
          fun m => ⟨_,d.spec x,m⟩⟩
      · intro t et
        have tz : t = z := extSet d.H fun s => iff_of_false (et s) (ez s)
        subst t
        exact (d.V.2.1 _ _).2.1 i q (d.W.gen.1.1 _ hi) qp qi fi
      · intro x y _ n f
        apply ((d.V.2.1 (d.nameOf y) a).2.2 q qp).mp
        intro r hr rq
        by_contra hn
        exact avoid r ((hD r).mpr ⟨hr,x,y,_,_,d.spec x,d.spec y,n,
          (d.V.2.1 _ _).2.1 q r qp hr rq f,fun s hs sr m => hn ⟨s,hs,sr,m⟩⟩)
          (d.ord.2.2.2 _ _ _ hr qp (d.W.gen.1.1 _ hj) rq qj)
    intro t ht
    obtain ⟨x,hx,rfl⟩ := (d.members _ _).mp ht
    exact (d.mem (d.named (d.spec x)) ha).mpr ⟨q,hq,allF x hx⟩
  let l := ↑₅ (0 : Fin 4)
  let m := ↑₅ (1 : Fin 4)
  let k := ↑₅ (2 : Fin 4)
  let s := ↑₅ (3 : Fin 4)
  refine cut d.H P bad
    (exist (exist (exist (exist (useOne N.checkF l v3 v1 ⊓ (useOne N.checkF l v2 v0 ⊓
      (Core.successor v3 v2 ⊓ (Formula.relabel ![m,k,v1,s,v4] C.member ⊓
        Core.ball m ((Core.eval (some k) v0 v5).imp
          (Formula.relabel ![some m,some k,v1,some s,v0] C.member).not))))))))) ![p,P,R,a] ?_
  intro q
  let _ := interpret E
  simp only [Core.satisfies,existClause,Formula.realize_inf,oneReal,atomAt,negReal,
    Core.successor,univClause,Formula.realize_iff,Formula.realize_sup,memReal,eqReal,Option.elim]
  rfl


private theorem twoUp (h : twoSet E x y z) :
    twoSet J (d.old x) (d.old y) (d.old z) := by
  intro t
  rw [d.members]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ((h i).mp hi).imp (congrArg d.old) (congrArg d.old)
  · rintro (rfl|rfl)
    · exact ⟨x,(h x).mpr (.inl rfl),rfl⟩
    · exact ⟨y,(h y).mpr (.inr rfl),rfl⟩

private theorem pairUp (h : kuratowski E x y z) :
    kuratowski J (d.old x) (d.old y) (d.old z) := by
  obtain ⟨i,hi,j,hj,k⟩ := h
  exact ⟨_,d.twoUp hi,_,d.twoUp hj,d.twoUp k⟩

omit d in
private theorem coord {i j k l t : Y} (h : kuratowski J i j t) (g : kuratowski J k l t) :
    i = k ∧ j = l := by
  have e := (firstCoord g i).mp ((firstCoord h i).mpr rfl)
  subst k
  have m (x : Y) := (coords h x).symm.trans (coords g x)
  have a := (m j).mp (.inr rfl)
  have b := (m l).mpr (.inr rfl)
  rcases a with rfl|e
  · exact ⟨rfl,(or_self_iff.mp b).symm⟩
  · exact ⟨rfl,e⟩

private theorem graph {f : A} :
    graphValue J (d.old f) (d.old x) (d.old y) ↔ graphValue E f x y := by
  constructor
  · rintro ⟨t,ht,k⟩
    obtain ⟨s,hs,rfl⟩ := (d.members _ _).mp ht
    obtain ⟨i,hi,j,hj,u⟩ := k
    obtain ⟨a,_,ea⟩ := (d.members _ _).mp ((u i).mpr (.inl rfl))
    obtain ⟨b,_,eb⟩ := (d.members _ _).mp ((u j).mpr (.inr rfl))
    subst i j
    have down (a b c : A) (h : twoSet J (d.old a) (d.old b) (d.old c)) : twoSet E a b c := by
      intro t
      have memiff : J (d.old t) (d.old c) ↔ E t c := by
        refine ⟨fun m => ?_,d.up⟩
        obtain ⟨r,hr,e⟩ := (d.members _ _).mp m
        exact d.inj e ▸ hr
      exact memiff.symm.trans ((h _).trans (or_congr d.inj.eq_iff d.inj.eq_iff))
    exact ⟨s,hs,a,down _ _ _ hi,b,down _ _ _ hj,down _ _ _ u⟩
  · rintro ⟨i,hi,k⟩
    exact ⟨_,d.up hi,d.pairUp k⟩

private theorem forcing {f : A} (h : isForcing E x f z) :
    isForcing J (d.old x) (d.old f) (d.old z) := by
  obtain ⟨⟨⟨_,rel,refl',tr⟩,anti⟩,hz,top'⟩ := h
  refine ⟨⟨⟨⟨_,d.up hz⟩,?_,?_,?_⟩,?_⟩,d.up hz,?_⟩
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := (d.members _ _).mp ht
    obtain ⟨j,hj,k,hk,u⟩ := rel _ hi
    exact ⟨_,d.up hj,_,d.up hk,d.pairUp u⟩
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := (d.members _ _).mp ht
    exact d.graph.mpr (refl' _ hi)
  · intro i j k hi hj hk
    obtain ⟨a,ha,rfl⟩ := (d.members _ _).mp hi
    obtain ⟨b,hb,rfl⟩ := (d.members _ _).mp hj
    obtain ⟨c,hc,rfl⟩ := (d.members _ _).mp hk
    exact fun u w => d.graph.mpr (tr _ _ _ ha hb hc (d.graph.mp u) (d.graph.mp w))
  · intro i j hi hj
    obtain ⟨a,ha,rfl⟩ := (d.members _ _).mp hi
    obtain ⟨b,hb,rfl⟩ := (d.members _ _).mp hj
    exact fun u w => congrArg d.old (anti _ _ ha hb (d.graph.mp u) (d.graph.mp w))
  · intro i hi
    obtain ⟨a,ha,rfl⟩ := (d.members _ _).mp hi
    exact d.graph.mpr (top' _ ha)


/- Form the restriction by retaining checked ordered pairs at conditions
which force their first coordinate into the given name. -/
set_option maxHeartbeats 1200000 in
private theorem restrictName (f : A) (ha : isName E P a) :
    ∃ B, ∀ t, J t B ↔ ∃ x y i, E i f ∧ kuratowski E x y i ∧
      J (d.old x) (v a) ∧ d.old i = t := by
  obtain ⟨D,hD,_⟩ := existsDomain E d.H (d.nameOf f)
  obtain ⟨U,hU,_⟩ := existsProduct E d.H D P
  let K := fun w => ∃ s r x y i b, kuratowski E s r w ∧ E i f ∧ kuratowski E x y i ∧
    ck i s ∧ ck x b ∧ IN b a r
  let par := fun i : Fin 5 => some (↑₆ i)
  obtain ⟨B,hB⟩ := cut d.H U K
    (exist (exist (exist (exist (exist (exist
      (Core.pair v5 v4 (some v5) ⊓ (Core.mem v1 (par 0) ⊓ (Core.pair v3 v2 v1 ⊓
      (useOne N.checkF (par 1) v1 v5 ⊓ (useOne N.checkF (par 1) v3 v0 ⊓
       Formula.relabel ![par 2,par 3,v0,par 4,v4] C.member)))))))))))
    ![f,p,P,R,a] (by intro w; realizeView E)
  have n : isName E P B := by
    apply (unfoldName d.H _ _).mpr
    intro w hw
    obtain ⟨u,s,r,x,y,i,b,k,_,_,hs,_⟩ := (hB w).mp hw
    obtain ⟨l,_,m,hm,j⟩ := (hU w).mp u
    obtain ⟨_,rfl⟩ := (pairEquality E d.H _ _ _ _ _ _ k j).mp rfl
    exact ⟨s,d.named hs,r,hm,k⟩
  refine ⟨v B,fun t => (d.W.eval B n t).trans ?_⟩
  constructor
  · rintro ⟨q,hq,c,⟨w,hw,g⟩,rfl⟩
    obtain ⟨_,s,r,x,y,i,b,k,hi,j,hs,hb,m⟩ := (hB w).mp hw
    obtain ⟨rfl,rfl⟩ := (pairEquality E d.H _ _ _ _ _ _ g k).mp rfl
    refine ⟨x,y,i,hi,j,?_,(d.valEq hs).symm⟩
    rw [← d.valEq hb]
    exact (d.mem (d.named hb) ha).mpr ⟨q,hq,m⟩
  · rintro ⟨x,y,i,hi,j,m,rfl⟩
    obtain ⟨q,hq,u⟩ := (d.mem (d.named (d.spec x)) ha).mp m
    obtain ⟨w,k,_⟩ := pairExists E d.H (d.nameOf i) q
    have sd := (hD _).mpr ⟨p,d.edge (d.spec f) hi (d.spec i)⟩
    exact ⟨q,hq,_,⟨w,(hB w).mpr ⟨(hU _).mpr ⟨_,sd,q,d.W.gen.1.1 _ hq,k⟩,
      _,q,x,y,i,_,k,hi,j,d.spec i,d.spec x,u⟩,k⟩,rfl⟩

private theorem chain (ho : Omega.leastInductive E o) (h : injectsInto E x o) (y : Y) :
    ccc J (d.old x) y := by
  intro B hB
  obtain ⟨a,ha,rfl⟩ := d.W.onto B
  obtain ⟨f,hf,rf,jf⟩ := h
  obtain ⟨T,hT⟩ := d.restrictName f ha
  have read (i j : Y) : graphValue J T i j ↔
      J i (v a) ∧ ∃ s t, graphValue E f s t ∧ d.old s = i ∧ d.old t = j := by
    constructor
    · rintro ⟨u,hu,k⟩
      obtain ⟨s,t,w,hw,g,m,rfl⟩ := (hT u).mp hu
      obtain ⟨rfl,rfl⟩ := coord k (d.pairUp g)
      exact ⟨m,s,t,⟨w,hw,g⟩,rfl,rfl⟩
    · rintro ⟨m,s,t,⟨w,hw,g⟩,rfl,rfl⟩
      exact ⟨_,(hT _).mpr ⟨s,t,w,hw,g,m,rfl⟩,d.pairUp g⟩
  have total (i : Y) (hi : J i (v a)) : ∃! j, graphValue J T i j := by
    obtain ⟨s,hs,rfl⟩ := (d.members _ _).mp (hB.1 i hi)
    obtain ⟨t,ht,ut⟩ := hf.1.2 _ hs
    refine ⟨_,(read _ _).mpr ⟨hi,s,t,ht,rfl,rfl⟩,?_⟩
    intro j hj
    obtain ⟨_,l,m,g,e,rfl⟩ := (read _ _).mp hj
    obtain rfl := d.inj e
    exact congrArg d.old (ut _ g)
  refine ⟨_,d.omega ho,T,⟨⟨fun i => ⟨fun hi => (total i hi).exists,
    fun ⟨j,hj⟩ => ((read _ _).mp hj).1⟩,total⟩,?_⟩,?_,?_⟩
  · intro t ht
    obtain ⟨s,u,w,_,g,m,rfl⟩ := (hT _).mp ht
    exact ⟨_,m,_,d.pairUp g⟩
  · intro i j h
    obtain ⟨_,s,t,g,_,rfl⟩ := (read _ _).mp h
    exact d.up (rf _ _ g)
  · intro i j k h l
    obtain ⟨_,s,t,g,rfl,rfl⟩ := (read _ _).mp h
    obtain ⟨_,u,w,b,rfl,e⟩ := (read _ _).mp l
    obtain rfl := d.inj e
    exact congrArg d.old (jf _ _ _ g b)


omit d in
private theorem single {X S Z : Y} (pairing : ∀ i j, ∃ k, twoSet J i j k)
    (h : trivial J Z X S) : isForcing J X S Z := by
  have m := (h.1 Z).mpr rfl
  obtain ⟨i,hi⟩ := pairing Z Z
  obtain ⟨j,hj⟩ := pairing i i
  have k : kuratowski J Z Z j := ⟨i,hi,i,hi,hj⟩
  have r : stronger J S Z Z := ⟨j,(h.2 j).mpr k,k⟩
  have e : ∀ t, J t X → t = Z := fun t => (h.1 t).mp
  refine ⟨⟨⟨⟨Z,m⟩,fun t ht => ⟨Z,m,Z,m,(h.2 t).mp ht⟩,?_,?_⟩,?_⟩,m,?_⟩
  · intro t ht
    rw [e t ht]
    exact r
  · intro a b c ha _ hc _ _
    rw [e a ha,e c hc]
    exact r
  · exact fun a b ha hb _ _ => (e a ha).trans (e b hb).symm
  · intro a ha
    rw [e a ha]
    exact r

private theorem unitSmall {u : A} (ho : Omega.leastInductive E o)
    (hz : Omega.voidSet E z) (hu : Omega.nextSet E z u) : setIncl E u o := by
  obtain ⟨i,hi,ei⟩ := ho.1.1
  have e : i = z := extSet d.H fun t => iff_of_false (ei t) (hz t)
  subst i
  intro t ht
  have l := ((hu t).mp ht).resolve_left (hz t)
  exact l.symm ▸ hi

private theorem trivialFacts {u l : A} (ho : Omega.leastInductive E o)
    (hz : Omega.voidSet E z) (hu : Omega.nextSet E z u) (hl : E z l)
    (X S : Y) (h : trivial J (d.old z) X S) :
    isForcing J X S (d.old z) ∧ ccc J X S ∧ setIncl J X (d.old l) := by
  refine ⟨single d.pair h,?_,fun t ht => ?_⟩
  · have e : X = d.old u := by
      apply d.ext
      intro t
      rw [h.1,d.next hu t]
      exact (or_iff_right (d.empty hz t)).symm
    rw [e]
    exact d.chain ho (inclusionInjection d.H (d.unitSmall ho hz hu)) S
  · rw [(h.1 t).mp ht]
    exact d.up hl

private theorem groundFacts {u l : A} (ho : Omega.leastInductive E o)
    (hz : Omega.voidSet E z) (hu : Omega.nextSet E z u) (hl : E z l)
    (h : cohenCopy E o l z u x y ∨ trivial E z x y) :
    isForcing E x y z ∧ injectsInto E x o ∧ setIncl E x l := by
  have sm := d.unitSmall ho hz hu
  rcases h with ⟨b,X,B,U,S,f,data,hf,range,_,pos,_⟩|h
  · have count := ((Cohen.ground E d.H d.ac).2 _ _ _ _ _ _ _ _ data).2.2
      (inclusionInjection d.H sm)
    obtain ⟨w,hw,g,hg⟩ := count
    have e : w = o := extSet d.H fun t => ⟨hw.2 o ho.1 t,ho.2 w hw.1 t⟩
    subst w
    have rev : injectsInto E x U := by
      apply Reduction.smallImage d.H d.ac hf.1
      intro i hi
      obtain ⟨j,hj⟩ := (range i).mp hi
      exact ⟨j,(hf.1.1.1 _).mpr ⟨i,hj⟩,hj⟩
    refine ⟨pos,injectionTrans d.H rev ⟨g,hg⟩,?_⟩
    intro i hi
    obtain ⟨j,hj⟩ := (range i).mp hi
    exact hf.2.1 j i hj
  · refine ⟨single (two d.H) h,inclusionInjection d.H ?_,?_⟩
    · intro i hi
      rw [(h.1 i).mp hi]
      exact sm z ((hu z).mpr (.inr rfl))
    · intro i hi
      rw [(h.1 i).mp hi]
      exact hl

end Data

theorem facts_conditional : Specs.JointFoundations.FND02.MAViewChecks.facts_type.{w} := by
  intro A _ _ E H ac C N law P R p ord top V G Y _ J v W o l z u cw cl t ho _ hz hu hl hw hc ht
  let d : Data E C N P R p G J v := ⟨H,ac,law,ord,top,V,W⟩
  rw [d.valEq hw,d.valEq ht,d.valEq hc]
  refine ⟨d.ext,d.pair,d.omega ho,d.trivialFacts ho hz hu hl,?_⟩
  intro x y q s h hq hs
  rw [d.valEq hq,d.valEq hs]
  obtain ⟨pos,sm,sub⟩ := d.groundFacts ho hz hu hl h
  refine ⟨d.forcing pos,d.chain ho sm _,?_⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := (d.members _ _).mp hi
  exact d.up (sub _ hj)

end JointFoundations.FND02.MAViewChecks

theorem _root_.«JointFoundations».«FND02».«MAViewChecks».«facts» : _root_.«Specs».«JointFoundations».«FND02».«MAViewChecks».«facts_type» :=
  @_root_.«JointFoundations».«FND02».«MAViewChecks».«facts_conditional»
