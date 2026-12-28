import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.TwoStep
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Mixing
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingConventions
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_03
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w u
namespace JointFoundations.FND02.TwoStep
open Core Core.Forcing Core.Names Core.Atomic Core.ForcingSyntax Core.TwoStep
open NameProof HierarchyProof SyntaxProof FormulaTruth
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private pairReal unfoldName from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private defines atomAt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
open private topGuard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_02
open Mixing
open private Context Context.self Context.sym Context.transport Context.substTree from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Mixing

theorem localTests : Specs.JointFoundations.FND02.TwoStep.local_type.{u} := Reduction.localTests

set_option maxHeartbeats 1200000
variable {A : Type w} [Nonempty A] {E : A → A → Prop} {C : Atomic.Codes}
  {P R Q S t B I J p q r x y z a b : A}
local notation "IN" => test E C.member P R
local notation "EQ" => test E C.equal P R
local notation "LE" => TwoStep.below E C P R Q S
local notation "L" => stronger E R
local notation "NM" => isName E P
local notation "Kp" => kuratowski E
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "s₃" x:max => some (some (some x))
local notation "s₅" x:max => some (some (some (some (some x))))


structure Data (E : A → A → Prop) (C : Atomic.Codes) (P R : A) : Prop where
  H : modelsZF E
  ac : Core.satisfies E choiceAx default
  ord : isPreorder E P R
  V : Core.Mixing.valid E C P R

namespace Data
variable (d : Data E C P R)
include d

theorem refl (h : E p P) : L p p := d.ord.2.2.1 p h
theorem tr (hr : E r P) (hq : E q P) (hp : E p P) : L r q → L q p → L r p := d.ord.2.2.2 r q p hr hq hp
theorem down (hp : E p P) (hq : E q P) (l : L q p) : IN x y p → IN x y q :=
  (d.V.2.1 x y).2.1 p q hp hq l

theorem goodF {α : Type} {n} (v : α → A) (f : Tree α n) (b : Fin n → A) : good E P R (forces E C P R Set.univ v f b) :=
  forcingLaws E P R d.ord C d.V.2.1 d.V.2.2 Set.univ v f b

theorem lower (hp : E p P) (hq : E q P) (l : L q p) : LE x y p → LE x y q :=
  (d.goodF ![S,Q,Q] edge ![y,x]).1 p q hp hq l

private theorem ctx : Context E C P R :=
  Context.mk d.H ((choiceEquivalences E d.H).2.2.mpr d.ac) d.ord d.V

theorem selfEq (hp : E p P) (x) : EQ x x p := Context.self d.ctx x p hp
theorem symEq (hp : E p P) (e : EQ x y p) : EQ y x p := Context.sym d.ctx hp e
theorem substMem (hp : E p P) (e : EQ x y p) (h : IN x z p) : IN y z p :=
  Context.transport d.ctx hp e (d.selfEq hp z) h

theorem substLE (hp : E p P) (e : EQ x a p) (f : EQ y b p) (h : LE x y p) : LE a b p :=
  Context.substTree d.ctx ![S,Q,Q] edge ![y,x] ![b,a] p hp (by
    intro i
    fin_cases i
    · exact f
    · exact e) h

omit d in
theorem unique (H : modelsZF E) (k : Kp p x a) (j : Kp q y a) : p = q ∧ x = y :=
  (pairEquality E H _ _ _ _ _ _ k j).mp rfl

theorem info (i : Iteration E C P R Q S B I J) (ha : E a I) (k : Kp p x a) :
    E p P ∧ E x B ∧ IN x Q p := by
  obtain ⟨q,y,j,m⟩ := (i.cond a).mp ha
  obtain ⟨rfl,rfl⟩ := unique d.H k j
  exact m

theorem make (i : Iteration E C P R Q S B I J) (hp : E p P) (hx : E x B)
    (m : IN x Q p) : ∃ a, E a I ∧ Kp p x a := by
  obtain ⟨a,k,_⟩ := pairExists E d.H p x
  exact ⟨a,(i.cond a).mpr ⟨p,x,k,hp,hx,m⟩,k⟩

theorem build (f : Factor E C P R Q S t) {o} (top : greatest E P R o) (X : A) :
    ∃ B I J, (∀ x, E x X → NM x → E x B) ∧ Iteration E C P R Q S B I J := by
  obtain ⟨B,nb,inc,cov⟩ := (Mixing.ground E d.H d.ac C P R d.ord d.V).2.2 Q X f.carrier
  have cover (p x) (hp : E p P) (nx : NM x) (m : IN x Q p) :
      ∃ y, E y B ∧ EQ x y p := by
    obtain ⟨y,h,e,_⟩ := cov x p nx hp m
    exact ⟨y,h,e⟩
  obtain ⟨U,u,_⟩ := existsProduct E d.H P B
  obtain ⟨I,hi⟩ := cut d.H U (fun a => ∃ p x, Kp p x a ∧ IN x Q p)
    (k := 3) (exist (exist (Core.pair v1 v0 v2 ⊓
      Formula.relabel ![s₃ 0,s₃ 1,v0,s₃ 2,v1] C.member))) ![P,R,Q] (by
      intro a
      let _ := interpret E
      simp only [Core.satisfies,existClause,Formula.realize_inf,pairReal,atomAt,Option.elim]
      rfl)
  have cond (a) : E a I ↔ ∃ p x, Kp p x a ∧ E p P ∧ E x B ∧ IN x Q p := by
    rw [hi,u]
    constructor
    · rintro ⟨⟨p,hp,x,hx,k⟩,q,y,j,m⟩
      obtain ⟨rfl,rfl⟩ := unique d.H k j
      exact ⟨p,x,k,hp,hx,m⟩
    · rintro ⟨p,x,k,hp,hx,m⟩
      exact ⟨⟨p,hp,x,hx,k⟩,p,x,k,m⟩
  obtain ⟨W,w,_⟩ := existsProduct E d.H I I
  let β := Option (Option (Option (Option (Option (Option (Option (Fin 4)))))))
  let up : Fin 4 → β := fun i => some (some (s₅ i))
  let va : β := some (s₅ none)
  let vb : β := s₅ none
  obtain ⟨g,hg⟩ := defines.{w} C edge (β := β) (up 0) (up 1) v3 ⊤
    ![up 3,up 2,up 2] ![v0,v2]
  let D := fun z => ∃ a b p x q y, Kp a b z ∧ Kp p x a ∧ Kp q y b ∧ L p q ∧ LE x y p
  obtain ⟨J,hj⟩ := cut d.H W D (k := 4)
    (exist (exist (exist (exist (exist (exist
      (Core.pair vb v4 va ⊓ (Core.pair v3 v2 vb ⊓ (Core.pair v1 v0 v4 ⊓
        (Core.eval (up 1) v3 v1 ⊓ g)))))))))) ![P,R,Q,S] (by
      intro a
      let _ := interpret E
      simp only [Core.satisfies,existClause,Formula.realize_inf,pairReal,realEval,Option.elim,D,stronger]
      apply exists_congr; intro b
      apply exists_congr; intro c
      apply exists_congr; intro p
      apply exists_congr; intro x
      apply exists_congr; intro q
      apply exists_congr; intro y
      let s : β → A := fun i => i.elim y fun j => j.elim q fun k => k.elim x fun l =>
        l.elim p fun m => m.elim c fun n => n.elim b fun o => o.elim a ![P,R,Q,S]
      have h := hg E s
      rw [topGuard] at h
      exact and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right' h))))
  have rel (a b p x q y) (ha : E a I) (hb : E b I) (ka : Kp p x a) (kb : Kp q y b) :
      stronger E J a b ↔ L p q ∧ LE x y p := by
    constructor
    · rintro ⟨z,hz,k⟩
      obtain ⟨_,a',b',p',x',q',y',l,j,m,h⟩ := (hj z).mp hz
      obtain ⟨rfl,rfl⟩ := unique d.H k l
      obtain ⟨rfl,rfl⟩ := unique d.H ka j
      obtain ⟨rfl,rfl⟩ := unique d.H kb m
      exact h
    · rintro ⟨l,h⟩
      obtain ⟨z,k,_⟩ := pairExists E d.H a b
      exact ⟨z,(hj z).mpr ⟨(w z).mpr ⟨a,ha,b,hb,k⟩,a,b,p,x,q,y,k,ka,kb,l,h⟩,k⟩
  obtain ⟨v,hv,e⟩ := cover o t top.1 f.top (f.mem o top.1)
  obtain ⟨i,k,_⟩ := pairExists E d.H o v
  have hi' := (cond i).mpr ⟨o,v,k,top.1,hv,d.substMem top.1 e (f.mem o top.1)⟩
  refine ⟨B,I,J,inc,nb,cover,cond,rel,⟨⟨i,hi'⟩,fun z hz => (w z).mp ((hj z).mp hz).1,?_,?_⟩,i,hi',?_⟩
  · intro a ha
    obtain ⟨p,x,j,hp,hx,m⟩ := (cond a).mp ha
    exact (rel _ _ _ _ _ _ ha ha j j).mpr ⟨d.refl hp,f.refl p x hp (nb x hx) m⟩
  · intro a b c ha hb hc ab bc
    obtain ⟨p,x,j,hp,hx,m⟩ := (cond a).mp ha
    obtain ⟨q,y,l,hq,hy,n⟩ := (cond b).mp hb
    obtain ⟨r,z,g,hr,hz,o'⟩ := (cond c).mp hc
    obtain ⟨pq,xy⟩ := (rel _ _ _ _ _ _ ha hb j l).mp ab
    obtain ⟨qr,yz⟩ := (rel _ _ _ _ _ _ hb hc l g).mp bc
    have pr := d.tr hp hq hr pq qr
    exact (rel _ _ _ _ _ _ ha hc j g).mpr ⟨pr,f.trans p x y z hp (nb x hx) (nb y hy)
      (nb z hz) m (d.down hq hp pq n) (d.down hr hp pr o') xy (d.lower hq hp pq yz)⟩
  · intro a ha
    obtain ⟨p,x,j,hp,hx,m⟩ := (cond a).mp ha
    have po := top.2 p hp
    exact (rel _ _ _ _ _ _ ha hi' j k).mpr ⟨po,d.substLE hp (d.selfEq hp x)
      ((d.V.2.2 t v).2.1 o p top.1 hp po e) (f.greatest p x hp (nb x hx) m)⟩


def refines (E : A → A → Prop) (C : Atomic.Codes) (P R Q S D y q : A) :=
  ∃ x, isName E P x ∧ test E C.member P R x Q q ∧ test E C.member P R x D q ∧ TwoStep.below E C P R Q S x y q

theorem denseIff (D : A) (hp : E p P) : denseName E C P R Q S D p ↔
    ∀ q, E q P → L q p → ∀ y, NM y → IN y Q q →
      denseAt E P R (refines E C P R Q S D y) q := by
  let v := ![S,Q,D]
  let b := fun y => Fin.snoc (α := fun _ => A) Fin.elim0 y
  let m : T 2 := .conj (.member (.inr 1) (.inl 1)) (.conj (.member (.inr 1) (.inl 2)) edge)
  let bad : T 1 := .conj (.member (.inr 0) (.inl 1)) (.neg (.ex m))
  have step (x y q : A) : forces E C P R Set.univ v m (Fin.snoc (b y) x) q ↔
      IN x Q q ∧ IN x D q ∧ LE x y q := by
    have e : Fin.snoc (α := fun _ => A) (b y) x = ![y,x] := by
      funext i
      fin_cases i <;> rfl
    rw [e]
    rfl
  change negative E P R (forces E C P R Set.univ v (.ex bad) Fin.elim0) p ↔ _
  constructor
  · intro h q hq qp y ny my r hr rq
    by_contra no
    apply h r hr (d.tr hr hq hp rq qp)
    intro s hs sr
    refine ⟨s,hs,d.refl hs,y,ny,Set.mem_univ _,d.down hq hs (d.tr hs hr hq sr rq) my,?_⟩
    intro a ha as' g
    obtain ⟨c,hc,ca,x,nx,_,u⟩ := g a ha (d.refl ha)
    exact no ⟨c,hc,d.tr hc ha hr ca (d.tr ha hs hr as' sr),x,nx,(step x y c).mp u⟩
  · intro h q hq qp g
    obtain ⟨r,hr,rq,y,ny,_,my,no⟩ := g q hq (d.refl hq)
    apply no r hr (d.refl hr)
    intro s hs sr
    obtain ⟨a,ha,as',x,nx,u⟩ := h r hr (d.tr hr hq hp rq qp) y ny my s hs sr
    exact ⟨a,ha,as',x,nx,Set.mem_univ _,(step x y a).mpr u⟩

theorem reverseDense (i : Iteration E C P R Q S B I J) (D : A) (den : dense E I J D) :
    ∃ U, NM U ∧ (∀ x p, graphValue E U x p ↔ graphValue E D p x) ∧
      ∀ p, E p P → denseName E C P R Q S U p := by
  obtain ⟨W,w,_⟩ := existsProduct E d.H B P
  obtain ⟨U,h⟩ := cut d.H W (fun z => ∃ x p, Kp x p z ∧ graphValue E D p x)
    (k := 1) (exist (exist (Core.pair v1 v0 v2 ⊓ Core.eval (s₃ 0) v0 v1))) ![D] (by
      intro a
      let _ := interpret E
      simp only [Core.satisfies,existClause,Formula.realize_inf,pairReal,realEval,Option.elim]
      rfl)
  have rev (x p) : graphValue E U x p ↔ graphValue E D p x := by
    constructor
    · rintro ⟨z,hz,k⟩
      obtain ⟨_,y,q,l,g⟩ := (h z).mp hz
      obtain ⟨rfl,rfl⟩ := unique d.H k l
      exact g
    · rintro ⟨a,ha,k⟩
      obtain ⟨hp,hx,_⟩ := d.info i (den.1 a ha) k
      obtain ⟨z,j,_⟩ := pairExists E d.H x p
      exact ⟨z,(h z).mpr ⟨(w z).mpr ⟨x,hx,p,hp,j⟩,x,p,j,a,ha,k⟩,j⟩
  refine ⟨U,(unfoldName d.H P U).mpr ?_,rev,?_⟩
  · intro z hz
    obtain ⟨x,hx,p,hp,k⟩ := (w z).mp ((h z).mp hz).1
    exact ⟨x,i.names x hx,p,hp,k⟩
  intro p hp
  apply (d.denseIff U hp).mpr
  intro q hq _ y ny my r hr rq
  obtain ⟨z,hz,e⟩ := i.cover q y hq ny my
  obtain ⟨a,ha,ka⟩ := d.make i hr hz (d.down hq hr rq (d.substMem hq e my))
  obtain ⟨b,hb,ba⟩ := den.2 a ha
  have ib := den.1 b hb
  obtain ⟨s,x,k,hs,hx,mx⟩ := (i.cond b).mp ib
  obtain ⟨sr,xz⟩ := (i.rel _ _ _ _ _ _ ib ha k ka).mp ba
  have eq := (d.V.2.2 y z).2.1 q s hq hs (d.tr hs hr hq sr rq) e
  refine ⟨s,hs,sr,x,i.names x hx,mx,(d.V.1.1 x U s).mpr ?_,
    d.substLE hs (d.selfEq hs x) (d.symEq hs eq) xz⟩
  intro j hj js
  exact ⟨j,hj,d.refl hj,x,s,(rev x s).mpr ⟨b,hb,k⟩,js,d.selfEq hj x⟩

theorem liftDense (i : Iteration E C P R Q S B I J) (D p : A) (_ : NM D) (hp : E p P)
    (h : denseName E C P R Q S D p) :
    ∃ U, (∀ a, E a U ↔ E a I ∧ ∃ q x, Kp q x a ∧ IN x D q) ∧
      ∀ a q x, E a I → Kp q x a → L q p → denseBelow E I J U a := by
  obtain ⟨U,u⟩ := cut d.H I (fun a => ∃ q x, Kp q x a ∧ IN x D q)
    (k := 3) (exist (exist (Core.pair v1 v0 v2 ⊓
      Formula.relabel ![s₃ 0,s₃ 1,v0,s₃ 2,v1] C.member))) ![P,R,D] (by
      intro a
      let _ := interpret E
      simp only [Core.satisfies,existClause,Formula.realize_inf,pairReal,atomAt,Option.elim]
      rfl)
  refine ⟨U,u,?_⟩
  intro a q x ha ka qp
  refine ⟨fun b hb => ((u b).mp hb).1,ha,?_⟩
  intro b hb ba
  obtain ⟨r,y,kb,hr,hy,my⟩ := (i.cond b).mp hb
  have rq := ((i.rel _ _ _ _ _ _ hb ha kb ka).mp ba).1
  have rp := d.tr hr (d.info i ha ka).1 hp rq qp
  obtain ⟨s,hs,sr,z,nz,mz,zd,zy⟩ := (d.denseIff D hp).mp h r hr rp y
    (i.names y hy) my r hr (d.refl hr)
  obtain ⟨v,hv,e⟩ := i.cover s z hs nz mz
  obtain ⟨c,hc,kc⟩ := d.make i hs hv (d.substMem hs e mz)
  exact ⟨c,(u c).mpr ⟨hc,s,v,kc,d.substMem hs e zd⟩,
    (i.rel _ _ _ _ _ _ hc hb kc kb).mpr ⟨sr,d.substLE hs e (d.selfEq hs y) zy⟩⟩

theorem transfer (f : Factor E C P R Q S t) (i : Iteration E C P R Q S B I J) :
    transfers E C P R Q S B I J := by
  refine ⟨?_,d.reverseDense i,d.liftDense i,fun p x hp hx m q hq l =>
    d.make i hq hx (d.down hp hq l m)⟩
  intro p x y a b ha hb k l e
  obtain ⟨hp,hx,m⟩ := d.info i ha k
  have h := f.refl p x hp (i.names x hx) m
  exact ⟨(i.rel _ _ _ _ _ _ ha hb k l).mpr ⟨d.refl hp,d.substLE hp (d.selfEq hp x) e h⟩,
    (i.rel _ _ _ _ _ _ hb ha l k).mpr ⟨d.refl hp,d.substLE hp e (d.selfEq hp x) h⟩⟩

theorem project (f : Factor E C P R Q S t) (i : Iteration E C P R Q S B I J)
    (K : Set A) (k : genericOver E I J K) : genericOver E P R (first E P R I K) := by
  have key {a p x} (ha : a ∈ K) (ka : Kp p x a) : p ∈ first E P R I K := by
    have hp := (d.info i (k.1.1 _ ha) ka).1
    exact ⟨hp,a,ha,k.1.1 _ ha,p,x,ka,d.refl hp⟩
  refine ⟨⟨fun _ h => h.1,?_,?_,?_⟩,?_⟩
  · obtain ⟨a,ha⟩ := k.1.2.1
    obtain ⟨p,x,j,_⟩ := (i.cond a).mp (k.1.1 _ ha)
    exact ⟨p,key ha j⟩
  · rintro p ⟨hp,a,ha,ia,q,x,j,l⟩ r hr pr
    exact ⟨hr,a,ha,ia,q,x,j,d.tr (d.info i ia j).1 hp hr l pr⟩
  · rintro p ⟨hp,a,ha,ia,q,x,j,l⟩ s ⟨hs,b,hb,ib,r,y,m,n⟩
    obtain ⟨c,hc,ca,cb⟩ := k.1.2.2.2 _ ha _ hb
    have ic := k.1.1 _ hc
    obtain ⟨v,z,g,hv,_⟩ := (i.cond c).mp ic
    exact ⟨v,key hc g,d.tr hv (d.info i ia j).1 hp
      ((i.rel _ _ _ _ _ _ ic ia g j).mp ca).1 l,d.tr hv (d.info i ib m).1 hs
      ((i.rel _ _ _ _ _ _ ic ib g m).mp cb).1 n⟩
  intro D den
  obtain ⟨U,u⟩ := cut d.H I (fun a => ∃ p x, Kp p x a ∧ E p D)
    (k := 1) (exist (exist (Core.pair v1 v0 v2 ⊓ mem v1 (s₃ 0)))) ![D] (by
      intro a
      let _ := interpret E
      simp only [Core.satisfies,existClause,Formula.realize_inf,pairReal,memReal,Option.elim]
      rfl)
  have du : dense E I J U := by
    refine ⟨fun a h => ((u a).mp h).1,?_⟩
    intro a ha
    obtain ⟨p,x,j,hp,hx,m⟩ := (i.cond a).mp ha
    obtain ⟨q,hq,l⟩ := den.2 p hp
    have qp := den.1 q hq
    have n := d.down hp qp l m
    obtain ⟨b,hb,g⟩ := d.make i qp hx n
    exact ⟨b,(u b).mpr ⟨hb,q,x,g,hq⟩,(i.rel _ _ _ _ _ _ hb ha g j).mpr
      ⟨l,f.refl q x qp (i.names x hx) n⟩⟩
  obtain ⟨a,ha,ua⟩ := k.2 U du
  obtain ⟨_,p,x,j,m⟩ := (u a).mp ua
  exact ⟨p,key ha j,m⟩
end Data

theorem ground : Specs.JointFoundations.FND02.TwoStep.ground_type.{w} := by
  intro A _ E H ac C P R o Q S t pre top v f X
  have d : Data E C P R := ⟨H,ac,pre,v⟩
  obtain ⟨B,I,J,inc,i⟩ := d.build f top X
  exact ⟨B,I,J,inc,i,d.transfer f i,d.project f i⟩

private theorem twoTruth {n} (v : Fin 3 → A) (b : Fin n → A) (i j k : Fin n) :
    ForcingSyntax.truth E v (two i j k) b ↔ twoSet E (b i) (b j) (b k) := by
  simp only [two,ForcingSyntax.truth,Sum.elim_inr,Fin.snoc_last,Fin.snoc_castSucc,
    not_exists,not_not,twoSet]
  apply forall_congr'
  intro x
  tauto

private theorem edgeTruth (v : Fin 3 → A) (b : Fin 2 → A) :
    ForcingSyntax.truth E v edge b ↔ stronger E (v 0) (b 1) (b 0) := by
  simp only [edge,ForcingSyntax.truth,twoTruth,Sum.elim_inr,Sum.elim_inl]
  rfl

private theorem hitsTruth (v : Fin 3 → A) (b : Fin 0 → A) :
    ForcingSyntax.truth E v hits b ↔
      ∀ y, E y (v 1) → ∃ x, E x (v 1) ∧ E x (v 2) ∧ stronger E (v 0) x y := by
  simp only [hits,ForcingSyntax.truth,edgeTruth,Sum.elim_inr,Sum.elim_inl,
    not_exists,not_and,not_not]
  simp only [Classical.not_forall,Classical.not_imp,not_not,exists_prop]
  rfl

private theorem meetCone (H : modelsZF E) (pre : isPreorder E I J) {K : Set A}
    (k : genericOver E I J K) (ha : a ∈ K) {D} (den : denseBelow E I J D a) :
    ∃ b ∈ K, E b D := by
  obtain ⟨U,u⟩ := cut H I (fun x => E x D ∨ incompatible E I J x a)
    (k := 4) (mem v0 (some 0) ⊔
      (bex (some 1) (Core.eval (some (some 2)) v0 v1 ⊓
        Core.eval (some (some 2)) v0 (some (some 3)))).not) ![D,I,J,a] (by
      intro x
      let _ := interpret E
      simp only [Core.satisfies,Core.bex,existClause,Formula.realize_not,Formula.realize_sup,
        Formula.realize_inf,memReal,realEval,Option.elim]
      rfl)
  have du : dense E I J U := by
    refine ⟨fun _ h => ((u _).mp h).1,?_⟩
    intro x hx
    by_cases c : compatible E I J x a
    · obtain ⟨y,hy,yx,ya⟩ := c
      obtain ⟨z,hz,zy⟩ := den.2.2 y hy ya
      exact ⟨z,(u z).mpr ⟨den.1 z hz,.inl hz⟩,pre.2.2.2 z y x (den.1 z hz) hy hx zy yx⟩
    exact ⟨x,(u x).mpr ⟨hx,.inr c⟩,pre.2.2.1 x hx⟩
  obtain ⟨x,hx,m⟩ := k.2 U du
  obtain ⟨y,hy,l⟩ := k.1.2.2.2 x hx a ha
  exact ⟨x,hx,((u x).mp m).2.resolve_right fun n => n ⟨y,k.1.1 y hy,l⟩⟩

variable {F : Type w} {D : F → F → Prop} {G K : Set A} {v : A → F}

/-- A valuation into the extension, with the truth lemma and the valuation clause. -/
structure View (E : A → A → Prop) (C : Atomic.Codes) (P R : A)
    (G : Set A) (D : F → F → Prop) (v : A → F) : Prop where
  gen : genericOver E P R G
  onto : ∀ y, ∃ x, isName E P x ∧ v x = y
  eval : ∀ x, isName E P x → ∀ y, D y (v x) ↔
    ∃ p ∈ G, ∃ z, graphValue E x z p ∧ v z = y
  sound : ∀ {α : Type} {n} (a : α → A) (b : Fin n → A),
    (∀ i, isName E P (a i)) → (∀ i, isName E P (b i)) → ∀ φ : Tree α n,
    ForcingSyntax.truth D (v ∘ a) φ (v ∘ b) ↔
      ∃ p ∈ G, forces E C P R Set.univ a φ b p

namespace View
variable [Nonempty F] (h : View E C P R G D v)
include h

theorem memIff (nx : NM x) (ny : NM y) :
    D (v x) (v y) ↔ ∃ p ∈ G, IN x y p :=
  h.sound ![x,y] Fin.elim0 (by intro i; fin_cases i; exact nx; exact ny)
    (fun i => Fin.elim0 i) (.member (.inl 0) (.inl 1))

theorem eqIff (nx : NM x) (ny : NM y) :
    v x = v y ↔ ∃ p ∈ G, EQ x y p :=
  h.sound ![x,y] Fin.elim0 (by intro i; fin_cases i; exact nx; exact ny)
    (fun i => Fin.elim0 i) (.equal (.inl 0) (.inl 1))

theorem orderIff (f : Factor E C P R Q S t) (nx : NM x) (ny : NM y) :
    stronger D (v S) (v x) (v y) ↔ ∃ p ∈ G, LE x y p := by
  have e := h.sound ![S,Q,Q] ![y,x] (by
    intro j; fin_cases j; exact f.order; exact f.carrier; exact f.carrier)
    (by intro j; fin_cases j; exact ny; exact nx) edge
  rw [edgeTruth] at e
  exact e

theorem hitIff (f : Factor E C P R Q S t) (nx : NM x) :
    (∀ y, D y (v Q) → ∃ z, D z (v Q) ∧ D z (v x) ∧ stronger D (v S) z y) ↔
      ∃ p ∈ G, denseName E C P R Q S x p := by
  have e := h.sound ![S,Q,x] Fin.elim0 (by
    intro j; fin_cases j; exact f.order; exact f.carrier; exact nx)
    (fun j => Fin.elim0 j) hits
  rw [hitsTruth] at e
  exact e


variable (d : Data E C P R)
include d

theorem five {s u} (a : p ∈ G) (b : q ∈ G) (c : r ∈ G) (e : s ∈ G) (f : u ∈ G) :
    ∃ j ∈ G, L j p ∧ L j q ∧ L j r ∧ L j s ∧ L j u := by
  have g := h.gen.1
  have tr {x y z} (i : x ∈ G) (j : y ∈ G) (k : z ∈ G) :=
    d.tr (g.1 _ i) (g.1 _ j) (g.1 _ k)
  obtain ⟨x,hx,xp,xq⟩ := g.2.2.2 _ a _ b
  obtain ⟨y,hy,yr,ys⟩ := g.2.2.2 _ c _ e
  obtain ⟨z,hz,zx,zy⟩ := g.2.2.2 _ hx _ hy
  obtain ⟨j,hj,jz,ju⟩ := g.2.2.2 _ hz _ f
  have jx := tr hj hz hx jz zx
  have jy := tr hj hz hy jz zy
  exact ⟨j,hj,tr hj hx a jx xp,tr hj hx b jx xq,tr hj hy c jy yr,tr hj hy e jy ys,ju⟩

variable (f : Factor E C P R Q S t)
include f

omit d in
theorem reflexive {u} (m : D u (v Q)) : stronger D (v S) u u := by
  obtain ⟨x,nx,rfl⟩ := h.onto u
  obtain ⟨p,hp,g⟩ := (h.memIff nx f.carrier).mp m
  exact (h.orderIff f nx nx).mpr ⟨p,hp,f.refl p x (h.gen.1.1 _ hp) nx g⟩

theorem transitive {u w z} (mu : D u (v Q)) (mw : D w (v Q)) (mz : D z (v Q))
    (l : stronger D (v S) u w) (k : stronger D (v S) w z) : stronger D (v S) u z := by
  obtain ⟨x,nx,rfl⟩ := h.onto u
  obtain ⟨y,ny,rfl⟩ := h.onto w
  obtain ⟨a,na,rfl⟩ := h.onto z
  obtain ⟨p,hp,m⟩ := (h.memIff nx f.carrier).mp mu
  obtain ⟨q,hq,n⟩ := (h.memIff ny f.carrier).mp mw
  obtain ⟨r,hr,o⟩ := (h.memIff na f.carrier).mp mz
  obtain ⟨s,hs,g⟩ := (h.orderIff f nx ny).mp l
  obtain ⟨t',ht,j⟩ := (h.orderIff f ny na).mp k
  obtain ⟨i,hi,ip,iq,ir,is',it⟩ := h.five d hp hq hr hs ht
  have sub := h.gen.1.1
  have a' := sub i hi
  exact (h.orderIff f nx na).mpr ⟨i,hi,f.trans _ _ _ _ a' nx ny na (d.down (sub _ hp) a' ip m)
    (d.down (sub _ hq) a' iq n) (d.down (sub _ hr) a' ir o) (d.lower (sub _ hs) a' is' g)
    (d.lower (sub _ ht) a' it j)⟩

variable (i : Iteration E C P R Q S B I J)
include i

theorem sliceDense (U) (den : dense E I J U) :
    ∃ Z, dense D (v Q) (v S) Z ∧ ∀ y, D y Z ↔
      ∃ p ∈ G, ∃ x, graphValue E U p x ∧ v x = y := by
  obtain ⟨a,na,rev,hit⟩ := d.reverseDense i U den
  obtain ⟨p,hp⟩ := h.gen.1.2.1
  have co := (h.hitIff f na).mpr ⟨p,hp,hit p (h.gen.1.1 _ hp)⟩
  have eq (y) : D y (v a) ↔ ∃ p ∈ G, ∃ x, graphValue E U p x ∧ v x = y := by
    simp only [h.eval a na y,rev]
  refine ⟨v a,⟨?_,?_⟩,eq⟩
  · intro y hy
    obtain ⟨q,hq,x,⟨b,hb,k⟩,rfl⟩ := (eq y).mp hy
    obtain ⟨_,hx,m⟩ := d.info i (den.1 b hb) k
    exact (h.memIff (i.names x hx) f.carrier).mpr ⟨q,hq,m⟩
  intro y hy
  obtain ⟨x,_,m,l⟩ := co y hy
  exact ⟨x,m,l⟩

theorem joinGeneric (H : Set F) (g : genericOver D (v Q) (v S) H) :
    genericOver E I J {a | E a I ∧ ∃ p x, Kp p x a ∧ p ∈ G ∧ v x ∈ H} := by
  have meet (U) (den : dense E I J U) :
      ∃ a, (E a I ∧ ∃ p x, Kp p x a ∧ p ∈ G ∧ v x ∈ H) ∧ E a U := by
    obtain ⟨Z,dz,e⟩ := h.sliceDense d f i U den
    obtain ⟨y,hy,m⟩ := g.2 Z dz
    obtain ⟨p,hp,x,⟨a,ha,k⟩,rfl⟩ := (e y).mp m
    exact ⟨a,⟨den.1 _ ha,p,x,k,hp,hy⟩,ha⟩
  refine ⟨⟨fun _ m => m.1,?_,?_,?_⟩,meet⟩
  · obtain ⟨a,ha,_⟩ := meet I ⟨fun _ e => e,fun a m => ⟨a,m,i.pre.2.2.1 a m⟩⟩
    exact ⟨a,ha⟩
  · rintro a ⟨ha,p,x,k,hp,hx⟩ b hb ab
    obtain ⟨q,y,l,hq,hy,m⟩ := (i.cond b).mp hb
    obtain ⟨pq,xy⟩ := (i.rel _ _ _ _ _ _ ha hb k l).mp ab
    have qg := h.gen.1.2.2.1 p hp q hq pq
    have ny := i.names y hy
    have nx := i.names x (d.info i ha k).2.1
    exact ⟨hb,q,y,l,qg,g.1.2.2.1 _ hx _ ((h.memIff ny f.carrier).mpr ⟨q,qg,m⟩)
      ((h.orderIff f nx ny).mpr ⟨p,hp,xy⟩)⟩
  rintro a ⟨ha,p,x,k,hp,hx⟩ b ⟨hb,q,y,l,hq,hy⟩
  obtain ⟨u,hu,ux,uy⟩ := g.1.2.2.2 _ hx _ hy
  obtain ⟨z,nz,rfl⟩ := h.onto u
  have nx := i.names x (d.info i ha k).2.1
  have ny := i.names y (d.info i hb l).2.1
  obtain ⟨r,hr,m⟩ := (h.memIff nz f.carrier).mp (g.1.1 _ hu)
  obtain ⟨s,hs,j⟩ := (h.orderIff f nz nx).mp ux
  obtain ⟨w,hw,o⟩ := (h.orderIff f nz ny).mp uy
  obtain ⟨u,gu,up,uq,ur,us,uw⟩ := h.five d hp hq hr hs hw
  have sub := h.gen.1.1
  have pu := sub u gu
  have mz := d.down (sub r hr) pu ur m
  obtain ⟨t',ht,e⟩ := i.cover u z pu nz mz
  obtain ⟨c,hc,kc⟩ := d.make i pu ht (d.substMem pu e mz)
  have eq := (h.eqIff nz (i.names _ ht)).mpr ⟨u,gu,e⟩
  exact ⟨c,⟨hc,u,t',kc,gu,eq ▸ hu⟩,
    (i.rel _ _ _ _ _ _ hc ha kc k).mpr ⟨up,d.substLE pu e (d.selfEq pu x) (d.lower (sub s hs) pu us j)⟩,
    (i.rel _ _ _ _ _ _ hc hb kc l).mpr ⟨uq,d.substLE pu e (d.selfEq pu y) (d.lower (sub w hw) pu uw o)⟩⟩

theorem secondGeneric (k : genericOver E I J K) (e : G = first E P R I K) :
    genericOver D (v Q) (v S) {u | D u (v Q) ∧ ∃ a ∈ K, ∃ p x,
      Kp p x a ∧ stronger D (v S) (v x) u} := by
  have key {a p x} (ha : a ∈ K) (ka : Kp p x a) :
      p ∈ G ∧ NM x ∧ D (v x) (v Q) := by
    obtain ⟨hp,hx,m⟩ := d.info i (k.1.1 a ha) ka
    have pg : p ∈ G := e.symm ▸ (show p ∈ first E P R I K from
      ⟨hp,a,ha,k.1.1 a ha,p,x,ka,d.refl hp⟩)
    exact ⟨pg,i.names _ hx,(h.memIff (i.names _ hx) f.carrier).mpr ⟨p,pg,m⟩⟩
  have ord {a p x b q y} (ha : a ∈ K) (ka : Kp p x a) (hb : b ∈ K) (kb : Kp q y b)
      (l : stronger E J a b) : stronger D (v S) (v x) (v y) :=
    (h.orderIff f (key ha ka).2.1 (key hb kb).2.1).mpr
      ⟨p,(key ha ka).1,((i.rel _ _ _ _ _ _ (k.1.1 _ ha) (k.1.1 _ hb) ka kb).mp l).2⟩
  refine ⟨⟨fun _ m => m.1,?_,?_,?_⟩,?_⟩
  · obtain ⟨a,ha⟩ := k.1.2.1
    obtain ⟨p,x,j,_⟩ := (i.cond a).mp (k.1.1 _ ha)
    have m := (key ha j).2.2
    exact ⟨v x,m,a,ha,p,x,j,h.reflexive f m⟩
  · rintro u ⟨mu,a,ha,p,x,j,l⟩ w mw g
    exact ⟨mw,a,ha,p,x,j,h.transitive d f (key ha j).2.2 mu mw l g⟩
  · rintro u ⟨mu,a,ha,p,x,j,l⟩ w ⟨mw,b,hb,q,y,m,n⟩
    obtain ⟨c,hc,ca,cb⟩ := k.1.2.2.2 _ ha _ hb
    obtain ⟨r,z,g,_⟩ := (i.cond c).mp (k.1.1 _ hc)
    have mz := (key hc g).2.2
    exact ⟨v z,⟨mz,c,hc,r,z,g,h.reflexive f mz⟩,
      h.transitive d f mz (key ha j).2.2 mu (ord hc g ha j ca) l,
      h.transitive d f mz (key hb m).2.2 mw (ord hc g hb m cb) n⟩
  intro U den
  obtain ⟨x,nx,rfl⟩ := h.onto U
  obtain ⟨p,hp,hit⟩ := (h.hitIff f nx).mp (by
    intro y hy
    obtain ⟨z,hz,l⟩ := den.2 y hy
    exact ⟨z,den.1 _ hz,hz,l⟩)
  obtain ⟨U,u,du⟩ := d.liftDense i x p nx (h.gen.1.1 _ hp) hit
  rw [e] at hp
  obtain ⟨_,a,ha,ia,q,y,j,l⟩ := hp
  obtain ⟨b,hb,m⟩ := meetCone d.H i.pre k ha (du _ _ _ ia j l)
  obtain ⟨_,r,z,g,n⟩ := (u b).mp m
  obtain ⟨rg,nz,mz⟩ := key hb g
  exact ⟨v z,⟨mz,b,hb,r,z,g,h.reflexive f mz⟩,(h.memIff nz nx).mpr ⟨r,rg,n⟩⟩
end View

open private graphDown graphUp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names

private theorem child (H : modelsZF E) (nx : NM x) (k : graphValue E x y p) : NM y := by
  obtain ⟨a,ha,j⟩ := k
  obtain ⟨s,ns,q,_,l⟩ := (unfoldName H P x).mp nx a ha
  obtain ⟨rfl,rfl⟩ := Data.unique H j l
  exact ns

section Ambient
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "base" M:max => inner Vmem M
variable {M W : ZFSet.{u}} {N : Names.Codes}

private theorem pack (tr : transSet Vmem M) (P R : ↥M) (g : Set ↥M)
    (gen : genericOver (base M) P R g) :
    ∃ G, isGeneric Vmem M P.val R.val G ∧ {p : ↥M | p.val ∈ G} = g := by
  let G := ZFSet.sep (fun a => ∃ h : a ∈ M, (⟨a,h⟩ : ↥M) ∈ g) P.val
  have e : {p : ↥M | p.val ∈ G} = g := by
    ext p
    exact ZFSet.mem_sep.trans ⟨fun h => h.2.choose_spec,fun h => ⟨gen.1.1 p h,p.property,h⟩⟩
  exact ⟨G,(ExternalGround.groundGeneric M tr P R G
    (fun _ h => (ZFSet.mem_sep.mp h).1)).mp (by rw [e]; exact gen),e⟩

variable [Nonempty ↥M]

private theorem modelView (law : laws (M := ZFSet.{u}) Vmem N) (tr : transSet Vmem M)
    (H : modelsZF (base M)) (P R X : ↥M) (nx : isName (base M) P X)
    (G : ZFSet.{u}) (g : isGeneric Vmem M P.val R.val G)
    (na : ∀ x : ↥M, isName (base M) P x ↔ name Vmem N P.val x.val)
    (hw : extension N M P G W)
    (truth : ∀ {α : Type} {n} (a : α → ↥M) (b : α → ↥W) (c : Fin n → ↥M) (e : Fin n → ↥W),
      (∀ i, name Vmem N P.val (a i).val ∧ val Vmem N G (a i).val (b i).val) →
      (∀ i, name Vmem N P.val (c i).val ∧ val Vmem N G (c i).val (e i).val) →
      ∀ φ : Tree α n, ForcingSyntax.truth (base W) b φ e ↔
        ∃ p : ↥M, p.val ∈ G ∧ forces (base M) C P R Set.univ a φ c p) :
    Nonempty ↥W ∧ transSet Vmem W ∧ ∃ v : ↥M → ↥W,
      (∀ x, isName (base M) P x → ∀ y, val Vmem N G x.val y ↔ (v x).val = y) ∧
      View (base M) C P R {p | p.val ∈ G} (base W) v := by
  have lawG := law.2.2.2.2.1 G
  obtain ⟨z,hz,_⟩ := lawG.1 X.val
  have zw := (hw z).mpr ⟨_,X.property,(na X).mp nx,hz⟩
  have ex (x : ↥M) : ∃ y : ↥W, isName (base M) P x → val Vmem N G x.val y.val := by
    by_cases n : isName (base M) P x
    · obtain ⟨y,hy,_⟩ := lawG.1 x.val
      exact ⟨⟨y,(hw y).mpr ⟨_,x.property,(na x).mp n,hy⟩⟩,fun _ => hy⟩
    exact ⟨⟨z,zw⟩,fun m => (n m).elim⟩
  choose v hv using ex
  have eq (x : ↥M) (n : isName (base M) P x) (y) :
      val Vmem N G x.val y ↔ (v x).val = y :=
    ⟨fun l => (lawG.1 x.val).unique (hv x n) l,fun e => e ▸ hv x n⟩
  have step (x : ↥M) (n : isName (base M) P x) (y) :
      y ∈ (v x).val ↔ ∃ p : ↥M, p.val ∈ G ∧ ∃ s : ↥M, graphValue (base M) x s p ∧
        (v s).val = y := by
    refine (lawG.2 _ _ (hv x n) y).trans ?_
    constructor
    · rintro ⟨s,⟨p,hp,k⟩,l⟩
      obtain ⟨sm,pm,j⟩ := graphDown tr (x := x) k
      exact ⟨⟨p,pm⟩,hp,⟨s,sm⟩,j,(eq _ (child H n j) y).mp l⟩
    · rintro ⟨p,hp,s,j,l⟩
      exact ⟨s.val,⟨p.val,hp,graphUp tr j⟩,(eq _ (child H n j) y).mpr l⟩
  have onto (y) (hy : y ∈ W) : ∃ x : ↥M, isName (base M) P x ∧ (v x).val = y := by
    obtain ⟨x,hx,n,l⟩ := (hw y).mp hy
    have m := (na ⟨x,hx⟩).mpr n
    exact ⟨_,m,(eq _ m y).mp l⟩
  refine ⟨⟨⟨z,zw⟩⟩,?_,v,eq,(ExternalGround.groundGeneric M tr P R G
    (fun _ h => g.1.1 _ h)).mpr g,?_,?_,?_⟩
  · intro y hy a ha
    obtain ⟨x,n,rfl⟩ := onto y hy
    obtain ⟨_,_,s,_,rfl⟩ := (step x n a).mp ha
    exact (v s).property
  · intro y
    obtain ⟨x,n,e⟩ := onto y.val y.property
    exact ⟨x,n,Subtype.ext e⟩
  · intro x n y
    simp only [Subtype.ext_iff]
    exact step x n y.val
  intro α n a b ma mb φ
  exact truth a (v ∘ a) b (v ∘ b) (fun i => ⟨(na _).mp (ma i),hv _ (ma i)⟩)
    (fun i => ⟨(na _).mp (mb i),hv _ (mb i)⟩) φ


open Core.Reduction Reduction ExtensionProof
open private treeTransfer sameValue from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingConventions
open private ambient from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01

private theorem absoluteName (law : laws (M := ZFSet.{u}) Vmem N)
    (tr : transSet Vmem M) (H : modelsZF (base M)) (P x : ↥M) :
    isName (base M) P x ↔ name Vmem N P.val x.val := by
  obtain ⟨N',_,hn⟩ := names.{u+1}
  obtain ⟨l,_,ab⟩ := (hn Vmem).2 ambient
  have m := ((hn (base M)).2 H).1
  have abs := ab M tr ((hn (base M)).1.mpr ⟨m,fun a b => (pairExists _ H a b).exists⟩)
  exact (m.1 P x).symm.trans ((abs.1 P x).trans
    ((l.1 P.val x.val).trans (law.1 P.val x.val).symm))

/-- Use the quotient only for the truth lemma. Both the valuation and the
iteration conditions in the resulting view use the original names. -/
theorem actualPreorder : Specs.JointFoundations.FND02.TwoStep.actualPreorder_type.{u} := by
  obtain ⟨C,N,law,ok,mix⟩ := Mixing.generic.{u}
  refine ⟨C,N,law,?_⟩
  intro M _ tr E H ac P R o Q S t pre top
  have good := ok E H P R pre
  refine ⟨good,?_⟩
  intro f B I J i
  have d : Data E C P R := ⟨H,ac,pre,good⟩
  obtain ⟨A,T,r,j,pos,corr⟩ := Reduction.quotientOrder E H P R o pre top
  obtain ⟨a,ra⟩ := (j.fn.1.1 o).mp top.1
  have ord := pos a ra
  obtain ⟨_,naQ,extQ⟩ := mix M tr H ac A T a.val ((ExternalGround.groundPoset M tr A T a).mp ord)
  obtain ⟨c,b,mapAll⟩ := Reduction.transport.{u+1}
  have mapsR := (mapAll E H P R A T r pre j).1
  have na := absoluteName law tr H P
  have give (G : ZFSet.{u}) (gen : isGeneric Vmem M P.val R.val G) :
      ∃ W : ZFSet.{u}, extension N M P G W ∧ Nonempty ↥W ∧ transSet Vmem W ∧
        ∃ v : ↥M → ↥W, (∀ x, isName E P x → ∀ y, val Vmem N G x.val y ↔ (v x).val = y) ∧
          View E C P R {p | p.val ∈ G} (base W) v := by
    have g := (ExternalGround.groundGeneric M tr P R G (fun _ h => gen.1.1 _ h)).mpr gen
    obtain ⟨K,gk,e⟩ := pack tr A T _ ((corr.2.2.2.1 _ g.1).2.2.mp g)
    obtain ⟨W,hw,tq⟩ := extQ K gk
    have ve (x y : ↥M) (nx : isName E P x) (l : trName E c r x y) (z) :
        val Vmem N G x.val z ↔ val Vmem N K y.val z := by
      have eq := sameValue tr H law j mapsR.1 g.1 e
      constructor
      · intro vz
        obtain ⟨w,vw,_⟩ := (law.2.2.2.2.1 K).1 y.val
        exact (eq z x y nx l w vz vw).symm ▸ vw
      · intro vz
        obtain ⟨w,vw,_⟩ := (law.2.2.2.2.1 G).1 x.val
        exact eq w x y nx l z vw vz ▸ vw
    have ext : extension N M P G W := by
      intro z
      rw [hw]
      constructor
      · rintro ⟨y,hy,n,v⟩
        have ny := (naQ ⟨y,hy⟩).mpr n
        obtain ⟨x,l,_⟩ := mapsR.2.1.1 ⟨y,hy⟩
        have nx := (mapsR.2.1.2 _ _ ny l).1
        exact ⟨x.val,x.property,(na x).mp nx,(ve _ _ nx (mapsR.2.2 _ _ ny l) z).mpr v⟩
      · rintro ⟨x,hx,n,v⟩
        have nx := (na ⟨x,hx⟩).mpr n
        obtain ⟨y,l,_⟩ := mapsR.1.1 ⟨x,hx⟩
        exact ⟨y.val,y.property,(naQ y).mp (mapsR.1.2 _ _ nx l).1,(ve _ _ nx l z).mp v⟩
    refine ⟨W,ext,modelView law tr H P R Q f.carrier G gen na ext ?_⟩
    intro α n u w s z uw sz φ
    choose u' hu using fun i => (mapsR.1.1 (u i)).exists
    choose s' hs using fun i => (mapsR.1.1 (s i)).exists
    have nu i := (na _).mpr (uw i).1
    have ns i := (na _).mpr (sz i).1
    refine (tq u' w s' z (fun i => ⟨(naQ _).mp (mapsR.1.2 _ _ (nu i) (hu i)).1,
      (ve _ _ (nu i) (hu i) _).mp (uw i).2⟩) (fun i =>
      ⟨(naQ _).mp (mapsR.1.2 _ _ (ns i) (hs i)).1,(ve _ _ (ns i) (hs i) _).mp (sz i).2⟩) φ).trans ?_
    have ft := treeTransfer H j mapsR good.1 (ok E H A T ord.1.1).1 φ
      u u' (fun i => ⟨nu i,hu i⟩) s s' (fun i => ⟨ns i,hs i⟩)
    constructor
    · rintro ⟨q,hq,h⟩
      obtain ⟨p,hp,l⟩ := (Set.ext_iff.mp e q).mp hq
      exact ⟨p,hp,(ft p q l).mpr h⟩
    · rintro ⟨p,hp,h⟩
      obtain ⟨q,l⟩ := (j.fn.1.1 p).mp (g.1.1 p hp)
      exact ⟨q,(Set.ext_iff.mp e q).mpr ⟨p,hp,l⟩,(ft p q l).mp h⟩
  constructor
  · intro G gen
    obtain ⟨W,hw,ne,tw,v,eq,h⟩ := give G gen
    letI := ne
    refine ⟨W,(v Q).val,(v S).val,hw,(eq Q f.carrier _).mpr rfl,(eq S f.order _).mpr rfl,?_,?_⟩
    · intro U den
      obtain ⟨Z,dz,ez⟩ := h.sliceDense d f i U den
      refine ⟨Z.val,Z.property,(ExternalGround.groundDense W tw _ _ _).mp dz,?_⟩
      intro y
      constructor
      · intro hy
        let a : ↥W := ⟨y,tw _ Z.property _ hy⟩
        obtain ⟨p,hp,x,g,l⟩ := (ez a).mp hy
        obtain ⟨b,hb,k⟩ := g
        have nx := i.names x (d.info i (den.1 _ hb) k).2.1
        exact ⟨p,x,⟨b,hb,k⟩,hp,(eq x nx _).mpr (congrArg Subtype.val l)⟩
      · rintro ⟨p,x,⟨b,hb,k⟩,hp,l⟩
        have nx := i.names x (d.info i (den.1 _ hb) k).2.1
        rw [← (eq x nx _).mp l]
        exact (ez (v x)).mpr ⟨p,hp,x,⟨b,hb,k⟩,rfl⟩
    intro U genU
    have gu := (ExternalGround.groundGeneric W tw (v Q) (v S) U
      (fun _ h => genU.1.1 _ h)).mpr genU
    obtain ⟨K,gk,e⟩ := pack tr I J _ (h.joinGeneric d f i _ gu)
    refine ⟨K,gk,?_⟩
    intro a
    refine (Set.ext_iff.mp e a).trans ?_
    constructor
    · rintro ⟨ha,p,x,k,hp,m⟩
      have nx := i.names x (d.info i ha k).2.1
      exact ⟨ha,p,x,k,hp,(v x).val,m,(eq x nx _).mpr rfl⟩
    · rintro ⟨ha,p,x,k,hp,y,hy,l⟩
      have nx := i.names x (d.info i ha k).2.1
      exact ⟨ha,p,x,k,hp,show (v x).val ∈ U by rwa [(eq x nx _).mp l]⟩
  intro K genK
  have k := (ExternalGround.groundGeneric M tr I J K (fun _ h => genK.1.1 _ h)).mpr genK
  obtain ⟨G,gen,eg⟩ := pack tr P R _ (d.project f i _ k)
  obtain ⟨W,hw,ne,tw,v,eq,h⟩ := give G gen
  letI := ne
  obtain ⟨U,gu,e⟩ := pack tw (v Q) (v S) _ (h.secondGeneric d f i k eg)
  refine ⟨G,W,(v Q).val,(v S).val,U,gen,eg,hw,(eq Q f.carrier _).mpr rfl,
    (eq S f.order _).mpr rfl,gu,?_⟩
  intro y
  constructor
  · intro hy
    have my := gu.1.1 _ hy
    let u : ↥W := ⟨y,tw _ (v Q).property _ my⟩
    obtain ⟨_,a,ha,p,x,j,l⟩ := (Set.ext_iff.mp e u).mp hy
    have nx := i.names x (d.info i (k.1.1 _ ha) j).2.1
    exact ⟨my,a,ha,p,x,j,(v x).val,(eq x nx _).mpr rfl,graphUp tw l⟩
  · rintro ⟨my,a,ha,p,x,j,z,l,m⟩
    let u : ↥W := ⟨y,tw _ (v Q).property _ my⟩
    have nx := i.names x (d.info i (k.1.1 _ ha) j).2.1
    rw [← (eq x nx _).mp l] at m
    exact (Set.ext_iff.mp e u).mpr ⟨my,a,ha,p,x,j,
      (ExternalGround.groundValue W tw (v S) (v x) u).mpr
        ((ExternalGround.values _ _ _).mp m)⟩

theorem actual : Specs.JointFoundations.FND02.TwoStep.actual_type.{u} := by
  obtain ⟨C,N,law,h⟩ := actualPreorder.{u}
  refine ⟨C,N,law,?_⟩
  intro M _ tr E H ac P R o Q S t pos
  exact h M tr H ac P R o Q S t pos.1.1 pos.2

end Ambient
end JointFoundations.FND02.TwoStep
