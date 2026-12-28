import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Iterations
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C02_02
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w u
namespace JointFoundations.FND02.Iterations
open Core Core.Forcing Core.Names Core.Iterations Core.Reduction
open NameProof
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private graphUp graphDown from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private Reduction.buildMap Reduction.childName from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingConventions
open private TwoStep.pack from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep

theorem localTests : Specs.JointFoundations.FND02.Iterations.local_type.{u} :=
  TwoStep.localTests

variable {A : Type w} [Nonempty A] {E : A → A → Prop} {P R U V f r : A}

theorem preservation (H : modelsZF E) (h : isPreorder E P R) (_k : isPreorder E U V)
    (j : Core.Iterations.Projection E P R U V f r) :
    Core.Iterations.preserves E P R U V f r := by
  have src {b p} (m : graphValue E r b p) := (j.res.1.1 b).mpr ⟨p,m⟩
  have dst {b p} (m : graphValue E r b p) := (j.onto p).mpr ⟨b,m⟩
  have imageD (D) (d : predense E P R D) :
      ∃ L, elts E L = direct E f (elts E D) ∧ predense E U V L := by
    obtain ⟨L,l⟩ := cut H U (fun a => ∃ x, E x D ∧ graphValue E f x a)
      (Core.bex (some (0 : Fin 2)) (Core.eval (some (some 1)) none (some none))) ![D,f] (by
        intro x
        let _ := interpret E
        simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal,realEval,Option.elim]
        rfl)
    refine ⟨L,Set.ext fun a => (l a).trans (and_iff_right_of_imp ?_),
      fun a ha => ((l a).mp ha).1,?_⟩
    · rintro ⟨p,_,m⟩
      exact j.into p a m
    intro b hb
    obtain ⟨p,m⟩ := (j.res.1.1 b).mp hb
    obtain ⟨q,hq,v,hv,vp,vq⟩ := d.2 p (dst m)
    obtain ⟨c,n,cb⟩ := j.lift b p v m hv vp
    obtain ⟨a,t⟩ := (j.emb.1.1 q).mp (d.1 q hq)
    exact ⟨a,(l a).mpr ⟨j.into q a t,q,hq,t⟩,c,src n,cb,(j.adj c v a q n t).mp vq⟩
  refine ⟨imageD,?_,?_⟩
  · intro D d mx
    apply imageD D
    refine ⟨d.1,?_⟩
    intro p hp
    by_cases e : E p D
    · exact ⟨p,e,p,hp,h.2.2.1 p hp,h.2.2.1 p hp⟩
    exact mx p hp e
  intro K g
  have eq : direct E r K = back E f K := by
    ext p
    constructor
    · rintro ⟨b,hb,m⟩
      obtain ⟨a,t⟩ := (j.emb.1.1 p).mp (dst m)
      exact ⟨a,g.1.2.2.1 b hb a (j.into p a t)
        ((j.adj b p a p m t).mp (h.2.2.1 p (dst m))),t⟩
    · rintro ⟨a,ha,t⟩
      exact ⟨a,ha,j.retract p a t⟩
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_⟩,eq⟩
  · rintro p ⟨b,_,m⟩
    exact dst m
  · obtain ⟨b,hb⟩ := g.1.2.1
    obtain ⟨p,m⟩ := (j.res.1.1 b).mp (g.1.1 b hb)
    exact ⟨p,b,hb,m⟩
  · rintro p ⟨b,hb,m⟩ q hq pq
    obtain ⟨a,t⟩ := (j.emb.1.1 q).mp hq
    exact ⟨a,g.1.2.2.1 b hb a (j.into q a t) ((j.adj b p a q m t).mp pq),j.retract q a t⟩
  · rintro p ⟨a,ha,m⟩ q ⟨b,hb,n⟩
    obtain ⟨c,hc,ca,cb⟩ := g.1.2.2.2 a ha b hb
    obtain ⟨v,l⟩ := (j.res.1.1 c).mp (g.1.1 c hc)
    exact ⟨v,⟨c,hc,l⟩,j.mono c a v p l m ca,j.mono c b v q l n cb⟩
  · intro D d
    obtain ⟨L,l⟩ := cut H U (fun a => ∃ x, E x D ∧ graphValue E r a x)
      (Core.bex (some (0 : Fin 2)) (Core.eval (some (some 1)) (some none) none)) ![D,r] (by
        intro x
        let _ := interpret E
        simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal,realEval,Option.elim]
        rfl)
    have den : dense E U V L := by
      refine ⟨fun a ha => ((l a).mp ha).1,?_⟩
      intro b hb
      obtain ⟨p,m⟩ := (j.res.1.1 b).mp hb
      obtain ⟨v,hv,vp⟩ := d.2 p (dst m)
      obtain ⟨c,n,cb⟩ := j.lift b p v m (d.1 v hv) vp
      exact ⟨c,(l c).mpr ⟨src n,v,hv,n⟩,cb⟩
    obtain ⟨b,hb,bl⟩ := g.2 L den
    obtain ⟨_,p,hp,m⟩ := (l b).mp bl
    exact ⟨p,⟨b,hb,m⟩,hp⟩

theorem projection : Specs.JointFoundations.FND02.Iterations.projection_type.{w} := by
  obtain ⟨c,hc⟩ := Reduction.buildMap.{w} false
  exact ⟨c,fun E H P R U V f r h k j =>
    ⟨preservation H h k j,hc E H P U f j.into⟩⟩

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
theorem actual : Specs.JointFoundations.FND02.Iterations.actual_type.{u} := by
  obtain ⟨_,N,law,_⟩ := TwoStep.actual.{u}
  obtain ⟨c,proj⟩ := projection.{u+1}
  refine ⟨N,c,law,?_⟩
  intro M _ tr E H P R U V f r h k j
  obtain ⟨pr,push⟩ := proj E H P R U V f r h k j
  refine ⟨push,?_⟩
  intro K gen
  have g := (ExternalGround.groundGeneric M tr U V K gen.1.1).mpr gen
  obtain ⟨d,e⟩ := pr.2.2 _ g
  obtain ⟨G,hG,eq⟩ := TwoStep.pack tr P R _ d
  refine ⟨G,hG,eq,?_⟩
  have backEq := Set.ext_iff.mp (eq.trans e)
  have vg := law.2.2.2.2.1 G
  have vk := law.2.2.2.2.1 K
  have same (z : ZFSet.{u}) : ∀ x y : ↥M, isName E P x → trName E c f x y →
      ∀ w, val Vmem N G x.val z → val Vmem N K y.val w → z = w := by
    induction z using ZFSet.inductionOn with
    | _ z ih =>
      intro x y hx xy w vz vw
      have step := (push.2 x y hx xy).2
      apply ZFSet.ext
      intro t
      constructor
      · intro ht
        obtain ⟨s,⟨p,hp,m⟩,vs⟩ := (vg.2 _ _ vz t).mp ht
        obtain ⟨hs,mp,l⟩ := graphDown tr (x := x) m
        obtain ⟨a,ha,pa⟩ := (backEq ⟨p,mp⟩).mp hp
        obtain ⟨b,sb,_⟩ := push.1 ⟨s,hs⟩
        obtain ⟨u,vu,_⟩ := vk.1 b.val
        have tu := ih t ht _ _ (Reduction.childName H hx l).1 sb u vs vu
        exact (vk.2 _ _ vw t).mpr ⟨b.val,⟨a.val,ha,
          graphUp tr ((step b a).mpr ⟨_,_,l,sb,pa⟩)⟩,tu.symm ▸ vu⟩
      · intro ht
        obtain ⟨b,⟨a,ha,m⟩,vb⟩ := (vk.2 _ _ vw t).mp ht
        obtain ⟨hb,ma,l⟩ := graphDown tr (x := y) m
        obtain ⟨s,p,sp,sb,pa⟩ := (step _ _).mp l
        have hp : p.val ∈ G := (backEq p).mpr ⟨⟨a,ma⟩,ha,pa⟩
        obtain ⟨u,vu,_⟩ := vg.1 s.val
        have hu := (vg.2 _ _ vz u).mpr ⟨s.val,⟨p.val,hp,graphUp tr sp⟩,vu⟩
        have ut := ih u hu _ _ (Reduction.childName H hx sp).1 sb t vu vb
        exact ut ▸ hu
  intro x y hx xy z
  obtain ⟨v,hv,_⟩ := vg.1 x.val
  obtain ⟨w,hw,_⟩ := vk.1 y.val
  exact ⟨fun hz => (same z x y hx xy w hz hw).symm ▸ hw,
    fun hz => (same v x y hx xy z hv hz) ▸ hv⟩

open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private restrOn voidEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

variable {C : Atomic.Codes} {countable : Bool} {a Q S T F i j B D p q v : A}

theorem stageUnique (H : modelsZF E) (sys : System E C countable a Q S T F)
    (s : stage E F i P R B) (t : stage E F i U V D) : P = U ∧ R = V ∧ B = D := by
  obtain ⟨b,_,g⟩ := sys.dom
  obtain ⟨z,d,h,k,l⟩ := s
  obtain ⟨w,e,m,n,o⟩ := t
  have u := (g.1.2 i ((g.1.1 i).mpr ⟨z,h⟩)).unique h m
  obtain ⟨de,bd⟩ := (pairEquality E H _ _ _ _ _ _ l o).mp u
  exact ⟨((pairEquality E H _ _ _ _ _ _ k n).mp de).1,
    ((pairEquality E H _ _ _ _ _ _ k n).mp de).2,bd⟩

theorem stageIndex (sys : System E C countable a Q S T F)
    (s : stage E F i P R B) : E i a ∨ i = a := by
  obtain ⟨b,l,g⟩ := sys.dom
  obtain ⟨z,_,h,_⟩ := s
  exact (l i).mp ((g.1.1 i).mpr ⟨z,h⟩)

theorem stageOrder (H : modelsZF E) (sys : System E C countable a Q S T F)
    (s : stage E F i P R B) (hp : E p P) (hq : E q P) :
    stronger E R p q ↔ ∀ k, E k i → compares E C F Q S k p q := by
  constructor
  · rintro ⟨z,hz,l⟩
    obtain ⟨x,y,m,_,_,e⟩ := (sys.order _ _ _ _ s z).mp hz
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ l m).mp rfl
    exact e
  · intro e
    obtain ⟨z,hz,_⟩ := pairExists E H p q
    exact ⟨z,(sys.order _ _ _ _ s z).mpr ⟨p,q,hz,hp,hq,e⟩,hz⟩

theorem stageRestrict (H : modelsZF E) (sys : System E C countable a Q S T F)
    (s : stage E F i P R B) (t : stage E F j U V D)
    (ij : E i j ∨ i = j) (hp : E p U) (l : isRestriction E p i v) : E v P := by
  rcases ij with h | rfl
  · obtain ⟨_,_,_,_,_,u,g,_,_,_,m,hu,_⟩ := ((sys.carrier _ _ _ _ t p).mp hp).2.2 i h
    obtain ⟨rfl,_,_⟩ := stageUnique H sys s g
    exact (existsRestriction E H p i).unique m l ▸ hu
  · obtain ⟨rfl,_,_⟩ := stageUnique H sys s t
    have m : isRestriction E p i p := fun z => ⟨fun hz =>
      ⟨hz,((sys.carrier _ _ _ _ s p).mp hp).1.2 z hz⟩,And.left⟩
    exact (existsRestriction E H p i).unique m l ▸ hp

theorem trivialStart (H : modelsZF E) (sys : System E C countable a Q S T F)
    (s : stage E F i P R B) (z : Omega.voidSet E i) : ∀ x, E x P ↔ x = i := by
  have no {x y} (l : graphValue E i x y) : False := by
    obtain ⟨b,hb,_⟩ := l
    exact z b hb
  have g : graphOn E i i :=
    ⟨⟨fun x => iff_of_false (z x) (fun ⟨_,h⟩ => no h),fun x h => (z x h).elim⟩,
      fun x h => (z x h).elim⟩
  intro x
  rw [sys.carrier _ _ _ _ s]
  constructor
  · rintro ⟨h,_⟩
    apply voidEq H _ z
    intro b hb
    obtain ⟨u,hu,_⟩ := h.2 b hb
    exact z u hu
  rintro rfl
  refine ⟨g,?_,fun k h => (z k h).elim⟩
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E H
  obtain ⟨n,hn,_⟩ := ho.1.1
  exact ⟨x,o,if countable then o else n,x,
    fun k => iff_of_false (z k) (fun ⟨_,m,_⟩ => no m),ho,by cases countable <;> simp [hn],
    g,fun _ _ l => (no l).elim,fun _ _ _ l => (no l).elim⟩

open HierarchyProof SyntaxProof FormulaTruth Core.TwoStep Core.Atomic Core.Recursion
open private eqReal two power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realGraph realRestr from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private coords pairReal nameCode from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private successorOrd app from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
open private nameAt atomAt defines from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
open private topGuard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_02

namespace Construction
set_option maxHeartbeats 1500000
variable {α : Type} {o W x : A}

private def EdgeCode (E : A → A → Prop) (C : Atomic.Codes) (e : Form (Fin 7)) :=
  ∀ s : Fin 7 → A, Core.satisfies E e s ↔ below E C (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6)

private theorem edgeCode (E : A → A → Prop) (C : Atomic.Codes) :
    ∃ e, EdgeCode E C e := by
  obtain ⟨e,h⟩ := defines.{w} C edge (β := Fin 7) 0 1 6 ⊤ ![3,2,2] ![5,4]
  refine ⟨e,fun s => ?_⟩
  have t := h E s
  rw [topGuard] at t
  exact t

private theorem edgeReal {e} (h : EdgeCode E C e) (P R Q S x y v : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (Formula.relabel ![P,R,Q,S,x,y,v] e) s ↔
    below E C (s P) (s R) (s Q) (s S) (s x) (s y) (s v) := by
  let _ := interpret E
  rw [Formula.realize_relabel]
  exact h _

private def fits (E : A → A → Prop) (c : Bool) (o T p : A) :=
  ∃ D n f, (∀ i, E i D ↔ ∃ x, graphValue E p i x ∧ ¬ graphValue E T i x) ∧
    (if c then n = o else E n o) ∧ graphOn E f D ∧
    (∀ i k, graphValue E f i k → E k n) ∧
    ∀ i j k, graphValue E f i k → graphValue E f j k → i = j

private theorem fitsIff (H : modelsZF E) (ho : Omega.leastInductive E o) :
    fits E countable o T p ↔ small E countable T p := by
  constructor
  · rintro ⟨D,n,f,h,l⟩
    exact ⟨D,o,n,f,h,ho,l⟩
  rintro ⟨D,b,n,f,h,hb,l⟩
  have e : b = o := extSet H fun i => ⟨hb.2 o ho.1 i,ho.2 b hb.1 i⟩
  subst b
  exact ⟨D,n,f,h,l⟩

private def allowed (E : A → A → Prop) (W P x : A) :=
  isName E P x ∧ (E x W ∨ ∀ z, E z x → ∃ y r, E y W ∧ E r P ∧ kuratowski E y r z)

private def cond (E : A → A → Prop) (C : Atomic.Codes) (c : Bool)
    (o T Q F i p : A) :=
  graphOn E p i ∧ fits E c o T p ∧ ∀ k, E k i → legal E C F Q k p

private def rel (E : A → A → Prop) (C : Atomic.Codes) (Q S F i P z : A) :=
  ∃ p q, kuratowski E p q z ∧ E p P ∧ E q P ∧ ∀ k, E k i → compares E C F Q S k p q

private def make (E : A → A → Prop) (C : Atomic.Codes) (c : Bool)
    (o T Q S W i F z : A) :=
  ∃ P R B d, kuratowski E P R d ∧ kuratowski E d B z ∧
    (∀ p, E p P ↔ cond E C c o T Q F i p) ∧
    (∀ u, E u R ↔ rel E C Q S F i P u) ∧
    ∀ x, E x B ↔ allowed E W P x
local notation "v0" => none
local notation "v1" => (some none)
local notation "v2" => (some (some none))
local notation "v3" => (some (some (some none)))
local notation "v4" => (some (some (some (some none))))
local notation "v5" => (some (some (some (some (some none)))))
local notation "v6" => (some (some (some (some (some (some none))))))
local notation "v7" => (some (some (some (some (some (some (some none)))))))
local notation "v8" => (some (some (some (some (some (some (some (some none))))))))
local notation "up1" x:max => (some x)
local notation "up2" x:max => (some (some x))
local notation "up3" x:max => (some (some (some x)))
local notation "up4" x:max => (some (some (some (some x))))
local notation "up5" x:max => (some (some (some (some (some x)))))
local notation "up6" x:max => (some (some (some (some (some (some x))))))
local notation "up7" x:max => (some (some (some (some (some (some (some x)))))))
local notation "up8" x:max => (some (some (some (some (some (some (some (some x))))))))

private def stageF (F i P R B : α) : Form α :=
  (exist (exist ((Core.eval (up2 F) (up2 i) v1) ⊓
      ((Core.pair (up2 P) (up2 R) v0) ⊓
      ((Core.pair v0 (up2 B) v1))))))
private theorem stageReal (F i P R B : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (stageF  F i P R B) s ↔
      stage E  (s F) (s i) (s P) (s R) (s B) := by
  let _ := interpret E
  simp only [stageF,stage,existClause,Formula.realize_inf,
    realEval,
    pairReal,Option.elim]

private def allowedF (W P x : α) : Form α :=
  (app nameCode Fin.elim0 P x) ⊓
      (((Core.mem x W) ⊔ (univ (((Core.mem v0 (up1 x))).imp ((exist (exist ((Core.mem v1 (up3 W)) ⊓
      ((Core.mem v0 (up3 P)) ⊓
      ((Core.pair v1 v0 v2)))))))))))
private theorem allowedReal (W P x : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (allowedF  W P x) s ↔
      allowed E  (s W) (s P) (s x) := by
  let _ := interpret E
  simp only [allowedF,allowed,existClause,univClause,Formula.realize_inf,Formula.realize_sup,
    Formula.realize_imp,memReal,
    pairReal,Option.elim,nameAt]

private def fitsF (c : Bool) (o T p : α) : Form α :=
  (exist (exist (exist ((univ (((Core.mem v0 v3)).iff ((exist ((Core.eval (up5 p) v1 v0) ⊓
      (((Core.eval (up5 T) v1 v0)).not)))))) ⊓
      ((if c then Core.eq v1 (up3 o) else Core.mem v1 (up3 o)) ⊓
      ((Core.functionGraph v0 v2) ⊓
      ((univ (univ (((Core.eval v2 v1 v0)).imp ((Core.mem v0 v3))))) ⊓
      ((univ (univ (univ (((Core.eval v3 v2 v0)).imp (((Core.eval v3 v1 v0)).imp ((Core.eq v2 v1)))))))))))))))
private theorem fitsReal (c : Bool) (o T p : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (fitsF c o T p) s ↔
      fits E c (s o) (s T) (s p) := by
  let _ := interpret E
  cases c <;>
  simp only [fitsF,fits,existClause,univClause,Formula.realize_inf,
    Formula.realize_iff,Formula.realize_imp,Formula.realize_not,memReal,eqReal,realEval,
    realGraph,Option.elim,Bool.false_eq_true,ite_false,ite_true]

private def legalF (C : Atomic.Codes) (F Q i p : α) : Form α :=
  (exist (exist (exist (exist (exist (exist ((stageF (up6 F) (up6 i) v5 v4 v3) ⊓
      ((Core.eval (up6 Q) (up6 i) v2) ⊓
      ((Core.eval (up6 p) (up6 i) v1) ⊓
      ((Core.mem v1 v3) ⊓
      ((Core.restriction (up6 p) (up6 i) v0) ⊓
      ((Core.mem v0 v5) ⊓
      ((Formula.relabel ![v5,v4,v1,v2,v0] C.member))))))))))))))
private theorem legalReal (C : Atomic.Codes) (F Q i p : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (legalF C F Q i p) s ↔
      legal E C (s F) (s Q) (s i) (s p) := by
  let _ := interpret E
  simp only [legalF,legal,existClause,Formula.realize_inf,
    memReal,realEval,
    realRestr,Option.elim,stageReal,atomAt]

private def comparesF (e : Form (Fin 7)) (F Q S i p q : α) : Form α :=
  (exist (exist (exist (exist (exist (exist (exist (exist ((stageF (up8 F) (up8 i) v7 v6 v5) ⊓
      ((Core.eval (up8 Q) (up8 i) v4) ⊓
      ((Core.eval (up8 S) (up8 i) v3) ⊓
      ((Core.eval (up8 p) (up8 i) v2) ⊓
      ((Core.eval (up8 q) (up8 i) v1) ⊓
      ((Core.restriction (up8 p) (up8 i) v0) ⊓
      ((Formula.relabel ![v7,v6,v4,v3,v2,v1,v0] e))))))))))))))))
private theorem comparesReal {C : Atomic.Codes} {e} (he : EdgeCode E C e) (F Q S i p q : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (comparesF e F Q S i p q) s ↔
      compares E C (s F) (s Q) (s S) (s i) (s p) (s q) := by
  let _ := interpret E
  simp only [comparesF,compares,existClause,Formula.realize_inf,
    realEval,
    realRestr,Option.elim,stageReal,edgeReal he]

private def condF (C : Atomic.Codes) (c : Bool) (o T Q F i p : α) : Form α :=
  (Core.functionGraph p i) ⊓
      ((fitsF c o T p) ⊓
      ((univ (((Core.mem v0 (up1 i))).imp ((legalF C (up1 F) (up1 Q) v0 (up1 p)))))))
private theorem condReal (C : Atomic.Codes) (c : Bool) (o T Q F i p : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (condF C c o T Q F i p) s ↔
      cond E C c (s o) (s T) (s Q) (s F) (s i) (s p) := by
  let _ := interpret E
  simp only [condF,cond,univClause,Formula.realize_inf,
    Formula.realize_imp,memReal,
    realGraph,Option.elim,fitsReal,legalReal]

private def relF (e : Form (Fin 7)) (Q S F i P z : α) : Form α :=
  (exist (exist ((Core.pair v1 v0 (up2 z)) ⊓
      ((Core.mem v1 (up2 P)) ⊓
      ((Core.mem v0 (up2 P)) ⊓
      ((univ (((Core.mem v0 (up3 i))).imp ((comparesF e (up3 F) (up3 Q) (up3 S) v0 v2 v1))))))))))
private theorem relReal {C : Atomic.Codes} {e} (he : EdgeCode E C e) (Q S F i P z : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (relF e Q S F i P z) s ↔
      rel E C (s Q) (s S) (s F) (s i) (s P) (s z) := by
  let _ := interpret E
  simp only [relF,rel,existClause,univClause,Formula.realize_inf,
    Formula.realize_imp,memReal,
    pairReal,Option.elim,comparesReal he]

private def makeF (C : Atomic.Codes) (c : Bool) (e : Form (Fin 7)) (o T Q S W i F z : α) : Form α :=
  (exist (exist (exist (exist ((Core.pair v3 v2 v0) ⊓
      ((Core.pair v0 v1 (up4 z)) ⊓
      ((univ (((Core.mem v0 v4)).iff ((condF C c (up5 o) (up5 T) (up5 Q) (up5 F) (up5 i) v0)))) ⊓
      ((univ (((Core.mem v0 v3)).iff ((relF e (up5 Q) (up5 S) (up5 F) (up5 i) v4 v0)))) ⊓
      ((univ (((Core.mem v0 v2)).iff ((allowedF (up5 W) v4 v0)))))))))))))
private theorem makeReal (C : Atomic.Codes) (c : Bool) {e} (he : EdgeCode E C e) (o T Q S W i F z : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (makeF C c e o T Q S W i F z) s ↔
      make E C c (s o) (s T) (s Q) (s S) (s W) (s i) (s F) (s z) := by
  let _ := interpret E
  simp only [makeF,make,existClause,univClause,Formula.realize_inf,
    Formula.realize_iff,memReal,
    pairReal,Option.elim,condReal,relReal he,allowedReal]
open private unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

private theorem repSet (H : modelsZF E) (W P : A) :
    ∃ B, ∀ x, E x B ↔ allowed E W P x := by
  obtain ⟨Y,hY,_⟩ := existsProduct E H W P
  obtain ⟨U,hU⟩ := power H Y
  obtain ⟨b,hb⟩ := two H W U
  obtain ⟨d,hd⟩ := unionSet H b
  obtain ⟨B,hB⟩ := cut H d (allowed E W P)
    (allowedF (some (0 : Fin 2)) (some 1) none) ![W,P] (fun _ => allowedReal _ _ _ _)
  refine ⟨B,fun x => (hB x).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨_,h|h⟩
  · exact (hd x).mpr ⟨W,(hb W).mpr (.inl rfl),h⟩
  refine (hd x).mpr ⟨U,(hb U).mpr (.inr rfl),(hU x).mpr ?_⟩
  intro z hz
  obtain ⟨y,r,hy,hr,k⟩ := h z hz
  exact (hY z).mpr ⟨y,hy,r,hr,k⟩

private theorem carrierSet (H : modelsZF E) (C : Atomic.Codes) (c : Bool)
    (o T Q F i : A) : ∃ P, ∀ p, E p P ↔ cond E C c o T Q F i p := by
  obtain ⟨_,W,_,_,tr,hF,_⟩ := singletonClosure E H F
  obtain ⟨Y,hY,_⟩ := existsMaps E H i W
  obtain ⟨P,hP⟩ := cut H Y (cond E C c o T Q F i)
    (condF C c (some (0 : Fin 5)) (some 1) (some 2) (some 3) (some 4) none)
    ![o,T,Q,F,i] (fun _ => condReal _ _ _ _ _ _ _ _ _)
  refine ⟨P,fun p => (hP p).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨g,_,h⟩
  refine (hY p).mpr ⟨g,?_⟩
  intro z hz
  obtain ⟨k,hk,x,l⟩ := g.2 z hz
  obtain ⟨_,_,B,_,y,_,⟨w,d,⟨b,hb,m⟩,_,n⟩,_,gy,hy,_⟩ := h k hk
  have e := (g.1.2 k hk).unique (y₁ := x) ⟨z,hz,l⟩ gy
  have hw := (coords tr (tr _ hF _ hb) m).2
  have hB := (coords tr hw n).2
  exact ⟨k,hk,x,e.symm ▸ tr _ hB _ hy,l⟩

private theorem orderSet (H : modelsZF E) (C : Atomic.Codes) (Q S F i P : A) :
    ∃ R, ∀ z, E z R ↔ rel E C Q S F i P z := by
  obtain ⟨e,he⟩ := edgeCode E C
  obtain ⟨Y,hY,_⟩ := existsProduct E H P P
  obtain ⟨R,hR⟩ := cut H Y (rel E C Q S F i P)
    (relF e (some (0 : Fin 5)) (some 1) (some 2) (some 3) (some 4) none)
    ![Q,S,F,i,P] (fun _ => relReal he _ _ _ _ _ _ _)
  refine ⟨R,fun z => (hR z).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨p,q,l,hp,hq,_⟩
  exact (hY z).mpr ⟨p,hp,q,hq,l⟩

private theorem makeUnique (H : modelsZF E) (C : Atomic.Codes) (c : Bool)
    (o T Q S W i F : A) : ∃! z, make E C c o T Q S W i F z := by
  obtain ⟨P,hP⟩ := carrierSet H C c o T Q F i
  obtain ⟨R,hR⟩ := orderSet H C Q S F i P
  obtain ⟨B,hB⟩ := repSet H W P
  obtain ⟨d,k,u⟩ := pairExists E H P R
  obtain ⟨z,l,v⟩ := pairExists E H d B
  refine ⟨z,⟨P,R,B,d,k,l,hP,hR,hB⟩,?_⟩
  rintro w ⟨U,V,D,b,m,n,hU,hV,hD⟩
  have e : U = P := extSet H fun p => (hU p).trans (hP p).symm
  subst U
  have e : V = R := extSet H fun z => (hV z).trans (hR z).symm
  have a : D = B := extSet H fun x => (hD x).trans (hB x).symm
  subst V D
  have b' := u b m
  subst b
  exact v w n

omit [Nonempty A] in
private theorem past {g k : A} (h : isRestriction E F i g) (hk : E k i) :
    ∀ P R B, stage E g k P R B ↔ stage E F k P R B := by
  intro P R B
  constructor
  · rintro ⟨z,d,⟨b,hb,m⟩,n,l⟩
    exact ⟨z,d,⟨b,((h b).mp hb).1,m⟩,n,l⟩
  · rintro ⟨z,d,⟨b,hb,m⟩,n,l⟩
    exact ⟨z,d,⟨b,(h b).mpr ⟨hb,k,hk,z,m⟩,m⟩,n,l⟩

private theorem extendPast {g z : A} (h : isRestriction E F i g)
    (m : make E C countable o T Q S W i g z) :
    make E C countable o T Q S W i F z := by
  obtain ⟨P,R,B,d,u,v,hp,hr,hb⟩ := m
  refine ⟨P,R,B,d,u,v,?_,?_,hb⟩
  · intro p
    refine (hp p).trans (and_congr_right' (and_congr_right' (forall_congr' ?_)))
    intro k
    apply imp_congr_right
    intro hk
    simp only [legal,past h hk]
  intro b
  rw [hr]
  unfold rel
  apply exists_congr
  intro p
  apply exists_congr
  intro q
  refine and_congr_right' (and_congr_right' (and_congr_right' (forall_congr' ?_)))
  intro k
  apply imp_congr_right
  intro hk
  simp only [compares,past h hk]

private theorem stages (H : modelsZF E) (ha : isOrdSet E a) (C : Atomic.Codes)
    (c : Bool) (o T Q S W : A) :
    ∃ b F, Omega.nextSet E a b ∧ graphOn E F b ∧
      ∀ i, E i b → ∃ z, graphValue E F i z ∧ make E C c o T Q S W i F z := by
  obtain ⟨e,he⟩ := edgeCode E C
  let step : Rule 5 := makeF C c e (up3 0) (up3 1) (up3 2) (up3 3) (up3 4) v2 v1 v0
  let params := ![o,T,Q,S,W]
  have law (i g z) : ruleValue E step params i g z ↔ make E C c o T Q S W i g z :=
    makeReal C c he (up3 (0 : Fin 5)) (up3 1) (up3 2) (up3 3) (up3 4) v2 v1 v0
      (fun l => l.elim z fun j => j.elim g fun k => k.elim i params)
  have total : OrdinalRec.total E step params := by
    intro i _ g _
    simp only [law]
    exact makeUnique H C c o T Q S W i g
  obtain ⟨_,recLaw⟩ := transfiniteRecursion.{w} step
  obtain ⟨b,ord,n⟩ := successorOrd H ha
  obtain ⟨F,⟨fn,h⟩,_⟩ := (recLaw E H params total).2.1 b ord
  refine ⟨b,F,n,fn,?_⟩
  intro i hi
  obtain ⟨g,r,z,l,t⟩ := h i hi
  exact ⟨z,l,extendPast r ((law _ _ _).mp t)⟩

private theorem bound (H : modelsZF E) (Q T X : A) :
    ∃ W, transSet E W ∧ E Q W ∧ E T W ∧ E X W := by
  obtain ⟨b,hb⟩ := two H Q T
  obtain ⟨a,ha⟩ := two H b X
  obtain ⟨_,W,_,_,tr,h,_⟩ := singletonClosure E H a
  have m := tr a h b ((ha b).mpr (.inl rfl))
  exact ⟨W,tr,tr b m Q ((hb Q).mpr (.inl rfl)),tr b m T ((hb T).mpr (.inr rfl)),
    tr a h X ((ha X).mpr (.inr rfl))⟩

omit [Nonempty A] in
private theorem enclosed (tr : transSet E W) {b x y : A} (hb : E b W)
    (g : graphValue E b x y) : E x W ∧ E y W := by
  obtain ⟨z,hz,k⟩ := g
  exact coords tr (tr b hb z hz) k

private theorem coverage (H : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (pre : isPreorder E P R) (valid : Core.Mixing.valid E C P R)
    (tr : transSet E W) (hq : E q W) (nq : isName E P q)
    (hp : E p P) (nx : isName E P x) (m : test E C.member P R x q p) :
    ∃ y, allowed E W P y ∧ test E C.equal P R x y p := by
  obtain ⟨_,names,_,cov⟩ := (Mixing.ground E H ac C P R pre valid).2.2 q W nq
  obtain ⟨y,hy,l,D,g,_,sub,mix⟩ := cov x p nx hp m
  refine ⟨y,⟨names y hy,.inr ?_⟩,l⟩
  intro z hz
  obtain ⟨a,t,s,u,r,_,h,k,hr,_,_,j⟩ := (mix z).mp hz
  obtain ⟨_,w⟩ := sub a t h
  exact ⟨s,r,(enclosed tr (enclosed tr hq w).1 k).1,hr,j⟩
end Construction

open Construction in
theorem construction : Specs.JointFoundations.FND02.Iterations.construction_type.{w} := by
  intro A _ E H ac C valid c a Q S T X ha _
  obtain ⟨W,tr,hQ,hT,hX⟩ := bound H Q T X
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E H
  obtain ⟨b,F,n,g,m⟩ := stages H ha C c o T Q S W
  have law {i P R B} (s : stage E F i P R B) :
      (∀ p, E p P ↔ cond E C c o T Q F i p) ∧
      (∀ u, E u R ↔ rel E C Q S F i P u) ∧
      ∀ x, E x B ↔ allowed E W P x := by
    obtain ⟨z,d,l,k,j⟩ := s
    have hi := (g.1.1 i).mpr ⟨z,l⟩
    obtain ⟨w,t,U,V,D,e,u,v,h⟩ := m i hi
    obtain ⟨de,rfl⟩ := (pairEquality E H _ _ _ _ _ _ j v).mp ((g.1.2 i hi).unique l t)
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ k u).mp de
    exact h
  refine ⟨F,⟨⟨b,n,g⟩,?_,?_,?_,?_⟩,?_⟩
  · intro i hi
    obtain ⟨z,l,P,R,B,d,k,j,_⟩ := m i ((n i).mpr hi)
    exact ⟨P,R,B,z,d,l,k,j⟩
  · intro i P R B s p
    exact ((law s).1 p).trans (and_congr_right' (and_congr_left' (fitsIff H ho)))
  · intro i P R B s
    exact (law s).2.1
  · intro i P R B q u t s l _ j pre fac
    have hb := (law s).2.2
    refine ⟨(hb t).mpr ⟨fac.top,.inl (enclosed tr hT j).2⟩,
      fun x hx => ((hb x).mp hx).1,?_⟩
    intro p x hp nx h
    obtain ⟨y,hy,e⟩ := coverage H ac pre (valid P R pre) tr (enclosed tr hQ l).2
      fac.carrier hp nx h
    exact ⟨y,(hb y).mpr hy,e⟩
  · intro i P R B s x hx nx
    exact ((law s).2.2 x).mpr ⟨nx,.inl (tr X hX x hx)⟩

namespace Verification
set_option maxHeartbeats 800000
variable {k x y z t s b u w : A}

theorem subValue (H : modelsZF E) (h : isRestriction E p i v) :
    graphValue E v k x ↔ E k i ∧ graphValue E p k x := by
  constructor
  · rintro ⟨z,hz,l⟩
    obtain ⟨m,j,hj,y,n⟩ := (h z).mp hz
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ l n).mp rfl
    exact ⟨hj,z,m,l⟩
  rintro ⟨hk,z,hz,l⟩
  exact ⟨z,(h z).mpr ⟨hz,k,hk,x,l⟩,l⟩

theorem nested (_H : modelsZF E) (ki : setIncl E k i)
    (m : isRestriction E p i v) (n : isRestriction E p k u) :
    isRestriction E v k u := by
  intro z
  constructor
  · intro hz
    obtain ⟨l,j,hj,y,o⟩ := (n z).mp hz
    exact ⟨(m z).mpr ⟨l,j,ki j hj,y,o⟩,j,hj,y,o⟩
  rintro ⟨l,h⟩
  exact (n z).mpr ⟨((m z).mp l).1,h⟩

structure Context (E : A → A → Prop) (C : Atomic.Codes)
    (c : Bool) (a Q S T F : A) : Prop where
  H : modelsZF E
  ac : Core.satisfies E choiceAx default
  valid : ∀ P R, isPreorder E P R → Core.Mixing.valid E C P R
  ord : isOrdSet E a
  data : Core.Iterations.inputs E a Q S T
  sys : System E C c a Q S T F
  fac : factors E C F Q S T

namespace Context
variable (d : Context E C countable a Q S T F)
include d

theorem incl (st : stage E F i P R B) : setIncl E i a := by
  rcases stageIndex d.sys st with h|h
  · exact d.ord.1 i h
  exact h ▸ fun _ l => l

theorem ordinal (st : stage E F i P R B) : isOrdSet E i := by
  rcases stageIndex d.sys st with h|h
  · exact ordMember d.ord h
  exact h.symm ▸ d.ord

theorem fn (st : stage E F i P R B) (hp : E p P) : graphOn E p i :=
  ((d.sys.carrier _ _ _ _ st p).mp hp).1

theorem restrictLE (st : stage E F i P R B) (sj : stage E F j U V D)
    (ij : E i j ∨ i = j) (hp : E p U) (hq : E q U)
    (m : isRestriction E p i v) (n : isRestriction E q i w)
    (l : stronger E V p q) : stronger E R v w := by
  apply (stageOrder d.H d.sys st (stageRestrict d.H d.sys st sj ij hp m)
    (stageRestrict d.H d.sys st sj ij hq n)).mpr
  intro k hk
  have kj := ((ordinalComparison E d.H i j (d.ordinal st) (d.ordinal sj)).2.2.2.1.mpr ij) k hk
  obtain ⟨P',R',B',q',s',x,y,u',g,h,r,o,t',e,f'⟩ :=
    (stageOrder d.H d.sys sj hp hq).mp l k kj
  exact ⟨P',R',B',q',s',x,y,u',g,h,r,(subValue d.H m).mpr ⟨hk,o⟩,
    (subValue d.H n).mpr ⟨hk,t'⟩,nested d.H ((d.ordinal st).1 k hk) m e,f'⟩

theorem atCoordinate (st : stage E F i P R B) (sj : stage E F j U V D)
    (ij : E i j) (hq : graphValue E Q i q) (hp : E p U) :
    ∃ x v, graphValue E p i x ∧ E x B ∧ isRestriction E p i v ∧ E v P ∧
      test E C.member P R x q v := by
  obtain ⟨_,_,_,q',x,v,g,h,o,hx,l,hv,m⟩ :=
    ((d.sys.carrier _ _ _ _ sj p).mp hp).2.2 i ij
  obtain ⟨rfl,rfl,rfl⟩ := stageUnique d.H d.sys st g
  have e := (d.data.1.1.2 i (d.incl sj i ij)).unique hq h
  subst q'
  exact ⟨x,v,o,hx,l,hv,m⟩

theorem compareAt (st : stage E F i P R B) (sj : stage E F j U V D)
    (ij : E i j) (hq : graphValue E Q i q) (hs : graphValue E S i s)
    (hp : E p U) (hb : E b U) (l : stronger E V p b)
    (m : graphValue E p i x) (n : graphValue E b i y) (r : isRestriction E p i v) :
    below E C P R q s x y v := by
  obtain ⟨_,_,_,q',s',x',y',v',g,h,o,hx,hy,f',le⟩ :=
    (stageOrder d.H d.sys sj hp hb).mp l i ij
  obtain ⟨rfl,rfl,rfl⟩ := stageUnique d.H d.sys st g
  have e := (d.data.1.1.2 i (d.incl sj i ij)).unique hq h
  have e' := (d.data.2.1.1.2 i (d.incl sj i ij)).unique hs o
  have ex := ((d.fn sj hp).1.2 i ij).unique m hx
  have ey := ((d.fn sj hb).1.2 i ij).unique n hy
  have ev := (existsRestriction E d.H p i).unique r f'
  subst q' s' x' y' v'
  exact le

def Good (E : A → A → Prop) (T i P R : A) :=
  isPreorder E P R ∧ ∃ o, greatest E P R o ∧ isRestriction E T i o

def Earlier (E : A → A → Prop) (F T j : A) :=
  ∀ i, E i j → ∀ P R B, stage E F i P R B → Good E T i P R

theorem get (sj : stage E F j U V D) (ih : Earlier E F T j) (ij : E i j) :
    ∃ P R B q s t, stage E F i P R B ∧ graphValue E Q i q ∧ graphValue E S i s ∧
      graphValue E T i t ∧ TwoStep.Data E C P R ∧ Factor E C P R q s t ∧
      E t B ∧ ∀ x, E x B → isName E P x := by
  have ia := d.incl sj i ij
  obtain ⟨P,R,B,st⟩ := d.sys.full i (.inl ia)
  obtain ⟨q,hq⟩ := (d.data.1.1.1 i).mp ia
  obtain ⟨s,hs⟩ := (d.data.2.1.1.1 i).mp ia
  obtain ⟨t,ht⟩ := (d.data.2.2.1.1 i).mp ia
  obtain ⟨pre,o,top,_⟩ := ih i ij P R B st
  have fac := d.fac i P R B q s t st hq hs ht pre ⟨o,top⟩
  obtain ⟨m,n,_⟩ := d.sys.reps i P R B q s t st hq hs ht pre fac
  exact ⟨P,R,B,q,s,t,st,hq,hs,ht,⟨d.H,d.ac,pre,d.valid _ _ pre⟩,fac,m,n⟩

theorem top (sj : stage E F j U V D) (ih : Earlier E F T j) :
    ∃ o, greatest E U V o ∧ isRestriction E T j o := by
  obtain ⟨o,l,_⟩ := existsRestriction E d.H T j
  have fn := restrOn d.H d.data.2.2 (d.incl sj) l
  have ho : E o U := by
    refine (d.sys.carrier _ _ _ _ sj o).mpr ⟨fn,?_,?_⟩
    · obtain ⟨w,⟨hw,_⟩,_⟩ := omegaExists E d.H
      obtain ⟨z,hz,empty⟩ := hw.1.1
      have no {i x} (g : graphValue E z i x) : False := by
        obtain ⟨b,hb,_⟩ := g
        exact empty b hb
      have emp : graphOn E z z :=
        ⟨⟨fun x => iff_of_false (empty x) (fun ⟨_,h⟩ => no h),fun x h => (empty x h).elim⟩,
          fun x h => (empty x h).elim⟩
      exact ⟨z,w,if countable then w else z,z,fun i =>
        iff_of_false (empty i) (fun ⟨_,m,n⟩ => n ((subValue d.H l).mp m).2),
        hw,by cases countable <;> simp [hz],emp,fun _ _ g => (no g).elim,
        fun _ _ _ g => (no g).elim⟩
    intro i ij
    obtain ⟨P,R,B,q,s,t,st,hq,_,ht,_,fac,mt,_⟩ := d.get sj ih ij
    obtain ⟨_,v,gv,m⟩ := ih i ij P R B st
    exact ⟨P,R,B,q,t,v,st,hq,(subValue d.H l).mpr ⟨ij,ht⟩,mt,
      nested d.H ((d.ordinal sj).1 i ij) l m,gv.1,fac.mem v gv.1⟩
  refine ⟨o,⟨ho,?_⟩,l⟩
  intro p hp
  apply (stageOrder d.H d.sys sj hp ho).mpr
  intro i ij
  obtain ⟨P,R,B,q,s,t,st,hq,hs,ht,_,fac,_,nm⟩ := d.get sj ih ij
  obtain ⟨x,v,m,hx,r,hv,h⟩ := d.atCoordinate st sj ij hq hp
  exact ⟨P,R,B,q,s,x,t,v,st,hq,hs,m,(subValue d.H l).mpr ⟨ij,ht⟩,r,
    fac.greatest v x hv (nm x hx) h⟩

theorem goodStep (sj : stage E F j U V D) (ih : Earlier E F T j) : Good E T j U V := by
  have t := d.top sj ih
  refine ⟨⟨⟨t.choose,t.choose_spec.1.1⟩,?_,?_,?_⟩,t⟩
  · intro z hz
    obtain ⟨p,q,l,hp,hq,_⟩ := (d.sys.order _ _ _ _ sj z).mp hz
    exact ⟨p,hp,q,hq,l⟩
  · intro p hp
    apply (stageOrder d.H d.sys sj hp hp).mpr
    intro i ij
    obtain ⟨P,R,B,q,s,_,st,hq,hs,_,_,fac,_,nm⟩ := d.get sj ih ij
    obtain ⟨x,v,m,hx,r,hv,h⟩ := d.atCoordinate st sj ij hq hp
    exact ⟨P,R,B,q,s,x,x,v,st,hq,hs,m,m,r,fac.refl v x hv (nm x hx) h⟩
  intro p b u hp hb hu pb bu
  apply (stageOrder d.H d.sys sj hp hu).mpr
  intro i ij
  obtain ⟨P,R,B,q,s,_,st,hq,hs,_,data,fac,_,nm⟩ := d.get sj ih ij
  obtain ⟨x,v,m,hx,r,hv,h⟩ := d.atCoordinate st sj ij hq hp
  obtain ⟨y,w,n,hy,l,hw,k⟩ := d.atCoordinate st sj ij hq hb
  obtain ⟨z,a',o,hz,g,ha,e⟩ := d.atCoordinate st sj ij hq hu
  have vw := d.restrictLE st sj (.inl ij) hp hb r l pb
  have wa := d.restrictLE st sj (.inl ij) hb hu l g bu
  have xy := d.compareAt st sj ij hq hs hp hb pb m n r
  have yz := d.compareAt st sj ij hq hs hb hu bu n o l
  exact ⟨P,R,B,q,s,x,z,v,st,hq,hs,m,o,r,fac.trans v x y z hv (nm x hx) (nm y hy) (nm z hz)
    h (data.down hw hv vw k) (data.down ha hv (data.tr hv hw ha vw wa) e)
    xy (data.lower hw hv vw yz)⟩
local notation "v0" => none
local notation "v1" => (some none)
local notation "v2" => (some (some none))
local notation "v3" => (some (some (some none)))
local notation "v4" => (some (some (some (some none))))
local notation "v5" => (some (some (some (some (some none)))))
local notation "v6" => (some (some (some (some (some (some none))))))
local notation "v7" => (some (some (some (some (some (some (some none)))))))
local notation "v8" => (some (some (some (some (some (some (some (some none))))))))
local notation "up1" x:max => (some x)
local notation "up2" x:max => (some (some x))
local notation "up3" x:max => (some (some (some x)))
local notation "up4" x:max => (some (some (some (some x))))
local notation "up5" x:max => (some (some (some (some (some x)))))
local notation "up6" x:max => (some (some (some (some (some (some x))))))
local notation "up7" x:max => (some (some (some (some (some (some (some x)))))))
local notation "up8" x:max => (some (some (some (some (some (some (some (some x))))))))
private def goodF {α : Type} (T i P R : α) : Form α :=
  ((exist ((Core.mem v0 (up1 P)))) ⊓
      ((univ (((Core.mem v0 (up1 R))).imp ((exist ((Core.mem v0 (up2 P)) ⊓
      ((exist ((Core.mem v0 (up3 P)) ⊓
      ((Core.pair v1 v0 v2)))))))))) ⊓
      ((univ (((Core.mem v0 (up1 P))).imp ((Core.eval (up1 R) v0 v0)))) ⊓
      ((univ (univ (univ (((Core.mem v2 (up3 P))).imp (((Core.mem v1 (up3 P))).imp (((Core.mem v0 (up3 P))).imp (((Core.eval (up3 R) v2 v1)).imp (((Core.eval (up3 R) v1 v0)).imp ((Core.eval (up3 R) v2 v0)))))))))))))) ⊓ ((exist (((Core.mem v0 (up1 P)) ⊓
      ((univ (((Core.mem v0 (up2 P))).imp ((Core.eval (up2 R) v0 v1)))))) ⊓
      ((Core.restriction (up1 T) (up1 i) v0)))))

omit d in
private theorem goodReal {α : Type} (T i P R : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (goodF T i P R) s ↔
      Good E (s T) (s i) (s P) (s R) := by
  let _ := interpret E
  simp only [goodF,Good,isPreorder,greatest,stronger,existClause,univClause,Formula.realize_inf,
    Formula.realize_imp,memReal,realEval,pairReal,realRestr,Option.elim]

open Construction in
theorem good (sj : stage E F j U V D) : Good E T j U V := by
  apply d.goodStep sj
  let bad := fun i => ∃ P R B, stage E F i P R B ∧ ¬ Good E T i P R
  obtain ⟨b,hb⟩ := cut d.H j bad (k := 2)
    (exist (exist (exist (stageF (up4 0) v3 v2 v1 v0 ⊓ (goodF (up4 1) v3 v2 v1).not))))
    ![F,T] (by
      intro i
      let _ := interpret E
      simp only [Core.satisfies,existClause,Formula.realize_inf,Formula.realize_not,stageReal,
        goodReal,Option.elim]
      rfl)
  intro i hi P R B st
  by_contra h
  obtain ⟨k,hk,minimal⟩ := (d.ordinal sj).2.1 b (fun x l => ((hb x).mp l).1)
    ⟨i,(hb i).mpr ⟨hi,P,R,B,st,h⟩⟩
  obtain ⟨kj,X,Y,Z,m,n⟩ := (hb k).mp hk
  apply n (d.goodStep m ?_)
  intro u uk A' B' C' g
  by_contra e
  exact minimal u ((hb u).mpr ⟨(d.ordinal sj).1 k kj u uk,A',B',C',g,e⟩) uk

theorem earlier (_sj : stage E F j U V D) : Earlier E F T j :=
  fun _ _ _ _ _ st => d.good st
end Context

namespace Support
open Codes.Grid
open private indBy from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
variable {o n m X Y Z g : A} {c : Bool}
local notation "N" => Codes.Num E o
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "up2" x:max => (some (some x))
local notation "up3" x:max => (some (some (some x)))
local notation "up4" x:max => (some (some (some (some x))))

def Bound (E : A → A → Prop) (c : Bool) (o n : A) : Prop :=
  if c then n = o else E n o

def Injects (E : A → A → Prop) (f X n : A) :=
  graphOn E f X ∧ (∀ i k, graphValue E f i k → E k n) ∧
    ∀ i j k, graphValue E f i k → graphValue E f j k → i = j

def code (E : A → A → Prop) (u k x b : A) :=
  ∃ p, graphValue E u k p ∧ kuratowski E x b p

variable {base : Base E o} (e : Enumeration base)

theorem unique (x b : N) : ∃! k, code E e.f k x.val b.val := by
  have l := e.val (e.back x b)
  rw [e.at_back] at l
  refine ⟨(e.back x b).val,⟨_,l,base.kp_spec x b⟩,?_⟩
  rintro k ⟨p,hp,kp⟩
  have hk := (e.hist.1.1.1 k).mpr ⟨_,hp⟩
  rw [(pairExists E base.Z _ _).unique kp (base.kp_spec x b)] at hp
  exact congrArg Subtype.val (e.inj ((e.equalAt ⟨k,hk⟩ x b hp).trans (e.at_back x b).symm))

theorem decode {b a' : A} (l : code E e.f k x b) (r : code E e.f k y a') :
    x = y ∧ b = a' := by
  obtain ⟨p,hp,u⟩ := l
  obtain ⟨q,hq,v⟩ := r
  exact (pairEquality E base.Z _ _ _ _ _ _ u v).mp
    ((e.hist.1.1.2 k ((e.hist.1.1.1 k).mpr ⟨_,hp⟩)).unique hp hq)

include base in
theorem common (a b : A) (ha : E a o) (hb : E b o) :
    ∃ m, E m o ∧ setIncl E a m ∧ setIncl E b m := by
  rcases ((omegaOrder E base.Z o base.ho).2 b hb).2.2.2.1 a ha with ab|ab|ba
  · exact ⟨b,hb,((omegaOrder E base.Z o base.ho).2 b hb).1 a ab,fun _ h => h⟩
  · subst a
    exact ⟨b,hb,fun _ h => h,fun _ h => h⟩
  exact ⟨a,ha,fun _ h => h,((omegaOrder E base.Z o base.ho).2 a ha).1 b ba⟩

theorem bounded (b : N) (hn : Bound E c o n) :
    ∃ m, Bound E c o m ∧ ∀ x k, E x n → code E e.f k x b.val → E k m := by
  cases c
  case true =>
    exact ⟨o,rfl,fun _ k _ ⟨p,hp,_⟩ => (e.hist.1.1.1 k).mpr ⟨p,hp⟩⟩
  change E n o at hn
  let D := fun n => ∃ m, E m o ∧ ∀ x k, E x n → code E e.f k x b.val → E k m
  refine indBy base.Z base.ho D (k := 3)
    (exist (Core.mem v0 (up2 0) ⊓ univ (univ ((Core.mem v1 v3).imp
      ((Codes.Grid.coords (up4 1) v0 v1 (up4 2)).imp (Core.mem v0 v2))))))
    ![o,e.f,b.val] ?_ ?_ ?_ n hn
  · intro l
    let _ := interpret E
    simp only [Core.satisfies,existClause,univClause,Formula.realize_inf,Formula.realize_imp,
      memReal,Codes.Grid.coords,realEval,pairReal,Option.elim]
    rfl
  · intro z hz
    exact ⟨base.z.val,base.z.property,fun x _ h => (hz x h).elim⟩
  intro i j hi l h
  obtain ⟨r,hr,u⟩ := h
  let v := e.back ⟨i,hi⟩ b
  obtain ⟨m,hm,rm,vm⟩ := common (base := base) r (base.s v).val hr (base.s v).property
  refine ⟨m,hm,?_⟩
  intro x k hx hk
  rcases (l x).mp hx with h|rfl
  · exact rm _ (u _ _ h hk)
  have t := e.val v
  unfold v at t
  rw [e.at_back] at t
  have eq : k = v.val := (unique e ⟨_,hi⟩ b).unique hk ⟨_,t,base.kp_spec _ _⟩
  rw [eq]
  exact vm _ (base.self v)


theorem within (hn : Bound E c o n) (h : E x n) (ho : Omega.leastInductive E o)
    (H : modelsZF E) : E x o := by
  cases c
  · exact (omegaOrder E H o ho).1 n hn x h
  exact (show n = o from hn) ▸ h

theorem tagged (b : N) (hn : Bound E c o n) (hf : Injects E f X n) (hi : E i X) :
    ∃! k, ∃ x, graphValue E f i x ∧ code E e.f k x b.val := by
  obtain ⟨x,hx,u⟩ := hf.1.1.2 i hi
  obtain ⟨k,l,v⟩ := unique e ⟨x,within hn (hf.2.1 i x hx) base.ho base.Z⟩ b
  refine ⟨k,⟨x,hx,l⟩,?_⟩
  rintro a ⟨y,hy,t⟩
  exact v a (u y hy ▸ t)

include base in
theorem maxBound (hn : Bound E c o n) (hm : Bound E c o m) :
    ∃ l, Bound E c o l ∧ setIncl E n l ∧ setIncl E m l := by
  cases c
  · exact common (base := base) _ _ hn hm
  change n = o at hn
  change m = o at hm
  subst n m
  exact ⟨o,rfl,fun _ h => h,fun _ h => h⟩

include e in
theorem merge (hn : Bound E c o n) (hm : Bound E c o m) (hf : Injects E f X n)
    (hg : Injects E g Y m) (sub : ∀ i, E i Z → E i X ∨ E i Y) :
    ∃ l h, Bound E c o l ∧ Injects E h Z l := by
  let b := base.z
  let d := base.s b
  have ne : d.val ≠ b.val := fun eq => base.nz b (Subtype.ext eq)
  let R := fun i k =>
    (E i X ∧ ∃ x, graphValue E f i x ∧ code E e.f k x b.val) ∨
    (¬ E i X ∧ ∃ y, graphValue E g i y ∧ code E e.f k y d.val)
  have tot (i) (hi : E i Z) : ∃! k, R i k := by
    by_cases h : E i X
    · simpa only [R,h,true_and,not_true,false_and,or_false] using tagged e b hn hf h
    simpa only [R,h,false_and,not_false_eq_true,true_and,false_or] using
      tagged e d hm hg ((sub i hi).resolve_left h)
  let φ : Form (Option (Option (Fin 6))) :=
    (Core.mem v1 (up2 0) ⊓ exist (Core.eval (up3 1) v2 v0 ⊓
      Codes.Grid.coords (up3 2) v1 v0 (up3 3))) ⊔
    ((Core.mem v1 (up2 0)).not ⊓ exist (Core.eval (up3 4) v2 v0 ⊓
      Codes.Grid.coords (up3 2) v1 v0 (up3 5)))
  let params := ![X,f,e.f,b.val,g,d.val]
  have law (i k) : instanceRel E φ params i k ↔ R i k := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,φ,existClause,Formula.realize_inf,Formula.realize_sup,
      Formula.realize_not,memReal,Codes.Grid.coords,realEval,pairReal,Option.elim]
    rfl
  obtain ⟨h,⟨fn,t⟩,_⟩ := exactGraph E base.Z φ params Z (by
    intro i hi
    simp only [law]
    exact tot i hi)
  have val {i k} (h' : graphValue E h i k) := (law i k).mp ((t i k).mp h').2
  obtain ⟨l,hl,u⟩ := bounded e b hn
  obtain ⟨r,hr,v⟩ := bounded e d hm
  obtain ⟨s,hs,ls,rs⟩ := maxBound (base := base) hl hr
  refine ⟨s,h,hs,fn,?_,?_⟩
  · intro i k ik
    rcases val ik with ⟨_,x,hx,cx⟩|⟨_,y,hy,cy⟩
    · exact ls _ (u x k (hf.2.1 _ _ hx) cx)
    exact rs _ (v y k (hg.2.1 _ _ hy) cy)
  intro i j k ik jk
  rcases val ik with ⟨_,x,hx,cx⟩|⟨_,x,hx,cx⟩ <;>
    rcases val jk with ⟨_,y,hy,cy⟩|⟨_,y,hy,cy⟩
  · exact hf.2.2 i j y ((decode e cx cy).1 ▸ hx) hy
  · exact (ne (decode e cy cx).2).elim
  · exact (ne (decode e cx cy).2).elim
  exact hg.2.2 i j y ((decode e cx cy).1 ▸ hx) hy

def off (E : A → A → Prop) (T p i : A) :=
  ∃ x, graphValue E p i x ∧ ¬ graphValue E T i x

theorem supportSet (H : modelsZF E) (hp : graphOn E p j) (T : A) :
    ∃ Z, ∀ i, E i Z ↔ off E T p i := by
  obtain ⟨Z,r⟩ := cut H j (off E T p)
    (exist (Core.eval (up2 (0 : Fin 2)) v1 v0 ⊓ (Core.eval (up2 1) v1 v0).not)) ![p,T] (by
      intro i
      let _ := interpret E
      simp only [Core.satisfies,existClause,Formula.realize_inf,Formula.realize_not,realEval,Option.elim]
      rfl)
  exact ⟨Z,fun i => (r i).trans (and_iff_right_of_imp fun ⟨x,hx,_⟩ => (hp.1.1 i).mpr ⟨x,hx⟩)⟩

theorem combine (H : modelsZF E) (hp : graphOn E p j)
    (hv : small E c T v) (hq : small E c T q)
    (sub : ∀ i, off E T p i → off E T v i ∨ off E T q i) : small E c T p := by
  obtain ⟨Z,hZ⟩ := supportSet H hp T
  obtain ⟨X,o,n,f,hX,ho,hn,hf⟩ := hv
  obtain ⟨Y,o',m,g,hY,ho',hm,hg⟩ := hq
  have eq : o' = o := extSet H fun i => ⟨ho'.2 o ho.1 i,ho.2 o' ho'.1 i⟩
  subst o'
  obtain ⟨base⟩ := baseExists H ho
  obtain ⟨e⟩ := enumerate base
  obtain ⟨l,h,hl,hh⟩ := merge e (c := c) (Z := Z) (n := n) (m := m) (X := X) (Y := Y)
    (f := f) (g := g) hn hm hf hg (fun i hi =>
      (sub i ((hZ i).mp hi)).imp (hX i).mpr (hY i).mpr)
  exact ⟨Z,o,l,h,hZ,ho,hl,hh⟩

theorem addOne (H : modelsZF E) (hp : graphOn E p j) (hv : small E c T v)
    (sub : ∀ k, off E T p k → off E T v k ∨ k = i) : small E c T p := by
  obtain ⟨Z,hZ⟩ := supportSet H hp T
  obtain ⟨X,o,n,f,hX,ho,hn,hf⟩ := hv
  obtain ⟨base⟩ := baseExists H ho
  obtain ⟨e⟩ := enumerate base
  obtain ⟨Y,hY⟩ := two H i i
  let φ : Form (Option (Option (Fin 1))) := Core.eq v0 (up2 0)
  have eq (a b) : instanceRel E φ (fun _ => base.z.val) a b ↔ b = base.z.val := Iff.rfl
  obtain ⟨g,⟨fn,val⟩,_⟩ := exactGraph E H φ (fun _ => base.z.val) Y (by
    intro a _
    exact ⟨base.z.val,(eq _ _).mpr rfl,fun b h => (eq a b).mp h⟩)
  let m := if c then o else (base.s base.z).val
  have hm : Bound E c o m := by
    cases c
    · exact (base.s base.z).property
    exact rfl
  have hg : Injects E g Y m := by
    refine ⟨fn,?_,?_⟩
    · intro a b h
      rw [(eq a b).mp ((val a b).mp h).2]
      cases c
      · exact base.self _
      exact base.z.property
    intro a b k h l
    have u := or_self_iff.mp ((hY a).mp ((val a k).mp h).1)
    have t := or_self_iff.mp ((hY b).mp ((val b k).mp l).1)
    exact u.trans t.symm
  obtain ⟨l,h,hl,hh⟩ := merge e (c := c) (Z := Z) (n := n) (X := X) (f := f)
    hn hm hf hg (fun k hk =>
      (sub k ((hZ k).mp hk)).imp (hX k).mpr (fun r => (hY k).mpr (.inl r)))
  exact ⟨Z,o,l,h,hZ,ho,hl,hh⟩
end Support

theorem graphExt (H : modelsZF E) (hp : graphOn E p i) (hq : graphOn E q i)
    (l : ∀ k x, E k i → (graphValue E p k x ↔ graphValue E q k x)) : p = q := by
  apply extSet H
  intro z
  constructor
  · intro hz
    obtain ⟨k,hk,x,m⟩ := hp.2 z hz
    obtain ⟨b,hb,n⟩ := (l k x hk).mp ⟨z,hz,m⟩
    exact (pairExists E H k x).unique n m ▸ hb
  intro hz
  obtain ⟨k,hk,x,m⟩ := hq.2 z hz
  obtain ⟨b,hb,n⟩ := (l k x hk).mpr ⟨z,hz,m⟩
  exact (pairExists E H k x).unique n m ▸ hb

theorem restrictBy (H : modelsZF E) (hp : graphOn E p j) (hq : graphOn E q i)
    (ij : setIncl E i j)
    (l : ∀ k x, E k i → (graphValue E p k x ↔ graphValue E q k x)) :
    isRestriction E p i q := by
  obtain ⟨b,hb,_⟩ := existsRestriction E H p i
  have e := graphExt H (restrOn H hp ij hb) hq (fun k x hk =>
    (subValue H hb).trans ((and_iff_right hk).trans (l k x hk)))
  exact e ▸ hb

theorem paste (H : modelsZF E) (hp : graphOn E p j) (hv : graphOn E v i)
    (ij : setIncl E i j) : ∃ b, graphOn E b j ∧ splice E i p v b := by
  let φ : Form (Option (Option (Fin 3))) :=
    (Core.mem (some none) (some (some 0)) ⊓ Core.eval (some (some 1)) (some none) none) ⊔
    ((Core.mem (some none) (some (some 0))).not ⊓ Core.eval (some (some 2)) (some none) none)
  have law (k x) : instanceRel E φ ![i,v,p] k x ↔
      (E k i ∧ graphValue E v k x) ∨ (¬ E k i ∧ graphValue E p k x) := by
    let _ := interpret E
    simp only [φ,instanceRel,Core.satisfies,Formula.realize_sup,Formula.realize_inf,
      Formula.realize_not,memReal,realEval,Option.elim]
    rfl
  obtain ⟨b,⟨fn,h⟩,_⟩ := exactGraph E H φ ![i,v,p] j (by
    intro k hk
    by_cases e : E k i
    · simpa only [law,e,true_and,not_true,false_and,or_false] using hv.1.2 k e
    simpa only [law,e,false_and,not_false_eq_true,true_and,false_or] using hp.1.2 k hk)
  refine ⟨b,fn,restrictBy H fn hv ij ?_,?_⟩
  · intro k x hk
    simp [h,law,hk,ij k hk]
  intro k nk x
  simp only [h,law,nk,false_and,not_false_eq_true,true_and,false_or]
  exact and_iff_right_of_imp fun l => (hp.1.1 k).mpr ⟨x,l⟩

theorem through (H : modelsZF E) (ki : setIncl E k i)
    (m : isRestriction E p i v) (n : isRestriction E v k u) :
    isRestriction E p k u := by
  obtain ⟨w,hw,_⟩ := existsRestriction E H p k
  exact (existsRestriction E H v k).unique (nested H ki m hw) n ▸ hw

namespace Context
local notation "v0" => none
local notation "v1" => (some none)
local notation "v2" => (some (some none))
local notation "v3" => (some (some (some none)))
local notation "v4" => (some (some (some (some none))))
local notation "v5" => (some (some (some (some (some none)))))
local notation "v6" => (some (some (some (some (some (some none))))))
local notation "v7" => (some (some (some (some (some (some (some none)))))))
local notation "v8" => (some (some (some (some (some (some (some (some none))))))))
local notation "up1" x:max => (some x)
local notation "up2" x:max => (some (some x))
local notation "up3" x:max => (some (some (some x)))
local notation "up4" x:max => (some (some (some (some x))))
local notation "up5" x:max => (some (some (some (some (some x)))))
local notation "up6" x:max => (some (some (some (some (some (some x))))))
local notation "up7" x:max => (some (some (some (some (some (some (some x)))))))
local notation "up8" x:max => (some (some (some (some (some (some (some (some x))))))))
variable (d : Context E C countable a Q S T F)
include d

theorem prefixOrder (st : stage E F i P R B) (sj : stage E F j U V D)
    (ij : E i j ∨ i = j) (hp : E p U) (hq : E q U)
    (m : isRestriction E p i v) (n : isRestriction E q i w)
    (l : stronger E R v w) (hk : E k i) : compares E C F Q S k p q := by
  obtain ⟨P',R',B',q',s',x,y,u',g,h,r,o,t',e,f'⟩ :=
    (stageOrder d.H d.sys st (stageRestrict d.H d.sys st sj ij hp m)
      (stageRestrict d.H d.sys st sj ij hq n)).mp l k hk
  exact ⟨P',R',B',q',s',x,y,u',g,h,r,((subValue d.H m).mp o).2,
    ((subValue d.H n).mp t').2,through d.H ((d.ordinal st).1 k hk) m e,f'⟩

def Improved (E : A → A → Prop) (F b p k : A) :=
  ∃ P R B v w, stage E F k P R B ∧ isRestriction E b k v ∧ isRestriction E p k w ∧
    E v P ∧ stronger E R v w

variable {X Y Z : A}
theorem improveStep (st : stage E F i P R B) (sj : stage E F j U V D)
    (hp : E p U) (hv : E v P) (hw : E w P) (l : isRestriction E p i w) (vw : stronger E R v w)
    (hb : graphOn E b j) (sp : splice E i p v b)
    (sk : stage E F k X Y Z) (kj : E k j ∨ k = j)
    (ih : ∀ u, E u k → Improved E F b p u) : Improved E F b p k := by
  have sub := (ordinalComparison E d.H k j (d.ordinal sk) (d.ordinal sj)).2.2.2.1.mpr kj
  obtain ⟨r,hr,_⟩ := existsRestriction E d.H b k
  obtain ⟨t,ht,_⟩ := existsRestriction E d.H p k
  have fn := restrOn d.H hb sub hr
  have et := stageRestrict d.H d.sys sk sj kj hp ht
  have both (u) (uk : E u k) : legal E C F Q u r ∧ compares E C F Q S u r t := by
    obtain ⟨A',R',B',q,s,_,su,hq,hs,_,data,fac,_,nm⟩ := d.get sk (d.earlier sk) uk
    obtain ⟨_,_,_,r',t',su',m,n,er,rt⟩ := ih u uk
    obtain ⟨rfl,rfl,rfl⟩ := stageUnique d.H d.sys su su'
    have mr := nested d.H ((d.ordinal sk).1 u uk) hr m
    obtain ⟨y,v',ny,hy,nt,ev,mem⟩ := d.atCoordinate su sk uk hq et
    have eq := (existsRestriction E d.H t u).unique nt (nested d.H ((d.ordinal sk).1 u uk) ht n)
    subst v'
    suffices ∃ x, graphValue E r u x ∧ E x B' ∧ test E C.member A' R' x q r' ∧
        below E C A' R' q s x y r' by
      obtain ⟨x,g,hx,h,le⟩ := this
      exact ⟨⟨A',R',B',q,x,r',su,hq,g,hx,mr,er,h⟩,
        ⟨A',R',B',q,s,x,y,r',su,hq,hs,g,ny,mr,le⟩⟩
    by_cases ui : E u i
    · obtain ⟨x,z,g,hx,e,_,h⟩ := d.atCoordinate su st ui hq hv
      have ez := (existsRestriction E d.H v u).unique e (nested d.H ((d.ordinal st).1 u ui) sp.1 m)
      subst z
      have wy := (subValue d.H l).mpr ⟨ui,((subValue d.H ht).mp ny).2⟩
      exact ⟨x,(subValue d.H hr).mpr ⟨uk,((subValue d.H sp.1).mp g).2⟩,hx,h,
        d.compareAt su st ui hq hs hv hw vw g wy (nested d.H ((d.ordinal st).1 u ui) sp.1 m)⟩
    have h := data.down ev er rt mem
    exact ⟨y,(subValue d.H hr).mpr ⟨uk,(sp.2 u ui y).mpr ((subValue d.H ht).mp ny).2⟩,
      hy,h,fac.refl r' y er (nm _ hy) h⟩
  have er : E r X := by
    refine (d.sys.carrier _ _ _ _ sk r).mpr ⟨fn,?_,fun u uk => (both u uk).1⟩
    refine Support.combine d.H fn ((d.sys.carrier _ _ _ _ st v).mp hv).2.1
      ((d.sys.carrier _ _ _ _ sj p).mp hp).2.1 ?_
    rintro u ⟨x,g,h⟩
    have bg := ((subValue d.H hr).mp g).2
    by_cases ui : E u i
    · exact .inl ⟨x,(subValue d.H sp.1).mpr ⟨ui,bg⟩,h⟩
    exact .inr ⟨x,(sp.2 u ui x).mp bg,h⟩
  exact ⟨X,Y,Z,r,t,sk,hr,ht,er,(stageOrder d.H d.sys sk er et).mpr fun u uk => (both u uk).2⟩

open Construction in
theorem amalgamate (st : stage E F i P R B) (sj : stage E F j U V D)
    (ij : E i j ∨ i = j) (hp : E p U) (hv : E v P)
    (l : isRestriction E p i w) (vw : stronger E R v w) :
    ∃ b, E b U ∧ stronger E V b p ∧ splice E i p v b := by
  have hw := stageRestrict d.H d.sys st sj ij hp l
  obtain ⟨b,hb,sp⟩ := paste d.H (d.fn sj hp) (d.fn st hv)
    ((ordinalComparison E d.H i j (d.ordinal st) (d.ordinal sj)).2.2.2.1.mpr ij)
  have step := fun {k X Y Z} (sk : stage E F k X Y Z) =>
    d.improveStep st sj hp hv hw l vw hb sp sk
  have h : Improved E F b p j := by
    apply step sj (.inr rfl)
    obtain ⟨bad,law⟩ := cut d.H j (fun k => ¬ Improved E F b p k) (k := 3)
      (exist (exist (exist (exist (exist
        (stageF (up6 0) v5 v4 v3 v2 ⊓ (Core.restriction (up6 1) v5 v1 ⊓
          (Core.restriction (up6 2) v5 v0 ⊓ (Core.mem v1 v4 ⊓ Core.eval v3 v1 v0))))))))).not
      ![F,b,p] (by
        intro k
        let _ := interpret E
        simp only [Core.satisfies,Formula.realize_not,existClause,Formula.realize_inf,
          stageReal,realRestr,memReal,realEval,Option.elim]
        rfl)
    intro u hu
    by_contra nh
    obtain ⟨k,hk,minimal⟩ := (d.ordinal sj).2.1 bad (fun x hx => ((law x).mp hx).1)
      ⟨u,(law u).mpr ⟨hu,nh⟩⟩
    obtain ⟨kj,n⟩ := (law k).mp hk
    obtain ⟨X,Y,Z,sk⟩ := d.sys.full k (.inl (d.incl sj k kj))
    apply n (step sk (.inl kj) ?_)
    intro a ak
    by_contra e
    exact minimal a ((law a).mpr ⟨(d.ordinal sj).1 k kj a ak,e⟩) ak
  obtain ⟨_,_,_,r,t,sk,m,n,hr,rt⟩ := h
  obtain ⟨rfl,rfl,_⟩ := stageUnique d.H d.sys sj sk
  have er : r = b := (existsRestriction E d.H b j).unique m
    (fun z => ⟨fun h => ⟨h,hb.2 z h⟩,And.left⟩)
  have et : t = p := (existsRestriction E d.H p j).unique n
    (fun z => ⟨fun h => ⟨h,(d.fn sj hp).2 z h⟩,And.left⟩)
  subst r t
  exact ⟨b,hr,rt,sp⟩

theorem padding (st : stage E F i P R B) (sj : stage E F j U V D)
    (ij : E i j ∨ i = j) (hp : E p P) :
    ∃! b, E b U ∧ pad E T i j p b := by
  obtain ⟨o,top,l⟩ := (d.good sj).2
  obtain ⟨w,m,n⟩ := (d.good st).2
  have sub := (ordinalComparison E d.H i j (d.ordinal st) (d.ordinal sj)).2.2.2.1.mpr ij
  obtain ⟨b,hb,_,u,v⟩ := d.amalgamate st sj ij top.1 hp (nested d.H sub l n) (m.2 p hp)
  have h : pad E T i j p b :=
    ⟨u,fun k kj ki x => (v k ki x).trans ((subValue d.H l).trans (and_iff_right kj))⟩
  refine ⟨b,⟨hb,h⟩,?_⟩
  rintro a ⟨ha,r,t⟩
  apply graphExt d.H (d.fn sj ha) (d.fn sj hb)
  intro k x kj
  by_cases ki : E k i
  · rw [← and_iff_right ki (b := graphValue E a k x), ← subValue d.H r,
      subValue d.H u,and_iff_right ki]
  exact (t k kj ki x).trans (h.2 k kj ki x).symm

theorem adjunction (st : stage E F i P R B) (sj : stage E F j U V D)
    (ij : E i j ∨ i = j) (hp : E p U) (hb : E b U)
    (m : isRestriction E p i v) (padb : pad E T i j w b) :
    stronger E R v w ↔ stronger E V p b := by
  refine ⟨?_,d.restrictLE st sj ij hp hb m padb.1⟩
  intro l
  apply (stageOrder d.H d.sys sj hp hb).mpr
  intro k kj
  by_cases ki : E k i
  · exact d.prefixOrder st sj ij hp hb m padb.1 l ki
  obtain ⟨X,Y,Z,q,s,t,sk,hq,hs,ht,_,fac,_,nm⟩ := d.get sj (d.earlier sj) kj
  obtain ⟨x,u,g,hx,r,hu,h⟩ := d.atCoordinate sk sj kj hq hp
  exact ⟨X,Y,Z,q,s,x,t,u,sk,hq,hs,g,(padb.2 k kj ki t).mpr ht,r,
    fac.greatest u x hu (nm x hx) h⟩

theorem project (st : stage E F i P R B) (sj : stage E F j U V D)
    (ij : E i j ∨ i = j) :
    ∃ f r, Core.Iterations.Projection E P R U V f r ∧
      (∀ p b, graphValue E f p b ↔ E p P ∧ E b U ∧ pad E T i j p b) ∧
      (∀ b p, graphValue E r b p ↔ E b U ∧ isRestriction E b i p) ∧
      (∀ b p v, graphValue E r b p → E v P → stronger E R v p →
        ∃ c, graphValue E r c v ∧ stronger E V c b ∧ splice E i b v c) ∧
      Core.Iterations.preserves E P R U V f r := by
  let φ : Form (Option (Option (Fin 4))) :=
    Core.mem v0 (up2 0) ⊓ (Core.restriction v0 (up2 1) v1 ⊓
      univ ((Core.mem v0 (up3 2)).imp ((Core.mem v0 (up3 1)).not.imp
        (univ ((Core.eval v2 v1 v0).iff (Core.eval (up4 3) v1 v0))))))
  have code (p b) : instanceRel E φ ![U,i,j,T] p b ↔ E b U ∧ pad E T i j p b := by
    let _ := interpret E
    simp only [φ,instanceRel,Core.satisfies,Formula.realize_inf,Formula.realize_imp,
      Formula.realize_not,Formula.realize_iff,univClause,memReal,realRestr,realEval,Option.elim]
    rfl
  obtain ⟨f,⟨emb,hf⟩,_⟩ := exactGraph E d.H φ ![U,i,j,T] P (by
    intro p hp
    simp only [code]
    exact d.padding st sj ij hp)
  have e (p b) := (hf p b).trans (and_congr_right' (code p b))
  let ψ : Form (Option (Option (Fin 1))) := Core.restriction v1 (up2 0) v0
  have law (b p) : instanceRel E ψ (fun _ => i) b p ↔ isRestriction E b i p :=
    realRestr v1 (up2 0) v0 (fun x : Option (Option (Fin 1)) => x.elim p fun y => y.elim b fun _ => i)
  obtain ⟨r,⟨res,hr⟩,_⟩ := exactGraph E d.H ψ (fun _ => i) U (by
    intro b _
    simp only [law]
    exact existsRestriction E d.H b i)
  have t (b p) := (hr b p).trans (and_congr_right' (law b p))
  have lift (b p v) (l : graphValue E r b p) (hv : E v P) (vp : stronger E R v p) :
      ∃ c, graphValue E r c v ∧ stronger E V c b ∧ splice E i b v c := by
    obtain ⟨hb,m⟩ := (t b p).mp l
    obtain ⟨c,hc,cb,sp⟩ := d.amalgamate st sj ij hb hv m vp
    exact ⟨c,(t c v).mpr ⟨hc,sp.1⟩,cb,sp⟩
  have ret (p b) (h : graphValue E f p b) : graphValue E r b p :=
    (t b p).mpr ⟨((e p b).mp h).2.1,((e p b).mp h).2.2.1⟩
  have adj (a p b q) (h : graphValue E r a p) (g : graphValue E f q b) :=
    d.adjunction st sj ij ((t a p).mp h).1 ((e q b).mp g).2.1
      ((t a p).mp h).2 ((e q b).mp g).2.2
  have proj : Core.Iterations.Projection E P R U V f r := by
    refine ⟨emb,res,fun p b h => ((e p b).mp h).2.1,?_,ret,
      fun p q a b h g => adj a p b q (ret p a h) g,?_,adj,?_⟩
    · intro p
      constructor
      · intro hp
        obtain ⟨b,h⟩ := (emb.1.1 p).mp hp
        exact ⟨b,ret p b h⟩
      rintro ⟨b,h⟩
      exact stageRestrict d.H d.sys st sj ij ((t b p).mp h).1 ((t b p).mp h).2
    · intro a b p q h g
      exact d.restrictLE st sj ij ((t a p).mp h).1 ((t b q).mp g).1
        ((t a p).mp h).2 ((t b q).mp g).2
    intro b p v l hv vp
    obtain ⟨c,h,k,_⟩ := lift b p v l hv vp
    exact ⟨c,h,k⟩
  exact ⟨f,r,proj,e,t,lift,preservation d.H (d.good st).1 (d.good sj).1 proj⟩
end Context

theorem restrictedStep (d : TwoStep.Data E C P R) {o : A}
    (top : greatest E P R o) (fac : Factor E C P R q s t)
    (ht : E t B) (names : ∀ x, E x B → isName E P x)
    (cover : ∀ p x, E p P → isName E P x → test E C.member P R x q p →
      ∃ y, E y B ∧ test E C.equal P R x y p) :
    ∃ I J, Iteration E C P R q s B I J := by
  obtain ⟨B',I',J',inc,it⟩ := d.build fac top B
  obtain ⟨L,hl,_⟩ := existsProduct E d.H P B
  obtain ⟨I,hi⟩ := cut d.H L (fun a => E a I') (Core.mem none (some (0 : Fin 1)))
    (fun _ => I') (fun _ => Iff.rfl)
  obtain ⟨W,hw,_⟩ := existsProduct E d.H I I
  obtain ⟨J,hj⟩ := cut d.H W (fun a => E a J') (Core.mem none (some (0 : Fin 1)))
    (fun _ => J') (fun _ => Iff.rfl)
  have sub (a) (ha : E a I) := ((hi a).mp ha).2
  have cond (a) : E a I ↔ ∃ p x, kuratowski E p x a ∧ E p P ∧ E x B ∧
      test E C.member P R x q p := by
    constructor
    · intro ha
      obtain ⟨p,hp,x,hx,k⟩ := (hl a).mp ((hi a).mp ha).1
      exact ⟨p,x,k,hp,hx,(d.info it (sub a ha) k).2.2⟩
    rintro ⟨p,x,k,hp,hx,m⟩
    exact (hi a).mpr ⟨(hl a).mpr ⟨p,hp,x,hx,k⟩,
      (it.cond a).mpr ⟨p,x,k,hp,inc x hx (names x hx),m⟩⟩
  have ord {a b} (ha : E a I) (hb : E b I) :
      stronger E J a b ↔ stronger E J' a b := by
    constructor
    · rintro ⟨z,hz,l⟩
      exact ⟨z,((hj z).mp hz).2,l⟩
    rintro ⟨z,hz,l⟩
    exact ⟨z,(hj z).mpr ⟨(hw z).mpr ⟨a,ha,b,hb,l⟩,hz⟩,l⟩
  obtain ⟨b,k,_⟩ := pairExists E d.H o t
  have hb := (cond b).mpr ⟨o,t,k,top.1,ht,fac.mem o top.1⟩
  refine ⟨I,J,names,cover,cond,fun a b p x r y ha hb u v =>
    (ord ha hb).trans (it.rel a b p x r y (sub a ha) (sub b hb) u v),
    ⟨⟨b,hb⟩,fun z hz => (hw z).mp ((hj z).mp hz).1,
      fun a ha => (ord ha ha).mpr (it.pre.2.2.1 a (sub a ha)),?_⟩,b,hb,?_⟩
  · intro a b c ha hb hc ab bc
    exact (ord ha hc).mpr (it.pre.2.2.2 _ _ _ (sub _ ha) (sub _ hb) (sub _ hc)
      ((ord ha hb).mp ab) ((ord hb hc).mp bc))
  intro a ha
  obtain ⟨p,x,l,hp,hx,m⟩ := (cond a).mp ha
  exact (ord ha hb).mpr ((it.rel a b p x o t (sub _ ha) (sub _ hb) l k).mpr
    ⟨top.2 _ hp,fac.greatest p x hp (names x hx) m⟩)

open private extendGraph noLoop from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

theorem splitAppend (H : modelsZF E) (hp : graphOn E p i) (h : Omega.appended E p i x b) :
    isRestriction E b i p ∧ graphValue E b i x := by
  obtain ⟨z,k,_⟩ := pairExists E H i x
  refine ⟨?_,z,(h z).mpr (.inr k),k⟩
  intro w
  refine ⟨fun hw => ⟨(h w).mpr (.inl hw),hp.2 w hw⟩,?_⟩
  rintro ⟨l,u,hu,y,t⟩
  rcases (h w).mp l with e|e
  · exact e
  obtain ⟨rfl,_⟩ := (pairEquality E H _ _ _ _ _ _ e t).mp rfl
  exact (noLoop H _ hu).elim

theorem makeAppend (H : modelsZF E) (n : Omega.nextSet E i j) (hb : graphOn E b j)
    (r : isRestriction E b i p) (l : graphValue E b i x) : Omega.appended E p i x b := by
  intro z
  constructor
  · intro hz
    obtain ⟨k,hk,y,g⟩ := hb.2 z hz
    rcases (n k).mp hk with e|rfl
    · exact .inl ((r z).mpr ⟨hz,k,e,y,g⟩)
    have eq := (hb.1.2 _ hk).unique l (y₂ := y) ⟨z,hz,g⟩
    exact .inr (eq.symm ▸ g)
  rintro (h|h)
  · exact ((r z).mp h).1
  obtain ⟨u,hu,m⟩ := l
  exact (pairExists E H _ _).unique m h ▸ hu

namespace Context
variable (d : Context E C countable a Q S T F)
include d

theorem append (st : stage E F i P R B) (sj : stage E F j U V D)
    (n : Omega.nextSet E i j) (hq : graphValue E Q i q)
    (hp : E p P) (hx : E x B) (l : test E C.member P R x q p) :
    ∃! b, E b U ∧ Omega.appended E p i x b := by
  obtain ⟨b,h,fn⟩ := extendGraph d.H (d.fn st hp) n x
  obtain ⟨r,g⟩ := splitAppend d.H (d.fn st hp) h
  refine ⟨b,⟨(d.sys.carrier _ _ _ _ sj b).mpr ⟨fn,?_,?_⟩,h⟩,
    fun a ha => extSet d.H fun z => (ha.2 z).trans (h z).symm⟩
  · apply Support.addOne d.H fn ((d.sys.carrier _ _ _ _ st p).mp hp).2.1 (i := i)
    rintro k ⟨y,m,e⟩
    rcases (n k).mp ((fn.1.1 k).mpr ⟨y,m⟩) with ki|ki
    · exact .inl ⟨y,(subValue d.H r).mpr ⟨ki,m⟩,e⟩
    exact .inr ki
  intro k kj
  rcases (n k).mp kj with ki|rfl
  · obtain ⟨X,Y,Z,q',y,v,t',m,u,hy,l',hv,w⟩ :=
      ((d.sys.carrier _ _ _ _ st p).mp hp).2.2 k ki
    exact ⟨X,Y,Z,q',y,v,t',m,((subValue d.H r).mp u).2,hy,
      through d.H ((d.ordinal st).1 k ki) r l',hv,w⟩
  exact ⟨P,R,B,q,x,p,st,hq,g,hx,r,hp,l⟩

theorem step (st : stage E F i P R B) (sj : stage E F j U V D)
    (n : Omega.nextSet E i j) (hq : graphValue E Q i q) (hs : graphValue E S i s) :
    Core.Iterations.successor E C P R B q s i U V := by
  have ij := (n i).mpr (.inr rfl)
  obtain ⟨t,ht⟩ := (d.data.2.2.1.1 i).mp (d.incl sj i ij)
  obtain ⟨pre,o,top,_⟩ := d.good st
  have fac := d.fac i P R B q s t st hq hs ht pre ⟨o,top⟩
  obtain ⟨mt,nm,cov⟩ := d.sys.reps i P R B q s t st hq hs ht pre fac
  have data : TwoStep.Data E C P R := ⟨d.H,d.ac,pre,d.valid _ _ pre⟩
  obtain ⟨I,J,it⟩ := restrictedStep data top fac mt nm cov
  refine ⟨I,J,it,?_⟩
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro a ha
    obtain ⟨p,x,k,hp,hx,h⟩ := (it.cond a).mp ha
    obtain ⟨b,⟨hb,m⟩,u⟩ := d.append st sj n hq hp hx h
    refine ⟨b,⟨hb,p,x,k,m⟩,?_⟩
    rintro c ⟨hc,v,y,l,r⟩
    obtain ⟨rfl,rfl⟩ := (pairEquality E d.H _ _ _ _ _ _ k l).mp rfl
    exact u c ⟨hc,r⟩
  · intro b hb
    obtain ⟨x,p,g,hx,r,hp,h⟩ := d.atCoordinate st sj ij hq hb
    obtain ⟨a,k,u⟩ := pairExists E d.H p x
    refine ⟨a,⟨(it.cond a).mpr ⟨p,x,k,hp,hx,h⟩,p,x,k,makeAppend d.H n (d.fn sj hb) r g⟩,?_⟩
    rintro c ⟨hc,v,y,l,m⟩
    obtain ⟨hv,_,_⟩ := data.info it hc l
    obtain ⟨r',g'⟩ := splitAppend d.H (d.fn st hv) m
    have e := (existsRestriction E d.H b i).unique r r'
    have t' := ((d.fn sj hb).1.2 i ij).unique g g'
    subst v y
    exact u c l
  rintro a b c e ha hb hc he ⟨p,x,k,m⟩ ⟨v,y,l,r⟩
  obtain ⟨hp,_,_⟩ := data.info it ha k
  obtain ⟨hv,_,_⟩ := data.info it hc l
  obtain ⟨bp,bx⟩ := splitAppend d.H (d.fn st hp) m
  obtain ⟨ev,ey⟩ := splitAppend d.H (d.fn st hv) r
  rw [it.rel a c p x v y ha hc k l]
  constructor
  · rintro ⟨pv,xy⟩
    apply (stageOrder d.H d.sys sj hb he).mpr
    intro u uj
    rcases (n u).mp uj with ui|rfl
    · exact d.prefixOrder st sj (.inl ij) hb he bp ev pv ui
    exact ⟨P,R,B,q,s,x,y,p,st,hq,hs,bx,ey,bp,xy⟩
  intro be
  exact ⟨d.restrictLE st sj (.inl ij) hb he bp ev be,
    d.compareAt st sj ij hq hs hb he be bx ey bp⟩

end Context
end Verification

theorem verification : Specs.JointFoundations.FND02.Iterations.verification_type.{w} := by
  intro A _ E H ac C valid c a Q S T F ord inp sys fac
  have d : Verification.Context E C c a Q S T F := ⟨H,ac,valid,ord,inp,sys,fac⟩
  exact ⟨fun _ _ _ _ st => d.good st,
    fun _ _ _ _ st => trivialStart H sys st,
    fun _ _ _ _ _ _ _ _ _ _ st sj n hq hs => d.step st sj n hq hs,
    fun _ _ _ _ _ _ _ _ st sj ij => d.project st sj ij⟩

end JointFoundations.FND02.Iterations
