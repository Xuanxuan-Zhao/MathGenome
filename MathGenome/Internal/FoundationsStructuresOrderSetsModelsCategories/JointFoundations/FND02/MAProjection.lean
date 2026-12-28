import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingConventions
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MAProjection
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02.MAProjection
open Core Core.ClassRec Core.Recursion Core.Names Core.Forcing Core.Reduction Core.Atomic
open NameProof HierarchyProof
open private inductionOn unfoldName checkFacts from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private Reduction.agrees Reduction.agreeCode Reduction.agreeReal Reduction.childName
  Reduction.mapF Reduction.mapReal Reduction.namedF Reduction.namedReal
  from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingConventions
set_option maxHeartbeats 800000
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "up4" x:max => some (some (some (some x)))

section
variable {A : Type w} [Nonempty A] {E : A → A → Prop} {P R U V f r x y u v : A}
  {c : Rel 1} {C : Atomic.Codes}
  (H : modelsZF E) (j : Core.Iterations.Projection E P R U V f r)
  (push : translates E P U (graphValue E f) (trName E c f))
  (B : clauses E C P R) (D : clauses E C U V)

include j
omit [Nonempty A] in
private theorem down {a p} (l : graphValue E r a p) : E p P :=
  (j.onto p).mpr ⟨a,l⟩
omit [Nonempty A] in
private theorem up {a p} (l : graphValue E r a p) : E a U :=
  (j.res.1.1 a).mpr ⟨p,l⟩

omit [Nonempty A] in
private theorem density {X Y : A → Prop}
    (e : ∀ b q, graphValue E r b q → (Y b ↔ X q)) {a p} (l : graphValue E r a p) :
    denseAt E U V Y a ↔ denseAt E P R X p := by
  constructor
  · intro h q hq qp
    obtain ⟨b,m,ba⟩ := j.lift a p q l hq qp
    obtain ⟨d,hd,db,yd⟩ := h b (up j m) ba
    obtain ⟨t,n⟩ := (j.res.1.1 d).mp hd
    exact ⟨t,down j n,j.mono d b t q n m db,(e d t n).mp yd⟩
  · intro h b hb ba
    obtain ⟨q,m⟩ := (j.res.1.1 b).mp hb
    obtain ⟨t,ht,tq,xt⟩ := h q (down j m) (j.mono b a q p m l ba)
    obtain ⟨d,n,db⟩ := j.lift b q t m ht tq
    exact ⟨d,up j n,db,(e d t n).mpr xt⟩

include B D
private theorem swap (e : Reduction.agrees E C.equal U V P R r u v x y) :
    Reduction.agrees E C.equal U V P R r v u y x := by
  intro a p l
  specialize e a p l
  rw [B.2.2 _ _ _ (down j l), D.2.2 _ _ _ (up j l)] at e ⊢
  exact and_comm.trans (e.trans and_comm)

include H push
private theorem memIff (hy : isName E P y) (ly : trName E c f y v)
    (ih : ∀ t d, subname E t y → trName E c f t d → Reduction.agrees E C.equal U V P R r u d x t) :
    Reduction.agrees E C.member U V P R r u v x y := by
  intro a p l
  rw [D.1,B.1]
  unfold memberStep
  refine density j ?_ l
  intro b q m
  constructor
  · rintro ⟨d,w,k,h,e⟩
    obtain ⟨t,s,g,n,o⟩ := ((push.2 y v hy ly).2 d w).mp k
    exact ⟨t,s,g,(j.adj b q w s m o).mpr h,(ih t d ⟨s,g⟩ n b q m).mp e⟩
  · rintro ⟨t,s,g,h,e⟩
    obtain ⟨d,n,_⟩ := push.1 t
    obtain ⟨w,o⟩ := (j.emb.1.1 s).mp (Reduction.childName H hy g).2
    exact ⟨d,w,((push.2 y v hy ly).2 d w).mpr ⟨t,s,g,n,o⟩,
      (j.adj b q w s m o).mp h,(ih t d ⟨s,g⟩ n b q m).mpr e⟩

private theorem subIff (hx : isName E P x) (hy : isName E P y)
    (lx : trName E c f x u) (ly : trName E c f y v)
    (ih : ∀ t d, subname E t x → trName E c f t d →
      ∀ s b, subname E s y → trName E c f s b → Reduction.agrees E C.equal U V P R r d b t s) :
    Reduction.agrees E C.inclusion U V P R r u v x y := by
  intro a p l
  rw [D.2.1,B.2.1]
  constructor
  · intro h t s g q hq qp qs
    obtain ⟨b,m,ba⟩ := j.lift a p q l hq qp
    obtain ⟨d,n,_⟩ := push.1 t
    obtain ⟨w,o⟩ := (j.emb.1.1 s).mp (Reduction.childName H hx g).2
    exact (memIff H j push B D hy ly (ih t d ⟨s,g⟩ n) b q m).mp
      (h d w (((push.2 x u hx lx).2 d w).mpr ⟨t,s,g,n,o⟩) b (up j m) ba
        ((j.adj b q w s m o).mp qs))
  · intro h d w k b hb ba bw
    obtain ⟨t,s,g,n,o⟩ := ((push.2 x u hx lx).2 d w).mp k
    obtain ⟨q,m⟩ := (j.res.1.1 b).mp hb
    exact (memIff H j push B D hy ly (ih t d ⟨s,g⟩ n) b q m).mpr
      (h t s g q (down j m) (j.mono b a q p m l ba) ((j.adj b q w s m o).mpr bw))

omit H j push B D in
private theorem smaller (H : modelsZF E) {t} (hx : isName E P x)
    (k : subname E t x) : isName E P t := by
  obtain ⟨_,g⟩ := k
  exact (Reduction.childName H hx g).1

-- Include the restriction graph as a parameter of the internal induction formula.
private theorem eqIff (x) : isName E P x → ∀ y u v, isName E P y →
    trName E c f x u → trName E c f y v → Reduction.agrees E C.equal U V P R r u v x y := by
  let code : Dom 6 := (Reduction.namedF (some 0) v0).imp (univ (univ (univ (
    (Reduction.namedF (up4 0) v2).imp ((Reduction.mapF c (up4 4) v3 v1).imp ((Reduction.mapF c (up4 4) v2 v0).imp
      (Reduction.agreeCode C.equal (up4 2) (up4 3) (up4 0) (up4 1) (up4 5) v1 v0 v3 v2)))))))
  refine inductionOn H (fun t => isName E P t → ∀ y u v, isName E P y →
    trName E c f t u → trName E c f y v → Reduction.agrees E C.equal U V P R r u v t y)
    code ![P,R,U,V,f,r] ?_ ?_ x
  · intro z
    let _ := interpret E
    simp only [point,Core.satisfies,code,Formula.realize_imp,univClause,Reduction.namedReal,Reduction.mapReal,
      Reduction.agreeReal,Option.elim]
    rfl
  intro z ih hz y u v hy lz ly a p m
  have step t d (k : subname E t z) (n : trName E c f t d)
      s b (k' : subname E s y) (n' : trName E c f s b) :=
    ih t (.inr k) (smaller H hz k) s d b (smaller H hy k') n n'
  rw [D.2.2 _ _ _ (up j m),B.2.2 _ _ _ (down j m)]
  exact and_congr (subIff H j push B D hz hy lz ly step a p m)
    (subIff H j push B D hy hz ly lz
      (fun s b k n t d l o => swap j B D (step t d l o s b k n)) a p m)
end

theorem atomicProjection : Specs.JointFoundations.FND02.MAProjection.atomicProjection.{w} := by
  intro A inst E P R U V f r C c H _ _ j B D push x y u v hx hy lx ly a p m
  refine ⟨(eqIff H j push B D x hx y u v hy lx ly a p m).symm,
    (memIff H j push B D hy ly ?_ a p m).symm,
    (subIff H j push B D hx hy lx ly ?_ a p m).symm⟩
  · exact fun t d k n => eqIff H j push B D x hx t u d (smaller H hy k) lx n
  · exact fun t d k n s b l o =>
      eqIff H j push B D t (smaller H hx k) s d b (smaller H hy l) n o

theorem checkProjection : Specs.JointFoundations.FND02.MAProjection.checkProjection.{w} := by
  intro A inst E P R U V f r N c H _ _ j push L t s ht _ ts z
  let code : Dom 3 := univ ((Reduction.mapF N.checkF (some (some 0)) v1 v0).imp
    (univ ((Reduction.mapF c (some (some (some 1))) v1 v0).iff
      (Reduction.mapF N.checkF (some (some (some 2))) v2 v0))))
  refine inductionOn H (fun i => ∀ x, check E N t i x → ∀ u,
    trName E c f x u ↔ check E N s i u) code ![t,f,s] ?_ ?_ z
  · intro i
    let _ := interpret E
    simp only [point,Core.satisfies,code,univClause,Formula.realize_imp,Formula.realize_iff,
      Reduction.mapReal,Option.elim]
    rfl
  intro i ih x hx u
  obtain ⟨y,ly,_⟩ := push.1 x
  obtain ⟨v,hv,_⟩ := (L.2.2.1 s).1 i
  have nx := (L.1 P x).mp (checkFacts H L P t P ht.1 ht.1 i x hx).1
  obtain ⟨ny,parts⟩ := push.2 x y nx ly
  have tx := (L.2.2.1 t).2 i x hx
  have sv := (L.2.2.1 s).2 i v hv
  have eq : y = v := by
    apply extSet H
    intro k
    rw [sv]
    constructor
    · intro hk
      obtain ⟨b,_,w,_,pair⟩ := (unfoldName H U y).mp ny k hk
      obtain ⟨d,q,⟨l,hl,pair'⟩,db,qw⟩ := (parts b w).mp ⟨k,hk,pair⟩
      obtain ⟨a,ha,e,he,et⟩ := (tx l).mp hl
      obtain ⟨de,qt⟩ := (pairEquality E H _ _ _ _ _ _ pair' et).mp rfl
      subst e q
      have ws := (j.emb.1.2 t ht.1).unique qw ts
      exact ⟨a,ha,b,(ih a (.inl ha) _ he b).mp db,ws ▸ pair⟩
    · rintro ⟨a,ha,b,hb,pair⟩
      obtain ⟨d,hd,_⟩ := (L.2.2.1 t).1 a
      obtain ⟨l,dt,_⟩ := pairExists E H d t
      have g : graphValue E x d t := ⟨l,(tx l).mpr ⟨a,ha,d,hd,dt⟩,dt⟩
      obtain ⟨m,hm,bs⟩ := (parts b s).mpr ⟨d,t,g,(ih a (.inl ha) d hd b).mpr hb,ts⟩
      exact (pairExists E H b s).unique bs pair ▸ hm
  subst v
  exact ⟨fun h => (push.1 x).unique ly h ▸ hv,
    fun h => ((L.2.2.1 s).1 i).unique hv h ▸ ly⟩

end JointFoundations.FND02.MAProjection
