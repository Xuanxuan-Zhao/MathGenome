import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MAReduction
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Martin
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TopConvention
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SuccessorCardinal
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02.Reduction
open Core Core.Omega Core.Forcing Core.Reduction Arithmetic
open private extSet two memReal eqReal unionSet graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut indBy realEval restrOn valSub from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private Hartogs.rp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
open private Arithmetic.uniform Arithmetic.chooseInj Arithmetic.embF Arithmetic.realEmb
  from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
open private Top.joinSets from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TopConvention
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}
variable {a b c f g x y z u k o P R F A Q S d one : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some v1
local notation "v3" => some v2
local notation "v4" => some v3
local notation "v5" => some v4
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))
local notation "↑₅" x:max => some (some (some (some (some x))))
local notation "↑₆" x:max => some (some (some (some (some (some x)))))
local macro "realizeMA" e:ident : tactic => `(tactic| (
  let _ := interpret $e
  simp only [instanceRel, Core.satisfies,Core.ball,Core.bex,existClause,univClause,
    Formula.realize_inf,Formula.realize_sup,Formula.realize_imp,Formula.realize_not,
    Formula.realize_iff,memReal,eqReal,realEval,Hartogs.rp,Option.elim]
  try rfl))

omit [Nonempty M] in
private theorem dom (h : graphOn E f a) (e : graphValue E f x y) : E x a :=
  (h.1.1 x).mpr ⟨y,e⟩

omit [Nonempty M] in
private theorem uniq (h : graphOn E f a) (e : graphValue E f x y)
    (l : graphValue E f x z) : y = z := (h.1.2 x (dom h e)).unique e l

private theorem smallImage (H : modelsZF E) (ac : satisfies E choiceAx default)
    (hf : graphOn E f a) (h : ∀ y, E y b → ∃ x, E x c ∧ graphValue E f x y) :
    injectsInto E b c :=
  Arithmetic.chooseInj H ac b c (fun y x => graphValue E f x y)
    (Core.eval (↑₂ (0 : Fin 1)) v0 v1) (fun _ => f) (fun _ _ => realEval _ _ _ _)
    h (fun _ _ _ _ _ => uniq hf)

omit [Nonempty M] in
private theorem subOK (hk : isSuccessorCardinal E o k) : setIncl E o k :=
  hk.2.1.1.1 o hk.2.2.1

private theorem zeros (H : modelsZF E) (ho : leastInductive E o)
    (hk : isSuccessorCardinal E o k) (hz : voidSet E z) :
    E z k ∧ ∃ u, nextSet E z u ∧ E u k ∧ z ≠ u := by
  obtain ⟨t,ht,vt⟩ := ho.1.1
  have e : t = z := extSet H fun i => iff_of_false (vt i) (hz i)
  subst t
  obtain ⟨u,hu,n⟩ := ho.1.2 z ht
  exact ⟨subOK hk z ht,u,n,subOK hk u hu,fun h => hz z (h.symm ▸ (n z).mpr (.inr rfl))⟩

private theorem doubleton (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ho : leastInductive E o) (hk : isSuccessorCardinal E o k)
    (h : ∀ x, E x c ↔ x = a ∨ x = b) : injectsInto E c k := by
  obtain ⟨z,_,hz⟩ := ho.1.1
  obtain ⟨zk,u,_,uk,ne⟩ := zeros H ho hk hz
  refine Arithmetic.chooseInj H ac c k (fun x y => (x = a ∧ y = z) ∨ (x = b ∧ y = u))
    ((Core.eq v1 (↑₂ (0 : Fin 4)) ⊓ Core.eq v0 (↑₂ 1)) ⊔
     (Core.eq v1 (↑₂ 2) ⊓ Core.eq v0 (↑₂ 3))) ![a,z,b,u] ?_ ?_ ?_
  · intro x y
    realizeMA E
  · intro x hx
    rcases (h x).mp hx with e|e
    · exact ⟨z,zk,.inl ⟨e,rfl⟩⟩
    · exact ⟨u,uk,.inr ⟨e,rfl⟩⟩
  · rintro x y i _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩) (⟨rfl,e⟩|⟨rfl,e⟩) <;> first | rfl | exact (ne e).elim | exact (ne e.symm).elim

private theorem smallJoin (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ho : leastInductive E o) (hk : isSuccessorCardinal E o k)
    (ha : injectsInto E a k) (hb : injectsInto E b k) :
    ∃ c, (∀ x, E x c ↔ E x a ∨ E x b) ∧ injectsInto E c k := by
  obtain ⟨t,ht⟩ := two H a b
  obtain ⟨f,⟨hf,l⟩,_⟩ := exactGraph E H (Core.eq v0 v1) (fun _ : Fin 0 => a) t
    (fun i _ => ⟨i,rfl,fun _ e => e⟩)
  change ∀ i j, graphValue E f i j ↔ E i t ∧ j = i at l
  obtain ⟨c,hc,ic⟩ := boundedUnion E H ac k o hk.2.1 ho (subOK hk) t f hf
    (doubleton H ac ho hk ht) (by
      intro i j e
      obtain ⟨hi,rfl⟩ := (l i j).mp e
      rcases (ht j).mp hi with rfl|rfl <;> assumption)
  refine ⟨c,fun x => (hc x).trans ⟨?_,?_⟩,ic⟩
  · rintro ⟨i,j,e,h⟩
    obtain ⟨hi,rfl⟩ := (l i j).mp e
    rcases (ht j).mp hi with rfl|rfl
    · exact .inl h
    · exact .inr h
  · rintro (h|h)
    · exact ⟨a,a,(l a a).mpr ⟨(ht a).mpr (.inl rfl),rfl⟩,h⟩
    · exact ⟨b,b,(l b b).mpr ⟨(ht b).mpr (.inr rfl),rfl⟩,h⟩

private def generated (E : M → M → Prop) (f X y : M) :=
  ∃ x t p, E x X ∧ E t X ∧ kuratowski E x t p ∧ graphValue E f p y

private theorem genSet (H : modelsZF E) (f X : M) :
    ∃ b, ∀ y, E y b ↔ generated E f X y := by
  obtain ⟨r,hr,_⟩ := existsRange E H f
  obtain ⟨b,hb⟩ := cut H r (generated E f X)
    (exist (exist (exist (Core.mem v2 (↑₄ (0 : Fin 2)) ⊓ (Core.mem v1 (↑₄ 0) ⊓
      (Core.pair v2 v1 v0 ⊓ Core.eval (↑₄ 1) v0 v3)))))) ![X,f]
    (by intro y; unfold generated; realizeMA E)
  refine ⟨b,fun y => (hb y).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨_,_,p,_,_,_,e⟩ := h
  exact (hr y).mpr ⟨p,e⟩

private theorem genSmall (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ho : leastInductive E o) (hk : isSuccessorCardinal E o k)
    (hf : graphOn E f a) (ix : injectsInto E x k)
    (hb : ∀ y, E y b ↔ generated E f x y) : injectsInto E b k := by
  obtain ⟨p,hp,_⟩ := existsProduct E H x x
  obtain ⟨q,hq,cq⟩ := infiniteSquare E H ac k o hk.2.1 ho (subOK hk)
  refine injectionTrans H (smallImage H ac hf (c := p) ?_)
    (injectionTrans H (squareMap H hp hq ix) (sizeInjections H cq.2.1).1)
  intro y hy
  obtain ⟨s,t,r,hs,ht,e,l⟩ := (hb y).mp hy
  exact ⟨r,(hp r).mpr ⟨s,hs,t,ht,e⟩,l⟩

private def past (E : M → M → Prop) (r X : M) :=
  ∀ x, E x X ↔ ∃ j a, graphValue E r j a ∧ E x a

private def step (E : M → M → Prop) (f g r Y : M) :=
  ∃ X, past E r X ∧ ∀ y, E y Y ↔ E y X ∨ generated E f X y ∨ generated E g X y

private theorem stepExists (H : modelsZF E) (f g r : M) : ∃! Y, step E f g r Y := by
  obtain ⟨d,hd,_⟩ := existsRange E H r
  obtain ⟨X,hX⟩ := unionSet H d
  have px : past E r X := by
    intro x
    rw [hX]
    constructor
    · rintro ⟨a,ha,h⟩
      obtain ⟨j,e⟩ := (hd a).mp ha
      exact ⟨j,a,e,h⟩
    · rintro ⟨j,a,e,h⟩
      exact ⟨a,(hd a).mpr ⟨j,e⟩,h⟩
  obtain ⟨b,hb⟩ := genSet H f X
  obtain ⟨c,hc⟩ := genSet H g X
  obtain ⟨l,hl⟩ := Top.joinSets H b c
  obtain ⟨Y,hY⟩ := Top.joinSets H X l
  have eq (y) := (hY y).trans (or_congr_right ((hl y).trans (or_congr (hb y) (hc y))))
  refine ⟨Y,⟨X,px,eq⟩,?_⟩
  rintro Z ⟨T,p,h⟩
  have e : T = X := extSet H fun x => (p x).trans (px x).symm
  subst T
  exact extSet H fun x => (h x).trans (eq x).symm

private theorem stepSmall (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ho : leastInductive E o) (hk : isSuccessorCardinal E o k)
    (hf : graphOn E f a) (hg : graphOn E g b)
    {i r Y : M} (hr : graphOn E r i) (hi : incl E i o)
    (small : ∀ j X, graphValue E r j X → injectsInto E X k)
    (st : step E f g r Y) : injectsInto E Y k := by
  obtain ⟨X,px,hY⟩ := st
  obtain ⟨T,ht,it⟩ := boundedUnion E H ac k o hk.2.1 ho (subOK hk) i r hr
    (inclusionInjection H (fun x h => subOK hk x (hi x h))) small
  have e : T = X := extSet H fun x => (ht x).trans (px x).symm
  subst T
  obtain ⟨s,hs⟩ := genSet H f X
  obtain ⟨t,ht'⟩ := genSet H g X
  obtain ⟨u,hu,iu⟩ := smallJoin H ac ho hk (genSmall H ac ho hk hf it hs)
    (genSmall H ac ho hk hg it ht')
  obtain ⟨v,hv,iv⟩ := smallJoin H ac ho hk it iu
  have e : Y = v := extSet H fun y => (hY y).trans
    ((hv y).trans (or_congr_right ((hu y).trans (or_congr (hs y) (ht' y))))).symm
  exact e.symm ▸ iv

private def genF (f X y : α) : Form α :=
  exist (exist (exist (Core.mem v2 (↑₃ X) ⊓ (Core.mem v1 (↑₃ X) ⊓
    (Core.pair v2 v1 v0 ⊓ Core.eval (↑₃ f) v0 (↑₃ y))))))

private def stepF : Form (Option (Option (Fin 2))) :=
  exist (univ ((Core.mem v0 v1).iff (exist (exist (Core.eval v5 v1 v0 ⊓ Core.mem v2 v0)))) ⊓
    univ ((Core.mem v0 v2).iff (Core.mem v0 v1 ⊔ (genF (↑₄ 0) v1 v0 ⊔ genF (↑₄ 1) v1 v0))))

private theorem stepReal (r Y : M) : instanceRel E stepF ![f,g] r Y ↔ step E f g r Y := by
  unfold stepF step past genF generated
  realizeMA E

/-- Internally iterate two partial binary operations. A nonzero stage uses the
union of its entire history, so any two elements occur together in the input
to a later stage. Induct on the bound for all earlier stages at once. -/
private theorem hull (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ho : leastInductive E o) (hk : isSuccessorCardinal E o k)
    (hf : graphOn E f a) (hg : graphOn E g b) (ic : injectsInto E c k) :
    ∃ X, incl E c X ∧ injectsInto E X k ∧
      ∀ y, generated E f X y ∨ generated E g X y → E y X := by
  obtain ⟨h,⟨hh,recH⟩,_⟩ := (omegaRecursion E H o ho stepF ![f,g] c (by
    intro i _ _ r _
    simp only [stepReal]
    exact stepExists H f g r)).2.1
  simp only [stepReal] at recH
  have prev : ∀ n, E n o → ∀ i, E i n → ∀ Y, graphValue E h i Y → injectsInto E Y k := by
    refine indBy H ho _ (Core.ball v0 (univ ((Core.eval (↑₃ (0 : Fin 2)) v1 v0).imp
      (exist (Arithmetic.embF v1 (↑₄ 1) v0))))) ![h,k] ?_ ?_ ?_
    · intro n
      let _ := interpret E
      simp only [Core.satisfies,Core.ball,univClause,existClause,Formula.realize_imp,
        memReal,realEval,Arithmetic.realEmb,Option.elim]
      rfl
    · exact fun n hn i hi => (hn i hi).elim
    · intro n s hn ns ih i hi Y e
      rcases (ns i).mp hi with l|rfl
      · exact ih i l Y e
      obtain ⟨Z,ez,r,hr,w⟩ := recH i hn
      have eq := uniq hh ez e
      subst Z
      rcases w with ⟨_,rfl⟩|⟨_,st⟩
      · exact ic
      have sub := (omegaOrder E H o ho).1 i hn
      have gr := restrOn H hh sub hr
      exact stepSmall H ac ho hk hf hg gr sub
        (fun j U v => ih j (dom gr v) U (valSub (fun t ht => ((hr t).mp ht).1) v)) st
  have allSmall (i Y) (e : graphValue E h i Y) : injectsInto E Y k := by
    obtain ⟨s,hs,ns⟩ := ho.1.2 i (dom hh e)
    exact prev s hs i ((ns i).mpr (.inr rfl)) Y e
  obtain ⟨X,hX,ix⟩ := boundedUnion E H ac k o hk.2.1 ho (subOK hk) o h hh
    (inclusionInjection H (subOK hk)) allSmall
  refine ⟨X,?_,ix,?_⟩
  · intro x hx
    obtain ⟨z,hz,vz⟩ := ho.1.1
    obtain ⟨Y,e,_,_,w⟩ := recH z hz
    rcases w with ⟨_,rfl⟩|⟨nv,_⟩
    · exact (hX x).mpr ⟨z,_,e,hx⟩
    · exact (nv vz).elim
  · intro y hy
    obtain ⟨x,t,p,hx,ht,l,m⟩ : ∃ x t p, E x X ∧ E t X ∧ kuratowski E x t p ∧
        (graphValue E f p y ∨ graphValue E g p y) := by
      rcases hy with ⟨x,t,p,hx,ht,l,m⟩|⟨x,t,p,hx,ht,l,m⟩
      · exact ⟨x,t,p,hx,ht,l,.inl m⟩
      · exact ⟨x,t,p,hx,ht,l,.inr m⟩
    obtain ⟨i,U,ei,xu⟩ := (hX x).mp hx
    obtain ⟨j,V,ej,tv⟩ := (hX t).mp ht
    have io := dom hh ei
    have jo := dom hh ej
    obtain ⟨n,hn,hin,hjn⟩ : ∃ n, E n o ∧ E i n ∧ E j n := by
      rcases ((omegaOrder E H o ho).2 i io).2.2.2.1 j jo with l|rfl|l
      · obtain ⟨n,hn,ns⟩ := ho.1.2 i io
        exact ⟨n,hn,(ns i).mpr (.inr rfl),(ns j).mpr (.inl l)⟩
      · obtain ⟨n,hn,ns⟩ := ho.1.2 _ io
        exact ⟨n,hn,(ns _).mpr (.inr rfl),(ns _).mpr (.inr rfl)⟩
      · obtain ⟨n,hn,ns⟩ := ho.1.2 j jo
        exact ⟨n,hn,(ns i).mpr (.inl l),(ns j).mpr (.inr rfl)⟩
    obtain ⟨Y,e,r,hr,w⟩ := recH n hn
    obtain ⟨B,pb,hY⟩ := (w.resolve_left (fun h => h.1 i hin)).2
    have old {s T} (hs : E s n) (v : graphValue E h s T) : incl E T B := by
      obtain ⟨q,hq,kq⟩ := v
      exact fun u hu => (pb u).mpr ⟨s,T,⟨q,(hr q).mpr ⟨hq,s,hs,T,kq⟩,kq⟩,hu⟩
    refine (hX y).mpr ⟨n,Y,e,(hY y).mpr (.inr ?_)⟩
    exact m.imp (fun v => ⟨x,t,p,old hin ei x xu,old hjn ej t tv,l,v⟩)
      (fun v => ⟨x,t,p,old hin ei x xu,old hjn ej t tv,l,v⟩)

/-- Put the dense sets themselves in the seed alongside the top. The two
graphs act on P × P and P × F respectively. Intersect with P at the end. -/
private theorem subposet (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ho : leastInductive E o) (hk : isSuccessorCardinal E o k)
    (hp : isForcing E P R one) (hd : ∀ D, E D F → dense E P R D)
    (fi : injectsInto E F k) :
    ∃ A, incl E A P ∧ E one A ∧ injectsInto E A k ∧
      (∀ x y, E x A → E y A → compatible E P R x y → compatible E A R x y) ∧
      ∀ D, E D F → ∀ x, E x A → ∃ y, E y A ∧ E y D ∧ stronger E R y x := by
  obtain ⟨a,ha,_⟩ := existsProduct E H P P
  obtain ⟨b,hb,_⟩ := existsProduct E H P F
  obtain ⟨f,hf,lf⟩ := Arithmetic.uniform H ac a P (fun p y =>
    ∃ x t, kuratowski E x t p ∧ (compatible E P R x t →
      stronger E R y x ∧ stronger E R y t))
    (exist (exist ((Core.pair v1 none v3) ⊓ ((exist ((Core.mem none (↑₅ (0 : Fin 2))) ⊓
        ((Core.eval (↑₅ (1 : Fin 2)) none v2) ⊓ (Core.eval (↑₅ (1 : Fin 2)) none v1)))).imp
        ((Core.eval (↑₄ (1 : Fin 2)) v2 v1) ⊓ (Core.eval (↑₄ (1 : Fin 2)) v2 none)))))) ![P,R]
    (by intro p y; unfold compatible stronger; realizeMA E) (by
      intro p h
      obtain ⟨x,hx,t,_,e⟩ := (ha p).mp h
      by_cases l : compatible E P R x t
      · obtain ⟨y,hy,w⟩ := l
        exact ⟨y,hy,x,t,e,fun _ => w⟩
      · exact ⟨x,hx,x,t,e,fun m => (l m).elim⟩)
  obtain ⟨g,hg,lg⟩ := Arithmetic.uniform H ac b P (fun p y =>
    ∃ x D, kuratowski E x D p ∧ E y D ∧ stronger E R y x)
    (exist (exist ((Core.pair v1 none v3) ⊓ ((Core.mem v2 none) ⊓ (Core.eval (↑₄ (0 : Fin 1)) v2 v1))))) ![R]
    (by intro p y; unfold stronger; realizeMA E) (by
      intro p h
      obtain ⟨x,hx,D,hD,e⟩ := (hb p).mp h
      obtain ⟨y,hy,l⟩ := (hd D hD).2 x hx
      exact ⟨y,(hd D hD).1 y hy,x,D,e,hy,l⟩)
  obtain ⟨s,hs⟩ := two H one one
  obtain ⟨c,hc,ic⟩ := smallJoin H ac ho hk fi (doubleton H ac ho hk hs)
  obtain ⟨X,sub,ix,cl⟩ := hull H ac ho hk hf hg ic
  obtain ⟨B,hB⟩ := cut H P (fun x => E x X) (Core.mem v0 (some (0 : Fin 1)))
    (fun _ => X) (fun _ => memReal E _ _ _)
  refine ⟨B,fun x h => ((hB x).mp h).1,(hB one).mpr ⟨hp.2.1,
    sub one ((hc one).mpr (.inr ((hs one).mpr (.inl rfl))))⟩,
    Hartogs.restrictInjection H (fun x h => ((hB x).mp h).2) ix,?_,?_⟩
  · intro x y hx hy co
    obtain ⟨xp,xx⟩ := (hB x).mp hx
    obtain ⟨yp,yx⟩ := (hB y).mp hy
    obtain ⟨p,e,_⟩ := pairExists E H x y
    obtain ⟨w,l,_⟩ := hf.1.2 p ((ha p).mpr ⟨x,xp,y,yp,e⟩)
    obtain ⟨wp,i,j,v,r⟩ := lf p w l
    obtain ⟨rfl,rfl⟩ := coords H e v
    exact ⟨w,(hB w).mpr ⟨wp,cl w (.inl ⟨_,_,p,xx,yx,e,l⟩)⟩,r co⟩
  · intro D hD x hx
    obtain ⟨xp,xx⟩ := (hB x).mp hx
    obtain ⟨p,e,_⟩ := pairExists E H x D
    obtain ⟨w,l,_⟩ := hg.1.2 p ((hb p).mpr ⟨x,xp,D,hD,e⟩)
    obtain ⟨wp,i,j,v,r⟩ := lg p w l
    have dx := sub D ((hc D).mpr (.inl hD))
    obtain ⟨rfl,rfl⟩ := coords H e v
    exact ⟨w,(hB w).mpr ⟨wp,cl w (.inr ⟨_,_,p,xx,dx,e,l⟩)⟩,r⟩

private def inj (E : M → M → Prop) (f : M) :=
  ∀ x y z, graphValue E f x z → graphValue E f y z → x = y

private theorem renameTop (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ha : injectsInto E A k) (h : E one A) (hz : E z k) :
    ∃ f Q, graphOn E f A ∧ isRange E f Q ∧ inj E f ∧ graphValue E f one z ∧ incl E Q k := by
  obtain ⟨g,hg,r,j⟩ := ha
  obtain ⟨t,ht,_⟩ := hg.1.2 one h
  let sw := fun x y => (x = t ∧ y = z) ∨ (x = z ∧ y = t) ∨ (x ≠ t ∧ x ≠ z ∧ y = x)
  obtain ⟨f,hf,l⟩ := Arithmetic.uniform H ac A k (fun x y => ∃ i, graphValue E g x i ∧ sw i y)
    (exist ((Core.eval (↑₃ (0 : Fin 3)) v2 none) ⊓ (((Core.eq none (↑₃ (1 : Fin 3))) ⊓ (Core.eq v1
        (↑₃ (2 : Fin 3)))) ⊔ (((Core.eq none (↑₃ (2 : Fin 3))) ⊓ (Core.eq v1 (↑₃ (1 : Fin 3)))) ⊔
        ((Core.eq none (↑₃ (1 : Fin 3))).not ⊓ ((Core.eq none (↑₃ (2 : Fin 3))).not ⊓ (Core.eq v1
        none))))))) ![g,t,z]
    (by intro x y; unfold sw; realizeMA E) (by
      intro x hx
      obtain ⟨i,e,_⟩ := hg.1.2 x hx
      by_cases a : i = t
      · exact ⟨z,hz,i,e,.inl ⟨a,rfl⟩⟩
      by_cases b : i = z
      · exact ⟨t,r one t ht,i,e,.inr (.inl ⟨b,rfl⟩)⟩
      exact ⟨i,r x i e,i,e,.inr (.inr ⟨a,b,rfl⟩)⟩)
  obtain ⟨Q,hq,_⟩ := existsRange E H f
  refine ⟨f,Q,hf,hq,?_,?_,?_⟩
  · intro x y w e v
    obtain ⟨_,i,ei,si⟩ := l x w e
    obtain ⟨_,m,em,sm⟩ := l y w v
    have eq : m = i := by unfold sw at si sm; grind
    exact j x y i ei (eq ▸ em)
  · obtain ⟨w,e,_⟩ := hf.1.2 one h
    obtain ⟨_,i,ei,si⟩ := l one w e
    have eq := uniq hg ei ht
    have wz : w = z := by unfold sw at si; grind
    exact wz ▸ e
  · intro i hi
    obtain ⟨x,e⟩ := (hq i).mp hi
    exact (l x i e).1


private def transport (E : M → M → Prop) (f R S : M) :=
  ∀ x y i j, graphValue E f x i → graphValue E f y j →
    (stronger E R x y ↔ stronger E S i j)

private theorem orderImage (H : modelsZF E) (hp : isForcing E P R one)
    (sub : incl E A P) (hf : graphOn E f A) (hq : isRange E f Q)
    (j : inj E f) (top : graphValue E f one z) :
    ∃ S, isForcing E Q S z ∧ transport E f R S := by
  obtain ⟨B,hB,_⟩ := existsProduct E H Q Q
  obtain ⟨T,hT⟩ := cut H B (fun t => ∃ i l x y, kuratowski E i l t ∧
    graphValue E f x i ∧ graphValue E f y l ∧ stronger E R x y)
    (exist (exist (exist (exist ((Core.pair v3 v2 v4) ⊓ ((Core.eval (↑₅ (0 : Fin 2)) v1 v3) ⊓
        ((Core.eval (↑₅ (0 : Fin 2)) none v2) ⊓ (Core.eval (↑₅ (1 : Fin 2)) v1 none)))))))) ![f,R]
    (by intro t; unfold stronger; realizeMA E)
  have tr : transport E f R T := by
    intro x y i l e v
    constructor
    · intro h
      obtain ⟨t,p,_⟩ := pairExists E H i l
      exact ⟨t,(hT t).mpr ⟨(hB t).mpr ⟨i,(hq i).mpr ⟨x,e⟩,l,(hq l).mpr ⟨y,v⟩,p⟩,
        i,l,x,y,p,e,v,h⟩,p⟩
    · rintro ⟨t,ht,p⟩
      obtain ⟨_,a,b,s,r,u,m,n,h⟩ := (hT t).mp ht
      obtain ⟨rfl,rfl⟩ := coords H u p
      exact j s x _ m e ▸ j r y _ n v ▸ h
  have zq := (hq z).mpr ⟨one,top⟩
  have dp {x i} (e : graphValue E f x i) := sub x (dom hf e)
  refine ⟨T,⟨⟨⟨⟨z,zq⟩,fun t h => (hB t).mp ((hT t).mp h).1,?_,?_⟩,?_⟩,zq,?_⟩,tr⟩
  · intro i hi
    obtain ⟨x,e⟩ := (hq i).mp hi
    exact (tr _ _ _ _ e e).mp (hp.1.1.2.2.1 x (dp e))
  · intro i l m hi hl hm u v
    obtain ⟨x,ex⟩ := (hq i).mp hi
    obtain ⟨y,ey⟩ := (hq l).mp hl
    obtain ⟨w,ew⟩ := (hq m).mp hm
    exact (tr _ _ _ _ ex ew).mp (hp.1.1.2.2.2 x y w (dp ex) (dp ey) (dp ew)
      ((tr _ _ _ _ ex ey).mpr u) ((tr _ _ _ _ ey ew).mpr v))
  · intro i l hi hl u v
    obtain ⟨x,ex⟩ := (hq i).mp hi
    obtain ⟨y,ey⟩ := (hq l).mp hl
    have eq := hp.1.2 x y (dp ex) (dp ey) ((tr _ _ _ _ ex ey).mpr u)
      ((tr _ _ _ _ ey ex).mpr v)
    exact uniq hf ex (eq.symm ▸ ey)
  · intro i hi
    obtain ⟨x,e⟩ := (hq i).mp hi
    exact (tr _ _ _ _ e top).mp (hp.2.2 x (dp e))

private def agrees (E : M → M → Prop) (f P R Q S : M) :=
  ∀ x y i j, graphValue E f x i → graphValue E f y j →
    (compatible E P R x y ↔ compatible E Q S i j)

omit [Nonempty M] in
private theorem compatibility (sub : incl E A P) (hf : graphOn E f A)
    (hq : isRange E f Q) (tr : transport E f R S)
    (cl : ∀ x y, E x A → E y A → compatible E P R x y → compatible E A R x y) :
    agrees E f P R Q S := by
  intro x y i j ex ey
  constructor
  · intro h
    obtain ⟨w,hw,u,v⟩ := cl x y (dom hf ex) (dom hf ey) h
    obtain ⟨l,e,_⟩ := hf.1.2 w hw
    exact ⟨l,(hq l).mpr ⟨w,e⟩,(tr _ _ _ _ e ex).mp u,(tr _ _ _ _ e ey).mp v⟩
  · rintro ⟨l,hl,u,v⟩
    obtain ⟨w,e⟩ := (hq l).mp hl
    exact ⟨w,sub w (dom hf e),(tr _ _ _ _ e ex).mpr u,(tr _ _ _ _ e ey).mpr v⟩

private theorem cccImage (H : modelsZF E) (ac : satisfies E choiceAx default)
    (sub : incl E A P) (hf : graphOn E f A) (hq : isRange E f Q)
    (j : inj E f) (co : agrees E f P R Q S) (cc : ccc E P R) : ccc E Q S := by
  intro B hB
  obtain ⟨C,hC⟩ := cut H A (fun x => ∃ i, graphValue E f x i ∧ E i B)
    (exist ((Core.eval (↑₂ (0 : Fin 2)) v1 none) ⊓ (Core.mem none (↑₂ (1 : Fin 2))))) ![f,B] (by
        intro x; realizeMA E)
  have anti : antichain E P R C := by
    refine ⟨fun x h => sub x ((hC x).mp h).1,?_⟩
    intro x y hx hy ne w
    obtain ⟨_,i,e,hi⟩ := (hC x).mp hx
    obtain ⟨_,l,v,hl⟩ := (hC y).mp hy
    exact hB.2 i l hi hl (fun eq => ne (j x y l (eq ▸ e) v)) ((co x y i l e v).mp w)
  obtain ⟨n,hn,ic⟩ := cc C anti
  refine ⟨n,hn,injectionTrans H (smallImage H ac hf ?_) ic⟩
  intro i hi
  obtain ⟨x,e⟩ := (hq i).mp (hB.1 i hi)
  exact ⟨x,(hC x).mpr ⟨dom hf e,i,e,hi⟩,e⟩


private def covers (E : M → M → Prop) (F f d : M) :=
  ∀ D, E D F → ∃ i B, graphValue E d i B ∧
    ∀ x j, graphValue E f x j → (E j B ↔ E x D)

/-- A row at an unused index is all of Q, by vacuity. -/
private theorem family (H : modelsZF E) (hf : graphOn E f A) (hq : isRange E f Q)
    (j : inj E f) (tr : transport E f R S) (po : isForcing E Q S z)
    (fi : injectsInto E F k)
    (cl : ∀ D, E D F → ∀ x, E x A → ∃ y, E y A ∧ E y D ∧ stronger E R y x) :
    ∃ d, graphOn E d k ∧ (∀ i B, graphValue E d i B → dense E Q S B) ∧ covers E F f d := by
  obtain ⟨a,ha,ra,ja⟩ := fi
  let row := fun i t => ∃ x, graphValue E f x t ∧ ∀ D, graphValue E a D i → E x D
  let rel := fun i B => ∀ t, E t B ↔ E t Q ∧ row i t
  have fn (i) : ∃! B, rel i B := by
    obtain ⟨B,hB⟩ := cut H Q (row i)
      (exist ((Core.eval (↑₂ (0 : Fin 3)) none v1) ⊓ (univ ((Core.eval (↑₃ (1 : Fin 3)) none (↑₃
        (2 : Fin 3))).imp (Core.mem v1 none))))) ![f,a,i]
      (by intro t; unfold row; realizeMA E)
    exact ⟨B,hB,fun U hU => extSet H fun t => (hU t).trans (hB t).symm⟩
  obtain ⟨d,⟨hd,l⟩,_⟩ := exactGraph E H
    (univ ((Core.mem none v1).iff ((Core.mem none (↑₃ (0 : Fin 3))) ⊓ (exist ((Core.eval (↑₄ (1 :
        Fin 3)) none v1) ⊓ (univ ((Core.eval (↑₅ (2 : Fin 3)) none v4).imp (Core.mem v1
        none)))))))) ![Q,f,a]
    k (by
      intro i _
      let _ := interpret E
      simp only [instanceRel,Core.satisfies,univClause,existClause,Formula.realize_inf,
        Formula.realize_iff,Formula.realize_imp,memReal,realEval,Option.elim]
      exact fn i)
  have spec (i B) (e : graphValue E d i B) : rel i B := by
    have w := ((l i B).mp e).2
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,univClause,existClause,Formula.realize_inf,
      Formula.realize_iff,Formula.realize_imp,memReal,realEval,Option.elim] at w
    exact w
  have mem {i B x t} (e : graphValue E d i B) (v : graphValue E f x t) :
      E t B ↔ ∀ D, graphValue E a D i → E x D := by
    rw [spec i B e t]
    constructor
    · rintro ⟨_,y,w,h⟩
      exact j y x t w v ▸ h
    · exact fun h => ⟨(hq t).mpr ⟨x,v⟩,x,v,h⟩
  refine ⟨d,hd,?_,?_⟩
  · intro i B e
    refine ⟨fun t ht => ((spec i B e t).mp ht).1,?_⟩
    intro t ht
    obtain ⟨x,v⟩ := (hq t).mp ht
    by_cases h : ∃ D, graphValue E a D i
    · obtain ⟨D,w⟩ := h
      obtain ⟨y,hy,yd,yx⟩ := cl D (dom ha w) x (dom hf v)
      obtain ⟨u,r,_⟩ := hf.1.2 y hy
      exact ⟨u,(mem e r).mpr (fun C s => ja D C i w s ▸ yd),(tr _ _ _ _ r v).mp yx⟩
    · exact ⟨t,(mem e v).mpr (fun D w => (h ⟨D,w⟩).elim),po.1.1.2.2.1 t ht⟩
  · intro D hD
    obtain ⟨i,w,_⟩ := ha.1.2 D hD
    obtain ⟨B,e,_⟩ := hd.1.2 i (ra D i w)
    exact ⟨i,B,e,fun x t v => (mem e v).trans
      ⟨fun h => h D w,fun h C s => ja D C i w s ▸ h⟩⟩

private theorem liftFilter (H : modelsZF E) (hp : isForcing E P R one)
    (sub : incl E A P) (hf : graphOn E f A) (hq : isRange E f Q)
    (tr : transport E f R S) (cv : covers E F f d) (G : M) (h : solves E Q S d G) :
    ∃ K, (∀ y, E y K ↔ E y P ∧ ∃ x i, graphValue E f x i ∧ E i G ∧ stronger E R x y) ∧
      isFilter E P R K ∧ ∀ D, E D F → ∃ x, E x K ∧ E x D := by
  obtain ⟨K,hK⟩ := cut H P (fun y => ∃ x i, graphValue E f x i ∧ E i G ∧ stronger E R x y)
    (exist (exist ((Core.eval (↑₃ (0 : Fin 3)) v1 none) ⊓ ((Core.mem none (↑₃ (1 : Fin 3))) ⊓
        (Core.eval (↑₃ (2 : Fin 3)) v1 v2))))) ![f,G,R]
    (by intro y; unfold stronger; realizeMA E)
  have dp {x i} (e : graphValue E f x i) := sub x (dom hf e)
  have ins {x i} (e : graphValue E f x i) (hi : E i G) :=
    (hK x).mpr ⟨dp e,x,i,e,hi,hp.1.1.2.2.1 x (dp e)⟩
  have trans := hp.1.1.2.2.2
  refine ⟨K,hK,⟨fun x hx => ((hK x).mp hx).1,?_,?_,?_⟩,?_⟩
  · obtain ⟨i,hi⟩ := h.1.2.1
    obtain ⟨x,e⟩ := (hq i).mp (h.1.1 i hi)
    exact ⟨x,ins e hi⟩
  · intro x hx y hy xy
    obtain ⟨xp,s,i,e,hi,l⟩ := (hK x).mp hx
    exact (hK y).mpr ⟨hy,s,i,e,hi,trans s x y (dp e) xp hy l xy⟩
  · intro x hx y hy
    obtain ⟨xp,s,i,e,hi,l⟩ := (hK x).mp hx
    obtain ⟨yp,t,m,v,hm,r⟩ := (hK y).mp hy
    obtain ⟨u,hu,ui,um⟩ := h.1.2.2.2 i hi m hm
    obtain ⟨w,b⟩ := (hq u).mp (h.1.1 u hu)
    exact ⟨w,ins b hu,trans w s x (dp b) (dp e) xp ((tr _ _ _ _ b e).mpr ui) l,
      trans w t y (dp b) (dp v) yp ((tr _ _ _ _ b v).mpr um) r⟩
  · intro D hD
    obtain ⟨i,B,e,m⟩ := cv D hD
    obtain ⟨t,ht,tb⟩ := h.2 i B e
    obtain ⟨x,v⟩ := (hq t).mp (h.1.1 t ht)
    exact ⟨x,ins v ht,(m x t v).mp tb⟩

theorem reduce : Specs.JointFoundations.FND02.Reduction.reduce_type.{w} := by
  intro M _ E H ac o k z ho hk hz P R one hp cc F hd fi
  obtain ⟨B,sub,hb,ib,cl,dc⟩ := subposet H ac ho hk hp hd fi
  obtain ⟨f,Q,hf,hq,j,top,qk⟩ := renameTop H ac ib hb (zeros H ho hk hz).1
  obtain ⟨S,po,tr⟩ := orderImage H hp sub hf hq j top
  have co := compatibility sub hf hq tr cl
  obtain ⟨d,gd,den,cv⟩ := family H hf hq j tr po fi dc
  exact ⟨B,f,Q,S,d,sub,hb,hf,hq,j,top,⟨qk,po,cccImage H ac sub hf hq j co cc,gd,den⟩,
    fun x y i l e v => ⟨tr x y i l e v,co x y i l e v⟩,cv,liftFilter H hp sub hf hq tr cv⟩

theorem equivalence : Specs.JointFoundations.FND02.Reduction.equivalence_type.{w} := by
  intro M _ E H ac o k z ho hk hz
  constructor
  · intro ma Q S d h
    obtain ⟨_,po,cc,gd,den⟩ := h
    obtain ⟨F,hF,_⟩ := existsRange E H d
    obtain ⟨G,hg,m⟩ := ma.2 Q S z po cc F (by
      intro D hD
      obtain ⟨i,e⟩ := (hF D).mp hD
      exact den i D e) (smallImage H ac gd (fun D hD => by
        obtain ⟨i,e⟩ := (hF D).mp hD
        exact ⟨i,dom gd e,e⟩))
    exact ⟨G,hg,fun i D e => m D ((hF D).mpr ⟨i,e⟩)⟩
  · intro ma
    refine ⟨(sizeRealize E ![k] 0 0).2.2.1.mpr hk.2.1,?_⟩
    intro P R one hp cc F hd fi
    obtain ⟨_,_,Q,S,d,_,_,_,_,_,_,h,_,_,lift⟩ := reduce E H ac o k z ho hk hz P R one hp cc F hd fi
    obtain ⟨G,hg⟩ := ma Q S d h
    obtain ⟨K,_,l⟩ := lift G hg
    exact ⟨K,l⟩


private theorem recordExists (H : modelsZF E) (a b x y : M) :
    ∃ t, record E a b x y t := by
  obtain ⟨i,hi,_⟩ := pairExists E H a b
  obtain ⟨j,hj,_⟩ := pairExists E H x y
  obtain ⟨t,ht,_⟩ := pairExists E H i j
  exact ⟨t,i,j,hi,hj,ht⟩

private theorem readRecord (H : modelsZF E) {a' b' x' y' t : M}
    (h : record E a b x y t) (l : record E a' b' x' y' t) :
    (a = a' ∧ b = b') ∧ x = x' ∧ y = y' := by
  obtain ⟨i,j,e,v,w⟩ := h
  obtain ⟨s,r,p,q,m⟩ := l
  obtain ⟨rfl,rfl⟩ := coords H w m
  exact ⟨coords H e p,coords H v q⟩

private theorem decodeSub (H : modelsZF E) (ne : z ≠ u) {Q' S' d' : M}
    (h : indexed E k z Q S d) (h' : indexed E k z Q' S' d')
    (l : ∀ t, encoded E z u Q S d t → encoded E z u Q' S' d' t) :
    incl E Q Q' ∧ incl E S S' ∧
    ∀ i D B, graphValue E d i D → graphValue E d' i B → incl E D B := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨t,r⟩ := recordExists H z z x x
    rcases l t (.inl ⟨x,hx,r⟩) with ⟨y,hy,s⟩|⟨_,_,_,s⟩|⟨_,_,_,_,_,s⟩
    · exact (readRecord H r s).2.1.symm ▸ hy
    · exact (ne (readRecord H r s).1.2).elim
    · exact (ne (readRecord H r s).1.1).elim
  · intro p hp
    obtain ⟨x,_,y,_,e⟩ := h.2.1.1.1.2.1 p hp
    obtain ⟨t,r⟩ := recordExists H z u x y
    rcases l t (.inr (.inl ⟨x,y,⟨p,hp,e⟩,r⟩)) with ⟨_,_,s⟩|⟨a,b,v,s⟩|⟨_,_,_,_,_,s⟩
    · exact (ne (readRecord H s r).1.2).elim
    · obtain ⟨rfl,rfl⟩ := (readRecord H r s).2
      obtain ⟨q,hq,w⟩ := v
      exact peq H w e ▸ hq
    · exact (ne (readRecord H r s).1.1).elim
  · intro i D B e v x hx
    obtain ⟨t,r⟩ := recordExists H u z i x
    rcases l t (.inr (.inr ⟨i,D,x,e,hx,r⟩)) with ⟨_,_,s⟩|⟨_,_,_,s⟩|⟨j,C,y,w,hy,s⟩
    · exact (ne (readRecord H s r).1.1).elim
    · exact (ne (readRecord H s r).1.1).elim
    · obtain ⟨rfl,rfl⟩ := (readRecord H r s).2
      exact uniq h'.2.2.2.1 w v ▸ hy

private theorem decode (H : modelsZF E) (ne : z ≠ u) {Q' S' d' : M}
    (h : indexed E k z Q S d) (h' : indexed E k z Q' S' d')
    (l : ∀ t, encoded E z u Q S d t ↔ encoded E z u Q' S' d' t) :
    Q = Q' ∧ S = S' ∧ d = d' := by
  obtain ⟨q,s,m⟩ := decodeSub H ne h h' (fun t => (l t).mp)
  obtain ⟨q',s',m'⟩ := decodeSub H ne h' h (fun t => (l t).mpr)
  have gd := h.2.2.2.1
  have gd' := h'.2.2.2.1
  have eq {i D B} (e : graphValue E d i D) (v : graphValue E d' i B) :
      D = B := extSet H fun x => ⟨m i D B e v x,m' i B D v e x⟩
  refine ⟨extSet H fun x => ⟨q x,q' x⟩,extSet H fun x => ⟨s x,s' x⟩,
    graphExt H gd gd' ?_⟩
  intro i D
  constructor
  · intro e
    obtain ⟨B,v,_⟩ := gd'.1.2 i (dom gd e)
    exact (eq e v).symm ▸ v
  · intro v
    obtain ⟨B,e,_⟩ := gd.1.2 i (dom gd' v)
    exact eq e v ▸ e

private def recordF (a b x y t : α) : Form α :=
  exist (exist (Core.pair (↑₂ a) (↑₂ b) v1 ⊓
    (Core.pair (↑₂ x) (↑₂ y) v0 ⊓ Core.pair v1 v0 (↑₂ t))))

private theorem codeSet (H : modelsZF E) {B T : M} (hb : isProduct E k k B)
    (ht : isProduct E B B T) (zk : E z k) (uk : E u k) (h : indexed E k z Q S d) :
    ∃ C, incl E C T ∧ ∀ t, E t C ↔ encoded E z u Q S d t := by
  have bound {a b x y t} (ha : E a k) (hl : E b k) (hx : E x k) (hy : E y k)
      (r : record E a b x y t) : E t T := by
    obtain ⟨i,j,p,q,e⟩ := r
    exact (ht t).mpr ⟨i,(hb i).mpr ⟨a,ha,b,hl,p⟩,j,(hb j).mpr ⟨x,hx,y,hy,q⟩,e⟩
  let p : Form (Option (Fin 5)) :=
    exist (Core.mem v0 (↑₂ 2) ⊓ recordF (↑₂ 0) (↑₂ 0) v0 v0 v1) ⊔
    (exist (exist (Core.eval (↑₃ 3) v1 v0 ⊓ recordF (↑₃ 0) (↑₃ 1) v1 v0 v2)) ⊔
     exist (exist (exist (Core.eval (↑₄ 4) v2 v1 ⊓
       (Core.mem v0 v1 ⊓ recordF (↑₄ 1) (↑₄ 0) v2 v0 v3)))))
  obtain ⟨C,hC⟩ := cut H T (encoded E z u Q S d) p ![z,u,Q,S,d] (by
    intro t
    unfold p recordF encoded record
    realizeMA E)
  refine ⟨C,fun t w => ((hC t).mp w).1,fun t => (hC t).trans ⟨And.right,fun w => ⟨?_,w⟩⟩⟩
  rcases w with ⟨x,hx,r⟩|⟨x,y,⟨v,hv,e⟩,r⟩|⟨i,D,x,e,hx,r⟩
  · exact bound zk zk (h.1 x hx) (h.1 x hx) r
  · obtain ⟨a,ha,b,hl,l⟩ := h.2.1.1.1.2.1 v hv
    obtain ⟨rfl,rfl⟩ := coords H e l
    exact bound zk uk (h.1 _ ha) (h.1 _ hl) r
  · exact bound uk zk (dom h.2.2.2.1 e) (h.1 x ((h.2.2.2.2 i D e).1 x hx)) r

/-- The first pair tags carrier, order and dense membership respectively
by (0,0), (0,1) and (1,0). The second pair carries the data. -/
theorem coding : Specs.JointFoundations.FND02.Reduction.coding_type.{w} := by
  intro M _ E H ac o k z u ho hk hz nu
  obtain ⟨zk,v,nv,vk,ne⟩ := zeros H ho hk hz
  have vu : v = u := extSet H fun x => (nv x).trans (nu x).symm
  subst v
  obtain ⟨B,hb,cb⟩ := infiniteSquare E H ac k o hk.2.1 ho (subOK hk)
  obtain ⟨T,ht,_⟩ := existsProduct E H B B
  obtain ⟨bk,kb⟩ := sizeInjections H cb.2.1
  have ct := squeezeCard H hk.2.1 (injectionTrans H (squareMap H ht hb bk) bk)
    (injectionTrans H kb (squareMap H hb ht kb))
  refine ⟨B,T,hb,ht,ct,?_⟩
  intro Q S d h
  obtain ⟨C,sub,l⟩ := codeSet H hb ht zk vk h
  exact ⟨C,sub,l,fun _ _ _ h' m => decode H ne h h' (fun t => (l t).symm.trans (m t))⟩

end JointFoundations.FND02.Reduction
