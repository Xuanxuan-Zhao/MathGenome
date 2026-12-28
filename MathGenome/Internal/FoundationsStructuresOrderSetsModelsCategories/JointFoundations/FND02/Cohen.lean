import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Cohen
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.D01_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.LocalTest
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w u
namespace JointFoundations.FND02.Cohen
open Core Core.Omega Core.Forcing Core.Cohen
open private extSet two unionSet power memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private realSize buildInjection from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison
open private Delta.cover Delta.small Delta.slice from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.D01_01
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}
variable {θ o z b X B P R d p q x y : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))

open private Hartogs.rp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
open private realGraph seqIff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open Arithmetic

def seqF (b d p : α) : Form α :=
  functionGraph p d ⊓ univ (univ ((Core.eval (↑₂ p) v1 v0).imp (Core.mem v0 (↑₂ b))))

theorem rs (b d p : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (seqF b d p) s ↔ finiteSeq E (s b) (s d) (s p) := by
  let _ := interpret E
  simp only [seqF,finiteSeq,Formula.realize_inf,univClause,Formula.realize_imp,
    realGraph,realEval,memReal,Option.elim]

def condF (X b o p : α) : Form α :=
  exist (bex (some o) (equipotent v1 v0) ⊓
    (Core.subset v0 (some X) ⊓ seqF (some b) v0 (some p)))

theorem rc (X b o p : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (condF X b o p) s ↔
      condition E (s X) (s b) (s o) (s p) := by
  let _ := interpret E
  simp only [condF,condition,Core.bex,Core.subset,Core.ball,existClause,univClause,Formula.realize_inf,
    Formula.realize_imp,memReal,realSize,rs,Option.elim,setIncl]

def entryF (P t : α) : Form α :=
  bex P (bex (some P) (Core.subset v0 v1 ⊓ Core.pair v1 v0 (↑₂ t)))

theorem re (P t : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (entryF P t) s ↔
    ∃ q, E q (s P) ∧ ∃ p, E p (s P) ∧ setIncl E p q ∧ kuratowski E q p (s t) := by
  let _ := interpret E
  simp only [entryF,Core.bex,Core.subset,Core.ball,existClause,univClause,Formula.realize_inf,
    Formula.realize_imp,memReal,Hartogs.rp,Option.elim,setIncl]

theorem construct (H : modelsZF E) (θ : M) : ∃ o z b X B P R, data E θ o z b X B P R := by
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E H
  obtain ⟨z,hz,e⟩ := ho.1.1
  obtain ⟨i,hi,u⟩ := ho.1.2 z hz
  obtain ⟨b,_,v⟩ := ho.1.2 i hi
  obtain ⟨X,hX,_⟩ := existsProduct E H θ o
  obtain ⟨B,hB,_⟩ := existsMaps E H o b
  obtain ⟨Y,hY,_⟩ := existsProduct E H X b
  obtain ⟨U,hU⟩ := power H Y
  obtain ⟨P,hP⟩ := cut H U (condition E X b o) (k := 3)
    (condF (some 0) (some 1) (some 2) v0) ![X,b,o] (fun _ => rc _ _ _ _ _)
  obtain ⟨T,hT,_⟩ := existsProduct E H P P
  obtain ⟨R,hR⟩ := cut H T (fun t => ∃ q, E q P ∧ ∃ p, E p P ∧ setIncl E p q ∧ kuratowski E q p t)
    (k := 1) (entryF (some 0) v0) (fun _ => P) (fun _ => re _ _ _)
  refine ⟨o,z,b,X,B,P,R,ho,e,⟨i,u,v⟩,hX,hB,?_,?_⟩
  · intro p
    rw [hP]
    refine and_iff_right_of_imp ?_
    rintro ⟨d,_,sub,h⟩
    apply (hU p).mpr
    intro t ht
    obtain ⟨x,hx,y,hy,k⟩ := ((seqIff H b d p).mp h).2 t ht
    exact (hY t).mpr ⟨x,sub x hx,y,hy,k⟩
  · intro t
    rw [hR]
    refine and_iff_right_of_imp ?_
    rintro ⟨q,hq,p,hp,_,k⟩
    exact (hT t).mpr ⟨q,hq,p,hp,k⟩

theorem le_iff (H : modelsZF E) (r : order E P R) (hq : E q P) (hp : E p P) :
    stronger E R q p ↔ setIncl E p q := by
  constructor
  · rintro ⟨t,ht,e⟩
    obtain ⟨a,_,b,_,s,k⟩ := (r t).mp ht
    obtain ⟨rfl,rfl⟩ := coords H e k
    exact s
  · intro s
    obtain ⟨t,ht,_⟩ := pairExists E H q p
    exact ⟨t,(r t).mpr ⟨q,hq,p,hp,s,ht⟩,ht⟩

theorem poset (H : modelsZF E) (h : data E θ o z b X B P R) : isForcing E P R z := by
  obtain ⟨ho,hz,_,_,_,c,r⟩ := h
  have no (x y) : ¬ graphValue E z x y := fun ⟨t,ht,_⟩ => hz t ht
  have gz : graphOn E z z :=
    ⟨⟨fun x => iff_of_false (hz x) (fun ⟨y,h⟩ => no x y h),fun x hx => (hz x hx).elim⟩,
      fun x hx => (hz x hx).elim⟩
  obtain ⟨a,ha,ea⟩ := ho.1.1
  have az : a = z := extSet H fun t => iff_of_false (ea t) (hz t)
  subst a
  have top : E z P := (c z).mpr ⟨z,⟨z,ha,z,gz,fun y => iff_of_false (hz y)
    (fun ⟨x,k⟩ => no x y k),fun x _ y k => (no x y k).elim⟩,
    fun x hx => (hz x hx).elim,gz,fun x y k => (no x y k).elim⟩
  refine ⟨⟨⟨⟨z,top⟩,?_,fun p hp => (le_iff H r hp hp).mpr fun _ a => a,?_⟩,?_⟩,
    top,fun p hp => (le_iff H r hp top).mpr fun x hx => (hz x hx).elim⟩
  · intro t ht
    obtain ⟨q,hq,p,hp,_,k⟩ := (r t).mp ht
    exact ⟨q,hq,p,hp,k⟩
  · intro a q p ha hq hp u v
    exact (le_iff H r ha hp).mpr fun t ht =>
      (le_iff H r ha hq).mp u t ((le_iff H r hq hp).mp v t ht)
  · intro p q hp hq u v
    exact extSet H fun t => ⟨(le_iff H r hq hp).mp v t,(le_iff H r hp hq).mp u t⟩

open private Hartogs.inverse from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
variable {A Y a i n t f : M}

theorem graphSize (H : modelsZF E) (g : graphOn E p d) : sameSize E p d := by
  let F : Form (Option (Option (Fin 0))) := exist (Core.pair v1 v0 v2)
  have spec (x y : M) : instanceRel E F Fin.elim0 x y ↔ ∃ u, kuratowski E y u x := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,F,existClause,Hartogs.rp,Option.elim]
  obtain ⟨h,⟨gh,e⟩,_⟩ := exactGraph E H F Fin.elim0 p (by
    simp only [spec]
    intro x hx
    obtain ⟨y,_,k⟩ := g.2 x hx
    exact ⟨y,k,fun z ⟨_,l⟩ => (coords H l k.choose_spec).1⟩)
  simp only [spec] at e
  refine ⟨h,gh,?_,?_⟩
  · intro y
    simp only [e,g.1.1]
    simp only [graphValue]
    exact ⟨fun ⟨u,x,hx,k⟩ => ⟨x,hx,u,k⟩,fun ⟨x,hx,u,k⟩ => ⟨u,x,hx,k⟩⟩
  · intro x y z u v
    obtain ⟨hx,a,l⟩ := (e x z).mp u
    obtain ⟨hy,b,m⟩ := (e y z).mp v
    have hz := (g.1.1 z).mpr ⟨a,x,hx,l⟩
    have ab := (g.1.2 z hz).unique (y₁ := a) (y₂ := b) ⟨x,hx,l⟩ ⟨y,hy,m⟩
    subst b
    exact peq H l m

theorem countProd (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ho : leastInductive E o) (hy : isProduct E a b Y)
    (ia : injectsInto E a o) (ib : setIncl E b o) : injectsInto E Y o := by
  obtain ⟨s,hs,cs⟩ := infiniteSquare E H ac o o (omegaInitial H ac ho) ho (fun _ h => h)
  obtain ⟨f,hf,r,j⟩ := ia
  let rel := fun x y => ∃ m n k, kuratowski E m n x ∧ E n b ∧
    graphValue E f m k ∧ kuratowski E k n y
  let F : Form (Option (Option (Fin 2))) := exist (exist (exist
    (Core.pair v2 v1 (some v3) ⊓ (Core.mem v1 (some (↑₄ 0)) ⊓
      (Core.eval (some (↑₄ 1)) v2 v0 ⊓ Core.pair v0 v1 v3)))))
  have spec (x y) : instanceRel E F ![b,f] x y ↔ rel x y := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,F,existClause,Formula.realize_inf,
      Hartogs.rp,realEval,memReal,Option.elim,rel]
    rfl
  refine injectionTrans H (buildInjection H Y s rel F _ spec ?_ ?_ ?_).1 (sizeInjections H cs.2.1).1
  · intro x hx
    obtain ⟨m,hm,n,hn,l⟩ := (hy x).mp hx
    obtain ⟨k,hk,uk⟩ := hf.1.2 m hm
    obtain ⟨y,ey,uy⟩ := pairExists E H k n
    refine ⟨y,⟨m,n,k,l,hn,hk,ey⟩,?_⟩
    rintro z ⟨m',n',k',l',_,h',e'⟩
    obtain ⟨rfl,rfl⟩ := coords H l l'
    exact uy z (uk k' h' ▸ e')
  · rintro x y _ ⟨m,n,k,_,hn,hk,l⟩
    exact (hs y).mpr ⟨k,r m k hk,n,ib n hn,l⟩
  · rintro x y z _ _ ⟨m,n,k,l,_,h,u⟩ ⟨m',n',k',l',_,h',u'⟩
    obtain ⟨rfl,rfl⟩ := coords H u u'
    exact peq H l (j m' m k h' h ▸ l')

def rangeF (f p : α) := univ ((Core.mem v0 (some p)).iff (exist (Core.eval (↑₂ f) v0 v1)))

theorem rr (f p : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (rangeF f p) s ↔ isRange E (s f) (s p) := by
  let _ := interpret E
  simp only [rangeF,isRange,univClause,Formula.realize_iff,existClause,memReal,realEval,Option.elim]

-- Cover a family of finite subsets by the singleton ranges of finite sequences.
theorem countFinite (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ho : leastInductive E o) (iy : injectsInto E Y o)
    (all : ∀ p, E p A → setIncl E p Y ∧ ∃ n, E n o ∧ sameSize E p n) : injectsInto E A o := by
  obtain ⟨s,hs,is',_⟩ := (finitePowers E H ac o o (omegaInitial H ac ho) ho
    (fun _ h => h) Y iy).2
  let rel := fun f B => ∀ p, E p B ↔ E p A ∧ isRange E f p
  refine Delta.cover H ac ho is' rel (k := 1)
    (univ ((Core.mem v0 v1).iff (Core.mem v0 (↑₃ 0) ⊓ rangeF v2 v0)))
    (fun _ => A) ?_ ?_ ?_ ?_
  · intro f B
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,univClause,Formula.realize_iff,Formula.realize_inf,
      memReal,rr,Option.elim,rel]
  · intro f _
    exact Delta.slice H A (isRange E f) (k := 1) (rangeF (some 0) v0)
      (fun _ => f) (fun _ => rr _ _ _)
  · intro f B _ k
    exact Delta.small H ho fun p q hp hq =>
      (existsRange E H f).unique ((k p).mp hp).2 ((k q).mp hq).2
  · intro p hp
    obtain ⟨sub,n,hn,f,hf,r,j⟩ := all p hp
    obtain ⟨g,hg,e⟩ := Hartogs.inverse H r j
    have eq (x) : E x p ↔ ∃ y, graphValue E g y x := by
      simp only [e,hf.1.1]
    exact ⟨g,(hs g).mpr ⟨n,hn,hg,fun i x h => sub x ((eq x).mpr ⟨i,h⟩)⟩,
      fun B k => (k p).mpr ⟨hp,eq⟩⟩

open private Arithmetic.finiteBound from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
open private noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder

-- Bound the natural-number values on an internally finite domain.
theorem bounded (H : modelsZF E) (ho : leastInductive E o)
    (fin : ∃ n, E n o ∧ sameSize E d n) (g : graphOn E f t) :
    ∃ b, E b o ∧ ∀ x, E x d → ∀ i, E i o → graphValue E f x i → E i b := by
  obtain ⟨n,hn,a,ga,ra,ja⟩ := fin
  let rel := fun y i => E i o ∧ ∃ x, graphValue E a x y ∧ graphValue E f x i
  let F : Form (Option (Option (Fin 3))) := Core.mem v0 (↑₂ 0) ⊓
    exist (Core.eval (↑₃ 1) v0 v2 ⊓ Core.eval (↑₃ 2) v0 v1)
  have spec (y i) : instanceRel E F ![o,a,f] y i ↔ rel y i := by
    let _ := interpret E
    simp only [F,instanceRel,Core.satisfies,Formula.realize_inf,memReal,
      existClause,realEval,Option.elim,rel]
    rfl
  obtain ⟨b,hb,l⟩ := Arithmetic.finiteBound H ho rel F _ spec (by
    intro y
    by_cases h : ∃ i, rel y i
    · obtain ⟨i,hi,x,u,v⟩ := h
      obtain ⟨s,hs,ns⟩ := ho.1.2 i hi
      refine ⟨s,hs,?_⟩
      rintro j ⟨_,w,r,k⟩
      have e := ja w x y r u
      subst w
      exact (ns j).mpr (.inr ((g.1.2 x ((g.1.1 x).mpr ⟨i,v⟩)).unique k v))
    · exact ⟨n,hn,fun i hi => (h ⟨i,hi⟩).elim⟩) n hn
  refine ⟨b,hb,?_⟩
  intro x hx i hi v
  obtain ⟨y,hy,_⟩ := ga.1.2 x hx
  exact l y ((ra y).mpr ⟨x,hy⟩) i ⟨hi,x,hy,v⟩

theorem finiteUnion (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ho : leastInductive E o) (ha : ∃ n, E n o ∧ sameSize E a n)
    (hd : ∃ n, E n o ∧ sameSize E d n) (ht : ∀ x, E x t → E x a ∨ E x d) :
    ∃ n, E n o ∧ sameSize E t n := by
  obtain ⟨k,⟨c,_⟩,_⟩ := cardinalExists E H ac t
  by_cases h : E k o
  · exact ⟨k,h,c.2.1⟩
  have oo := (omegaInitial H ac ho).1
  have sub : setIncl E o k := (ordinalComparison E H o k oo c.1).2.2.2.1.mpr
    (by rcases (ordinalComparison E H o k oo c.1).1 with l|l|l
        · exact .inl l
        · exact .inr l
        · exact (h l).elim)
  obtain ⟨f,g,r,_⟩ := c.2.1
  obtain ⟨m,hm,u⟩ := bounded H ho ha g
  obtain ⟨n,hn,v⟩ := bounded H ho hd g
  have ord (x) (hx : E x o) : isOrdSet E x :=
    ordOfTransitiveMembers H ((omegaOrder E H o ho).2 x hx).1
      (fun y hy => ((omegaOrder E H o ho).2 y (oo.1 x hx y hy)).1)
  have absurd' (i) (hi : E i o) (s : setIncl E m i) (l : setIncl E n i) : False := by
    obtain ⟨x,hx⟩ := (r i).mp (sub i hi)
    apply noSelf H i
    exact (ht x ((g.1.1 x).mpr ⟨i,hx⟩)).elim
      (fun e => s i (u x e i hi hx)) (fun e => l i (v x e i hi hx))
  exfalso
  rcases (ordinalComparison E H m n (ord m hm) (ord n hn)).1 with e|e|e
  · exact absurd' n hn ((ord n hn).1 m e) (fun _ h => h)
  · subst n
    exact absurd' m hm (fun _ h => h) (fun _ h => h)
  · exact absurd' m hm (fun _ h => h) ((ord m hm).1 n e)

theorem countConditions (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ho : leastInductive E o) (ib : setIncl E b o)
    (ix : injectsInto E X o) (h : ∀ p, E p A → condition E X b o p) :
    injectsInto E A o := by
  obtain ⟨Y,hY,_⟩ := existsProduct E H X b
  apply countFinite H ac ho (countProd H ac ho hY ix ib)
  intro p hp
  obtain ⟨d,⟨n,hn,e⟩,sub,g⟩ := h p hp
  refine ⟨?_,n,hn,sizeTrans H (graphSize H g.1) e⟩
  intro t ht
  obtain ⟨x,hx,y,hy,k⟩ := ((seqIff H b d p).mp g).2 t ht
  exact (hY t).mpr ⟨x,sub x hx,y,hy,k⟩

variable {r D L' : M}
open private restrOn realRestr from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

theorem combine (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ho : leastInductive E o) (hp : condition E X b o p) (hq : condition E X b o q)
    (agree : ∀ x y z, graphValue E p x y → graphValue E q x z → y = z) :
    ∃ s, condition E X b o s ∧ setIncl E p s ∧ setIncl E q s ∧
      ∀ x y, graphValue E s x y ↔ graphValue E p x y ∨ graphValue E q x y := by
  obtain ⟨d,fd,sd,gp,vp⟩ := hp
  obtain ⟨a,fa,sa,gq,vq⟩ := hq
  have join (p q : M) : ∃ s, ∀ x, E x s ↔ E x p ∨ E x q := by
    obtain ⟨l,hl⟩ := two H p q
    obtain ⟨s,hs⟩ := unionSet H l
    refine ⟨s,fun x => (hs x).trans ?_⟩
    unfold twoSet at hl
    simp only [hl,or_and_right,exists_or,exists_eq_left]
  obtain ⟨s,hs⟩ := join p q
  obtain ⟨t,ht⟩ := join d a
  have ev (x y) : graphValue E s x y ↔ graphValue E p x y ∨ graphValue E q x y := by
    simp only [graphValue,hs,or_and_right,exists_or]
  have dom (x) : E x t ↔ ∃ y, graphValue E s x y := by
    simp only [ht,gp.1.1,gq.1.1,ev,exists_or]
  refine ⟨s,⟨t,finiteUnion H ac ho fd fa (fun x => (ht x).mp),
    fun x h => ((ht x).mp h).elim (sd x) (sa x),⟨⟨dom,?_⟩,?_⟩,
    fun x y h => ((ev x y).mp h).elim (vp x y) (vq x y)⟩,
    fun x h => (hs x).mpr (.inl h),(fun x h => (hs x).mpr (.inr h)),ev⟩
  · intro x hx
    obtain ⟨y,hy⟩ := (dom x).mp hx
    refine ⟨y,hy,?_⟩
    intro z hz
    rcases (ev x z).mp hz with l|l <;> rcases (ev x y).mp hy with k|k
    · exact (gp.1.2 x ((gp.1.1 x).mpr ⟨y,k⟩)).unique l k
    · exact agree x z y l k
    · exact (agree x y z k l).symm
    · exact (gq.1.2 x ((gq.1.1 x).mpr ⟨y,k⟩)).unique l k
  · intro z hz
    rcases (hs z).mp hz with h|h
    · obtain ⟨x,hx,w⟩ := gp.2 z h
      exact ⟨x,(ht x).mpr (.inl hx),w⟩
    · obtain ⟨x,hx,w⟩ := gq.2 z h
      exact ⟨x,(ht x).mpr (.inr hx),w⟩

def domF (p d : α) := univ ((Core.mem v0 (some d)).iff (exist (Core.eval (↑₂ p) v1 v0)))

theorem rd (p d : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (domF p d) s ↔ isDomain E (s p) (s d) := by
  let _ := interpret E
  simp only [domF,isDomain,univClause,Formula.realize_iff,existClause,memReal,realEval,Option.elim]

theorem domCondition (H : modelsZF E) (hp : condition E X b o p) (hd : isDomain E p d) :
    (∃ n, E n o ∧ sameSize E d n) ∧ setIncl E d X ∧ finiteSeq E b d p := by
  obtain ⟨a,fin,sub,g⟩ := hp
  have e := (existsDomain E H p).unique hd g.1.1.1
  exact e.symm ▸ And.intro fin ⟨sub,g⟩

-- Fibers over a domain are countable. Apply the internal delta-system theorem to the image.
theorem manyDomains (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ho : leastInductive E o) (ib : setIncl E b o)
    (h : ∀ p, E p A → condition E X b o p) (u : ¬ injectsInto E A o) :
    ∃ D r, ¬ injectsInto E D o ∧ (∃ n, E n o ∧ sameSize E r n) ∧
      (∀ d, E d D → ∃ p, E p A ∧ isDomain E p d) ∧
      ∀ d a, E d D → E a D → d ≠ a → ∀ x, E x r ↔ E x d ∧ E x a := by
  obtain ⟨U,hU⟩ := power H X
  obtain ⟨T,hT⟩ := cut H U (fun d => ∃ p, E p A ∧ isDomain E p d)
    (k := 1) (bex (some 0) (domF v0 v1)) (fun _ => A) (by
      intro d
      let _ := interpret E
      simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal,rd,Option.elim])
  have fin (d) (hd : E d T) : ∃ n, E n o ∧ sameSize E d n := by
    obtain ⟨_,p,hp,k⟩ := (hT d).mp hd
    exact (domCondition H (h p hp) k).1
  have unc : ¬ injectsInto E T o := by
    intro j
    apply u
    let rel := fun d B => ∀ p, E p B ↔ E p A ∧ isDomain E p d
    refine Delta.cover H ac ho j rel (k := 1)
      (univ ((Core.mem v0 v1).iff (Core.mem v0 (↑₃ 0) ⊓ domF v0 v2)))
      (fun _ => A) ?_ ?_ ?_ ?_
    · intro d B
      let _ := interpret E
      simp only [instanceRel,Core.satisfies,univClause,Formula.realize_iff,Formula.realize_inf,
        memReal,rd,Option.elim,rel]
    · intro d _
      exact Delta.slice H A (fun p => isDomain E p d) (k := 1) (domF v0 (some 0))
        (fun _ => d) (fun _ => rd _ _ _)
    · intro d B hd k
      obtain ⟨n,hn,e⟩ := fin d hd
      apply countConditions H ac ho ib (injectionTrans H (sizeInjections H e).1
        (inclusionInjection H ((omegaOrder E H o ho).1 n hn)))
      intro p hp
      obtain ⟨ha,l⟩ := (k p).mp hp
      exact ⟨d,⟨n,hn,e⟩,fun _ w => w,(domCondition H (h p ha) l).2.2⟩
    · intro p hp
      obtain ⟨d,_,s,g⟩ := h p hp
      exact ⟨d,(hT d).mpr ⟨(hU d).mpr s,p,hp,g.1.1.1⟩,fun B k => (k p).mpr ⟨hp,g.1.1.1⟩⟩
  obtain ⟨D,r,sub,l,e,k⟩ := uncountableDeltaSystem E H ac o ho T unc fin
  exact ⟨D,r,l,e,fun d hd => ((hT d).mp (sub d hd)).2,k⟩

-- Partition the delta system by assignments on the root. For an antichain each part has at most one domain.
theorem chainCondition (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ho : leastInductive E o) (ib : setIncl E b o)
    (c : ∀ p, E p P ↔ condition E X b o p) (ord : order E P R) : ccc E P R := by
  intro A anti
  refine ⟨o,ho,?_⟩
  change injectsInto E A o
  by_contra u
  have h (p) (hp : E p A) := (c p).mp (anti.1 p hp)
  obtain ⟨D,r,unc,⟨n,hn,e⟩,rep,delta⟩ := manyDomains H ac ho ib h u
  have sub (d) (hd : E d D) : setIncl E r d := by
    have other : ∃ a, E a D ∧ d ≠ a := by
      by_contra no
      have eq (a) (ha : E a D) : d = a := by
        by_contra ne
        exact no ⟨a,ha,ne⟩
      exact unc (Delta.small H ho fun a b ha hb => (eq a ha).symm.trans (eq b hb))
    obtain ⟨a,ha,ne⟩ := other
    exact fun x hx => ((delta d a hd ha ne x).mp hx).1
  obtain ⟨L',hl,_⟩ := existsMaps E H r b
  have il : injectsInto E L' o := by
    apply countConditions H ac ho ib (injectionTrans H (sizeInjections H e).1
      (inclusionInjection H ((omegaOrder E H o ho).1 n hn)))
    exact fun f hf => ⟨r,⟨n,hn,e⟩,fun _ w => w,(seqIff H b r f).mpr ((hl f).mp hf)⟩
  let matchAt := fun f d => ∃ p, E p A ∧ isDomain E p d ∧ isRestriction E p r f
  let rel := fun f B => ∀ d, E d B ↔ E d D ∧ matchAt f d
  let F : Form (Option (Option (Option (Fin 3)))) :=
    bex (↑₃ 0) (domF v0 v1 ⊓ Core.restriction v0 (↑₄ 1) v3)
  apply unc
  refine Delta.cover H ac ho il rel
    (univ ((Core.mem v0 v1).iff (Core.mem v0 (↑₃ 2) ⊓ F))) ![A,r,D] ?_ ?_ ?_ ?_
  · intro f B
    let _ := interpret E
    simp only [F,instanceRel,Core.satisfies,univClause,Formula.realize_iff,Formula.realize_inf,
      memReal,Core.bex,existClause,rd,realRestr,Option.elim,rel,matchAt]
    rfl
  · intro f _
    exact Delta.slice H D (matchAt f) (k := 3)
      (bex (some 0) (domF v0 v1 ⊓ Core.restriction v0 (↑₂ 1) (↑₂ 2))) ![A,r,f] (by
        intro d
        let _ := interpret E
        simp only [Core.satisfies,Formula.realize_inf,memReal,Core.bex,
          existClause,rd,realRestr,Option.elim,matchAt]
        rfl)
  · intro f B hf k
    apply Delta.small H ho
    intro d a hd ha
    by_contra ne
    obtain ⟨dd,p,hp,pd,pf⟩ := (k d).mp hd
    obtain ⟨aa,q,hq,qa,qf⟩ := (k a).mp ha
    have pq : p ≠ q := by
      rintro rfl
      exact ne ((existsDomain E H p).unique pd qa)
    have agree (x y z) (v : graphValue E p x y) (w : graphValue E q x z) : y = z := by
      have xr := (delta d a dd aa ne x).mpr ⟨(pd x).mpr ⟨y,v⟩,(qa x).mpr ⟨z,w⟩⟩
      obtain ⟨t,ht,l⟩ := v
      obtain ⟨s,hs,m⟩ := w
      exact (((hl f).mp hf).1.1.2 x xr).unique
        ⟨t,(pf t).mpr ⟨ht,x,xr,y,l⟩,l⟩ ⟨s,(qf s).mpr ⟨hs,x,xr,z,m⟩,m⟩
    obtain ⟨s,hs,ps,qs,_⟩ := combine H ac ho (h p hp) (h q hq) agree
    have sp := (c s).mpr hs
    exact anti.2 p q hp hq pq ⟨s,sp,(le_iff H ord sp (anti.1 p hp)).mpr ps,
      (le_iff H ord sp (anti.1 q hq)).mpr qs⟩
  · intro d hd
    obtain ⟨p,hp,pd⟩ := rep d hd
    obtain ⟨f,hf,_⟩ := existsRestriction E H p r
    obtain ⟨_,_,gp,vp⟩ := domCondition H (h p hp) pd
    have fl : E f L' := by
      refine (hl f).mpr ((seqIff H b r f).mp ⟨restrOn H gp (sub d hd) hf,?_⟩)
      rintro x y ⟨t,ht,l⟩
      exact vp x y ⟨t,((hf t).mp ht).1,l⟩
    exact ⟨f,fl,fun B k => (k d).mpr ⟨hd,p,hp,pd,hf⟩⟩

theorem ground : Specs.JointFoundations.FND02.Cohen.ground_type.{w} := by
  intro M _ E H ac
  refine ⟨construct H,?_⟩
  intro θ o z b X B P R h
  refine ⟨poset H h,?_⟩
  obtain ⟨ho,hz,⟨i,u,v⟩,hx,_,c,r⟩ := h
  obtain ⟨a,ha,ea⟩ := ho.1.1
  have az : a = z := extSet H fun t => iff_of_false (ea t) (hz t)
  subst a
  obtain ⟨m,hm,sm⟩ := ho.1.2 z ha
  have mi : m = i := extSet H fun t => (sm t).trans (u t).symm
  subst m
  obtain ⟨n,hn,sn⟩ := ho.1.2 i hm
  have nb : n = b := extSet H fun t => (sn t).trans (v t).symm
  subst n
  have ib := (omegaOrder E H o ho).1 b hn
  exact ⟨chainCondition H ac ho ib c r,fun j => ⟨o,ho,countConditions H ac ho ib
    (countProd H ac ho hx j fun _ w => w) (fun p => (c p).mp)⟩⟩

def bit (E : M → M → Prop) (p i n y : M) :=
  ∃ t, kuratowski E i n t ∧ graphValue E p t y

def diff (E : M → M → Prop) (o i j p : M) :=
  ∃ n, E n o ∧ ∃ y z, bit E p i n y ∧ bit E p j n z ∧ y ≠ z

def avoid (E : M → M → Prop) (o i a p : M) :=
  ∃ n, E n o ∧ ∃ y z, bit E p i n y ∧ graphValue E a n z ∧ y ≠ z

def tests (E : M → M → Prop) (θ o X B P R : M) :=
  (∀ t, E t X → ∃ D, dense E P R D ∧ ∀ p, E p D → ∃ y, graphValue E p t y) ∧
  (∀ i j, E i θ → E j θ → i ≠ j → ∃ D, dense E P R D ∧ ∀ p, E p D → diff E o i j p) ∧
  ∀ i a, E i θ → E a B → ∃ D, dense E P R D ∧ ∀ p, E p D → avoid E o i a p

-- Bound the second projection of the domain, uniformly over all columns.
theorem fresh (H : modelsZF E) (ho : leastInductive E o) (hx : isProduct E θ o X)
    (hp : condition E X b o p) : ∃ n, E n o ∧ ∀ i y, ¬ bit E p i n y := by
  obtain ⟨d,fd,sd,g⟩ := hp
  let F : Form (Option (Option (Fin 0))) := exist (Core.pair v0 v1 v2)
  have spec (t n : M) : instanceRel E F Fin.elim0 t n ↔ ∃ i, kuratowski E i n t := by
    let _ := interpret E
    simp only [instanceRel,F,Core.satisfies,existClause,Hartogs.rp,Option.elim]
  obtain ⟨f,⟨hf,e⟩,_⟩ := exactGraph E H F Fin.elim0 d (by
    simp only [spec]
    intro t ht
    obtain ⟨i,_,n,_,k⟩ := (hx t).mp (sd t ht)
    exact ⟨n,⟨i,k⟩,fun _ ⟨_,l⟩ => (coords H l k).2⟩)
  obtain ⟨n,hn,u⟩ := bounded H ho fd hf
  refine ⟨n,hn,?_⟩
  rintro i y ⟨t,k,v⟩
  have ht := (g.1.1.1 t).mpr ⟨y,v⟩
  exact noSelf H n (u t ht n hn ((e t n).mpr ⟨ht,(spec t n).mpr ⟨i,k⟩⟩))

theorem put (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ho : leastInductive E o) (hp : condition E X b o p)
    (ht : E t X) (hy : E y b) (free : ∀ z, ¬ graphValue E p t z) :
    ∃ q, condition E X b o q ∧ setIncl E p q ∧ graphValue E q t y ∧
      ∀ x z, graphValue E q x z → graphValue E p x z ∨ x = t := by
  obtain ⟨z,hz,vz⟩ := ho.1.1
  obtain ⟨i,hi,si⟩ := ho.1.2 z hz
  obtain ⟨a,ha⟩ := two H t t
  have ae (x) : E x a ↔ x = t := (ha x).trans or_self_iff
  have ie (x) : E x i ↔ x = z := (si x).trans (or_iff_right (vz x))
  have single (a t i z : M) (ae : ∀ x, E x a ↔ x = t) (ie : ∀ x, E x i ↔ x = z) :
      injectsInto E a i :=
    (buildInjection H a i (fun _ u => u = z) (n := 1) (Core.eq v0 (↑₂ 0))
      (fun _ => z) (fun _ _ => Iff.rfl) (fun _ _ => ⟨z,rfl,fun _ e => e⟩)
      (fun _ u _ e => (ie u).mpr e) (fun x w _ hx hw _ _ =>
        ((ae x).mp hx).trans ((ae w).mp hw).symm)).1
  have eq := cantorBernstein E H a i (single a t i z ae ie) (single i z a t ie ae)
  obtain ⟨s,⟨g,e⟩,_⟩ := exactGraph E H (n := 1) (Core.eq v0 (↑₂ 0)) (fun _ => y)
    a (fun _ _ => ⟨y,rfl,fun _ h => h⟩)
  change ∀ x u, graphValue E s x u ↔ E x a ∧ u = y at e
  have cs : condition E X b o s := ⟨a,⟨i,hi,eq⟩,fun x h => (ae x).mp h ▸ ht,
    g,fun x u h => ((e x u).mp h).2 ▸ hy⟩
  obtain ⟨q,cq,pq,_,ev⟩ := combine H ac ho hp cs (by
    intro x u w k l
    have xt := (ae x).mp ((e x w).mp l).1
    subst x
    exact (free u k).elim)
  exact ⟨q,cq,pq,(ev t y).mpr (.inr ((e t y).mpr ⟨(ae t).mpr rfl,rfl⟩)),
    fun x v h => ((ev x v).mp h).imp_right fun k => (ae x).mp ((e x v).mp k).1⟩

def bitF (p i n y : α) := exist (Core.pair (some i) (some n) v0 ⊓ Core.eval (some p) v0 (some y))
def diffF (o i j p : α) := bex o (exist (exist
  (bitF (↑₃ p) (↑₃ i) v2 v1 ⊓ (bitF (↑₃ p) (↑₃ j) v2 v0 ⊓ (Core.eq v1 v0).not))))
def avoidF (o i a p : α) := bex o (exist (exist
  (bitF (↑₃ p) (↑₃ i) v2 v1 ⊓ (Core.eval (↑₃ a) v2 v0 ⊓ (Core.eq v1 v0).not))))

theorem rb (p i n y : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (bitF p i n y) s ↔ bit E (s p) (s i) (s n) (s y) := by
  let _ := interpret E
  simp only [bitF,bit,existClause,Formula.realize_inf,Hartogs.rp,realEval,Option.elim]

theorem rdf (o i j p : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (diffF o i j p) s ↔ diff E (s o) (s i) (s j) (s p) := by
  let _ := interpret E
  simp only [diffF,diff,Core.bex,existClause,Formula.realize_inf,Formula.realize_not,
    memReal,eqReal,rb,Option.elim,ne_eq]

theorem rav (o i j p : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (avoidF o i j p) s ↔ avoid E (s o) (s i) (s j) (s p) := by
  let _ := interpret E
  simp only [avoidF,avoid,Core.bex,existClause,Formula.realize_inf,Formula.realize_not,
    memReal,eqReal,rb,realEval,Option.elim,ne_eq]

theorem denseTests (H : modelsZF E) (ac : satisfies E choiceAx default)
    (h : data E θ o z b X B P R) : tests E θ o X B P R := by
  obtain ⟨ho,hz,⟨l,u,v⟩,hx,hm,c,r⟩ := h
  have zl : E z l := (u z).mpr (.inr rfl)
  have zb : E z b := (v z).mpr (.inl zl)
  have lb : E l b := (v l).mpr (.inr rfl)
  have ne : z ≠ l := fun e => hz z (e ▸ zl)
  have make (F : M → Prop) {k} (φ : Form (Option (Fin k))) (s : Fin k → M)
      (spec : ∀ p, satisfies E φ (fun i => i.elim p s) ↔ F p)
      (ex : ∀ p, condition E X b o p → ∃ q, condition E X b o q ∧ setIncl E p q ∧ F q) :
      ∃ D, dense E P R D ∧ ∀ p, E p D → F p := by
    obtain ⟨D,hd⟩ := cut H P F φ s spec
    refine ⟨D,⟨fun p hp => ((hd p).mp hp).1,?_⟩,fun p hp => ((hd p).mp hp).2⟩
    intro p hp
    obtain ⟨q,hq,sq,fq⟩ := ex p ((c p).mp hp)
    exact ⟨q,(hd q).mpr ⟨(c q).mpr hq,fq⟩,(le_iff H r ((c q).mpr hq) hp).mpr sq⟩
  refine ⟨?_,?_,?_⟩
  · intro t ht
    refine make _ (k := 1) (exist (Core.eval v1 (↑₂ 0) v0)) (fun _ => t) ?_ ?_
    · intro p
      let _ := interpret E
      simp only [Core.satisfies,existClause,realEval,Option.elim]
    intro p hp
    by_cases e : ∃ y, graphValue E p t y
    · exact ⟨p,hp,fun _ w => w,e⟩
    obtain ⟨q,hq,sq,k,_⟩ := put H ac ho hp ht zb (fun y h => e ⟨y,h⟩)
    exact ⟨q,hq,sq,z,k⟩
  · intro i j hi hj ij
    refine make _ (k := 3) (diffF (some 0) (some 1) (some 2) v0)
      ![o,i,j] (fun _ => rdf _ _ _ _ _) ?_
    intro p hp
    obtain ⟨n,hn,free⟩ := fresh H ho hx hp
    obtain ⟨t,kt,_⟩ := pairExists E H i n
    obtain ⟨s,ks,_⟩ := pairExists E H j n
    obtain ⟨q,hq,pq,w,ev⟩ := put H ac ho hp ((hx t).mpr ⟨i,hi,n,hn,kt⟩) zb
      (fun y h => free i y ⟨t,kt,h⟩)
    obtain ⟨a,ha,qa,y,_⟩ := put H ac ho hq ((hx s).mpr ⟨j,hj,n,hn,ks⟩) lb
      (fun y h => (ev s y h).elim (fun k => free j y ⟨s,ks,k⟩)
        (fun e => ij (coords H kt (e ▸ ks)).1))
    obtain ⟨w,hw,k⟩ := w
    exact ⟨a,ha,fun x h => qa x (pq x h),n,hn,z,l,⟨t,kt,w,qa w hw,k⟩,⟨s,ks,y⟩,ne⟩
  · intro i a hi ha
    refine make _ (k := 3) (avoidF (some 0) (some 1) (some 2) v0)
      ![o,i,a] (fun _ => rav _ _ _ _ _) ?_
    intro p hp
    obtain ⟨n,hn,free⟩ := fresh H ho hx hp
    obtain ⟨t,kt,_⟩ := pairExists E H i n
    obtain ⟨y,hy,_⟩ := ((hm a).mp ha).1.1.2 n hn
    obtain ⟨w,hw,wy⟩ : ∃ w, E w b ∧ w ≠ y := by
      by_cases e : z = y
      · exact ⟨l,lb,e ▸ ne.symm⟩
      exact ⟨z,zb,e⟩
    obtain ⟨q,hq,pq,vq,_⟩ := put H ac ho hp ((hx t).mpr ⟨i,hi,n,hn,kt⟩) hw
      (fun y h => free i y ⟨t,kt,h⟩)
    exact ⟨q,hq,pq,n,hn,w,y,⟨t,kt,vq⟩,hy,wy⟩

open private Delta.injF Delta.ri from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.D01_01
-- Codes for transferring the ground theorem and the three dense tests.
-- v0 is the innermost bound variable.
local notation "v4" => some v3
local notation "v5" => some v4
local notation "v6" => some v5
local notation "v7" => some v6
set_option maxHeartbeats 1600000

def ProductF (a b p : α) : Form α :=
  (univ ((Core.mem v0 (some p)).iff (exist ((Core.mem v0 (↑₂ a)) ⊓ (exist ((Core.mem v0 (↑₃ b)) ⊓
    (Core.pair v1 v0 v2)))))))

theorem rProduct (a b p : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (ProductF a b p) s ↔ isProduct E (s a) (s b) (s p) := by
  let _ := interpret E
  simp only [ProductF, isProduct, univClause, existClause, Formula.realize_inf, Formula.realize_iff,
    memReal, Hartogs.rp, Option.elim]

def MapsF (a b p : α) : Form α :=
  (univ ((Core.mem v0 (some p)).iff ((functionGraph v0 (some a)) ⊓ (univ ((Core.mem v0 v1).imp
    (exist ((Core.mem v0 (↑₃ a)) ⊓ (exist ((Core.mem v0 (↑₄ b)) ⊓ (Core.pair v1 v0 v2))))))))))

theorem rMaps (a b p : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (MapsF a b p) s ↔ isMaps E (s a) (s b) (s p) := by
  let _ := interpret E
  simp only [MapsF, isMaps, univClause, existClause, Formula.realize_inf, Formula.realize_imp,
    Formula.realize_iff, memReal, realGraph, Hartogs.rp, Option.elim]

def DataF (θ o z b X B P R : α) : Form α :=
  ((omegaSet o) ⊓ ((Core.empty z) ⊓ ((exist ((Core.successor (some z) v0) ⊓ (Core.successor v0 (some
    b)))) ⊓ ((ProductF θ o X) ⊓ ((MapsF o b B) ⊓ ((univ ((Core.mem v0 (some P)).iff (condF (some X)
    (some b) (some o) v0))) ⊓ (univ ((Core.mem v0 (some R)).iff (entryF (some P) v0)))))))))

theorem rData (θ o z b X B P R : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (DataF θ o z b X B P R) s ↔ data E (s θ) (s o) (s z) (s b) (s X) (s B) (s P) (s R) := by
  let _ := interpret E
  simp only [DataF, data, order, Core.omegaSet, Core.inductiveSet, Core.bex, Core.ball, Core.empty,
    Core.successor, Core.subset, leastInductive, Omega.inductiveSet, voidSet, nextSet, Omega.incl,
    rProduct, rMaps, rc, re, univClause, existClause, Formula.realize_inf, Formula.realize_imp,
    Formula.realize_iff, Formula.realize_not, Formula.realize_sup, memReal, eqReal, Option.elim]

def ForceF (P R z : α) : Form α :=
  ((((exist (Core.mem v0 (some P))) ⊓ ((univ ((Core.mem v0 (some R)).imp (exist ((Core.mem v0 (↑₂
    P)) ⊓ (exist ((Core.mem v0 (↑₃ P)) ⊓ (Core.pair v1 v0 v2))))))) ⊓ ((univ ((Core.mem v0 (some
    P)).imp (Core.eval (some R) v0 v0))) ⊓ (univ (univ (univ ((Core.mem v2 (↑₃ P)).imp ((Core.mem v1
    (↑₃ P)).imp ((Core.mem v0 (↑₃ P)).imp ((Core.eval (↑₃ R) v2 v1).imp ((Core.eval (↑₃ R) v1
    v0).imp (Core.eval (↑₃ R) v2 v0)))))))))))) ⊓ (univ (univ ((Core.mem v1 (↑₂ P)).imp ((Core.mem
    v0 (↑₂ P)).imp ((Core.eval (↑₂ R) v1 v0).imp ((Core.eval (↑₂ R) v0 v1).imp (Core.eq v1
    v0)))))))) ⊓ ((Core.mem z P) ⊓ (univ ((Core.mem v0 (some P)).imp (Core.eval (some R) v0 (some
    z))))))

theorem rForce (P R z : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (ForceF P R z) s ↔ isForcing E (s P) (s R) (s z) := by
  let _ := interpret E
  simp only [ForceF, isForcing, isPoset, isPreorder, greatest, stronger, univClause, existClause,
    Formula.realize_inf, Formula.realize_imp, memReal, eqReal, realEval, Hartogs.rp, Option.elim]

def CountF (A : α) : Form α :=
  (exist ((omegaSet none) ⊓ (Delta.injF (some A) none)))

theorem rCount (A : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (CountF A) s ↔ atMostCountable E (s A) := by
  let _ := interpret E
  simp only [CountF, atMostCountable, Core.omegaSet, Core.inductiveSet, Core.bex, Core.ball,
    Core.empty, Core.successor, Core.subset, leastInductive, Omega.inductiveSet, voidSet, nextSet,
    Omega.incl, Delta.ri, univClause, existClause, Formula.realize_inf, Formula.realize_imp,
    Formula.realize_iff, Formula.realize_not, Formula.realize_sup, memReal, eqReal, Option.elim]
  rfl

def ChainF (P R : α) : Form α :=
  (univ (((Core.subset v0 (some P)) ⊓ (univ (univ ((Core.mem v1 v2).imp ((Core.mem v0 v2).imp
    (((Core.eq v1 v0).not).imp ((exist ((Core.mem v0 (↑₄ P)) ⊓ ((Core.eval (↑₄ R) v0 v2) ⊓
    (Core.eval (↑₄ R) v0 v1)))).not))))))).imp (CountF v0)))

theorem rChain (P R : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (ChainF P R) s ↔ ccc E (s P) (s R) := by
  let _ := interpret E
  simp only [ChainF, ccc, antichain, Core.subset, Core.ball, Omega.incl, incompatible, compatible,
    stronger, rCount, univClause, existClause, Formula.realize_inf, Formula.realize_imp,
    Formula.realize_not, memReal, eqReal, realEval, Option.elim, ne_eq]

def DenseF (P R D : α) : Form α :=
  ((Core.subset D P) ⊓ (univ ((Core.mem v0 (some P)).imp (exist ((Core.mem v0 (↑₂ D)) ⊓ (Core.eval
    (↑₂ R) v0 v1))))))

theorem rDense (P R D : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (DenseF P R D) s ↔ dense E (s P) (s R) (s D) := by
  let _ := interpret E
  simp only [DenseF, dense, Core.subset, Core.ball, Omega.incl, stronger, univClause, existClause,
    Formula.realize_inf, Formula.realize_imp, memReal, realEval, Option.elim]

def TestsF (θ o X B P R : α) : Form α :=
  ((univ ((Core.mem v0 (some X)).imp (exist ((DenseF (↑₂ P) (↑₂ R) v0) ⊓ (univ ((Core.mem v0 v1).imp
    (exist (Core.eval v1 v3 v0)))))))) ⊓ ((univ (univ ((Core.mem v1 (↑₂ θ)).imp ((Core.mem v0 (↑₂
    θ)).imp (((Core.eq v1 v0).not).imp (exist ((DenseF (↑₃ P) (↑₃ R) v0) ⊓ (univ ((Core.mem v0
    v1).imp (diffF (↑₄ o) v3 v2 v0)))))))))) ⊓ (univ (univ ((Core.mem v1 (↑₂ θ)).imp ((Core.mem v0
    (↑₂ B)).imp (exist ((DenseF (↑₃ P) (↑₃ R) v0) ⊓ (univ ((Core.mem v0 v1).imp (avoidF (↑₄ o) v3 v2
    v0)))))))))))

theorem rTests (θ o X B P R : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (TestsF θ o X B P R) s ↔ tests E (s θ) (s o) (s X) (s B) (s P) (s R) := by
  let _ := interpret E
  simp only [TestsF, tests, rDense, rdf, rav, univClause, existClause, Formula.realize_inf,
    Formula.realize_imp, Formula.realize_not, memReal, eqReal, realEval, Option.elim, ne_eq]

def internal (E : M → M → Prop) := Core.Cohen.ground E ∧
  ∀ θ o z b X B P R, data E θ o z b X B P R → tests E θ o X B P R

def InternalF : Form Empty :=
  (((univ (exist (exist (exist (exist (exist (exist (exist (DataF v7 v6 v5 v4 v3 v2 v1 v0))))))))) ⊓
    (univ (univ (univ (univ (univ (univ (univ (univ ((DataF v7 v6 v5 v4 v3 v2 v1 v0).imp ((ForceF v1
    v0 v5) ⊓ ((ChainF v1 v0) ⊓ ((Delta.injF v7 v6).imp (CountF v1)))))))))))))) ⊓ (univ (univ (univ
    (univ (univ (univ (univ (univ ((DataF v7 v6 v5 v4 v3 v2 v1 v0).imp (TestsF v7 v6 v3 v2 v1
    v0)))))))))))

theorem rInternal  (s : Empty → M) :
    @Formula.Realize L M (interpret E) Empty (InternalF) s ↔ internal E := by
  let _ := interpret E
  simp only [InternalF, internal, Core.Cohen.ground, rData, rForce, rChain, rCount, Delta.ri, rTests,
    univClause, existClause, Formula.realize_inf, Formula.realize_imp, Option.elim]

def col (E : M → M → Prop) (G θ o b X B : M) :=
  ∃ g f, (∀ t, E t g ↔ ∃ p, E p G ∧ E t p) ∧ finiteSeq E b X g ∧ graphOn E f θ ∧
    (∀ i j a, graphValue E f i a → graphValue E f j a → i = j) ∧
    ∀ i a, graphValue E f i a → finiteSeq E b o a ∧ ¬ E a B ∧
      ∀ n y, graphValue E a n y ↔ bit E g i n y

def ColumnsF (G θ o b X B : α) : Form α :=
  (exist (exist ((univ ((Core.mem v0 v2).iff (exist ((Core.mem v0 (↑₄ G)) ⊓ (Core.mem v1 v0))))) ⊓
    ((seqF (↑₂ b) (↑₂ X) v1) ⊓ ((functionGraph v0 (↑₂ θ)) ⊓ ((univ (univ (univ ((Core.eval v3 v2
    v0).imp ((Core.eval v3 v1 v0).imp (Core.eq v2 v1)))))) ⊓ (univ (univ ((Core.eval v2 v1 v0).imp
    ((seqF (↑₄ b) (↑₄ o) v0) ⊓ (((Core.mem v0 (↑₄ B)).not) ⊓ (univ (univ ((Core.eval v2 v1 v0).iff
    (bitF v5 v3 v1 v0)))))))))))))))

theorem rColumns (G θ o b X B : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (ColumnsF G θ o b X B) s ↔ col E (s G) (s θ) (s o) (s b) (s X) (s B) := by
  let _ := interpret E
  simp only [ColumnsF, col, rs, rb, univClause, existClause, Formula.realize_inf, Formula.realize_imp,
    Formula.realize_iff, Formula.realize_not, memReal, eqReal, realEval, realGraph, Option.elim]

open private graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

def row (E : M → M → Prop) (o g i a : M) :=
  graphOn E a o ∧ ∀ n y, graphValue E a n y ↔ E n o ∧ bit E g i n y

def rowF (o g i a : α) := functionGraph a o ⊓ univ (univ
  ((Core.eval (↑₂ a) v1 v0).iff (Core.mem v1 (↑₂ o) ⊓ bitF (↑₂ g) (↑₂ i) v1 v0)))

theorem rrow (o g i a : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (rowF o g i a) s ↔ row E (s o) (s g) (s i) (s a) := by
  let _ := interpret E
  simp only [rowF, row, univClause, Formula.realize_inf, Formula.realize_iff, realGraph,
    realEval,rb,memReal,Option.elim]

def family (E : M → M → Prop) :=
  ∀ θ o g, (∀ i n, E i θ → E n o → ∃! y, bit E g i n y) →
    ∃ f, graphOn E f θ ∧ ∀ i a, graphValue E f i a → row E o g i a

-- Two applications of Replacement, first to form each column and then to collect them.
theorem makeFamily (H : modelsZF E) : family E := by
  intro θ o g k
  have fn (i) (hi : E i θ) : ∃! a, row E o g i a := by
    let F : Form (Option (Option (Fin 2))) := bitF (↑₂ 0) (↑₂ 1) v1 v0
    have h (n y) : instanceRel E F ![g,i] n y ↔ bit E g i n y := rb _ _ _ _ _
    obtain ⟨a,ha,ua⟩ := exactGraph E H F ![g,i] o (by simp only [h]; exact fun n => k i n hi)
    simp only [h] at ha ua
    exact ⟨a,ha,ua⟩
  let F : Form (Option (Option (Fin 2))) := rowF (↑₂ 0) (↑₂ 1) v1 v0
  have h (i a) : instanceRel E F ![o,g] i a ↔ row E o g i a := rrow _ _ _ _ _
  obtain ⟨f,⟨hf,e⟩,_⟩ := exactGraph E H F ![o,g] θ (by simp only [h]; exact fn)
  exact ⟨f,hf,fun i a v => (h i a).mp ((e i a).mp v).2⟩

def FamilyF : Form Empty :=
  (univ (univ (univ ((univ (univ ((Core.mem v1 v4).imp ((Core.mem v0 v3).imp (exist ((bitF v3 v2 v1
    v0) ⊓ (univ ((bitF v4 v3 v2 v0).imp (Core.eq v0 v1))))))))).imp (exist ((functionGraph v0 v3) ⊓
    (univ (univ ((Core.eval v2 v1 v0).imp (rowF v4 v3 v1 v0))))))))))

theorem rFamily  (s : Empty → M) :
    @Formula.Realize L M (interpret E) Empty (FamilyF) s ↔ family E := by
  let _ := interpret E
  simp only [FamilyF, family, ExistsUnique, rrow, rb, univClause, existClause, Formula.realize_inf,
    Formula.realize_imp, memReal, eqReal, realEval, realGraph, Option.elim]

open Core.Names ExternalGround FormulaTruth BasicProof Preservation
open private ambient from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
open private graphDown pairUp pairDown from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private graphIff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "Vof" W:max => inner Vmem W

theorem supportedInternal : Supported.{u} fun W _ => satisfies (Vof W) choiceAx default →
    internal (Vof W) := by
  apply weaken (sentence (choiceAx.imp InternalF) ?_)
  · intro W _ _ h ac
    let _ := interpret (Vof W)
    exact (rInternal default).mp ((Formula.realize_imp.mp h) ac)
  intro A _ E H
  let _ := interpret E
  apply Formula.realize_imp.mpr
  intro ac
  exact (rInternal default).mpr ⟨ground E H ac,fun _ _ _ _ _ _ _ _ => denseTests H ac⟩

theorem supportedFamily : Supported.{u} fun W _ => Closed W ∧ family (Vof W) := by
  apply FormulaTruth.join closedSupport
  exact weaken (sentence FamilyF (fun _ H => (rFamily default).mpr (makeFamily H)))
    (fun _ _ _ h => (rFamily default).mp h)

section Sets
variable {U W G : ZFSet.{u}}

theorem seqAbs (tr : Core.transSet Vmem U) (b d p : ↥U) :
    finiteSeq (Vof U) b d p ↔ finiteSeq Vmem b.val d.val p.val := by
  refine and_congr (groundFunction U tr p d) ⟨?_,?_⟩
  · intro h x y k
    obtain ⟨hx,hy,l⟩ := graphDown tr (x := p) k
    exact h ⟨x,hx⟩ ⟨y,hy⟩ l
  · exact fun h x y k => h _ _ ((graphIff tr p x y).mp k)

theorem bitAbs (tr : Core.transSet Vmem U) (g i n y : ↥U) :
    bit (Vof U) g i n y ↔ bit Vmem g.val i.val n.val y.val := by
  constructor
  · rintro ⟨t,k,v⟩
    exact ⟨t.val,pairUp tr k,(graphIff tr g t y).mp v⟩
  · rintro ⟨t,k,v⟩
    obtain ⟨ht,_,l⟩ := graphDown tr (x := g) v
    obtain ⟨_,_,e⟩ := pairDown tr (z := (⟨t,ht⟩ : ↥U)) k
    exact ⟨⟨t,ht⟩,e,l⟩

theorem unionAbs (tr : Core.transSet Vmem U) (G g : ↥U)
    (h : ∀ t, (Vof U) t g ↔ ∃ p, (Vof U) p G ∧ (Vof U) t p) :
    ∀ t, t ∈ g.val ↔ ∃ p ∈ G.val, t ∈ p := by
  intro t
  constructor
  · intro ht
    obtain ⟨p,hp,k⟩ := (h ⟨t,tr _ g.property _ ht⟩).mp ht
    exact ⟨p.val,hp,k⟩
  · rintro ⟨p,hp,k⟩
    have pu := tr _ G.property _ hp
    exact (h ⟨t,tr _ pu _ k⟩).mpr ⟨⟨p,pu⟩,hp,k⟩

theorem downCol (tr : Core.transSet Vmem U) (G θ o b X B g f : ↥U)
    (un : ∀ t, (Vof U) t g ↔ ∃ p, (Vof U) p G ∧ (Vof U) t p)
    (hg : finiteSeq Vmem b.val X.val g.val) (hf : graphOn Vmem f.val θ.val)
    (j : ∀ i j a, graphValue Vmem f.val i a → graphValue Vmem f.val j a → i = j)
    (l : ∀ i a, graphValue Vmem f.val i a → finiteSeq Vmem b.val o.val a ∧
      a ∉ B.val ∧ ∀ n y, graphValue Vmem a n y ↔ bit Vmem g.val i n y) :
    col (Vof U) G θ o b X B := by
  refine ⟨g,f,un,(seqAbs tr b X g).mpr hg,(groundFunction U tr f θ).mpr hf,
    fun i k a v w => Subtype.ext (j _ _ _ ((graphIff tr f i a).mp v)
      ((graphIff tr f k a).mp w)),?_⟩
  intro i a v
  obtain ⟨h,e,d⟩ := l _ _ ((graphIff tr f i a).mp v)
  exact ⟨(seqAbs tr b o a).mpr h,e,fun n y =>
    (graphIff tr a n y).trans ((d n.val y.val).trans (bitAbs tr g i n y).symm)⟩

variable {θ' o' z' b' X' B' P' R' : ↥U}

theorem strongerSub (tr : Core.transSet Vmem U) (r : order (Vof U) P' R')
    {x y : ZFSet.{u}} (h : stronger Vmem R'.val x y) : setIncl Vmem y x := by
  obtain ⟨hx,hy,t,ht,k⟩ := graphDown tr (x := R') h
  obtain ⟨q,_,p,_,s,l⟩ := (r t).mp ht
  have e := coords ambient (pairUp tr k) (pairUp tr l)
  change x = q.val ∧ y = p.val at e
  rw [e.1,e.2]
  exact fun a ha => s ⟨a,tr _ p.property _ ha⟩ ha

theorem unionFacts (tr : Core.transSet Vmem U)
    (d : data (Vof U) θ' o' z' b' X' B' P' R')
    (test : tests (Vof U) θ' o' X' B' P' R')
    (gen : isGeneric Vmem U P'.val R'.val G)
    {g : ZFSet.{u}} (un : ∀ t, t ∈ g ↔ ∃ p ∈ G, t ∈ p) :
    finiteSeq Vmem b'.val X'.val g ∧
    (∀ i j, i ∈ θ'.val → j ∈ θ'.val → i ≠ j → diff Vmem o'.val i j g) ∧
    ∀ i a, i ∈ θ'.val → a ∈ B'.val → avoid Vmem o'.val i a g := by
  obtain ⟨_,_,_,_,_,c,r⟩ := d
  have part (p) (hp : p ∈ G) :
      ∃ d, setIncl Vmem d X'.val ∧ finiteSeq Vmem b'.val d p := by
    have pp := gen.1.1 p hp
    let a : ↥U := ⟨p,tr _ P'.property _ pp⟩
    obtain ⟨d,_,s,v⟩ := (c a).mp pp
    exact ⟨d.val,fun x hx => s ⟨x,tr _ d.property _ hx⟩ hx,(seqAbs tr b' d a).mp v⟩
  have meet (D : ↥U) (hd : dense (Vof U) P' R' D) :
      ∃ p : ↥U, p.val ∈ G ∧ (Vof U) p D := by
    obtain ⟨p,hp,k⟩ := gen.2 D.val D.property ((groundDense U tr P' R' D).mp hd)
    exact ⟨⟨p,tr _ D.property _ k⟩,hp,k⟩
  have up (p : ↥U) (pg : p.val ∈ G) (t y : ↥U) (v : graphValue (Vof U) p t y) :
      graphValue Vmem g t.val y.val := by
    obtain ⟨w,hw,k⟩ := (graphIff tr p t y).mp v
    exact ⟨w,(un w).mpr ⟨p.val,pg,hw⟩,k⟩
  have bu (p : ↥U) (pg : p.val ∈ G) (i n y : ↥U) (v : bit (Vof U) p i n y) :
      bit Vmem g i.val n.val y.val := by
    obtain ⟨t,k,h⟩ := v
    exact ⟨t.val,pairUp tr k,up p pg t y h⟩
  have fromG (x y) (v : graphValue Vmem g x y) : ∃ p ∈ G, graphValue Vmem p x y := by
    obtain ⟨t,ht,k⟩ := v
    obtain ⟨p,hp,h⟩ := (un t).mp ht
    exact ⟨p,hp,t,h,k⟩
  have dom (x) : x ∈ X'.val ↔ ∃ y, graphValue Vmem g x y := by
    constructor
    · intro hx
      let t : ↥U := ⟨x,tr _ X'.property _ hx⟩
      obtain ⟨D,hd,l⟩ := test.1 t hx
      obtain ⟨p,pg,pd⟩ := meet D hd
      obtain ⟨y,v⟩ := l p pd
      exact ⟨y.val,up p pg t y v⟩
    · rintro ⟨y,v⟩
      obtain ⟨p,hp,k⟩ := fromG x y v
      obtain ⟨d,s,w⟩ := part p hp
      exact s x ((w.1.1.1 x).mpr ⟨y,k⟩)
  refine ⟨⟨⟨⟨dom,?_⟩,?_⟩,?_⟩,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy⟩ := (dom x).mp hx
    refine ⟨y,hy,?_⟩
    intro z hz
    obtain ⟨p,hp,t,ht,k⟩ := fromG x z hz
    obtain ⟨q,hq,u,hu,l⟩ := fromG x y hy
    obtain ⟨s,hs,sp,sq⟩ := gen.1.2.2.2 p hp q hq
    obtain ⟨d,_,gs,_⟩ := part s hs
    have v : graphValue Vmem s x z := ⟨t,strongerSub tr r sp t ht,k⟩
    exact (gs.1.2 x ((gs.1.1 x).mpr ⟨z,v⟩)).unique v ⟨u,strongerSub tr r sq u hu,l⟩
  · intro t ht
    obtain ⟨p,hp,k⟩ := (un t).mp ht
    obtain ⟨d,s,gp,_⟩ := part p hp
    obtain ⟨x,hx,l⟩ := gp.2 t k
    exact ⟨x,s x hx,l⟩
  · intro x y v
    obtain ⟨p,hp,k⟩ := fromG x y v
    obtain ⟨_,_,_,w⟩ := part p hp
    exact w x y k
  · intro i j hi hj ne
    let a : ↥U := ⟨i,tr _ θ'.property _ hi⟩
    let b : ↥U := ⟨j,tr _ θ'.property _ hj⟩
    obtain ⟨D,hd,l⟩ := test.2.1 a b hi hj (fun e => ne (congrArg Subtype.val e))
    obtain ⟨p,pg,pd⟩ := meet D hd
    obtain ⟨n,hn,y,z,v,w,e⟩ := l p pd
    exact ⟨n.val,hn,y.val,z.val,bu p pg a n y v,bu p pg b n z w,fun eq => e (Subtype.ext eq)⟩
  · intro i j hi hj
    let a : ↥U := ⟨i,tr _ θ'.property _ hi⟩
    let b : ↥U := ⟨j,tr _ B'.property _ hj⟩
    obtain ⟨D,hd,l⟩ := test.2.2 a b hi hj
    obtain ⟨p,pg,pd⟩ := meet D hd
    obtain ⟨n,hn,y,z,v,w,e⟩ := l p pd
    exact ⟨n.val,hn,y.val,z.val,bu p pg a n y v,(graphIff tr b n z).mp w,
      fun eq => e (Subtype.ext eq)⟩

def actual (U W G θ o b X : ZFSet.{u}) :=
  ∃ g f, g ∈ W ∧ f ∈ W ∧ (∀ t, t ∈ g ↔ ∃ p ∈ G, t ∈ p) ∧
    finiteSeq Vmem b X g ∧ graphOn Vmem f θ ∧
    (∀ i j a, graphValue Vmem f i a → graphValue Vmem f j a → i = j) ∧
    ∀ i a, graphValue Vmem f i a → finiteSeq Vmem b o a ∧ a ∉ U ∧
      ∀ n y, graphValue Vmem a n y ↔ bit Vmem g i n y

-- Build the family in W, then use transitivity to read its values in the ambient universe.
theorem inModel [Nonempty ↥U] [Nonempty ↥W] (tr : Core.transSet Vmem U)
    (pa : satisfies (Vof U) pairingAx default)
    (d : data (Vof U) θ' o' z' b' X' B' P' R')
    (test : tests (Vof U) θ' o' X' B' P' R')
    (gen : isGeneric Vmem U P'.val R'.val G)
    (tw : Core.transSet Vmem W) (inc : U ⊆ W) (gw : G ∈ W)
    (cl : Closed W) (fam : family (Vof W)) :
    actual U W G θ'.val o'.val b'.val X'.val ∧
    col (Vof W) ⟨G,gw⟩ ⟨θ'.val,inc θ'.property⟩ ⟨o'.val,inc o'.property⟩
      ⟨b'.val,inc b'.property⟩ ⟨X'.val,inc X'.property⟩ ⟨B'.val,inc B'.property⟩ := by
  let θ : ↥W := ⟨θ'.val,inc θ'.property⟩
  let o : ↥W := ⟨o'.val,inc o'.property⟩
  obtain ⟨g,un⟩ := cl.union ⟨G,gw⟩
  have hu := unionAbs tw _ g un
  obtain ⟨hg,sep,old⟩ := unionFacts tr d test gen hu
  have prod := (groundProduct U tr pa θ' o' X').mp d.2.2.2.1
  have hx := (products θ'.val o'.val X'.val).mpr prod
  have bd (i n y) (v : bit Vmem g.val i n y) : n ∈ o'.val ∧ y ∈ b'.val := by
    obtain ⟨t,k,h⟩ := v
    obtain ⟨j,_,m,hm,l⟩ := (hx t).mp ((hg.1.1.1 t).mpr ⟨y,h⟩)
    obtain ⟨rfl,rfl⟩ := coords ambient k l
    exact ⟨hm,hg.2 t y h⟩
  have tot (i n : ↥W) (hi : (Vof W) i θ) (hn : (Vof W) n o) :
      ∃! y, bit (Vof W) g i n y := by
    obtain ⟨t,k,_⟩ := pairExists Vmem ambient i.val n.val
    obtain ⟨y,v,uy⟩ := hg.1.1.2 t ((hx t).mpr ⟨i.val,hi,n.val,hn,k⟩)
    obtain ⟨_,yw,_⟩ := graphDown tw (x := g) v
    refine ⟨⟨y,yw⟩,(bitAbs tw g i n _).mpr ⟨t,k,v⟩,?_⟩
    intro z hz
    obtain ⟨s,l,h⟩ := (bitAbs tw g i n z).mp hz
    exact Subtype.ext (uy z.val (peq ambient l k ▸ h))
  obtain ⟨f,hf,rows⟩ := fam θ o g tot
  have gf := (groundFunction W tw f θ).mp hf
  have all (i a) (v : graphValue Vmem f.val i a) :
      finiteSeq Vmem b'.val o'.val a ∧ ∀ n y, graphValue Vmem a n y ↔ bit Vmem g.val i n y := by
    obtain ⟨iw,aw,h⟩ := graphDown tw (x := f) v
    let a' : ↥W := ⟨a,aw⟩
    let i' : ↥W := ⟨i,iw⟩
    obtain ⟨ga,e⟩ := rows i' a' h
    have ev (n y) : graphValue Vmem a n y ↔ bit Vmem g.val i n y := by
      constructor
      · intro k
        obtain ⟨nw,yw,l⟩ := graphDown tw (x := a') k
        exact (bitAbs tw g i' ⟨n,nw⟩ ⟨y,yw⟩).mp ((e _ _).mp l).2
      · intro k
        obtain ⟨hn,hy⟩ := bd _ _ _ k
        let m : ↥W := ⟨n,inc (tr _ o'.property _ hn)⟩
        let z : ↥W := ⟨y,inc (tr _ b'.property _ hy)⟩
        exact (graphIff tw a' m z).mp ((e m z).mpr ⟨hn,(bitAbs tw g i' m z).mpr k⟩)
    exact ⟨⟨(groundFunction W tw a' o).mp ga,
      fun n y k => (bd _ _ _ ((ev n y).mp k)).2⟩,ev⟩
  have inj (i j a) (v : graphValue Vmem f.val i a) (w : graphValue Vmem f.val j a) : i = j := by
    by_contra ne
    obtain ⟨n,hn,y,z,l,k,e⟩ := sep i j ((gf.1.1 i).mpr ⟨a,v⟩) ((gf.1.1 j).mpr ⟨a,w⟩) ne
    exact e (((all i a v).1.1.1.2 n hn).unique (((all i a v).2 n y).mpr l)
      (((all j a w).2 n z).mpr k))
  have freshB (i a) (v : graphValue Vmem f.val i a) (ha : a ∈ B'.val) : False := by
    obtain ⟨n,hn,y,z,l,k,e⟩ := old i a ((gf.1.1 i).mpr ⟨a,v⟩) ha
    exact e (((all i a v).1.1.1.2 n hn).unique (((all i a v).2 n y).mpr l) k)
  refine ⟨⟨g.val,f.val,g.property,f.property,hu,hg,gf,inj,?_⟩,
    downCol tw _ _ _ _ _ _ g f un hg gf inj
      (fun i a v => ⟨(all i a v).1,freshB i a v,(all i a v).2⟩)⟩
  intro i a v
  refine ⟨(all i a v).1,?_,(all i a v).2⟩
  intro ha
  let a' : ↥U := ⟨a,ha⟩
  have h := (seqAbs tr b' o' a').mpr (all i a v).1
  apply freshB i a v
  apply (d.2.2.2.2.1 a').mpr
  refine ⟨h.1,?_⟩
  intro t ht
  obtain ⟨n,hn,y,k⟩ := h.1.2 t ht
  exact ⟨n,hn,y,h.2 n y ⟨t,ht,k⟩,k⟩
end Sets

open Specs.JointFoundations.FND02
open Core.ForcingSyntax

def statement : Form (Fin 6) := ColumnsF 0 1 2 3 4 5

theorem statementReal (E : M → M → Prop) (v : Fin 6 → M) :
    satisfies E statement v ↔ columns E v := rColumns _ _ _ _ _ _ _

section Codes
variable {D N : Names.Codes}

-- The forcing theorem and the names theorem may supply different codes.
theorem sameCheck (a : laws (M := ZFSet.{u}) Vmem D) (b : laws (M := ZFSet.{u}) Vmem N)
    (z x : ZFSet.{u}) : ∀ y, check Vmem D z x y → check Vmem N z x y := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    intro y h
    obtain ⟨w,k,_⟩ := (b.2.2.1 z).1 x
    suffices y = w by rwa [this]
    apply ZFSet.ext
    intro t
    change Vmem t y ↔ Vmem t w
    rw [(a.2.2.1 z).2 x y h t,(b.2.2.1 z).2 x w k t]
    refine exists_congr fun i => and_congr_right fun hi => exists_congr fun j =>
      and_congr_left fun _ => ⟨ih i hi j,?_⟩
    intro l
    obtain ⟨v,hv,_⟩ := (a.2.2.1 z).1 i
    exact ((b.2.2.1 z).1 i).unique (ih i hi v hv) l ▸ hv

theorem sameGeneric (a : laws (M := ZFSet.{u}) Vmem D) (b : laws (M := ZFSet.{u}) Vmem N)
    (z P y : ZFSet.{u}) (h : generic Vmem D z P y) : generic Vmem N z P y := by
  obtain ⟨w,k,_⟩ := (b.2.2.2.1 z).1 P
  suffices y = w by rwa [this]
  apply ZFSet.ext
  intro t
  change Vmem t y ↔ Vmem t w
  rw [(a.2.2.2.1 z).2 P y h t,(b.2.2.2.1 z).2 P w k t]
  exact exists_congr fun i => and_congr_right' (exists_congr fun j =>
    and_congr_left' ⟨sameCheck a b z i j,sameCheck b a z i j⟩)

def args (E : M → M → Prop) (D : Names.Codes) (z P : M)
    (x : Fin 5 → M) (v : Fin 6 → M) :=
  generic E D z P (v 0) ∧ ∀ i : Fin 5, check E D z (x i) (v i.succ)

theorem argsEx (a : laws E D) (z P : M) (x : Fin 5 → M) : ∃ v, args E D z P x v := by
  obtain ⟨y,hy,_⟩ := (a.2.2.2.1 z).1 P
  choose w hw using fun i => ((a.2.2.1 z).1 (x i)).exists
  exact ⟨Fin.cons y w,hy,by intro i; rw [Fin.cons_succ]; exact hw i⟩

variable {U W G : ZFSet.{u}} [Nonempty ↥U] {C : Atomic.Codes}
  {ψ : Form (Params (Fin 6))}

structure Ready (C : Atomic.Codes) (N D : Names.Codes) (ψ : Form (Params (Fin 6)))
    (U : ZFSet.{u}) [Nonempty ↥U] : Prop where
  tr : Core.transSet Vmem U
  pa : satisfies (Vof U) pairingAx default
  facts : internal (Vof U)
  ex : extensionFacts N U
  atomic : ∀ P R, Atomic.clauses (Vof U) C P R
  force : forcingConclusion C N statement ψ U
  codes : laws (Vof U) D
  abs : absolute Vmem D U
  build : overExt N (fun W _ => Closed W ∧ family (Vof W)) U

variable {θ' o' z' b' X' B' P' R' : ↥U} {v : Fin 6 → ↥U}

theorem Ready.pos (h : Ready C N D ψ U) (d : data (Vof U) θ' o' z' b' X' B' P' R') :
    isForcing Vmem P'.val R'.val z'.val :=
  (groundPoset U h.tr P' R' z').mp (h.facts.1.2 _ _ _ _ _ _ _ _ d).1

theorem Ready.actualCol (h : Ready C N D ψ U) (d : data (Vof U) θ' o' z' b' X' B' P' R')
    (gen : isGeneric Vmem U P'.val R'.val G) :
    ∃ W : ZFSet.{u}, Ext N U P'.val G W ∧ actual U W G θ'.val o'.val b'.val X'.val ∧
      ∃ w : Fin 6 → ↥W, (∀ i, (w i).val = ![G,θ'.val,o'.val,b'.val,X'.val,B'.val] i) ∧
        Core.truth (Vof W) statement w := by
  have pos := h.pos d
  obtain ⟨W,e,tw,inc,gw,_⟩ := h.ex _ _ _ G P'.property R'.property pos gen.1
  let : Nonempty ↥W := ⟨⟨G,gw⟩⟩
  obtain ⟨cl,fam⟩ := h.build P' R' z'.val G pos gen W e
  obtain ⟨a,c⟩ := inModel h.tr h.pa d (h.facts.2 _ _ _ _ _ _ _ _ d) gen tw inc gw cl fam
  let w : Fin 6 → ↥W := ![⟨G,gw⟩,⟨θ'.val,inc θ'.property⟩,⟨o'.val,inc o'.property⟩,
    ⟨b'.val,inc b'.property⟩,⟨X'.val,inc X'.property⟩,⟨B'.val,inc B'.property⟩]
  exact ⟨W,e,a,w,by intro i; fin_cases i <;> rfl,(statementReal _ w).mpr c⟩

theorem Ready.ambientArgs (h : Ready C N D ψ U)
    (a : args (Vof U) D z' P' ![θ',o',b',X',B'] v) :
    generic Vmem D z'.val P'.val (v 0).val ∧
    ∀ i : Fin 5, check Vmem D z'.val (![θ',o',b',X',B'] i).val (v i.succ).val :=
  ⟨(h.abs.2.2.1 _ _ _).mp a.1,fun i => (h.abs.2.1 _ _ _).mp (a.2 i)⟩

theorem Ready.named (h : Ready C N D ψ U) (d : data (Vof U) θ' o' z' b' X' B' P' R')
    (a : args (Vof U) D z' P' ![θ',o',b',X',B'] v)
    (ld : laws (M := ZFSet.{u}) Vmem D) (ln : laws (M := ZFSet.{u}) Vmem N)
    (ev : evaluations (M := ZFSet.{u}) Vmem D) : ∀ i, name Vmem N P'.val (v i).val := by
  have top := (h.pos d).2.1
  obtain ⟨g,k⟩ := h.ambientArgs a
  intro i
  apply (ln.1 _ _).mpr
  apply (ld.1 _ _).mp
  cases i using Fin.cases with
  | zero => exact ev.2.1 _ _ top _ g
  | succ i => exact ev.1 _ _ top _ _ (k i)

theorem Ready.counted (h : Ready C N D ψ U) (ct : Countable ↥U)
    (d : data (Vof U) θ' o' z' b' X' B' P' R')
    (a : args (Vof U) D z' P' ![θ',o',b',X',B'] v)
    (ld : laws (M := ZFSet.{u}) Vmem D) (ln : laws (M := ZFSet.{u}) Vmem N)
    (ev : evaluations (M := ZFSet.{u}) Vmem D)
    (p : ↥U) (hp : (Vof U) p P') : satisfies (Vof U) ψ (inputs P' R' p v) := by
  have pos := h.pos d
  have f := h.force P' R' z'.val pos v (h.named d a ld ln ev)
  apply (f.1 p).mpr
  apply (f.2.2.2 ct p hp).mpr
  intro G gen _
  obtain ⟨W,e,_,w,hw,k⟩ := h.actualCol d gen
  refine ⟨W,e,w,?_,k⟩
  have evG := ev.2.2.1 _ _ _ G pos gen.1
  obtain ⟨g,c⟩ := h.ambientArgs a
  intro i
  rw [hw]
  apply changeVal ld ln
  cases i using Fin.cases with
  | zero => exact evG.2 _ g
  | succ i =>
    have eq : ![G,θ'.val,o'.val,b'.val,X'.val,B'.val] i.succ =
        (![θ',o',b',X',B'] i).val := by fin_cases i <;> rfl
    rw [eq]
    exact evG.1 _ _ (c i)

theorem pullArgs {A : Type w} [Nonempty A] {F : A → A → Prop} (j : A → M)
    (el : ∀ {β : Type} (φ : Form β) (s : β → A), Core.truth F φ s ↔ Core.truth E φ (j ∘ s))
    (z P : A) (x : Fin 5 → A) (v : Fin 6 → A)
    (h : args E D (j z) (j P) (j ∘ x) (j ∘ v)) : args F D z P x v := by
  have pull (q : Core.ClassRec.Rel 1) (a b : A)
      (k : instanceRel E q (fun _ => j z) (j a) (j b)) : instanceRel F q (fun _ => z) a b := by
    let s : Option (Option (Fin 1)) → A := fun i => i.elim b (fun l => l.elim a (fun _ => z))
    have eq : j ∘ s = fun i : Option (Option (Fin 1)) =>
        i.elim (j b) (fun l => l.elim (j a) (fun _ => j z)) := by
      funext i
      rcases i with _|(_|_) <;> rfl
    apply (el q s).mpr
    rw [eq]
    exact k
  exact ⟨pull D.genericF _ _ h.1,fun i => pull D.checkF _ _ (h.2 i)⟩

theorem descend [Nonempty ↥W] (h : Ready C N D ψ W) (ct : Countable ↥W)
    (ld : laws (M := ZFSet.{u}) Vmem D) (ln : laws (M := ZFSet.{u}) Vmem N)
    (ev : evaluations (M := ZFSet.{u}) Vmem D)
    (j : ↥W → ↥U)
    (el : ∀ {β : Type} (φ : Form β) (s : β → ↥W),
      Core.truth (Vof W) φ s ↔ Core.truth (Vof U) φ (j ∘ s))
    (θ o z b X B P R p : ↥W) (v : Fin 6 → ↥W)
    (d : data (Vof U) (j θ) (j o) (j z) (j b) (j X) (j B) (j P) (j R))
    (a : args (Vof U) D (j z) (j P) ![j θ,j o,j b,j X,j B] (j ∘ v))
    (hp : (Vof U) (j p) (j P)) :
    satisfies (Vof U) ψ (inputs (j P) (j R) (j p) (j ∘ v)) := by
  have dw : data (Vof W) θ o z b X B P R := by
    let t : Fin 8 → ↥W := ![θ,o,z,b,X,B,P,R]
    apply (rData (0 : Fin 8) 1 2 3 4 5 6 7 t).mp
    apply (el _ t).mpr
    exact (rData _ _ _ _ _ _ _ _ _).mpr d
  have aw : args (Vof W) D z P ![θ,o,b,X,B] v := by
    apply pullArgs j el
    have eq : j ∘ ![θ,o,b,X,B] = ![j θ,j o,j b,j X,j B] := by
      funext i
      fin_cases i <;> rfl
    rw [eq]
    exact a
  have pw : (Vof W) p P :=
    (el (Core.mem (0 : Fin 2) 1) ![p,P]).mpr hp
  have eq : inputs (j P) (j R) (j p) (j ∘ v) = j ∘ inputs P R p v := by
    funext i
    rcases i with _|(_|(_|_)) <;> rfl
  rw [eq]
  exact (el ψ _).mp (h.counted ct dw aw ld ln ev p pw)

-- Collapse with all parameters, including the candidate condition and its name assignment.
theorem allForce (h : Ready C N D ψ U)
    (ld : laws (M := ZFSet.{u}) Vmem D) (ln : laws (M := ZFSet.{u}) Vmem N)
    (ev : evaluations (M := ZFSet.{u}) Vmem D)
    (S : Finset L.Sentence) (hs : ∀ σ ∈ S, satisfies (Vof U) σ default)
    (enough : ∀ (W : ZFSet.{u}) [Nonempty ↥W], Core.transSet Vmem W →
      (∀ σ ∈ S, satisfies (Vof W) σ default) → Ready C N D ψ W)
    (d : data (Vof U) θ' o' z' b' X' B' P' R')
    (a : args (Vof U) D z' P' ![θ',o',b',X',B'] v)
    (p : ↥U) (hp : (Vof U) p P') :
    forces (Vof U) C P' R' Set.univ v (parse statement) Fin.elim0 p := by
  apply ((h.force P' R' z'.val (h.pos d) v (h.named d a ld ln ev)).1 p).mp
  let x : Fin 9 → ↥U := ![θ',o',z',b',X',B',P',R',p]
  obtain ⟨W,⟨nw,tw,ct,sw,_⟩,j,b,_,eq,el⟩ :=
    LocalTest.setTransfer U h.tr S hs (Sum.elim x v)
  let : Nonempty ↥W := nw
  let t := fun i : Fin 9 => b (.inl i)
  let w := fun i : Fin 6 => b (.inr i)
  have jt (i) : j (t i) = x i := congrFun eq (.inl i)
  have jw : j ∘ w = v := funext fun i => congrFun eq (.inr i)
  have l := descend (enough W tw sw) ct ld ln ev j el
    (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6) (t 7) (t 8) w
  simp only [jt,jw] at l
  exact l d a hp
end Codes

theorem extension : Specs.JointFoundations.FND02.Cohen.extension_type.{u} := by
  classical
  obtain ⟨C,N,ln,fc⟩ := forcingTheorem.{u}
  obtain ⟨ψ,T,tz,ft⟩ := fc statement
  have forceSup : Supported.{u} fun U _ => (∀ P R, Atomic.clauses (Vof U) C P R) ∧
      extensionFacts N U ∧ forcingConclusion C N statement ψ U := by
    refine ⟨T,tz,?_⟩
    intro U _ tr h
    obtain ⟨a,_,e,f⟩ := (ft U tr).2 h
    exact ⟨a,e,f⟩
  obtain ⟨D,s,code⟩ := names.{u+1}
  obtain ⟨ld,ev,ab⟩ := (code Vmem).2 ambient.{u}
  have namesSup := sentence.{u} s (fun E H =>
    (code E).1.mpr ⟨((code E).2 H).1,fun x y => (pairExists E H x y).exists⟩)
  have pairSup := sentence.{u} pairingAx (fun E H => H _ (by simp [Core.ZF]))
  obtain ⟨A,az,k⟩ := FormulaTruth.join supportedInternal (FormulaTruth.join pairSup
    (FormulaTruth.join namesSup (FormulaTruth.join forceSup (liftSupport ln supportedFamily))))
  let S := insert choiceAx A
  have sz : (S : L.Theory) ⊆ ZFC := by
    intro σ hs
    rcases Finset.mem_insert.mp hs with e|e
    · exact .inl e
    exact .inr (az e)
  have enough (U : ZFSet.{u}) [Nonempty ↥U] (tr : Core.transSet Vmem U)
      (hs : ∀ σ ∈ S, satisfies (Vof U) σ default) : Ready C N D ψ U := by
    obtain ⟨g,pa,ns,⟨a,e,f⟩,build⟩ := k U tr (fun σ ha => hs σ (Finset.mem_insert_of_mem ha))
    exact ⟨tr,pa,g (hs choiceAx (Finset.mem_insert_self _ _)),e,a,f,
      ((code _).1.mp ns).1,ab U tr ns,build⟩
  refine ⟨C,N,statement,ψ,S,ln,sz,statementReal,?_⟩
  intro U _ tr
  dsimp only
  intro hs
  have h := enough U tr hs
  refine ⟨h.facts.1,h.ex,h.atomic,h.force,?_⟩
  intro θ o z b X B P R d
  obtain ⟨v,a⟩ := argsEx h.codes z P ![θ,o,b,X,B]
  obtain ⟨g,c⟩ := h.ambientArgs a
  refine ⟨h.pos d,⟨v,h.named d a ld ln ev,sameGeneric ld ln _ _ _ g,
    fun i => sameCheck ld ln _ _ _ (c i),allForce h ld ln ev S hs enough d a⟩,?_⟩
  intro G gen
  obtain ⟨W,e,r,_⟩ := h.actualCol d gen
  exact ⟨W,e,r⟩

end JointFoundations.FND02.Cohen

