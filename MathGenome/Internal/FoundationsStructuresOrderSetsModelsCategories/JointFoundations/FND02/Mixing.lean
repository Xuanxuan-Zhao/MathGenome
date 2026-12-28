import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Mixing
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.LocalTest
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_01
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe u w
namespace JointFoundations.FND02.Mixing
open Core Core.Names Core.Forcing Core.Atomic Core.ForcingSyntax Core.Mixing
open NameProof PartialChoice SyntaxProof ExtensionProof HierarchyProof
open private two unionSet power memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private inductionOn unfoldName coords pairReal nameCode nameReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private maximal maximalGraph covers from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_01
open private app appReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
open private defines from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
open FormulaTruth
open private topGuard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_02
open private nameAt atomAt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
open private ambient buildExtension from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01

variable {M : Type w} [Nonempty M] {E : M → M → Prop} {C : Atomic.Codes}
  {P R p q r x y z : M}
local notation "LE" => stronger E R
local notation "EQ" => test E C.equal P R
local notation "IN" => test E C.member P R
local notation "NM" => isName E P

private structure Context (E : M → M → Prop) (C : Atomic.Codes) (P R : M) : Prop where
  H : modelsZF E
  Z : Core.satisfies E Core.zornAx default
  ord : isPreorder E P R
  V : valid E C P R

namespace Context
variable (d : Context E C P R)
include d
private theorem refl (hp : E p P) : LE p p := d.ord.2.2.1 p hp
private theorem tr (hr : E r P) (hq : E q P) (hp : E p P) :
    LE r q → LE q p → LE r p := d.ord.2.2.2 r q p hr hq hp
private theorem mono (hp : E p P) (hq : E q P) (l : LE q p) :
    EQ x y p → EQ x y q := (d.V.2.2 x y).2.1 p q hp hq l
private theorem sym (hp : E p P) (h : EQ x y p) : EQ y x p :=
  (d.V.1.2.2 y x p hp).mpr (And.symm ((d.V.1.2.2 x y p hp).mp h))

private theorem sub (hp : E p P) (h : EQ x y p) :
    subStep E P R (test E C.member P R) x y p :=
  (d.V.1.2.1 x y p).mp ((d.V.1.2.2 x y p hp).mp h).1

private theorem bothEq (hp : E p P)
    (a : subStep E P R (test E C.member P R) x y p)
    (b : subStep E P R (test E C.member P R) y x p) : EQ x y p :=
  (d.V.1.2.2 x y p hp).mpr ⟨(d.V.1.2.1 x y p).mpr a,(d.V.1.2.1 y x p).mpr b⟩

private theorem self (x : M) : ∀ p, E p P → EQ x x p := by
  refine inductionOn d.H (fun x => ∀ p, E p P → EQ x x p)
    (k := 2) (univ ((mem none (some (some 0))).imp
      (Formula.relabel ![some (some 0),some (some 1),some none,some none,none] C.equal)))
    ![P,R] ?_ ?_ x
  · intro t
    let _ := interpret E
    simp only [ClassRec.point,Core.satisfies,univClause,Formula.realize_imp,memReal,
      atomAt,Option.elim]
    rfl
  · intro x ih p hp
    suffices a : subStep E P R (test E C.member P R) x x p from d.bothEq hp a a
    intro t s h q hq _ l
    apply (d.V.1.1 t x q).mpr
    intro r hr lr
    have hs : E s P := by
      obtain ⟨i,hi,k⟩ := l
      obtain ⟨a,_,b,hb,j⟩ := d.ord.2.1 i hi
      obtain ⟨_,rfl⟩ := (pairEquality E d.H _ _ _ _ _ _ k j).mp rfl
      exact hb
    exact ⟨r,hr,d.refl hr,t,s,h,d.tr hr hq hs lr l,ih t (.inr ⟨s,h⟩) r hr⟩

/-- Induct internally on the middle name. Matching a pair through both inclusions reduces the middle name to a direct subname. -/
private theorem compose (y : M) : ∀ x z p, E p P → EQ x y p → EQ y z p → EQ x z p := by
  let a : Option (Option (Option (Option (Fin 2)))) := some (some (some (some 0)))
  let b : Option (Option (Option (Option (Fin 2)))) := some (some (some (some 1)))
  let i : Option (Option (Option (Option (Fin 2)))) := some (some none)
  let j : Option (Option (Option (Option (Fin 2)))) := some (some (some none))
  let k : Option (Option (Option (Option (Fin 2)))) := some none
  refine inductionOn d.H (fun y => ∀ x z p, E p P → EQ x y p → EQ y z p → EQ x z p)
    (k := 2) (univ (univ (univ ((mem none a).imp
      ((Formula.relabel ![a,b,i,j,none] C.equal).imp
        ((Formula.relabel ![a,b,j,k,none] C.equal).imp
          (Formula.relabel ![a,b,i,k,none] C.equal))))))) ![P,R] ?_ ?_ y
  · intro t
    let _ := interpret E
    simp only [ClassRec.point,Core.satisfies,univClause,Formula.realize_imp,memReal,
      atomAt,Option.elim,a,b,i,j,k]
    rfl
  · intro y ih
    have one (x z p : M) (hp : E p P) (a : EQ x y p) (b : EQ y z p) :
        subStep E P R (test E C.member P R) x z p := by
      intro t s h q hq qp qs
      apply (d.V.1.1 t z q).mpr
      intro r hr rq
      obtain ⟨i,hi,ir,u,l,g,il,e⟩ := (d.V.1.1 t y q).mp
        (d.sub hp a t s h q hq qp qs) r hr rq
      have ip := d.tr hi hr hp ir (d.tr hr hq hp rq qp)
      obtain ⟨j,hj,ji,v,m,k,jm,f⟩ := (d.V.1.1 u z i).mp
        (d.sub hp b u l g i hi ip il) i hi (d.refl hi)
      exact ⟨j,hj,d.tr hj hi hr ji ir,v,m,k,jm,ih u (.inr ⟨l,g⟩) t v j hj (d.mono hi hj ji e) f⟩
    intro x z p hp a b
    exact d.bothEq hp (one x z p hp a b) (one z x p hp (d.sym hp b) (d.sym hp a))

private theorem transport (hp : E p P) {a b : M} (l : EQ x a p) (k : EQ y b p)
    (h : IN x y p) : IN a b p := by
  apply (d.V.1.1 a b p).mpr
  intro q hq qp
  obtain ⟨r,hr,rq,t,s,g,rs,e⟩ := (d.V.1.1 x y p).mp h q hq qp
  have rp := d.tr hr hq hp rq qp
  obtain ⟨i,hi,ir,u,v,j,iv,f⟩ := (d.V.1.1 t b r).mp
    (d.sub hp k t s g r hr rp rs) r hr (d.refl hr)
  exact ⟨i,hi,d.tr hi hr hq ir rq,u,v,j,iv,d.compose t a u i hi
    (d.mono hr hi ir (d.compose x a t r hr (d.mono hp hr rp (d.sym hp l)) e)) f⟩


omit d in
private theorem snoc {n : ℕ} {b c : Fin n → M} (h : ∀ i, EQ (b i) (c i) p)
    (e : EQ x y p) : ∀ i, EQ (Fin.snoc (α := fun _ => M) b x i) (Fin.snoc (α := fun _ => M) c y i) p := by
  intro i
  cases i using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact e
  | cast i => simp only [Fin.snoc_castSucc]; exact h i

private theorem substTree {α : Type} {n : ℕ} (v : α → M) (t : Tree α n) :
    ∀ (b c : Fin n → M) p, E p P → (∀ i, EQ (b i) (c i) p) →
    forces E C P R Set.univ v t b p → forces E C P R Set.univ v t c p := by
  have atom {k : ℕ} (b c : Fin k → M) p (hp : E p P) (h : ∀ i, EQ (b i) (c i) p) :
      ∀ i, EQ (Sum.elim v b i) (Sum.elim v c i) p := by
    rintro (i|i)
    · exact d.self _ p hp
    · exact h i
  induction t with
  | bot => exact fun _ _ _ _ _ f => f
  | equal i j =>
    intro b c p hp h f
    have a := atom b c p hp h
    exact d.compose _ _ _ p hp (d.sym hp (a i)) (d.compose _ _ _ p hp f (a j))
  | member i j =>
    intro b c p hp h f
    exact d.transport hp (atom b c p hp h i) (atom b c p hp h j) f
  | neg t ih =>
    intro b c p hp h f q hq l g
    exact f q hq l (ih c b q hq (fun i => d.sym hq (d.mono hp hq l (h i))) g)
  | conj t u ih j =>
    intro b c p hp h f
    exact ⟨ih b c p hp h f.1,j b c p hp h f.2⟩
  | ex t ih =>
    intro b c p hp h f q hq l
    obtain ⟨r,hr,rq,x,hx,hx',g⟩ := f q hq l
    exact ⟨r,hr,rq,x,hx,hx',ih _ _ r hr
      (snoc (fun i => d.mono hp hr (d.tr hr hq hp rq l) (h i)) (d.self x r hr)) g⟩

private theorem childName {s t : M} (h : NM x) (g : graphValue E x t s) :
    NM t ∧ E s P := by
  obtain ⟨i,hi,k⟩ := g
  obtain ⟨a,ha,b,hb,l⟩ := (unfoldName d.H P x).mp h i hi
  obtain ⟨rfl,rfl⟩ := (pairEquality E d.H _ _ _ _ _ _ k l).mp rfl
  exact ⟨ha,hb⟩

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "v5" => some (some (some (some (some none))))
local notation "s₁" x:max => some x
local notation "s₂" x:max => some (some x)
local notation "s₃" x:max => some (some (some x))
local notation "s₆" x:max => some (some (some (some (some (some x)))))

private theorem mixSet (A f : M) : ∃ x, mixed E P R A f x := by
  obtain ⟨_,W,_,_,tr,hf,_⟩ := singletonClosure E d.H f
  obtain ⟨D,hD,_⟩ := existsProduct E d.H W P
  obtain ⟨x,hx⟩ := cut d.H D (piece E P R A f) (k := 4)
    (exist (exist (exist (exist (exist (
      mem v4 (s₆ 0) ⊓ (Core.eval (s₆ 1) v4 v3 ⊓ (Core.eval v3 v2 v1 ⊓
       (mem v0 (s₆ 2) ⊓ (Core.eval (s₆ 3) v0 v4 ⊓
        (Core.eval (s₆ 3) v0 v1 ⊓ Core.pair v2 v0 v5))))))))))) ![A,f,P,R] (by
      intro z
      let _ := interpret E
      simp only [Core.satisfies,existClause,Formula.realize_inf,memReal,realEval,pairReal,
        Option.elim,piece,stronger]
      rfl)
  refine ⟨x,fun z => (hx z).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨a,t,s,q,r,_,⟨i,hi,k⟩,⟨j,hj,l⟩,hr,_,_,m⟩
  have ht := (coords tr (tr f hf i hi) k).2
  exact (hD z).mpr ⟨s,(coords tr (tr t ht j hj) l).1,r,hr,m⟩


private theorem mix {A f : M} (h : assignment E P R A f) :
    ∃ x, NM x ∧ mixed E P R A f x ∧ ∀ a t, graphValue E f a t → EQ x t a := by
  obtain ⟨x,hx⟩ := d.mixSet A f
  have nx : NM x := by
    apply (unfoldName d.H P x).mpr
    intro z hz
    obtain ⟨a,t,s,q,r,_,g,j,hr,_,_,k⟩ := (hx z).mp hz
    exact ⟨s,(d.childName (h.2.2 a t g) j).1,r,hr,k⟩
  refine ⟨x,nx,hx,?_⟩
  intro a t g
  have ha := (h.2.1.1.1 a).mpr ⟨t,g⟩
  have ap := h.1.1 a ha
  apply d.bothEq ap
  · rintro s r ⟨z,hz,k⟩ q hq qa qr
    obtain ⟨b,u,i,j,l,hb,v,m,hl,lb,lj,e⟩ := (hx z).mp hz
    obtain ⟨rfl,rfl⟩ := (pairEquality E d.H _ _ _ _ _ _ k e).mp rfl
    have eq : a = b := by
      by_contra ne
      exact h.1.2 a b ha hb ne ⟨q,hq,qa,d.tr hq hl (h.1.1 b hb) qr lb⟩
    subst b
    have et := (graphEvaluation E d.H f A a h.2.1 ha).unique g v
    subst u
    exact d.sub ap (d.self t a ap) s j m q hq qa
      (d.tr hq hl (d.childName (h.2.2 a t g) m).2 qr lj)
  · intro s r j q hq qa qr
    obtain ⟨z,k,_⟩ := pairExists E d.H s q
    have m : graphValue E x s q := ⟨z,(hx z).mpr ⟨a,t,s,r,q,ha,g,j,hq,qa,qr,k⟩,k⟩
    exact d.sub ap (d.self x a ap) s q m q hq qa (d.refl hq)


private theorem anti {D : M} (sub : ∀ i, E i D → E i P) :
    ∃ A, antichain E P R A ∧ setIncl E A D ∧
      ∀ i, E i D → ∃ a, E a A ∧ compatible E P R i a := by
  let sep := fun A => ∀ i j, E i A → E j A → compatible E P R i j → i = j
  obtain ⟨U,hU⟩ := power d.H D
  obtain ⟨T,hT⟩ := cut d.H U sep (k := 2)
    (univ (univ ((mem v1 v2).imp ((mem v0 v2).imp
      ((exist (mem v0 (s₃ (some 0)) ⊓
        (Core.eval (s₃ (some 1)) v0 v2 ⊓ Core.eval (s₃ (some 1)) v0 v1))).imp
         (Core.eq v1 v0)))))) ![P,R] (by
      intro A
      let _ := interpret E
      simp only [Core.satisfies,univClause,existClause,Formula.realize_imp,Formula.realize_inf,
        memReal,realEval,eqReal,Option.elim,sep,compatible,stronger]
      rfl)
  have ok (A : M) : E A T ↔ setIncl E A D ∧ sep A := (hT A).trans (and_congr_left' (hU A))
  obtain ⟨e,he⟩ := (emptySetSemantics E).mp (d.H _ ((memZF _).mpr (.inr (.inl rfl))))
  have ne : E e T := (ok e).mpr ⟨fun i h => (he i h).elim,fun i _ h => (he i h).elim⟩
  have ub (B : M) (s : setIncl E B T)
      (chain : ∀ x, E x B → ∀ y, E y B → setIncl E x y ∨ setIncl E y x) :
      ∃ u, E u T ∧ ∀ x, E x B → setIncl E x u := by
    obtain ⟨u,hu⟩ := unionSet d.H B
    refine ⟨u,(ok u).mpr ⟨?_,?_⟩,fun x hx i hi => (hu i).mpr ⟨x,hx,hi⟩⟩
    · intro i hi
      obtain ⟨x,hx,h⟩ := (hu i).mp hi
      exact ((ok x).mp (s x hx)).1 i h
    intro i j hi hj c
    obtain ⟨x,hx,a⟩ := (hu i).mp hi
    obtain ⟨y,hy,b⟩ := (hu j).mp hj
    rcases chain x hx y hy with l|l
    · exact ((ok y).mp (s y hy)).2 i j (l i a) b c
    · exact ((ok x).mp (s x hx)).2 i j a (l j b) c
  obtain ⟨A,hA,m⟩ := maximal d.H d.Z T ⟨e,ne⟩ ub
  obtain ⟨s,k⟩ := (ok A).mp hA
  refine ⟨A,⟨fun i h => sub i (s i h),fun i j a b n c => n (k i j a b c)⟩,s,?_⟩
  intro i hi
  by_contra no
  obtain ⟨B,hB⟩ := cut d.H D (fun x => E x A ∨ x = i) (k := 2)
    (mem v0 (some 0) ⊔ Core.eq v0 (some 1)) ![A,i] (by
      intro x
      let _ := interpret E
      simp only [Core.satisfies,Formula.realize_sup,memReal,eqReal,Option.elim]
      rfl)
  have eq : A = B := by
    apply m B _ (fun x h => (hB x).mpr ⟨s x h,.inl h⟩)
    refine (ok B).mpr ⟨fun x h => ((hB x).mp h).1,?_⟩
    intro x y hx hy c
    rcases ((hB x).mp hx).2 with a|rfl <;> rcases ((hB y).mp hy).2 with b|rfl
    · exact k x y a b c
    · obtain ⟨r,hr,l,t⟩ := c
      exact (no ⟨x,a,r,hr,t,l⟩).elim
    · exact (no ⟨y,b,c⟩).elim
    · rfl
  have hp := sub i hi
  exact no ⟨i,eq.symm ▸ (hB i).mpr ⟨hi,.inr rfl⟩,i,hp,d.refl hp,d.refl hp⟩


private def coded (E : M → M → Prop) (F : M → M → Prop) :=
  ∃ (n : ℕ) (f : ClassRec.Rel n) (v : Fin n → M), ∀ a x, instanceRel E f v a x ↔ F a x

omit d in
/-- Only the finitely many free slots of this particular forcing formula are needed as parameters in Collection. -/
private theorem compress {β : Type} (v : β → M) (f : Form (Option (Option β)))
    {F : M → M → Prop}
    (h : ∀ a x, Core.satisfies E f (fun i => i.elim x (fun j => j.elim a v)) ↔ F a x) :
    coded E F := by
  classical
  let _ := interpret E
  let e := Fintype.equivFin (↥f.freeVarFinset)
  let g := fun i : ↥f.freeVarFinset => i.val.map (Option.map fun _ => e i)
  let w := fun j => (e.symm j).val.elim (Classical.arbitrary M)
    (fun i => i.elim (Classical.arbitrary M) v)
  refine ⟨_,f.restrictFreeVar g,w,fun a x => Iff.trans ?_ (h a x)⟩
  apply BoundedFormula.realize_restrictFreeVar
  intro i
  simp only [g,w]
  rcases h' : i.val with _|(_|b) <;> simp [Option.elim,h']

private theorem select {F : M → M → Prop} (co : coded E F) (A : M)
    (ex : ∀ a, E a A → ∃ x, F a x) :
    ∃ f, graphOn E f A ∧ ∀ a x, graphValue E f a x → F a x := by
  obtain ⟨n,u,v,hu⟩ := co
  obtain ⟨B,hB⟩ := collectionScheme E d.H u v A (by simp_rw [hu]; exact ex)
  obtain ⟨D,hD,_⟩ := existsProduct E d.H A B
  let pred := fun z => ∃ a x, kuratowski E a x z ∧ F a x
  obtain ⟨T,hT⟩ := cut d.H D pred
    (exist (exist (Core.pair v1 v0 v2 ⊓ app u (fun i => s₃ i) v1 v0))) v (by
      intro z
      let _ := interpret E
      simp only [Core.satisfies,existClause,Formula.realize_inf,pairReal,appReal,Option.elim,pred]
      exact exists_congr fun a => exists_congr fun x => and_congr_right' (hu a x))
  obtain ⟨f,s,fn,m⟩ := maximalGraph d.H d.Z T
  have prop (a x : M) (g : graphValue E f a x) : E a A ∧ F a x := by
    obtain ⟨z,hz,k⟩ := g
    obtain ⟨hd,b,y,l,t⟩ := (hT z).mp (s z hz)
    obtain ⟨rfl,rfl⟩ := (pairEquality E d.H _ _ _ _ _ _ k l).mp rfl
    obtain ⟨i,hi,j,_,r⟩ := (hD z).mp hd
    obtain ⟨rfl,rfl⟩ := (pairEquality E d.H _ _ _ _ _ _ k r).mp rfl
    exact ⟨hi,t⟩
  have total (a : M) (ha : E a A) : ∃ y, graphValue E f a y := by
    obtain ⟨x,hx,t⟩ := hB a ha
    obtain ⟨z,k,_⟩ := pairExists E d.H a x
    exact covers d.H s fn m (i := a) (x := x)
      ⟨z,(hT z).mpr ⟨(hD z).mpr ⟨a,ha,x,hx,k⟩,a,x,k,(hu a x).mp t⟩,k⟩
  refine ⟨f,⟨⟨fun a => ⟨total a,fun ⟨x,g⟩ => (prop a x g).1⟩,?_⟩,?_⟩,
    fun a x g => (prop a x g).2⟩
  · intro a ha
    obtain ⟨x,hx⟩ := total a ha
    exact ⟨x,hx,fun y hy => fn a y x hy hx⟩
  intro z hz
  obtain ⟨a,ha,x,_,k⟩ := (hD z).mp ((hT z).mp (s z hz)).1
  exact ⟨a,ha,x,k⟩

/-- Take a maximal antichain in the set of all decisions. Its downward closure is dense on the specified cone. -/
private theorem decide {F : M → M → Prop} (co : coded E F)
    (dense : denseAt E P R (fun a => ∃ x, F a x) p) :
    ∃ A f, antichain E P R A ∧ graphOn E f A ∧
      (∀ a x, graphValue E f a x → F a x) ∧
      denseAt E P R (fun r => ∃ a, E a A ∧ LE r a) p := by
  obtain ⟨n,u,v,h⟩ := co
  obtain ⟨D,hD⟩ := cut d.H P (fun a => ∃ x, F a x) (exist u) v (by
    intro a
    let _ := interpret E
    exact (existClause _ _).trans (exists_congr fun x => h a x))
  obtain ⟨A,ha,s,k⟩ := d.anti (D := D) fun i hi => ((hD i).mp hi).1
  obtain ⟨f,hf,ok⟩ := d.select (F := F) ⟨n,u,v,h⟩ A fun i hi => ((hD i).mp (s i hi)).2
  refine ⟨A,f,ha,hf,ok,?_⟩
  intro q hq l
  obtain ⟨i,hi,iq,g⟩ := dense q hq l
  obtain ⟨a,hA,r,hr,ri,ra⟩ := k i ((hD i).mpr ⟨hi,g⟩)
  exact ⟨r,hr,d.tr hr hi hq ri iq,a,hA,ra⟩


open FormulaTruth
private theorem maximum {α : Type} {n : ℕ} (v : α → M) (b : Fin n → M)
    (t : Tree α (n+1)) (hp : E p P)
    (h : forces E C P R Set.univ v (.ex t) b p) :
    ∃ x, NM x ∧ forces E C P R Set.univ v t (Fin.snoc b x) p := by
  let J := fun a x => NM x ∧ forces E C P R Set.univ v t (Fin.snoc b x) a
  have co : coded E J := by
    obtain ⟨f,hf⟩ := defines.{w} C t (β := Option (Option (Args α n))) v2 v3 v1 ⊤
      (fun i => s₂ (s₂ (.inl i))) (Fin.snoc (α := fun _ => Option (Option (Args α n)))
        (fun i => s₂ (s₂ (.inr i))) none)
    apply compress (env P R v b) (app nameCode Fin.elim0 v2 v0 ⊓ f)
    intro a x
    let _ := interpret E
    let s : Option (Option (Args α n)) → M := fun i => i.elim x (fun j => j.elim a (env P R v b))
    have k := hf E s
    rw [topGuard,Fin.comp_snoc] at k
    exact Formula.realize_inf.trans (and_congr (nameAt v2 v0 s) k)
  have den : denseAt E P R (fun a => ∃ x, J a x) p := by
    intro q hq l
    obtain ⟨a,ha,aq,x,hx,_,f⟩ := h q hq l
    exact ⟨a,ha,aq,x,hx,f⟩
  obtain ⟨A,f,k,g,l,m⟩ := d.decide co den
  obtain ⟨x,hx,_,e⟩ := d.mix (A := A) (f := f) ⟨k,g,fun a y j => (l a y j).1⟩
  have law := forcingLaws E P R d.ord C d.V.2.1 d.V.2.2 Set.univ v t
  refine ⟨x,hx,((law (Fin.snoc b x)).2.1 p hp).mp ?_⟩
  intro q hq qp
  obtain ⟨r,hr,rq,a,ha,ra⟩ := m q hq qp
  obtain ⟨y,j,_⟩ := graphEvaluation E d.H f A a g ha
  have ap := k.1 a ha
  exact ⟨r,hr,rq,(law _).1 a r ap hr ra
    (d.substTree v t _ _ a ap (snoc (b := b) (c := b) (fun i => d.self _ a ap)
      (d.sym ap (e a y j))) (l a y j).2)⟩

/-- Each first coordinate of a mixed pair lies in the transitive closure of the carrier. Bound the mixtures uniformly before adding extra names. -/
private theorem bounds (Q B : M) :
    ∃ D, (∀ x, E x D → NM x) ∧ (∀ x, E x B → NM x → E x D) ∧
      ∀ A f x, NM x → (∀ a t, graphValue E f a t → subname E t Q) →
        mixed E P R A f x → E x D := by
  obtain ⟨_,W,_,_,tr,hQ,_⟩ := singletonClosure E d.H Q
  obtain ⟨T,hT,_⟩ := existsProduct E d.H W P
  obtain ⟨U,hU⟩ := power d.H T
  obtain ⟨J,hJ⟩ := two d.H B U
  obtain ⟨K,hK⟩ := unionSet d.H J
  obtain ⟨D,hD⟩ := cut d.H K (isName E P) (k := 1)
    (app nameCode Fin.elim0 (some 0) none) (fun _ => P) (fun x => nameAt _ _ _)
  refine ⟨D,fun x h => ((hD x).mp h).2,fun x h n =>
    (hD x).mpr ⟨(hK x).mpr ⟨B,(hJ B).mpr (.inl rfl),h⟩,n⟩,?_⟩
  intro A f x n l m
  refine (hD x).mpr ⟨(hK x).mpr ⟨U,(hJ U).mpr (.inr rfl),(hU x).mpr ?_⟩,n⟩
  intro z hz
  obtain ⟨a,t,s,q,r,_,g,⟨i,hi,k⟩,hr,_,_,e⟩ := (m z).mp hz
  obtain ⟨_,j,hj,o⟩ := l a t g
  have ht := (coords tr (tr Q hQ j hj) o).1
  exact (hT z).mpr ⟨s,(coords tr (tr t ht i hi) k).1,r,hr,e⟩


private theorem representative {Q : M} (n : NM Q) (hp : E p P) (h : IN y Q p) :
    ∃ A f x, assignment E P R A f ∧ (∀ a t, graphValue E f a t → subname E t Q) ∧
      NM x ∧ mixed E P R A f x ∧ EQ y x p := by
  let J := fun a t => subname E t Q ∧ EQ y t a
  have co : coded E J := by
    refine ⟨4,(exist (Core.eval (s₃ 0) v1 v0)) ⊓
      Formula.relabel ![s₂ 1,s₂ 2,s₂ 3,v0,v1] C.equal,![Q,P,R,y],?_⟩
    intro a t
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,Formula.realize_inf,existClause,realEval,atomAt,
      Option.elim,J,subname]
    rfl
  have den : denseAt E P R (fun a => ∃ t, J a t) p := by
    intro q hq l
    obtain ⟨r,hr,rq,t,s,g,_,e⟩ := (d.V.1.1 y Q p).mp h q hq l
    exact ⟨r,hr,rq,t,⟨s,g⟩,e⟩
  obtain ⟨A,f,k,g,l,m⟩ := d.decide co den
  have part (a t : M) (j : graphValue E f a t) := (l a t j).1
  have fn : assignment E P R A f := by
    refine ⟨k,g,?_⟩
    intro a t j
    obtain ⟨s,hg⟩ := part a t j
    exact (d.childName n hg).1
  obtain ⟨x,hx,b,e⟩ := d.mix fn
  refine ⟨A,f,x,fn,part,hx,b,((d.V.2.2 y x).2.2 p hp).mp ?_⟩
  intro q hq qp
  obtain ⟨r,hr,rq,a,ha,ra⟩ := m q hq qp
  obtain ⟨t,j,_⟩ := graphEvaluation E d.H f A a g ha
  have ap := k.1 a ha
  exact ⟨r,hr,rq,d.mono ap hr ra (d.compose t y x a ap (l a t j).2 (d.sym ap (e a t j)))⟩

end Context

theorem ground : Specs.JointFoundations.FND02.Mixing.ground_type.{w} := by
  intro M _ E H ac C P R ord V
  have d : Context E C P R := ⟨H,(choiceEquivalences E H).2.2.mpr ac,ord,V⟩
  refine ⟨fun _ _ h => d.mix h,fun v b t _ hp h => d.maximum v b t hp h,?_⟩
  intro Q B n
  obtain ⟨D,s,i,k⟩ := d.bounds Q B
  refine ⟨D,s,i,?_⟩
  intro y p _ hp h
  obtain ⟨A,f,x,j,l,nx,m,e⟩ := d.representative n hp h
  exact ⟨x,k A f x nx l m,e,A,f,j,l,m⟩


local notation "Vmem" => (fun x y : ZFSet => x ∈ y)

theorem generic : Specs.JointFoundations.FND02.Mixing.generic_type.{u} := by
  obtain ⟨C,_,_,hc⟩ := atomicForcing.{u+1}
  have cl : ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop), modelsZF E →
      ∀ P R, clauses E C P R := fun E H P R => (hc E H P R).2.1
  have ok : ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop), modelsZF E →
      ∀ P R, isPreorder E P R → valid E C P R := by
    intro A _ E H P R o
    obtain ⟨m,_,e⟩ := (hc E H P R).2.2 o
    exact ⟨cl E H P R,m,e⟩
  obtain ⟨S,sz,atEq⟩ := atomicTruth.{u} C cl
  obtain ⟨N,s,hn⟩ := names.{u+1}
  obtain ⟨l,ev,ab⟩ := (hn (fun x y : ZFSet.{u} => x ∈ y)).2 ambient
  refine ⟨C,N,l,ok,?_⟩
  intro M _ tr E H ac P R o pos
  have m := ((hn E).2 H).1
  have abs := ab M tr ((hn E).1.mpr ⟨m,fun a b => (pairExists E H a b).exists⟩)
  have na (x : ↥M) := (m.1 P x).symm.trans (abs.1 P x)
  have ord := FormulaTruth.preorder tr P R o pos
  refine ⟨ground E H ac C P R ord (ok E H P R ord),na,?_⟩
  intro G gen
  obtain ⟨U,hU,_⟩ := buildExtension l ev M tr m abs _ _ o G P.property R.property pos gen.1
  refine ⟨U,hU,?_⟩
  intro α n v w b c vw bc t
  obtain ⟨T,tz,ready⟩ := readySupport.{u} C t
  have law : Laws C M := by
    intro I J i h β k a t b
    have pre := FormulaTruth.preorder tr I J i h
    have goodIJ := (ok E H I J pre).2
    exact forcingLaws E I J pre C goodIJ.1 goodIJ.2 Set.univ a t b
  exact truthTree tr law ((atEq M tr).1 H) l P R o G U pos gen na hU v w vw t
    (ready M tr (fun σ h => H σ (tz h))) b c bc

end JointFoundations.FND02.Mixing

