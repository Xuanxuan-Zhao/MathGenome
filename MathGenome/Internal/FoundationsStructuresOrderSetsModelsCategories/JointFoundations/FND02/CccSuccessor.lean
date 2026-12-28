import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CccSuccessor
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CccCover
import Batteries.Tactic.OpenPrivate

universe u w
open FirstOrder FirstOrder.Language
namespace JointFoundations.FND02.Successor
open Core Core.Forcing Core.Names Core.Atomic Core.ForcingSyntax Core.TwoStep Core.Successor
open NameProof HierarchyProof SyntaxProof ExtensionProof FormulaTruth Arithmetic
open JointFoundations.FND02.TwoStep
open Specs.JointFoundations.FND02.Cover
open private twoTruth modelView Data.ctx from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep
open private memReal eqReal extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private unfoldName pairReal useOne oneReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private sizes subReal bodySem from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CccCover
open private uniform from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
open private ambient buildExtension from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
open private Context Context.compose Context.substTree from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Mixing
open Mixing
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
theorem localTests : Specs.JointFoundations.FND02.Successor.local_type.{u} := TwoStep.localTests

theorem number : Specs.JointFoundations.FND02.Successor.number_type.{w} := by
  intro A _ E D W Q f
  constructor
  · exact fun h => bodySem D W Q f h.1
  rintro h
  refine ⟨?_,?_⟩
  · let _ := interpret E
    unfold body
    apply (parseCorrect E _ _ _).mpr
    rw [BoundedFormula.realize_relabel]
    have j : @Formula.Realize L A (interpret E) _ injection ![D,W,Q,f] := by
      simp only [injection,Formula.realize_inf,subReal,realGraph,univClause,
        Formula.realize_imp,realEval,memReal,eqReal,Option.elim,and_assoc]
      exact h
    unfold Formula.Realize at j
    convert j using 1
    funext i; fin_cases i <;> rfl
  · simp only [entryX,entryY,ForcingSyntax.truth,twoTruth,Sum.elim_inr,Sum.elim_inl]
    change ¬ ∃ x, E x D ∧ ¬ ∃ n, E n W ∧ graphValue E f x n ∧
      ¬ ∃ y, graphValue E f y n ∧ ¬ y = x
    rintro ⟨x,hx,k⟩
    obtain ⟨n,e⟩ := (h.2.1.1.1 x).mp hx
    exact k ⟨n,h.2.2.1 _ _ e,e,fun ⟨y,l,ne⟩ => ne (h.2.2.2 y x n l e)⟩

variable {A : Type w} [Nonempty A] {E : A → A → Prop} {C : Atomic.Codes}
  {N : Names.Codes} {P R Q S t B I J p q r x y z a b D U o W cw f : A}
local notation "IN" => test E C.member P R
local notation "EQ" => test E C.equal P R
local notation "LE" => TwoStep.below E C P R Q S
local notation "Lr" => stronger E R
local notation "NM" => isName E P
local notation "Kp" => kuratowski E
local notation "F" => forces E C P R Set.univ
local notation "num" => Core.Successor.number
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "s₃" x:max => some (some (some x))

section
variable (d : Data E C P R) (i : Iteration E C P R Q S B I J) (h : antichain E I J D)
include d i h
/-- Reverse each pair of the antichain to collect its active second coordinates. -/
private theorem reverseName : ∃ U, NM U ∧ ∀ x p, graphValue E U x p ↔ graphValue E D p x := by
  obtain ⟨W,w,_⟩ := existsProduct E d.H B P
  obtain ⟨U,hu⟩ := cut d.H W (fun z => ∃ x p, Kp x p z ∧ graphValue E D p x)
    (k := 1) (exist (exist (Core.pair v1 v0 v2 ⊓ Core.eval (s₃ 0) v0 v1))) ![D] (by
      intro a
      let _ := interpret E
      simp only [Core.satisfies,existClause,Formula.realize_inf,pairReal,realEval,Option.elim]
      rfl)
  have rev (x p) : graphValue E U x p ↔ graphValue E D p x := by
    constructor
    · rintro ⟨z,hz,k⟩
      obtain ⟨_,y,q,l,g⟩ := (hu z).mp hz
      obtain ⟨rfl,rfl⟩ := Data.unique d.H k l
      exact g
    · rintro ⟨a,ha,k⟩
      obtain ⟨hp,hx,_⟩ := d.info i (h.1 a ha) k
      obtain ⟨z,j,_⟩ := pairExists E d.H x p
      exact ⟨z,(hu z).mpr ⟨(w z).mpr ⟨x,hx,p,hp,j⟩,x,p,j,a,ha,k⟩,j⟩
  refine ⟨U,(unfoldName d.H P U).mpr ?_,rev⟩
  · intro z hz
    obtain ⟨x,hx,p,hp,k⟩ := (w z).mp ((hu z).mp hz).1
    exact ⟨x,i.names x hx,p,hp,k⟩

private theorem common (ha : E a D) (hb : E b D) (ka : Kp p x a) (kb : Kp q y b)
    (hr : E r P) (rp : Lr r p) (rq : Lr r q) (nz : NM z) (mz : IN z Q r)
    (l : LE z x r) (k : LE z y r) : a = b := by
  obtain ⟨u,hu,e⟩ := i.cover r z hr nz mz
  obtain ⟨c,hc,j⟩ := d.make i hr hu (d.substMem hr e mz)
  by_contra ne
  exact h.2 a b ha hb ne ⟨c,hc,
    (i.rel _ _ _ _ _ _ hc (h.1 _ ha) j ka).mpr ⟨rp,d.substLE hr e (d.selfEq hr x) l⟩,
    (i.rel _ _ _ _ _ _ hc (h.1 _ hb) j kb).mpr ⟨rq,d.substLE hr e (d.selfEq hr y) k⟩⟩

private theorem anti (rev : ∀ x p, graphValue E U x p ↔ graphValue E D p x) :
    forcedAnti E C P R Q S U o := by
  intro p hp _
  constructor
  · intro x _ m
    apply ((d.V.2.1 x Q).2.2 p hp).mp
    intro q hq qp
    obtain ⟨r,hr,rq,y,s,g,rs,e⟩ := (d.V.1.1 _ _ _).mp m q hq qp
    obtain ⟨a,ha,k⟩ := (rev _ _).mp g
    obtain ⟨hs,_,my⟩ := d.info i (h.1 _ ha) k
    exact ⟨r,hr,rq,d.substMem hr (d.symEq hr e) (d.down hs hr rs my)⟩
  intro x y z _ _ nz mx my mz zx zy
  apply ((d.V.2.2 x y).2.2 p hp).mp
  intro q hq qp
  obtain ⟨r,hr,rq,u,s,g,rs,e⟩ := (d.V.1.1 _ _ _).mp mx q hq qp
  have rp := d.tr hr hq hp rq qp
  obtain ⟨j,hj,jr,v,t',g',jt,e'⟩ := (d.V.1.1 _ _ _).mp my r hr rp
  obtain ⟨a,ha,ka⟩ := (rev _ _).mp g
  obtain ⟨b,hb,kb⟩ := (rev _ _).mp g'
  have hs := (d.info i (h.1 _ ha) ka).1
  have jp := d.tr hj hr hp jr rp
  have ex := (d.V.2.2 x u).2.1 r j hr hj jr e
  have ab := common d i h ha hb ka kb hj (d.tr hj hr hs jr rs) jt nz
    (d.down hp hj jp mz) (d.substLE hj (d.selfEq hj z) ex (d.lower hp hj jp zx))
    (d.substLE hj (d.selfEq hj z) e' (d.lower hp hj jp zy))
  subst b
  obtain ⟨_,rfl⟩ := Data.unique d.H ka kb
  exact ⟨j,hj,d.tr hj hr hq jr rq,Context.compose (Data.ctx d) _ _ _ _ hj ex (d.symEq hj e')⟩

omit i h in
private theorem collision (fac : Factor E C P R Q S t)
    (hr : E r P) (rp : Lr r p) (rq : Lr r q)
    (ha : E a D) (hb : E b D) (ka : Kp p x a) (kb : Kp q y b)
    (e : EQ x y r) (it : Iteration E C P R Q S B I J) (ch : antichain E I J D) : a = b := by
  obtain ⟨hp,hx,m⟩ := d.info it (ch.1 _ ha) ka
  have n := it.names _ hx
  have v := d.down hp hr rp m
  have l := fac.refl _ _ hr n v
  exact common d it ch ha hb ka kb hr rp rq n v l (d.substLE hr (d.selfEq hr x) e l)
end

private def ticket : T 3 :=
  .conj entryX (.neg (.ex (.conj entryY (.neg (.equal (.inr 3) (.inr 1))))))

section
variable (d : Data E C P R) {v : Fin 3 → A} {n : A}
include d

private theorem sameNumber (hp : E p P) (ny : NM y)
    (u : F v ticket ![f,x,n] p) (k : F v ticket ![f,y,n] p) : EQ x y p := by
  apply d.symEq hp
  apply ((d.V.2.2 y x).2.2 p hp).mp
  intro q hq qp
  by_contra no
  apply u.2 q hq qp
  intro r hr rq
  have l := (d.goodF v entryX ![f,y,n]).1 p r hp hr (d.tr hr hq hp rq qp) k.1
  refine ⟨r,hr,d.refl hr,y,ny,Set.mem_univ _,?_,?_⟩
  · simp only [entryX,entryY,two,forces,Sum.elim_inr,Fin.snoc_last,Fin.snoc_castSucc] at l ⊢
    exact l
  · intro s hs sr e
    exact no ⟨s,hs,d.tr hs hr hq sr rq,e⟩

private theorem getNumber (law : laws E N) (ck : check E N o W cw)
    (hp : E p P) (nx : NM x) (mx : IN x U p)
    (g : F ![U,cw,Q] num (fun _ => f) p) :
    ∃ n, E n W ∧ ∃ r, E r P ∧ Lr r p ∧ ∃ c, check E N o n c ∧
      F ![U,cw,Q] ticket ![f,x,c] r := by
  by_contra no
  apply g.2 p hp (d.refl hp)
  intro q hq qp
  refine ⟨q,hq,d.refl hq,x,nx,Set.mem_univ _,d.down hp hq qp mx,?_⟩
  intro r hr rq ex
  obtain ⟨s,hs,sr,z,_,_,m,l⟩ := ex r hr (d.refl hr)
  have mz : IN z cw s := m
  obtain ⟨j,hj,js,c,b,⟨a,ha,k⟩,_,e⟩ := (d.V.1.1 _ _ _).mp mz s hs (d.refl hs)
  obtain ⟨n,hn,c',hc,k'⟩ := (law.2.2.1 o).2 W cw ck a |>.mp ha
  obtain ⟨rfl,rfl⟩ := Data.unique d.H k k'
  have l' : F ![U,cw,Q] ticket ![f,x,z] s := by
    have eq : Fin.snoc (α := fun _ => A) (Fin.snoc (α := fun _ => A)
        (fun _ : Fin 1 => f) x) z = ![f,x,z] := by funext i; fin_cases i <;> rfl
    rw [← eq]
    exact l
  apply no
  refine ⟨n,hn,j,hj,d.tr hj hs hp js (d.tr hs hr hp sr (d.tr hr hq hp rq qp)),c,hc,?_⟩
  exact Context.substTree (Data.ctx d) _ ticket ![f,x,z] _ j hj (by
    intro i; fin_cases i
    · exact d.selfEq hj f
    · exact d.selfEq hj x
    · exact e) ((d.goodF _ ticket _).1 s j hs hj js l')
end

/-- A strengthening q witnesses number n for the iteration condition a. -/
private def picks (E : A → A → Prop) (C : Atomic.Codes) (N : Names.Codes)
    (P R o f U cw Q n a q : A) :=
  E q P ∧ ∃ p x c, kuratowski E p x a ∧ stronger E R q p ∧ check E N o n c ∧
    forces E C P R Set.univ ![U,cw,Q] ticket ![f,x,c] q

private theorem picksCode (E : A → A → Prop) (C : Atomic.Codes) (N : Names.Codes) :
    ∃ l : TupleForm 10, ∀ {α : Type} (P R o f U cw Q n a q : α) (s : α → A),
      @Formula.Realize L A (interpret E) α (Formula.relabel ![P,R,o,f,U,cw,Q,n,a,q] l) s ↔
      picks E C N (s P) (s R) (s o) (s f) (s U) (s cw) (s Q) (s n) (s a) (s q) := by
  let _ := interpret E
  obtain ⟨g,hg⟩ := forcingFormula.{w} C ticket
    (s₃ (0 : Fin 10)) (s₃ 1) (s₃ 9) ⊤ ![s₃ 4,s₃ 5,s₃ 6] ![s₃ 3,v1,v0]
  refine ⟨mem 9 0 ⊓ exist (exist (exist (Core.pair v2 v1 (s₃ 8) ⊓
    (Core.eval (s₃ 1) (s₃ 9) v2 ⊓ (useOne N.checkF (s₃ 2) (s₃ 7) v0 ⊓ g))))),?_⟩
  intro α P R o f U cw Q n a q s
  rw [Formula.realize_relabel]
  simp only [Formula.realize_inf,memReal,existClause,pairReal,realEval,oneReal,picks,stronger,check]
  refine and_congr Iff.rfl (exists_congr fun p => exists_congr fun x => exists_congr fun c =>
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
  let b := s ∘ ![P,R,o,f,U,cw,Q,n,a,q]
  let v : Option (Option (Option (Fin 10))) → A := fun i => Option.elim i c (fun j => j.elim x (fun k => k.elim p b))
  have k := hg E v
  have d : {z | Core.satisfies E (⊤ : Form (Option _)) (fun i => i.elim z v)} = Set.univ := by
    ext; simp [Core.satisfies]
  rw [d, show v ∘ ![s₃ 4,s₃ 5,s₃ 6] = ![s U,s cw,s Q] by funext i; fin_cases i <;> rfl,
    show v ∘ ![s₃ 3,v1,v0] = ![s f,x,c] by funext i; fin_cases i <;> rfl] at k
  exact k

local notation "s₂" x:max => some (some x)
local notation "s₄" x:max => some (some (some (some x)))
/-- Ground covering argument. Separate each fiber, choose witnessing conditions
inside the ground, then bound the union of these countable fibers. -/
private theorem count (d : Data E C P R) (cc : ccc E P R) (w : Omega.leastInductive E W)
    (all : ∀ a, E a D → ∃ n, E n W ∧ ∃ q, picks E C N P R o f U cw Q n a q)
    (sep : ∀ n a b q r, E a D → E b D →
      picks E C N P R o f U cw Q n a q → picks E C N P R o f U cw Q n b r →
      compatible E P R q r → a = b) : atMostCountable E D := by
  let _ := interpret E
  obtain ⟨l,hl⟩ := picksCode E C N
  let Y := picks E C N P R o f U cw Q
  let T := fun n s => ∀ a, E a s ↔ E a D ∧ ∃ q, Y n a q
  let v : Fin 8 → A := ![P,R,o,f,U,cw,Q,D]
  let g : Form (Option (Option (Fin 8))) :=
    univ ((mem v0 v1).iff (mem v0 (s₃ 7) ⊓ exist (Formula.relabel
      ![s₄ 0,s₄ 1,s₄ 2,s₄ 3,s₄ 4,s₄ 5,s₄ 6,s₃ v0,v1,v0] l)))
  have spec (n s) : instanceRel E g v n s ↔ T n s := by
    simp only [instanceRel,Core.satisfies,g,univClause,Formula.realize_iff,Formula.realize_inf,
      memReal,existClause,hl,Option.elim]
    rfl
  let k : Form (Option (Option (Fin 8))) := Formula.relabel
      ![s₂ 0,s₂ 1,s₂ 2,s₂ 3,s₂ 4,s₂ 5,s₂ 6,s₂ 7,v1,v0] l
  have rel (n a q) : instanceRel E k ![P,R,o,f,U,cw,Q,n] a q ↔ Y n a q :=
    hl _ _ _ _ _ _ _ _ _ _ _
  have total (n) (_ : E n W) : ∃! s, instanceRel E g v n s := by
    obtain ⟨s,hs⟩ := cut d.H D (fun a => ∃ q, Y n a q) (exist k) ![P,R,o,f,U,cw,Q,n] (by
      intro a
      exact (existClause _ _).trans (exists_congr fun q => rel n a q))
    exact ⟨s,(spec n s).mpr hs,fun t ht => extSet d.H fun a =>
      ((spec n t).mp ht a).trans (hs a).symm⟩
  obtain ⟨m,⟨gm,em⟩,_⟩ := exactGraph E d.H g v W total
  have cnt (n s) (e : graphValue E m n s) : atMostCountable E s := by
    have t := (spec n s).mp ((em n s).mp e).2
    obtain ⟨j,gj,hj⟩ := uniform d.H d.ac s P (Y n) k ![P,R,o,f,U,cw,Q,n] (rel n) (by
      intro a ha
      obtain ⟨q,hq⟩ := ((t a).mp ha).2
      exact ⟨q,hq.1,hq⟩)
    obtain ⟨Z,hZ,_⟩ := existsRange E d.H j
    have key {a b q r} (u : graphValue E j a q) (v' : graphValue E j b r)
        (c : compatible E P R q r) : a = b :=
      sep n a b q r ((t a).mp ((gj.1.1 a).mpr ⟨q,u⟩)).1
        ((t b).mp ((gj.1.1 b).mpr ⟨r,v'⟩)).1 (hj a q u).2 (hj b r v').2 c
    have chain : antichain E P R Z := by
      constructor
      · intro q hq
        obtain ⟨a,u⟩ := (hZ q).mp hq
        exact (hj a q u).1
      intro q r hq hr ne c
      obtain ⟨a,u⟩ := (hZ q).mp hq
      obtain ⟨b,v'⟩ := (hZ r).mp hr
      obtain rfl := key u v' c
      exact ne ((gj.1.2 a ((gj.1.1 a).mpr ⟨q,u⟩)).unique u v')
    obtain ⟨w',hw,j'⟩ := cc Z chain
    refine ⟨w',hw,injectionTrans d.H ⟨j,gj,fun a q u => (hZ q).mpr ⟨a,u⟩,?_⟩ j'⟩
    intro a b q u v'
    have r := d.refl (hj a q u).1
    exact key u v' ⟨q,(hj a q u).1,r,r⟩
  obtain ⟨Z,hZ,bnd⟩ := sizes d.H d.ac gm cnt
  obtain ⟨w',hw,j⟩ := bnd.1 ⟨W,w,inclusionInjection d.H (fun _ h => h)⟩
  refine ⟨w',hw,injectionTrans d.H (inclusionInjection d.H ?_) j⟩
  intro a ha
  obtain ⟨n,hn,k'⟩ := all a ha
  obtain ⟨s,e⟩ := (gm.1.1 n).mp hn
  exact (hZ a).mpr ⟨n,s,e,((spec n s).mp ((em n s).mp e).2 a).mpr ⟨ha,k'⟩⟩

private theorem numbered (d : Data E C P R) (top : greatest E P R o)
    (i : Iteration E C P R Q S B I J) (h : antichain E I J D)
    (nu : NM U) (rev : ∀ x p, graphValue E U x p ↔ graphValue E D p x)
    (ch : forcedCcc E C P R Q S cw) :
    ∃ f, NM f ∧ F ![U,cw,Q] num (fun _ => f) o := by
  obtain ⟨f,nf,g⟩ := (Mixing.ground E d.H d.ac C P R d.ord d.V).2.1
    ![U,cw,Q] Fin.elim0 num o top.1 (ch o U top.1 nu (anti d i h rev))
  exact ⟨f,nf,by convert g using 1; funext j; fin_cases j; rfl⟩

/-- Work directly with the entire antichain as index set. Mixing supplies a
single name for the numbering, even if different witnesses work locally. -/
theorem ground : Specs.JointFoundations.FND02.Successor.ground_type.{w} := by
  intro A _ E H ac C N P R o Q S t B I J W cw ord top valid law w ck fac i cc ch D h
  let d : Data E C P R := ⟨H,ac,ord,valid⟩
  obtain ⟨U,nu,rev⟩ := reverseName d i h
  obtain ⟨f,nf,g⟩ := numbered d top i h nu rev ch
  apply count (o := o) (N := N) (f := f) (U := U) (cw := cw) (Q := Q) d cc w
  · intro a ha
    obtain ⟨p,x,k,hp,hx,_⟩ := (i.cond a).mp (h.1 _ ha)
    have mx : test E C.member P R x U p := by
      apply (valid.1.1 _ _ _).mpr
      intro q hq qp
      exact ⟨q,hq,d.refl hq,x,p,(rev _ _).mpr ⟨a,ha,k⟩,qp,d.selfEq hq x⟩
    obtain ⟨n,hn,r,hr,rp,c,hc,l⟩ := getNumber d law ck hp (i.names _ hx) mx
      ((d.goodF ![U,cw,Q] num (fun _ => f)).1 o p top.1 hp (top.2 p hp) g)
    exact ⟨n,hn,r,hr,p,x,c,k,rp,hc,l⟩
  rintro n a b q r ha hb ⟨hq,p,x,c,k,qp,hc,l⟩ ⟨hr,s,y,c',j,rs,hc',l'⟩ ⟨z,hz,zq,zr⟩
  have e := ((law.2.2.1 o).1 n).unique hc hc'
  subst c'
  have hp := (d.info i (h.1 _ ha) k).1
  obtain ⟨hs,hy,_⟩ := d.info i (h.1 _ hb) j
  exact collision d fac hz (d.tr hz hq hp zq qp) (d.tr hz hr hs zr rs) ha hb k j
    (sameNumber d hz (i.names _ hy)
      ((d.goodF ![U,cw,Q] ticket ![f,x,c]).1 q z hq hz zq l)
      ((d.goodF ![U,cw,Q] ticket ![f,y,c]).1 r z hr hz zr l')) i h

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "base" M:max => inner Vmem M

private theorem omegaUp {M W : ZFSet.{u}} [Nonempty ↥M] (tr : transSet Vmem M)
    (tw : transSet Vmem W) (sub : M ⊆ W) (H : modelsZF (base M))
    (w : ↥M) (hw : Omega.leastInductive (base M) w) :
    Omega.leastInductive (base W) ⟨w.val,sub w.property⟩ := by
  let j : ↥M → ↥W := fun a => ⟨a.val,sub a.property⟩
  have zero {a : ↥M} (e : Omega.voidSet (base M) a) : Omega.voidSet (base W) (j a) :=
    fun b h => e ⟨b.val,tr _ a.property _ h⟩ h
  have step {a b : ↥M} (e : Omega.nextSet (base M) a b) :
      Omega.nextSet (base W) (j a) (j b) := by
    intro c
    constructor
    · intro h
      rcases (e ⟨c.val,tr _ b.property _ h⟩).mp h with r|r
      · exact .inl r
      exact .inr (Subtype.ext (congrArg (fun a : ↥M => a.val) r))
    · rintro (h|rfl)
      · exact (e ⟨c.val,tr _ a.property _ h⟩).mpr (.inl h)
      exact (e a).mpr (.inr rfl)
  have ext {a b : ↥W} (e : ∀ c, (base W) c a ↔ (base W) c b) : a = b := by
    apply Subtype.ext
    apply ZFSet.ext
    intro c
    exact ⟨fun h => (e ⟨c,tw _ a.property _ h⟩).mp h,
      fun h => (e ⟨c,tw _ b.property _ h⟩).mpr h⟩
  constructor
  · obtain ⟨z,hz,e⟩ := hw.1.1
    refine ⟨⟨j z,hz,zero e⟩,?_⟩
    intro a ha
    obtain ⟨b,hb,k⟩ := hw.1.2 ⟨a.val,tr _ w.property _ ha⟩ ha
    exact ⟨j b,hb,step k⟩
  intro Z hZ a ha
  suffices ∀ x : ↥M, (base M) x w → (base W) (j x) Z from
    this ⟨a.val,tr _ w.property _ ha⟩ ha
  have wf : WellFounded (base M) := InvImage.wf (fun z : ↥M => z.val) ZFSet.mem_wf
  intro x
  induction x using wf.induction with
  | h x ih =>
    intro hx
    rcases ((omegaOrder _ H _ hw).2 x hx).2.2.1 with e|⟨y,hy,k⟩
    · obtain ⟨z,hz,v⟩ := hZ.1
      rwa [ext (a := j x) (b := z) (fun c => iff_of_false (zero e c) (v c))]
    obtain ⟨z,hz,v⟩ := hZ.2 _ (ih y ((k y).mpr (.inr rfl)) hy)
    rwa [ext (a := j x) (b := z) (fun c => (step k c).trans (v c).symm)]

section
variable {Y : Type w} [Nonempty Y] {T' : Y → Y → Prop} {G : Set A} {v : A → Y}

private theorem distinct (d : Data E C P R) (fac : Factor E C P R Q S t)
    (i : Iteration E C P R Q S B I J) (h : antichain E I J D)
    (view : View E C P R G T' v) (ha : E a D) (hb : E b D)
    (ka : Kp p x a) (kb : Kp q y b) (pg : p ∈ G) (qg : q ∈ G) (ne : a ≠ b) :
    v x ≠ v y ∧ incompatible T' (v Q) (v S) (v x) (v y) := by
  obtain ⟨hp,hx,m⟩ := d.info i (h.1 _ ha) ka
  have nx := i.names _ hx
  have ny := i.names _ (d.info i (h.1 _ hb) kb).2.1
  have no : incompatible T' (v Q) (v S) (v x) (v y) := by
    rintro ⟨u,mu,l,k⟩
    obtain ⟨z,nz,rfl⟩ := view.onto u
    obtain ⟨r,rg,mr⟩ := (view.memIff nz fac.carrier).mp mu
    obtain ⟨s,sg,ls⟩ := (view.orderIff fac nz nx).mp l
    obtain ⟨j,jg,kj⟩ := (view.orderIff fac nz ny).mp k
    obtain ⟨c,cg,cp,cq,cr,cs,cj⟩ := view.five d pg qg rg sg jg
    have incl := view.gen.1.1
    have hc := incl c cg
    exact ne (common d i h ha hb ka kb hc cp cq nz (d.down (incl _ rg) hc cr mr)
      (d.lower (incl _ sg) hc cs ls) (d.lower (incl _ jg) hc cj kj))
  have mx := (view.memIff nx fac.carrier).mpr ⟨p,pg,m⟩
  have l := view.reflexive fac mx
  exact ⟨fun e => no ⟨v x,mx,l,e ▸ l⟩,no⟩
end

theorem actual : Specs.JointFoundations.FND02.Successor.actual_type.{u} := by
  obtain ⟨C,_,_,hc⟩ := atomicForcing.{u+1}
  have cl : ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop), modelsZF E →
      ∀ P R, clauses E C P R := fun E H P R => (hc E H P R).2.1
  obtain ⟨_,_,atEq⟩ := atomicTruth.{u} C cl
  obtain ⟨N,_,hn⟩ := names.{u+1}
  obtain ⟨law,ev,ab⟩ := (hn (fun x y : ZFSet.{u} => x ∈ y)).2 ambient
  refine ⟨C,N,law,?_⟩
  intro M _ tr E H ac P R o Q S t B I J w cw pos
  have m := ((hn E).2 H).1
  have abs := ab M tr ((hn E).1.mpr ⟨m,fun a b => (pairExists E H a b).exists⟩)
  have na (x : ↥M) := (m.1 P x).symm.trans (abs.1 P x)
  have ok (X Y : ↥M) (ord : isPreorder E X Y) : Core.Mixing.valid E C X Y := by
    obtain ⟨a,_,b⟩ := (hc E H X Y).2.2 ord
    exact ⟨cl E H X Y,a,b⟩
  have valid := ok P R pos.1.1
  refine ⟨valid,m,?_⟩
  intro hw ck fac i cc ch
  refine ⟨ground E H ac C N P R o Q S t B I J w cw pos.1.1 pos.2 valid m hw ck fac i cc ch,?_⟩
  intro G gen
  have po := (ExternalGround.groundPoset M tr P R o).mp pos
  obtain ⟨W,ext,tw,sub,_⟩ := buildExtension law ev M tr m abs _ _ _ G P.property R.property po gen.1
  obtain ⟨ne,_,v,eq,view⟩ := modelView (C := C) law tr H P R Q fac.carrier G gen na
    (W := W) ext (by
      intro α n a b c e av bv φ
      obtain ⟨T,tz,ready⟩ := readySupport.{u} C φ
      have l : Laws C M := by
        intro X Y u p β k a ψ b
        have ord := FormulaTruth.preorder tr X Y u p
        have g := (ok X Y ord).2
        exact forcingLaws E X Y ord C g.1 g.2 Set.univ a ψ b
      exact truthTree tr l ((atEq M tr).1 H) law P R o.val G W po gen na ext a b av φ
        (ready M tr (fun σ h => H σ (tz h))) c e bv)
  let _ := ne
  refine ⟨W,ext,?_⟩
  intro D h
  let d : Data E C P R := ⟨H,ac,pos.1.1,valid⟩
  obtain ⟨U,nu,rev⟩ := reverseName d i h
  obtain ⟨f,nf,g⟩ := numbered d pos.2 i h nu rev ch
  have read (y) : (base W) y (v U) ↔
      ∃ p : ↥M, p.val ∈ G ∧ ∃ x, graphValue E D p x ∧ v x = y := by
    exact (view.eval U nu y).trans (exists_congr fun p => and_congr Iff.rfl (exists_congr fun x => and_congr (rev x p) Iff.rfl))
  have nx {p x a} (ha : E a D) (k : kuratowski E p x a) :=
    i.names x (d.info i (h.1 _ ha) k).2.1
  refine ⟨v Q,v S,v U,(eq _ fac.carrier _).mpr rfl,(eq _ fac.order _).mpr rfl,?_,?_,?_,?_⟩
  · intro y
    constructor
    · intro hy
      obtain ⟨p,hp,x,⟨a,ha,k⟩,l⟩ := (read ⟨y,tw _ (v U).property _ hy⟩).mp hy
      exact ⟨p,x,⟨a,ha,k⟩,hp,(eq x (nx ha k) _).mpr (congrArg (fun z : ↥W => z.val) l)⟩
    rintro ⟨p,x,⟨a,ha,k⟩,hp,l⟩
    rw [← (eq x (nx ha k) _).mp l]
    exact (read (v x)).mpr ⟨p,hp,x,⟨a,ha,k⟩,rfl⟩
  · constructor
    · intro y hy
      obtain ⟨p,hp,x,⟨a,ha,k⟩,rfl⟩ := (read y).mp hy
      exact (view.memIff (nx ha k) fac.carrier).mpr ⟨p,hp,(d.info i (h.1 _ ha) k).2.2⟩
    intro l r hl hr ne'
    obtain ⟨p,hp,x,⟨a,ha,k⟩,rfl⟩ := (read l).mp hl
    obtain ⟨q,hq,y,⟨b,hb,j⟩,rfl⟩ := (read r).mp hr
    apply (distinct d fac i h view ha hb k j hp hq ?_).2
    rintro rfl
    exact ne' (congrArg v (Data.unique H k j).2)
  · have ck' := (abs.2.1 o w cw).mp ck
    have nc := (na cw).mpr (ev.1 _ _ po.2.1 _ _ ck')
    have ew := (eq cw nc _).mp ((ev.2.2.1 _ _ _ _ po gen.1).1 _ _ ck')
    have ow : Omega.leastInductive (base W) (v cw) := by
      rw [show v cw = ⟨w.val,sub w.property⟩ from Subtype.ext ew]
      exact omegaUp tr tw sub H w hw
    obtain ⟨p,pg⟩ := view.gen.1.2.1
    have og := view.gen.1.2.2.1 _ pg o pos.2.1 (pos.2.2 _ (view.gen.1.1 _ pg))
    have j := (view.sound ![U,cw,Q] (fun _ : Fin 1 => f) (by
      intro a; fin_cases a; exact nu; exact nc; exact fac.carrier) (fun _ => nf) num).mpr ⟨o,og,g⟩
    have e : v ∘ ![U,cw,Q] = ![v U,v cw,v Q] := by funext a; fin_cases a <;> rfl
    rw [e] at j
    exact ⟨v cw,ow,v f,((number (base W) _ _ _ (v f)).mp j).2⟩
  intro a b p x q y ha hb k j pg qg ne' l r vl vr
  rw [← show v x = l from Subtype.ext ((eq _ (nx ha k) _).mp vl),
      ← show v y = r from Subtype.ext ((eq _ (nx hb j) _).mp vr)]
  exact distinct d fac i h view ha hb k j pg qg ne'


/-- Local test of the expanded ccc clause. The views can be taken in
countable transitive grounds, where there is a generic through every q. -/
theorem forcedCcc_of_views (d : Data E C P R) (fac : Factor E C P R Q S t)
    (nc : NM cw)
    (views : ∀ q, E q P → ∃ (G : Set A) (Y : Type w) (D : Y → Y → Prop) (v : A → Y),
      q ∈ G ∧ View E C P R G D v ∧ Omega.leastInductive D (v cw) ∧
      (∀ a b, (∀ c, D c a ↔ D c b) → a = b) ∧ ccc D (v Q) (v S)) :
    forcedCcc E C P R Q S cw := by
  intro p U hp nu ant
  let test := Tree.ex num
  let args := ![U,cw,Q]
  have good := d.goodF args test Fin.elim0
  apply (good.2.1 _ hp).mp
  intro q hq qp
  obtain ⟨G,Y,D,v,qg,h,hw,ext,cc⟩ := views q hq
  let _ : Nonempty Y := ⟨v U⟩
  have g := h.gen.1
  have pg := g.2.2.1 _ qg _ hp qp
  have chain : antichain D (v Q) (v S) (v U) := by
    constructor
    · intro a ha
      obtain ⟨x,nx,rfl⟩ := h.onto a
      obtain ⟨s,sg,m⟩ := (h.memIff nx nu).mp ha
      obtain ⟨r,rg,rp,rs⟩ := g.2.2.2 _ pg _ sg
      exact (h.memIff nx fac.carrier).mpr ⟨r,rg,(ant r (g.1 _ rg) rp).1 _ nx
        (d.down (g.1 _ sg) (g.1 _ rg) rs m)⟩
    rintro a b ha hb ne ⟨c,hc,l,k⟩
    obtain ⟨x,nx,rfl⟩ := h.onto a
    obtain ⟨y,ny,rfl⟩ := h.onto b
    obtain ⟨z,nz,rfl⟩ := h.onto c
    obtain ⟨a,ag,ma⟩ := (h.memIff nx nu).mp ha
    obtain ⟨b,bg,mb⟩ := (h.memIff ny nu).mp hb
    obtain ⟨c,cg,mc⟩ := (h.memIff nz fac.carrier).mp hc
    obtain ⟨s,sg,ls⟩ := (h.orderIff fac nz nx).mp l
    obtain ⟨j,jg,kj⟩ := (h.orderIff fac nz ny).mp k
    obtain ⟨u,ug,ua,ub,uc,us,uj⟩ := h.five d ag bg cg sg jg
    obtain ⟨r,rg,rp,ru⟩ := g.2.2.2 _ pg _ ug
    have hr := g.1 _ rg
    have below {m} (mg : m ∈ G) := d.tr hr (g.1 _ ug) (g.1 _ mg) ru
    exact ne ((h.eqIff nx ny).mpr ⟨r,rg,(ant r hr rp).2 x y z nx ny nz
      (d.down (g.1 _ ag) hr (below ag ua) ma) (d.down (g.1 _ bg) hr (below bg ub) mb)
      (d.down (g.1 _ cg) hr (below cg uc) mc) (d.lower (g.1 _ sg) hr (below sg us) ls)
      (d.lower (g.1 _ jg) hr (below jg uj) kj)⟩)
  obtain ⟨w',hw',f,inj⟩ := cc _ chain
  have ew := ext w' (v cw) (fun x => ⟨hw'.2 _ hw.1 x,hw.2 _ hw'.1 x⟩)
  subst w'
  have sem : ForcingSyntax.truth D (v ∘ args) test (v ∘ Fin.elim0) := by
    refine ⟨f,?_⟩
    rw [show v ∘ args = ![v U,v cw,v Q] by funext i; fin_cases i <;> rfl,
      show Fin.snoc (α := fun _ => Y) (v ∘ Fin.elim0) f = (fun _ : Fin 1 => f) by
        funext i; fin_cases i; rfl]
    exact (number D _ _ _ _).mpr ⟨chain.1,inj⟩
  obtain ⟨s,sg,k⟩ := (h.sound args Fin.elim0 (by
    intro i; fin_cases i; exact nu; exact nc; exact fac.carrier)
    (fun i => Fin.elim0 i) test).mp sem
  obtain ⟨r,rg,rq,rs⟩ := g.2.2.2 _ qg _ sg
  exact ⟨r,g.1 _ rg,rq,good.1 s r (g.1 _ sg) (g.1 _ rg) rs k⟩
end JointFoundations.FND02.Successor
