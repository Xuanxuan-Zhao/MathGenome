import Mathlib.Tactic.FinCases
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.HomogeneousModels
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language JointFoundations.FND02
open JointFoundations.FND02.Core JointFoundations.FND02.Core.ClassRec
open JointFoundations.FND02.Core.Los JointFoundations.FND02.Core.Omega
namespace PC2D1.FND06.HomogeneousModels
open Homogeneity
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
universe u
noncomputable section
variable {V : Type u} [Nonempty V] {E : V → V → Prop}
variable {I U η g a h b : V} {R : V → V → Prop}
set_option maxHeartbeats 1200000

structure Stage (E : V → V → Prop) (η I U : V) (R : V → V → Prop) : Prop where
  ultra : Core.powerUltrafilter E I U
  cc : Core.countablyComplete E I U
  graph : ∀ {g a}, R g a → graphOn E g I
  ord : ordinary E I U {a | ∃ g, R g a} R
  trans : Core.transitiveTarget E {a | ∃ g, R g a}
  const : ∀ x, ∃ g y, R g y ∧ (∀ i, E i I → graphValue E g i x) ∧ (E x η → y = x)

def raw (E : V → V → Prop) (s q : Rel 2) (I U g a : V) :=
  ∃ A, instanceRel E s (Scott.params I U) g A ∧ instanceRel E q (Scott.params I U) A a

/-- Use the uniform Scott assignment and the set-like class collapse from FND02-D02-03.
The bijection transports pointwise truth to ambient membership. -/
theorem stages (Z : SetTheory.models E Core.ZFC) (unc : Core.uncountableInitialOrdinal E η) :
    ∃ s q, ∀ I U, Core.powerUltrafilter E I U → Core.kappaComplete E η I U →
      Stage E η I U (raw E s q I U) := by
  have H : modelsZF E := fun σ h => Z σ ((memZFC σ).mpr (.inr h))
  obtain ⟨r,s,t,d,B,q,J,build⟩ := ultrapowers.{u}.2
  refine ⟨s,q,?_⟩
  intro I U ul comp
  have cc := measureCountable E H η I U unc comp
  obtain ⟨_,l,dom,_,_,collapse⟩ := build E Z I U ul
  obtain ⟨_,_,iso,_,j,emb,_,cst,_⟩ := collapse cc
  have fix := (measureEmbedding E H (Z _ ((memZFC _).mpr (.inl rfl))) η I U unc ul comp
    _ _ _ _ _ _ j l dom iso emb cst).1
  let S := instanceRel E s (Scott.params I U)
  let T := instanceRel E t (Scott.params I U)
  let F := instanceRel E q (Scott.params I U)
  let A := {x : V // ∃ g, S g x}
  let M : Set V := {a | ∃ g, raw E s q I U g a}
  obtain ⟨tr,src,tot,ran,inj,pres⟩ := iso
  have rangeF (y) : y ∈ M ↔ ∃ x, F x y := by
    constructor
    · rintro ⟨g,x,_,h⟩
      exact ⟨x,h⟩
    · rintro ⟨x,h⟩
      obtain ⟨g,hg⟩ := (dom x).mp (src _ _ h)
      exact ⟨g,x,hg,h⟩
  have gr {g a} (h : raw E s q I U g a) : graphOn E g I := by
    obtain ⟨x,hx,_⟩ := h
    exact ((l.1 _ _).mp hx).1
  refine ⟨ul,cc,fun h => gr h,⟨?_,fun _ _ => gr,fun _ => Iff.rfl,?_⟩,?_,?_⟩
  · intro g
    constructor
    · intro hg
      obtain ⟨x,hx,ux⟩ := l.2.1 g hg
      obtain ⟨y,hy,uy⟩ := tot x ((dom x).mpr ⟨g,hx⟩)
      refine ⟨y,⟨x,hx,hy⟩,?_⟩
      rintro z ⟨w,hw,hz⟩
      exact uy z (ux w hw ▸ hz)
    · rintro ⟨a,h,_⟩
      exact gr h
  · intro k p g a v ha hv
    have ex (x : A) : ∃ y : M, F x.val y.val := by
      obtain ⟨y,h,_⟩ := tot _ ((dom _).mpr x.property)
      exact ⟨⟨y,(rangeF _).mpr ⟨_,h⟩⟩,h⟩
    choose c hc using ex
    have bij : Function.Bijective c := by
      constructor
      · intro x y e
        exact Subtype.ext (inj _ _ _ (hc x) (by rw [e]; exact hc y))
      · intro y
        obtain ⟨x,hx⟩ := (rangeF _).mp y.property
        let z : A := ⟨x,(dom _).mp (src x _ hx)⟩
        exact ⟨z,Subtype.ext ((tot _ (src x _ hx)).unique (hc z) hx)⟩
    unfold raw at ha
    choose x hx fx using ha
    let w : Fin k → A := fun i => ⟨x i,g i,hx i⟩
    have e : a = c ∘ w := funext fun i => Subtype.ext
      ((tot _ (src _ _ (fx i))).unique (fx i) (hc (w i)))
    rw [e]
    exact (UP.isoTruth (fun x y : A => T x.val y.val) (fun x y : M => E x.val y.val)
      c bij (fun x y => pres _ _ _ _ (hc x) (hc y)) p w).symm.trans
      ((classLos E Z I U ul _ _ _ l).1 p g w v hx hv)
  · intro x y xy hy
    exact (rangeF _).mpr ((ran _).mp (tr _ ((ran _).mpr ((rangeF _).mp hy)) _ xy))
  · intro x
    obtain ⟨g,A,_,v,sx,fx⟩ := cst x
    exact ⟨g,_,⟨A,sx,fx⟩,v,fix x⟩

abbrev carrier (R : V → V → Prop) : Set V := {a | ∃ g, R g a}
namespace Stage
variable (L : Stage E η I U R)
include L

theorem total (hg : graphOn E g I) : ∃! a, R g a := (L.ord.1 g).mp hg

theorem full {P : V → Prop} (p : ∀ i, E i I → P i) : Scott.test E I U P :=
  ⟨I,L.ultra.1.1.2.1,fun i => ⟨fun h => ⟨h,p i h⟩,And.left⟩⟩

theorem somePoint {P : V → Prop} (t : Scott.test E I U P) : ∃ i, E i I ∧ P i := by
  obtain ⟨B,hB,r⟩ := t
  obtain ⟨i,hi⟩ := L.ultra.1.2 B hB
  exact ⟨i,(r i).mp hi⟩

theorem pairTruth (x : R g a) (y : R h b) (p : TupleForm 2) :
    inside E (carrier R) p ![⟨a,g,x⟩,⟨b,h,y⟩] ↔
    Scott.test E I U (fun i => truth E p ![atG E g i,atG E h i]) := by
  apply L.ord.2.2.2 p ![g,h]
  · intro i
    fin_cases i
    · exact x
    · exact y
  · intro i hi j
    fin_cases j
    · exact readG (L.graph x) hi
    · exact readG (L.graph y) hi

theorem eqTest (x : R g a) (y : R h b) :
    a = b ↔ Scott.test E I U (fun i => atG E g i = atG E h i) :=
  (Subtype.ext_iff (a1 := (⟨a,g,x⟩ : carrier R)) (a2 := ⟨b,h,y⟩)).symm.trans
    (L.pairTruth x y (Core.eq 0 1))

theorem memTest (x : R g a) (y : R h b) :
    E a b ↔ Scott.test E I U (fun i => E (atG E g i) (atG E h i)) :=
  L.pairTruth x y (Core.mem 0 1)

theorem model (Z : SetTheory.models E Core.ZFC) :
    SetTheory.transitiveModel E (carrier R) Core.ZFC := by
  obtain ⟨g,y,r,_⟩ := L.const (Classical.arbitrary V)
  refine ⟨⟨y,g,r⟩,fun _ _ h => L.trans h,?_⟩
  intro σ hs
  let p : TupleForm 0 := Formula.relabel Empty.elim σ
  have t := (L.ord.2.2.2 p Fin.elim0 Fin.elim0 (fun _ => Fin.elim0)
    (fun i => i.elim0) (fun _ _ i => i.elim0)).mpr
    (L.full fun _ _ => by
      let _ := Core.interpret E
      simpa only [truth,p,Formula.realize_relabel,Subsingleton.elim (Fin.elim0 ∘ Empty.elim : Empty → V) default]
        using (show truth E σ default from Z σ hs))
  let _ := Core.interpret (fun a b : carrier R => E a.val b.val)
  simpa only [Core.inside,truth,p,Formula.realize_relabel,
    Subsingleton.elim (Fin.elim0 ∘ Empty.elim : Empty → carrier R) default] using t
end Stage

variable {α : Type}
theorem relDef (p : Rel 2) {i u x y : (α → V) → V}
    (di : DT E i) (du : DT E u) (dx : DT E x) (dy : DT E y) :
    DP E fun v => instanceRel E p (Scott.params (i v) (u v)) (x v) (y v) := by
  apply di.bind (R := fun v a => instanceRel E p (Scott.params a (u v)) (x v) (y v))
  apply (du.ren some).bind (R := fun v b =>
    instanceRel E p (Scott.params (v none) b) (x (v ∘ some)) (y (v ∘ some)))
  apply ((dx.ren some).ren some).bind (R := fun v c =>
    instanceRel E p (Scott.params (v (some none)) (v none)) c (y ((v ∘ some) ∘ some)))
  apply (((dy.ren some).ren some).ren some).bind (R := fun v d =>
    instanceRel E p (Scott.params (v (some (some none))) (v (some none))) (v none) d)
  let f : Option (Option (Fin 2)) → Option (Option (Option (Option α))) ⊕ Empty :=
    fun j => .inl (j.elim none (fun k => k.elim (some none)
      (Scott.params (some (some (some none))) (some (some none)))))
  let _ := Core.interpret E
  refine ⟨Empty,inferInstance,Empty.elim,Formula.relabel f p,?_⟩
  intro v
  simp only [instanceRel,Core.satisfies,Formula.realize_relabel]
  apply Iff.of_eq
  apply congrArg (Formula.Realize _)
  funext j
  rcases j with (_|(_|j))
  · rfl
  · rfl
  · fin_cases j <;> rfl

local macro "defineP" : tactic =>
  `(tactic| (repeat' first | apply DP.both | apply DP.iffD | apply DP.impD | apply DP.orD |     apply DP.notD | apply exD | apply allD | apply seqD | apply onD | apply valD |     apply relDef | apply memD | apply eqD | apply constD | apply atD | apply varD))

variable {X γ ω T μ n m s t r i k J W : V}
theorem domainEq (H : modelsZF E) (p : graphOn E s n) (q : graphOn E s m) : n = m :=
  extSet H fun i => (p.1.1 i).trans (q.1.1 i).symm

omit [Nonempty V] in
theorem valueSub (p : setIncl E s t) (x : graphValue E s i a) : graphValue E t i a :=
  ⟨_,p _ x.choose_spec.1,x.choose_spec.2⟩

theorem domSub (p : graphOn E s n) (q : graphOn E t m) (l : setIncl E s t) :
    setIncl E n m :=
  fun i hi => (q.1.1 i).mpr ⟨_,valueSub l (readG p hi)⟩

theorem uniqueCut (H : modelsZF E) (p : graphOn E t m) (x : cut E t n s) (y : cut E t n r) :
    s = r := graphExt H x.1 y.1 fun _ hi =>
  (readEq p (valueSub x.2 (readG x.1 hi))).symm.trans (readEq p (valueSub y.2 (readG y.1 hi)))

theorem existsCut (H : modelsZF E) (p : graphOn E t m) (l : setIncl E n m) :
    ∃! s, cut E t n s := by
  obtain ⟨s,hs,e⟩ := makeGraph H n (fun i a => graphValue E t i a)
    (by unfold Binary; defineP) (fun i hi => p.1.2 i (l _ hi))
  have sub : setIncl E s t := by
    intro z hz
    obtain ⟨i,hi,a,ha⟩ := hs.2 _ hz
    obtain ⟨w,hw,pw⟩ := ((e i a).mp ⟨z,hz,ha⟩).2
    rwa [(pairExists E H i a).unique ha pw]
  exact ⟨s,⟨hs,sub⟩,fun _ h => uniqueCut H p h ⟨hs,sub⟩⟩

theorem seqCut (p : finiteSeq E X m t) (x : cut E t n s) : finiteSeq E X n s :=
  ⟨x.1,fun i a h => p.2 i a (valueSub x.2 h)⟩

structure System (E : V → V → Prop) (ω X γ T η μ : V) where
  par : parameters E ω X γ T η
  data : filterData E ω X γ T η μ
  d : V
  words : ∀ s, E s d ↔ word E ω X s
  mu : graphOn E μ d
  S : Rel 2
  Q : Rel 2
  build : ∀ I U, Core.powerUltrafilter E I U → Core.kappaComplete E η I U →
      Stage E η I U (raw E S Q I U)

namespace System
variable (C : System E ω X γ T η μ)

include C
theorem zf : modelsZF E := fun σ h => C.par.1 σ ((memZFC σ).mpr (.inr h))
theorem ac : Core.satisfies E Core.choiceAx default := C.par.1 _ ((memZFC _).mpr (.inl rfl))
theorem omegaSet : leastInductive E ω := C.par.2.1

def index (_C : System E ω X γ T η μ) (s n I : V) := E n ω ∧ finiteSeq E X n s ∧ ∀ i, E i I ↔ finiteSeq E γ n i
def Uat (_C : System E ω X γ T η μ) (s : V) := atG E μ s
def rep (s g a : V) := ∃ n I, C.index s n I ∧
  raw E C.S C.Q I (C.Uat s) g a
def M (s : V) := carrier (C.rep s)

include C
theorem idx (hs : word E ω X s) : ∃ n I, C.index s n I := by
  obtain ⟨n,hn,h⟩ := hs
  obtain ⟨I,hi,_⟩ := ((finiteSequences E C.zf ω C.omegaSet γ).2 n hn).1
  exact ⟨n,I,hn,h,hi⟩

theorem idxUniq (x : C.index s n I) (y : C.index s m J) : n = m ∧ I = J := by
  obtain rfl := domainEq C.zf x.2.1.1 y.2.1.1
  exact ⟨rfl,extSet C.zf fun i => (x.2.2 i).trans (y.2.2 i).symm⟩

theorem wordOf (x : C.index s n I) : word E ω X s := ⟨n,x.1,x.2.1⟩
theorem getU (x : C.index s n I) : graphValue E μ s (C.Uat s) :=
  readG C.mu ((C.words _).mpr (C.wordOf x))

theorem stage (x : C.index s n I) : Stage E η I (C.Uat s) (C.rep s) := by
  have e : C.rep s = raw E C.S C.Q I (C.Uat s) := by
    funext g a
    apply propext
    refine ⟨?_,fun h => ⟨n,I,x,h⟩⟩
    rintro ⟨m,J,y,h⟩
    obtain ⟨rfl,rfl⟩ := C.idxUniq x y
    exact h
  rw [e]
  obtain ⟨J,hJ,u,k⟩ := (C.data.2 n x.1 s x.2.1 _ (C.getU x)).1
  have eq : I = J := extSet C.zf fun i => (x.2.2 i).trans (hJ i).symm
  subst J
  exact C.build _ _ u k

theorem project (x : C.index s n I) (y : C.index t m J) (st : setIncl E s t) :
    pushes E γ n m (C.Uat s) (C.Uat t) := by
  rcases (omegaOrder E C.zf ω C.omegaSet).2 m y.1 |>.2.2.2.1 n x.1 with l|e|l
  · exact (C.data.2 m y.1 t y.2.1 _ (C.getU y)).2.2 n l s ⟨x.2.1.1,st⟩ _ (C.getU x)
  · subst m
    have e := uniqueCut C.zf y.2.1.1 (show cut E t n s from ⟨x.2.1.1,st⟩)
      (show cut E t n t from ⟨y.2.1.1,fun _ h => h⟩)
    subst t
    intro B hB
    have uniq (D) : (∀ v, E v D ↔ finiteSeq E γ n v ∧ ∃ r, cut E v n r ∧ E r B) ↔ D = B := by
      have p (v) : (finiteSeq E γ n v ∧ ∃ r, cut E v n r ∧ E r B) ↔ E v B := by
        refine ⟨?_,fun h => ⟨hB _ h,v,⟨(hB _ h).1,fun _ h => h⟩,h⟩⟩
        rintro ⟨hv,r,hr,rb⟩
        rwa [← uniqueCut C.zf hv.1 hr (show cut E v n v from ⟨hv.1,fun _ h => h⟩)]
      exact ⟨fun h => extSet C.zf fun v => (h v).trans (p v),by rintro rfl; exact fun v => (p v).symm⟩
    simp only [uniq,exists_eq_right]
  · exact ((omegaOrder E C.zf ω C.omegaSet).2 m y.1).2.1
      (domSub x.2.1.1 y.2.1.1 st _ l) |>.elim

def pull (E : V → V → Prop) (n g h : V) :=
  ∀ i z, graphValue E h i z → ∃ r, cut E i n r ∧ graphValue E g r z

theorem liftGraph (x : C.index s n I) (y : C.index t m J) (st : setIncl E s t)
    (hg : graphOn E g I) : ∃ h, graphOn E h J ∧ pull E n g h := by
  let P := fun i z => ∃ r, cut E i n r ∧ graphValue E g r z
  have ex (i) (hi : E i J) : ∃! z, P i z := by
    have d := (y.2.2 i).mp hi
    obtain ⟨r,hr,u⟩ := existsCut C.zf d.1 (domSub x.2.1.1 y.2.1.1 st)
    have ri := (x.2.2 r).mpr (seqCut d hr)
    refine ⟨_,⟨r,hr,readG hg ri⟩,?_⟩
    rintro z ⟨w,hw,hz⟩
    exact (readEq hg (u w hw ▸ hz : graphValue E g r z)).symm
  obtain ⟨h,hh,val⟩ := makeGraph C.zf J P (by unfold Binary P cut setIncl; defineP) ex
  exact ⟨h,hh,fun i z v => ((val i z).mp v).2⟩

theorem evalPull (y : C.index t m J) (hg : graphOn E g I) (hh : graphOn E h J)
    (p : pull E n g h) (hi : E i J) (hr : cut E i n r) :
    atG E h i = atG E g r := by
  obtain ⟨w,hw,v⟩ := p _ _ (readG hh hi)
  obtain rfl := uniqueCut C.zf ((y.2.2 i).mp hi).1 hr hw
  exact (readEq hg v).symm

theorem transfer (x : C.index s n I) (y : C.index t m J) (st : setIncl E s t)
    {l} (p : TupleForm l) (v : Fin l → C.M s) (w : Fin l → C.M t)
    (G H : Fin l → V) (hg : ∀ i, C.rep s (G i) (v i).val)
    (hh : ∀ i, C.rep t (H i) (w i).val) (ph : ∀ i, pull E n (G i) (H i)) :
    Core.inside E (C.M s) p v ↔ Core.inside E (C.M t) p w := by
  let u := fun i j => atG E (G j) i
  let z := fun i j => atG E (H j) i
  have gv := fun i hi j => readG ((C.stage x).graph (hg j)) (x := i) hi
  have hw := fun i hi j => readG ((C.stage y).graph (hh j)) (x := i) hi
  obtain ⟨B,hB⟩ := Los.separate C.zf p G u (fun j => (C.stage x).graph (hg j)) gv
  have eq (i) (hi : E i J) (r) (hr : cut E i n r) :
      (∃ r, cut E i n r ∧ E r B) ↔ truth E p (z i) := by
    have d := (y.2.2 i).mp hi
    have e : z i = u r := funext fun j => C.evalPull y ((C.stage x).graph (hg j))
      ((C.stage y).graph (hh j)) (ph j) hi hr
    rw [e]
    refine ⟨?_,fun a => ⟨r,hr,(hB r).mpr ⟨(x.2.2 _).mpr (seqCut d hr),a⟩⟩⟩
    rintro ⟨a,ha,ab⟩
    obtain rfl := uniqueCut C.zf d.1 hr ha
    exact ((hB _).mp ab).2
  refine ((C.stage x).ord.2.2.2 p G v u hg gv).trans (Iff.trans ?_ ((C.stage y).ord.2.2.2 p H w z hh hw).symm)
  have left : Scott.test E I (C.Uat s) (fun i => truth E p (u i)) ↔ E B (C.Uat s) := by
    refine ⟨?_,fun h => ⟨B,h,hB⟩⟩
    rintro ⟨D,hD,d⟩
    rwa [← show D = B from extSet C.zf fun i => (d i).trans (hB i).symm]
  rw [left,C.project x y st B (fun i h => (x.2.2 i).mp ((hB i).mp h).1)]
  apply exists_congr
  intro D
  apply and_congr_right'
  apply forall_congr'
  intro i
  rw [← y.2.2 i]
  apply iff_congr Iff.rfl
  apply and_congr_right
  intro hi
  obtain ⟨r,hr,_⟩ := existsCut C.zf ((y.2.2 i).mp hi).1 (domSub x.2.1.1 y.2.1.1 st)
  exact eq i hi r hr

def mapRel (s t a b : V) := ∃ n g h, graphOn E s n ∧ C.rep s g a ∧ C.rep t h b ∧ pull E n g h
def j (s t a : V) : V := open Classical in
  if e : ∃ b, C.mapRel s t a b then e.choose else a

theorem uniqueMap (x : C.index s n I) (y : C.index t m J) (st : setIncl E s t)
    {c} (hb : C.mapRel s t a b) (hc : C.mapRel s t a c) : b = c := by
  obtain ⟨k,g,h,sk,ga,hb,p⟩ := hb
  obtain ⟨l,f,d,sl,fa,dc,q⟩ := hc
  obtain rfl := domainEq C.zf x.2.1.1 sk
  obtain rfl := domainEq C.zf x.2.1.1 sl
  have eq := C.transfer x y st (Core.eq (0 : Fin 2) 1)
    ![⟨a,g,ga⟩,⟨a,f,fa⟩] ![⟨b,h,hb⟩,⟨c,d,dc⟩] ![g,f] ![h,d]
    (by intro i; fin_cases i; exact ga; exact fa)
    (by intro i; fin_cases i; exact hb; exact dc)
    (by intro i; fin_cases i; exact p; exact q)
  exact congrArg Subtype.val (eq.mp rfl)

theorem mapEq (x : C.index s n I) (y : C.index t m J) (st : setIncl E s t)
    (hb : C.mapRel s t a b) : C.j s t a = b := by
  have e : ∃ b, C.mapRel s t a b := ⟨b,hb⟩
  rw [j,dite_eq_left e]
  exact C.uniqueMap x y st e.choose_spec hb

theorem liftRep (x : C.index s n I) (y : C.index t m J) (st : setIncl E s t)
    (ga : C.rep s g a) : ∃ h, C.rep t h (C.j s t a) ∧ pull E n g h := by
  obtain ⟨h,hh,p⟩ := C.liftGraph x y st ((C.stage x).graph ga)
  obtain ⟨b,hb,_⟩ := (C.stage y).total hh
  rw [C.mapEq x y st (show C.mapRel s t a b from ⟨_,_,_,x.2.1.1,ga,hb,p⟩)]
  exact ⟨h,hb,p⟩

theorem elem (x : C.index s n I) (y : C.index t m J) (st : setIncl E s t) :
    embedding E (C.M s) (C.M t) (C.j s t) := by
  refine ⟨?_,?_⟩
  · rintro a ⟨g,hg⟩
    obtain ⟨h,r,_⟩ := C.liftRep x y st hg
    exact ⟨h,r⟩
  · intro l p v
    choose G hg using (fun i => (v i).property : ∀ i, ∃ g, C.rep s g (v i).val)
    choose H hh ph using fun i => C.liftRep x y st (hg i)
    exact C.transfer x y st p v _ G H hg hh ph

theorem identity (x : C.index s n I) (ha : a ∈ C.M s) : C.j s s a = a := by
  obtain ⟨g,hg⟩ := ha
  refine C.mapEq x x (fun _ h => h) ⟨n,g,g,x.2.1.1,hg,hg,?_⟩
  intro i z v
  have hi := (x.2.2 i).mp ((((C.stage x).graph hg).1.1 i).mpr ⟨z,v⟩)
  exact ⟨i,⟨hi.1,fun _ h => h⟩,v⟩

theorem comp (x : C.index s n I) (y : C.index t m J) (z : C.index r k W)
    (st : setIncl E s t) (tr : setIncl E t r) (ha : a ∈ C.M s) :
    C.j t r (C.j s t a) = C.j s r a := by
  obtain ⟨g,hg⟩ := ha
  obtain ⟨h,hh,p⟩ := C.liftRep x y st hg
  obtain ⟨d,hd,q⟩ := C.liftRep y z tr hh
  symm
  refine C.mapEq x z (fun i hi => tr i (st i hi)) ⟨n,g,d,x.2.1.1,hg,hd,?_⟩
  intro i a v
  obtain ⟨w,hw,u⟩ := q _ _ v
  obtain ⟨b,hb,l⟩ := p _ _ u
  exact ⟨b,⟨hb.1,fun i hi => hw.2 i (hb.2 i hi)⟩,l⟩

theorem fixed (x : C.index s n I) (y : C.index t m J) (st : setIncl E s t)
    (ha : E a η) : a ∈ C.M s ∧ C.j s t a = a := by
  obtain ⟨g,b,hg,v,f⟩ := (C.stage x).const a
  obtain ⟨h,c,hh,w,d⟩ := (C.stage y).const a
  obtain rfl := f ha
  obtain rfl := d ha
  refine ⟨⟨g,hg⟩,C.mapEq x y st ⟨n,g,h,x.2.1.1,hg,hh,?_⟩⟩
  intro i z l
  have hi := (((C.stage y).graph hh).1.1 i).mpr ⟨_,l⟩
  have e := (((C.stage y).graph hh).1.2 i hi).unique l (w i hi)
  obtain rfl := e
  have a := (y.2.2 i).mp hi
  obtain ⟨r,hr,_⟩ := existsCut C.zf a.1 (domSub x.2.1.1 y.2.1.1 st)
  exact ⟨r,hr,v _ ((x.2.2 r).mpr (seqCut a hr))⟩

def seed (s a : V) := ∃ g, C.rep s g a ∧ ∀ i z, graphValue E g i z → z = i

theorem seedUnique (x : C.index s n I) : ∃! a, C.seed s a := by
  obtain ⟨g,hg,v⟩ := makeGraph C.zf I (fun i z => z = i) (by unfold Binary; defineP)
    (fun i _ => ⟨i,rfl,fun _ h => h⟩)
  obtain ⟨a,ga,_⟩ := (C.stage x).total hg
  refine ⟨a,⟨g,ga,fun i z h => ((v i z).mp h).2⟩,?_⟩
  rintro b ⟨h,hb,p⟩
  apply ((C.stage x).eqTest hb ga).mpr
  exact (C.stage x).full fun i hi => (p i _ (readG ((C.stage x).graph hb) hi)).trans
    (readEq hg ((v i i).mpr ⟨hi,rfl⟩)).symm

omit C in
theorem rawD (p q : Rel 2) {f g h k : (α → V) → V}
    (df : DT E f) (dg : DT E g) (dh : DT E h) (dk : DT E k) :
    DP E fun v => raw E p q (f v) (g v) (h v) (k v) := by
  unfold raw
  apply exD
  exact (relDef p (df.ren some) (dg.ren some) (dh.ren some) (varD none)).both
    (relDef q (df.ren some) (dg.ren some) (varD none) (dk.ren some))

theorem repD {f g h : (α → V) → V} (df : DT E f) (dg : DT E g) (dh : DT E h) :
    DP E fun v => C.rep (f v) (g v) (h v) := by
  unfold rep index Uat
  apply exD
  apply exD
  apply DP.both
  · apply DP.both (memD (varD _) (constD _))
    apply DP.both (seqD (constD _) (varD _) ((df.ren some).ren some))
    defineP
  · exact rawD _ _ (varD _) (atD (constD _) ((df.ren some).ren some))
      ((dg.ren some).ren some) ((dh.ren some).ren some)

local macro "formP" : tactic =>
  `(tactic| (repeat' first | apply DP.both | apply DP.iffD | apply DP.impD | apply DP.orD | apply DP.notD | apply repD | apply exD | apply allD | apply seqD | apply onD | apply valD | apply memD | apply eqD | apply constD | apply atD | apply varD))

theorem seeds : ∃ f, graphOn E f C.d ∧ ∀ s a, graphValue E f s a ↔ E s C.d ∧ C.seed s a := by
  apply makeGraph C.zf C.d C.seed
  · unfold Binary seed
    formP
  · intro s hs
    obtain ⟨n,I,x⟩ := C.idx ((C.words _).mp hs)
    exact C.seedUnique x

theorem emptyStage {e} (x : C.index e e I) (he : voidSet E e) :
    ∀ a, ∃ g, C.rep e g a ∧ ∀ i, E i I → graphValue E g i a := by
  let P := fun a => ∃ g, C.rep e g a ∧ ∀ i, E i I → graphValue E g i a
  have one (i) (hi : E i I) : i = e := graphExt C.zf ((x.2.2 i).mp hi).1 x.2.1.1
    fun j hj => (he j hj).elim
  intro a
  obtain ⟨_,B,_,_,tr,ab,_⟩ := singletonClosure E C.zf a
  refine internalInduction C.zf B P (by unfold Unary P; formP) ?_ a ab
  intro b hb ih
  have L := C.stage x
  obtain ⟨g,y,r,v,_⟩ := L.const b
  suffices y = b by subst y; exact ⟨g,r,v⟩
  apply extSet C.zf
  intro z
  constructor
  · intro h
    obtain ⟨f,hf⟩ := L.trans h (show y ∈ carrier (C.rep e) from ⟨g,r⟩)
    obtain ⟨i,hi,l⟩ := L.somePoint ((L.memTest hf r).mp h)
    rw [readEq (L.graph r) (v i hi)] at l
    obtain ⟨d,hd,w⟩ := ih _ l (tr b hb _ l)
    have eq := (L.eqTest hf hd).mpr (L.full fun j hj =>
      (congrArg (atG E f) ((one j hj).trans (one i hi).symm)).trans
        (readEq (L.graph hd) (w j hj)).symm)
    rwa [eq]
  · intro h
    obtain ⟨f,hf,w⟩ := ih _ h (tr b hb _ h)
    apply (L.memTest hf r).mpr
    apply L.full
    intro i hi
    rwa [readEq (L.graph hf) (w i hi),readEq (L.graph r) (v i hi)]

omit C in
theorem pairD {f g h : (α → V) → V} (df : DT E f) (dg : DT E g) (dh : DT E h) :
    DP E fun v => kuratowski E (f v) (g v) (h v) := by
  apply df.bind (R := fun v a => kuratowski E a (g v) (h v))
  apply (dg.ren some).bind (R := fun v b => kuratowski E (v none) b (h (v ∘ some)))
  apply ((dh.ren some).ren some).bind (R := fun v c => kuratowski E (v (some none)) (v none) c)
  unfold kuratowski twoSet
  defineP

def key (b k : V) := ∃ s t a p, E s C.d ∧ E t C.d ∧ setIncl E s t ∧ E a b ∧
  (∃ g, C.rep s g a) ∧ kuratowski E s t p ∧ kuratowski E p a k

def output (k y : V) := ∃ s t a p, kuratowski E s t p ∧ kuratowski E p a k ∧ C.mapRel s t a y

local macro "codeP" : tactic =>
  `(tactic| (repeat' first | apply DP.both | apply DP.iffD | apply DP.impD | apply DP.orD | apply DP.notD | apply repD | apply pairD | apply exD | apply allD | apply seqD | apply onD | apply valD | apply memD | apply eqD | apply constD | apply atD | apply varD))

/-- Separate valid keys from (words × words) × b and apply Replacement
to the definable operation of pulling a representative back along restriction. -/
theorem coded : restrictions E ω X C.M C.j := by
  intro b
  obtain ⟨D,hD,_⟩ := existsProduct E C.zf C.d C.d
  obtain ⟨A,hA,_⟩ := existsProduct E C.zf D b
  obtain ⟨K,hK⟩ := sep C.zf A (C.key b) (by unfold Unary key setIncl; codeP)
  have out {s t a p k} (hs : E s C.d) (ht : E t C.d) (st : setIncl E s t)
      (ha : a ∈ C.M s) (hp : kuratowski E s t p) (hk : kuratowski E p a k) (z) :
      C.output k z ↔ z = C.j s t a := by
    obtain ⟨n,I,x⟩ := C.idx ((C.words _).mp hs)
    obtain ⟨m,J,y⟩ := C.idx ((C.words _).mp ht)
    constructor
    · rintro ⟨s',t',a',p',hp',hk',h⟩
      obtain ⟨rfl,rfl⟩ := (pairEquality E C.zf _ _ _ _ _ _ hk hk').mp rfl
      obtain ⟨rfl,rfl⟩ := (pairEquality E C.zf _ _ _ _ _ _ hp hp').mp rfl
      exact (C.mapEq x y st h).symm
    · rintro rfl
      obtain ⟨g,hg⟩ := ha
      obtain ⟨h,r,l⟩ := C.liftRep x y st hg
      exact ⟨_,_,_,_,hp,hk,n,g,h,x.2.1.1,hg,r,l⟩
  have tot (k) (h : E k K) : ∃! z, C.output k z := by
    obtain ⟨s,t,a,p,hs,ht,st,_,ha,hp,hk⟩ := ((hK _).mp h).2
    exact ⟨_,(out hs ht st ha hp hk _).mpr rfl,fun z => (out hs ht st ha hp hk z).mp⟩
  obtain ⟨G,hG,v⟩ := makeGraph C.zf K C.output
    (by unfold Binary output mapRel pull cut setIncl; codeP) tot
  refine ⟨G,fun p => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨k,hk,z,hz⟩ := hG.2 p h
    obtain ⟨s,t,a,q,hs,ht,st,ab,ha,hq,r⟩ := ((hK _).mp hk).2
    have e := (out hs ht st ha hq r z).mp (((v k z).mp ⟨p,h,hz⟩).2)
    exact ⟨s,t,a,q,k,(C.words _).mp hs,(C.words _).mp ht,st,ab,ha,hq,r,e ▸ hz⟩
  · rintro ⟨s,t,a,q,k,hs,ht,st,ab,ha,hq,r,l⟩
    have ds := (C.words _).mpr hs
    have dt := (C.words _).mpr ht
    have hk := (hK k).mpr ⟨(hA k).mpr ⟨q,(hD q).mpr ⟨s,ds,t,dt,hq⟩,a,ab,r⟩,
      s,t,a,q,ds,dt,st,ab,ha,hq,r⟩
    obtain ⟨w,hw,pw⟩ := (v k _).mpr ⟨hk,(out ds dt st ha hq r _).mpr rfl⟩
    rwa [(pairExists E C.zf _ _).unique l pw]

theorem small (hn : E n ω) : E n η := by
  obtain ⟨h,o,ho,he⟩ := C.par.2.2.2.2.2.2
  have ini : isInitial E η := (sizeRealize E (fun _ => η) () ()).2.2.1.mp h
  have lo := (UP.omegaReal (E := E) o).mp ho
  exact ini.1.1 o he n (C.omegaSet.2 o lo.1 n hn)

omit C in
theorem graphAbsolute {A : Set V} (H : modelsZF E) (tr : Core.transitiveTarget E A)
    {f d : A} (hf : graphOn (fun x y : A => E x.val y.val) f d) :
    graphOn E f.val d.val := by
  let B := fun x y : A => E x.val y.val
  have two {a b c : A} (h : twoSet B a b c) : twoSet E a.val b.val c.val := by
    intro z
    constructor
    · intro hz
      exact ((h ⟨z,tr hz c.property⟩).mp hz).imp (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro (rfl|rfl)
      · exact (h a).mpr (.inl rfl)
      · exact (h b).mpr (.inr rfl)
  have pair {a b c : A} (h : kuratowski B a b c) : kuratowski E a.val b.val c.val := by
    obtain ⟨_,x,_,y,z⟩ := h
    exact ⟨_,two x,_,two y,two z⟩
  have entries (p) (hp : E p f.val) :
      ∃ i : A, E i.val d.val ∧ ∃ y : A, kuratowski B i y ⟨p,tr hp f.property⟩ :=
    hf.2 _ hp
  have recover {i y} (h : graphValue E f.val i y) :
      E i d.val ∧ ∃ a b : A, i = a.val ∧ y = b.val ∧ graphValue B f a b := by
    obtain ⟨p,hp,k⟩ := h
    obtain ⟨a,ha,b,r⟩ := entries _ hp
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ k (pair r)).mp rfl
    exact ⟨ha,a,b,rfl,rfl,_,hp,r⟩
  have total (i) (hi : E i d.val) : ∃! y, graphValue E f.val i y := by
    let a : A := ⟨i,tr hi d.property⟩
    obtain ⟨b,⟨p,hp,k⟩,u⟩ := hf.1.2 a hi
    refine ⟨b.val,⟨_,hp,pair k⟩,?_⟩
    intro y v
    obtain ⟨_,c,z,e,rfl,g⟩ := recover v
    have ec : a = c := Subtype.ext e
    subst c
    exact congrArg Subtype.val (u _ g)
  refine ⟨⟨fun i => ⟨fun hi => (total _ hi).exists,fun ⟨_,h⟩ => (recover h).1⟩,total⟩,?_⟩
  intro p hp
  obtain ⟨a,ha,b,r⟩ := entries _ hp
  exact ⟨_,ha,_,pair r⟩

theorem coherence (x : C.index s n I) (y : C.index t m J) (st : setIncl E s t)
    (sa : C.seed s a) (sb : C.seed t b) : cut E b n (C.j s t a) := by
  obtain ⟨g,ga,vg⟩ := sa
  obtain ⟨f,fb,vf⟩ := sb
  obtain ⟨h,hh,p⟩ := C.liftRep x y st ga
  have L := C.stage y
  have cuts (i) (hi : E i J) : cut E i n (atG E h i) := by
    obtain ⟨r,hr,v⟩ := p _ _ (readG (L.graph hh) hi)
    rwa [vg _ _ v]
  constructor
  · obtain ⟨d,z,dz,vd,fix⟩ := L.const n
    have e := fix (C.small x.1)
    subst z
    let A := carrier (C.rep t)
    let u : Fin 2 → A := ![⟨_,h,hh⟩,⟨_,d,dz⟩]
    let _ : Nonempty A := ⟨u 0⟩
    have v := (L.pairTruth hh dz (Core.functionGraph 0 1)).mpr (L.full (by
      intro i hi
      rw [readEq (L.graph dz) (vd i hi)]
      exact (graphFormulas E ![atG E h i,n] 0 1 0).2.2.1.mpr (cuts i hi).1))
    exact graphAbsolute C.zf L.trans ((graphFormulas (fun a b : A => E a.val b.val)
      u 0 1 0).2.2.1.mp v)
  · intro z hz
    obtain ⟨d,dz⟩ := L.trans hz (show C.j s t a ∈ C.M t from ⟨h,hh⟩)
    obtain ⟨B,hB,w⟩ := (L.memTest dz hh).mp hz
    apply (L.memTest dz fb).mpr
    apply (Los.testIff L.ultra (sep C.zf J (fun i => E (atG E d i) (atG E f i))
      (by unfold Unary; defineP))).mpr
    refine ⟨B,hB,?_⟩
    intro i hi
    obtain ⟨ij,l⟩ := (w i).mp hi
    rw [vf i _ (readG (L.graph fb) ij)]
    exact (cuts i ij).2 _ l

theorem root : ∃ e I, voidSet E e ∧ C.index e e I := by
  obtain ⟨e,he,v⟩ := C.omegaSet.1.1
  have g : graphOn E e e := by
    refine ⟨⟨fun i => ⟨fun h => (v i h).elim,?_⟩,fun i h => (v _ h).elim⟩,fun i h => (v _ h).elim⟩
    rintro ⟨_,p,hp,_⟩
    exact (v p hp).elim
  obtain ⟨I,hI,_⟩ := ((finiteSequences E C.zf ω C.omegaSet γ).2 e he).1
  exact ⟨e,I,v,he,⟨g,fun i a h => (v i ((g.1.1 i).mpr ⟨a,h⟩)).elim⟩,hI⟩

theorem seedMem {e B} (x : C.index e e I) (he : voidSet E e)
    (y : C.index t m J) (sb : C.seed t b) (hB : E B (C.Uat t)) :
    E b (C.j e t B) := by
  obtain ⟨g,hg,v⟩ := C.emptyStage x he B
  obtain ⟨h,hh,p⟩ := C.liftRep x y (fun i hi => (he i hi).elim) hg
  obtain ⟨f,hf,w⟩ := sb
  have L := C.stage y
  apply (L.memTest hf hh).mpr
  refine ⟨B,hB,fun i => ⟨fun hi => ⟨L.ultra.1.1.1 _ hB _ hi,?_⟩,?_⟩⟩
  · have ij := L.ultra.1.1.1 _ hB _ hi
    obtain ⟨r,_,l⟩ := p _ _ (readG (L.graph hh) ij)
    have gr := (C.stage x).graph hg
    dsimp only
    rw [w _ _ (readG (L.graph hf) ij),(gr.1.2 r ((gr.1.1 r).mpr ⟨_,l⟩)).unique l (v r ((gr.1.1 r).mpr ⟨_,l⟩))]
    exact hi
  · rintro ⟨ij,l⟩
    obtain ⟨r,_,q⟩ := p _ _ (readG (L.graph hh) ij)
    have gr := (C.stage x).graph hg
    rwa [w _ _ (readG (L.graph hf) ij),(gr.1.2 r ((gr.1.1 r).mpr ⟨_,q⟩)).unique q (v r ((gr.1.1 r).mpr ⟨_,q⟩))] at l

theorem models {f} (hf : graphOn E f C.d)
    (v : ∀ s a, graphValue E f s a ↔ E s C.d ∧ C.seed s a) :
    modelData E ω X γ T η C.M C.j f := by
  obtain ⟨e,I,he,x⟩ := C.root
  refine ⟨C.coded,⟨C.d,C.words,hf⟩,e,he,Set.eq_univ_of_forall (fun a => ?_),?_⟩
  · obtain ⟨g,hg,_⟩ := C.emptyStage x he a
    exact ⟨g,hg⟩
  intro n hn s hs
  obtain ⟨J,hJ,_⟩ := ((finiteSequences E C.zf ω C.omegaSet γ).2 n hn).1
  have y : C.index s n J := ⟨hn,hs,hJ⟩
  obtain ⟨a,sa,_⟩ := C.seedUnique y
  obtain ⟨B,hB,ub⟩ := (C.data.2 n hn s hs _ (C.getU y)).2.1
  refine ⟨(C.stage y).model C.par.1,fun _ h => C.identity y h,a,B,
    (v s a).mpr ⟨(C.words _).mpr (C.wordOf y),sa⟩,?_,hB,C.seedMem x he y sa ub,?_⟩
  · obtain ⟨g,hg,_⟩ := sa
    exact ⟨g,hg⟩
  intro t ht st
  obtain ⟨m,K,z⟩ := C.idx ht
  refine ⟨C.elem y z st,fun _ => C.fixed y z st,
    fun b h => C.coherence y z st sa ((v t b).mp h).2,?_⟩
  intro r hr tr c hc
  obtain ⟨k,W,w⟩ := C.idx hr
  exact C.comp y z w st tr hc

open private smaller from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize
open private rangeInj from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences

def reads (E : V → V → Prop) (G k i a : V) :=
  ∃ r, setIncl E r i ∧ graphValue E (atG E G k) r a

def compareAt (E : V → V → Prop) (G k i : V) :=
  ∃ l a b, nextSet E k l ∧ reads E G l i a ∧ reads E G k i b ∧ E a b

def demands (E : V → V → Prop) (ω G U B : V) :=
  E B U ∧ ∀ k, E k ω → JointFoundations.FND02.Los.Large E U (compareAt E G k) →
    ∀ i, E i B → compareAt E G k i

/-- A single level can witness comparisons for many adjacent pairs of tags.
Intersect one large witness per applicable pair, using the full space otherwise. -/
theorem allDemands (x : C.index s n I) (G : V) : ∃ B, demands E ω G (C.Uat s) B := by
  let U := C.Uat s
  let P := fun k D => E D U ∧ (JointFoundations.FND02.Los.Large E U (compareAt E G k) →
    ∀ i, E i D → compareAt E G k i)
  have ex (k) (_ : E k ω) : ∃ D, P k D := by
    by_cases h : JointFoundations.FND02.Los.Large E U (compareAt E G k)
    · obtain ⟨D,hD,t⟩ := h
      exact ⟨D,hD,fun _ => t⟩
    exact ⟨I,(C.stage x).ultra.1.1.2.1,fun p => (h p).elim⟩
  obtain ⟨f,hf,v⟩ := UP.chooseOn C.zf C.ac ω P
    (by unfold Binary P JointFoundations.FND02.Los.Large compareAt nextSet reads setIncl; defineP) ex
  obtain ⟨A,r,_⟩ := existsRange E C.zf f
  have sub : Core.boolSubset E A U := by
    intro D hD
    obtain ⟨k,l⟩ := (r D).mp hD
    rw [← readEq hf l]
    exact (v k ((hf.1.1 k).mpr ⟨_,l⟩)).1
  obtain ⟨J,hJ,_,cc⟩ := (C.data.2 n x.1 s x.2.1 _ (C.getU x)).1
  obtain ⟨h,o,ho,he⟩ := C.par.2.2.2.2.2.2
  have ini : isInitial E η := (sizeRealize E (fun _ => η) () ()).2.2.1.mp h
  have lo := (UP.omegaReal (E := E) o).mp ho
  have eq : ω = o := extSet C.zf fun i =>
    ⟨C.omegaSet.2 o lo.1 i,lo.2 ω C.omegaSet.1 i⟩
  subst o
  obtain ⟨B,hB,w⟩ := cc A sub (smaller C.zf C.ac ini he
    (rangeInj C.zf (ordMember ini.1 he) hf r))
  exact ⟨B,hB,fun k hk h i hi =>
    (v k hk).2 h i (((w i).mp hi).2 _ ((r _).mpr ⟨k,readG hf hk⟩))⟩

variable {x z G d : V}
theorem onBranch (hx : finiteSeq E X ω x) (hn : E n ω) (p : cut E x n s) :
    ∃ I, C.index s n I := by
  obtain ⟨I,hI,_⟩ := ((finiteSequences E C.zf ω C.omegaSet γ).2 n hn).1
  exact ⟨I,hn,seqCut hx p,hI⟩

theorem realize (hx : finiteSeq E X ω x) (sim : Homogeneity.simultaneous E ω γ μ x) (G : V) :
    ∃ z, finiteSeq E γ ω z ∧ ∀ n, E n ω → ∀ s, cut E x n s → ∀ k, E k ω →
      JointFoundations.FND02.Los.Large E (C.Uat s) (compareAt E G k) → compareAt E G k z := by
  let P := fun n B => ∃ s, cut E x n s ∧ demands E ω G (C.Uat s) B
  have ex (n) (hn : E n ω) : ∃ B, P n B := by
    obtain ⟨s,hs,_⟩ := existsCut C.zf hx.1 ((omegaOrder E C.zf ω C.omegaSet).1 n hn)
    obtain ⟨I,l⟩ := C.onBranch hx hn hs
    obtain ⟨B,hB⟩ := C.allDemands l G
    exact ⟨B,s,hs,hB⟩
  obtain ⟨Z,hZ,v⟩ := UP.chooseOn C.zf C.ac ω P
    (by unfold Binary P cut demands Uat JointFoundations.FND02.Los.Large compareAt nextSet reads setIncl; defineP) ex
  have ok (n) (hn : E n ω) : ∃ s U B, cut E x n s ∧ graphValue E μ s U ∧
      graphValue E Z n B ∧ E B U := by
    obtain ⟨s,hs,hB⟩ := v n hn
    obtain ⟨I,l⟩ := C.onBranch hx hn hs
    exact ⟨s,_,_,hs,C.getU l,readG hZ hn,hB.1⟩
  obtain ⟨z,hz,w⟩ := sim Z hZ ok
  refine ⟨z,hz,?_⟩
  intro n hn s hs k hk l
  obtain ⟨r,hr,hB⟩ := v n hn
  obtain rfl := uniqueCut C.zf hx.1 hs hr
  obtain ⟨B,i,h,hi,ib⟩ := w n hn
  rw [← readEq hZ h] at ib
  obtain ⟨j,a,b,nj,⟨u,ui,ua⟩,⟨t,ti,tb⟩,ab⟩ := hB.2 k hk l i ib
  exact ⟨j,a,b,nj,⟨u,fun _ h => hi.2 _ (ui _ h),ua⟩,⟨t,fun _ h => hi.2 _ (ti _ h),tb⟩,ab⟩

/-- Choose one representative per tag occurrence, then realize every comparison
at its witnessing level. The resulting values along z form a set in the ambient
model, so Foundation excludes the descent even for nonstandard omega. -/
theorem noDescent (hx : finiteSeq E X ω x) (sim : Homogeneity.simultaneous E ω γ μ x) :
    limitWF E ω x C.M C.j := by
  rintro ⟨d,hd,desc⟩
  let P := fun k g => ∃ s a, kuratowski E s a (atG E d k) ∧ C.rep s g a
  have ex (k) (hk : E k ω) : ∃ g, P k g := by
    obtain ⟨_,_,q,_,_,vq,_,t,_,_,b,_,h,_,⟨g,r⟩,_⟩ := desc k hk
    rw [← readEq hd vq] at h
    exact ⟨g,t,b,h,r⟩
  obtain ⟨G,hG,sel⟩ := UP.chooseOn C.zf C.ac ω P (by unfold Binary P; codeP) ex
  have selected {i p s a} (v : graphValue E d i p) (r : kuratowski E s a p) :
      C.rep s (atG E G i) a := by
    obtain ⟨t,b,h,w⟩ := sel i ((hd.1.1 i).mpr ⟨p,v⟩)
    rw [readEq hd v] at h
    obtain ⟨rfl,rfl⟩ := (pairEquality E C.zf _ _ _ _ _ _ r h).mp rfl
    exact w
  obtain ⟨z,hz,real⟩ := C.realize hx sim G
  have step (k) (hk : E k ω) : compareAt E G k z := by
    obtain ⟨l,p,q,kl,vp,vq,s,t,r,a,b,hp,hq,_,_,⟨i,hi,si⟩,⟨j,hj,tj⟩,
      ⟨n,hn,rn⟩,sr,tr,edge⟩ := desc k hk
    obtain ⟨I,u⟩ := C.onBranch hx hi si
    obtain ⟨J,v⟩ := C.onBranch hx hj tj
    obtain ⟨K,w⟩ := C.onBranch hx hn rn
    obtain ⟨f,hf,pf⟩ := C.liftRep u w sr (selected vp hp)
    obtain ⟨g,hg,pg⟩ := C.liftRep v w tr (selected vq hq)
    have L := C.stage w
    obtain ⟨B,hB,h⟩ := (L.memTest hf hg).mp edge
    apply real n hn r rn k hk
    refine ⟨B,hB,?_⟩
    intro c hc
    obtain ⟨ck,lt⟩ := (h c).mp hc
    obtain ⟨r,hr,rv⟩ := pf _ _ (readG (L.graph hf) ck)
    obtain ⟨u,hu,uv⟩ := pg _ _ (readG (L.graph hg) ck)
    exact ⟨l,_,_,kl,⟨r,hr.2,rv⟩,⟨u,hu.2,uv⟩,lt⟩
  have val (k) (hk : E k ω) : ∃! a, reads E G k z a := by
    obtain ⟨_,_,q,_,_,vq,_,t,_,_,b,_,h,_,_,_,⟨n,hn,tn⟩,_⟩ := desc k hk
    obtain ⟨I,x⟩ := C.onBranch hx hn tn
    have gr := (C.stage x).graph (selected vq h)
    obtain ⟨_,_,a,_,_,ha,_⟩ := step k hk
    refine ⟨a,ha,?_⟩
    obtain ⟨r,hr,rv⟩ := ha
    rintro b ⟨u,hu,uv⟩
    have ri := (gr.1.1 r).mpr ⟨_,rv⟩
    have ui := (gr.1.1 u).mpr ⟨_,uv⟩
    obtain rfl := uniqueCut C.zf hz.1 (show cut E z n r from ⟨((x.2.2 _).mp ri).1,hr⟩)
      (show cut E z n u from ⟨((x.2.2 _).mp ui).1,hu⟩)
    exact (gr.1.2 _ ri).unique uv rv
  obtain ⟨f,hf,v⟩ := makeGraph C.zf ω (fun k a => reads E G k z a)
    (by unfold Binary reads setIncl; defineP) val
  obtain ⟨A,r,_⟩ := existsRange E C.zf f
  obtain ⟨e,he,_⟩ := C.omegaSet.1.1
  obtain ⟨a,ha,minimal⟩ := UP.minimal C.zf A ⟨_,(r _).mpr ⟨e,readG hf he⟩⟩
  obtain ⟨k,ka⟩ := (r _).mp ha
  obtain ⟨hk,ra⟩ := (v k a).mp ka
  obtain ⟨l,b,c,kl,rb,rc,bc⟩ := step k hk
  obtain rfl := (val k hk).unique ra rc
  obtain ⟨j,hj,kj⟩ := C.omegaSet.1.2 k hk
  obtain rfl := extSet C.zf (a := l) (b := j) (fun t => (kl t).trans (kj t).symm)
  exact minimal b bc ((r b).mpr ⟨l,(v l b).mpr ⟨hj,rb⟩⟩)

theorem construct : construction E ω X γ T η μ := by
  obtain ⟨f,hf,v⟩ := C.seeds
  refine ⟨C.M,C.j,f,C.rep,C.models hf v,?_,fun _ => C.noDescent,?_⟩
  · obtain ⟨e,I,he,x⟩ := C.root
    refine ⟨e,he,?_⟩
    intro a
    obtain ⟨g,hg,v⟩ := C.emptyStage x he a
    have gr := (C.stage x).graph hg
    refine ⟨g,hg,?_⟩
    intro i y h
    have hi := (gr.1.1 i).mpr ⟨y,h⟩
    exact (gr.1.2 i hi).unique h (v i hi)
  intro n hn s hs
  obtain ⟨I,hI,_⟩ := ((finiteSequences E C.zf ω C.omegaSet γ).2 n hn).1
  have x : C.index s n I := ⟨hn,hs,hI⟩
  refine ⟨I,_,hI,C.getU x,(C.stage x).ord,?_,?_⟩
  · obtain ⟨a,sa,_⟩ := C.seedUnique x
    have va := (v s a).mpr ⟨(C.words _).mpr (C.wordOf x),sa⟩
    obtain ⟨g,hg,w⟩ := sa
    have gr := (C.stage x).graph hg
    refine ⟨g,a,gr,?_,hg,va⟩
    intro i hi
    have u := readG gr hi
    rwa [w _ _ u] at u
  · intro t ht st g a ga
    obtain ⟨m,J,y⟩ := C.idx ht
    exact C.liftRep x y st ga
end System

theorem forward : Expected.forward.{u} := by
  intro V _ E ω X γ T η μ p h
  obtain ⟨s,q,build⟩ := stages p.1 p.2.2.2.2.2.2
  obtain ⟨d,words,mu⟩ := h.1
  exact System.construct ⟨p,h,d,words,mu,s,q,build⟩

end
end PC2D1.FND06.HomogeneousModels
