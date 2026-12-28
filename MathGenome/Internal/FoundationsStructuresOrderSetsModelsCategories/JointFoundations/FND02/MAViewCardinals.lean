import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MAViewCardinals
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CccCover
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SuccessorCardinal
import Batteries.Tactic.OpenPrivate

universe w
namespace JointFoundations.FND02.MAViewCardinals
open Core Core.Forcing Core.Names Core.ForcingSyntax Core.Atomic
open Core.MACodes FormulaTruth TruthProof CoverProof
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
variable {C : Atomic.Codes}
set_option maxHeartbeats 1500000

-- Adapted from the retained parent draft for auxiliary generics through
-- common refinements. Only the given view is assumed to satisfy ZFC.
section
open AtomicProof SyntaxProof
open private TwoStep.Data.ctx from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep
open private Mixing.Context Mixing.Context.compose Mixing.Context.transport Mixing.Context.childName from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Mixing
open private conditionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing
open private hitM hitS hitE facts hit from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
variable {A : Type w} [Nonempty A] {E : A → A → Prop} {U V : A} {G : Set A}
  {Y : Type w} {J : Y → Y → Prop} {v : A → Y}

private theorem sound (d : TwoStep.Data E C U V) (g : genericOver E U V G)
    (onto : ∀ y, ∃ x, isName E U x ∧ v x = y)
    (eq : ∀ x y, isName E U x → isName E U y → (v x = v y ↔ hit E U V G C.equal x y))
    (mem : ∀ x y, isName E U x → isName E U y → (J (v x) (v y) ↔ hit E U V G C.member x y))
    {α : Type} {n} (a : α → A) (b : Fin n → A)
    (na : ∀ i, isName E U (a i)) (nb : ∀ i, isName E U (b i)) (φ : Tree α n) :
    ForcingSyntax.truth J (v ∘ a) φ (v ∘ b) ↔
      ∃ p ∈ G, forces E C U V Set.univ a φ b p := by
  have dir := g.1.2.2.2
  have m := g.1.1
  induction φ with
  | bot => exact ⟨False.elim,fun ⟨_,_,h⟩ => h⟩
  | member i j =>
    cases i <;> cases j <;> apply mem <;> first | apply na | apply nb
  | equal i j =>
    cases i <;> cases j <;> apply eq <;> first | apply na | apply nb
  | neg t ih =>
    apply (not_congr (ih b nb)).trans
    constructor
    · intro no
      let D : ClassCode A := ⟨0,⊤,Fin.elim0⟩
      have un : Core.classSet E D = Set.univ := by
        let _ := interpret E
        ext x
        simp [D,Core.classSet,Core.satisfies]
      have k := (forcingSets E d.H U V C D a t b).2.1
      rw [un] at k
      obtain ⟨p,hp,h⟩ := meet d.ord g k
      exact ⟨p,hp,h.resolve_left (fun f => no ⟨p,hp,f⟩)⟩
    · rintro ⟨p,hp,k⟩ ⟨q,hq,j⟩
      obtain ⟨z,hz,zp,zq⟩ := dir p hp q hq
      exact k z (m z hz) zp ((d.goodF a t b).1 q z (m q hq) (m z hz) zq j)
  | conj t u it iu =>
    apply (and_congr (it b nb) (iu b nb)).trans
    constructor
    · rintro ⟨⟨p,hp,k⟩,q,hq,j⟩
      obtain ⟨z,hz,zp,zq⟩ := dir p hp q hq
      exact ⟨z,hz,(d.goodF a t b).1 p z (m p hp) (m z hz) zp k,
        (d.goodF a u b).1 q z (m q hq) (m z hz) zq j⟩
    · rintro ⟨p,hp,k⟩
      exact ⟨⟨p,hp,k.1⟩,p,hp,k.2⟩
  | ex t ih =>
    have lift (x : A) (nx : isName E U x) := ih (Fin.snoc b x) (by
      intro i
      cases i using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using nx
      | cast i => simpa only [Fin.snoc_castSucc] using nb i)
    rw [ForcingSyntax.truth]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨x,nx,rfl⟩ := onto y
      rw [← Fin.comp_snoc] at hy
      obtain ⟨p,hp,k⟩ := (lift x nx).mp hy
      exact ⟨p,hp,fun q hq qp => ⟨q,hq,d.refl hq,x,nx,Set.mem_univ _,
        (d.goodF a t (Fin.snoc b x)).1 p q (m p hp) hq qp k⟩⟩
    · rintro ⟨p,hp,k⟩
      obtain ⟨x,nx,hx⟩ := (Mixing.ground E d.H d.ac C U V d.ord d.V).2.1 a b t p (m p hp) k
      exact ⟨v x,by rw [← Fin.comp_snoc]; exact (lift x nx).mpr ⟨p,hp,hx⟩⟩

/-- Interpret names modulo generic equality. This construction does not require
the ground membership relation to be externally well founded. -/
private theorem view (d : TwoStep.Data E C U V) (g : genericOver E U V G)
    (seed : ∃ x, isName E U x) :
    ∃ (Y : Type w) (J : Y → Y → Prop) (v : A → Y), TwoStep.View E C U V G J v := by
  classical
  let e := hit E U V G C.equal
  let m := hit E U V G C.member
  have h := g.1.1
  have dir := g.1.2.2.2
  have refl (x) : e x x := by
    obtain ⟨p,hp⟩ := g.1.2.1
    exact ⟨p,hp,d.selfEq (h _ hp) x⟩
  have symm {x y} : e x y → e y x := fun ⟨p,hp,k⟩ => ⟨p,hp,d.symEq (h _ hp) k⟩
  have trans {x y z} : e x y → e y z → e x z := by
    rintro ⟨p,hp,k⟩ ⟨q,hq,l⟩
    obtain ⟨r,hr,rp,rq⟩ := dir p hp q hq
    exact ⟨r,hr,Mixing.Context.compose (TwoStep.Data.ctx d) y x z r (h _ hr)
      ((d.V.2.2 x y).2.1 p r (h _ hp) (h _ hr) rp k)
      ((d.V.2.2 y z).2.1 q r (h _ hq) (h _ hr) rq l)⟩
  have subst {x y z} : e y z → m x y → m x z := by
    rintro ⟨p,hp,k⟩ ⟨q,hq,l⟩
    obtain ⟨r,hr,rp,rq⟩ := dir p hp q hq
    exact ⟨r,hr,Mixing.Context.transport (TwoStep.Data.ctx d) (h _ hr) (d.selfEq (h _ hr) x)
      ((d.V.2.2 y z).2.1 p r (h _ hp) (h _ hr) rp k) (d.down (h _ hq) (h _ hr) rq l)⟩
  let Y := {s : Set A // ∃ x, isName E U x ∧ s = {y | e x y}}
  obtain ⟨x₀,n₀⟩ := seed
  let v : A → Y := fun x => if nx : isName E U x then ⟨_,x,nx,rfl⟩ else ⟨_,x₀,n₀,rfl⟩
  have val (x) (nx : isName E U x) : (v x).val = {y | e x y} := by simp [v,nx]
  have onto (s : Y) : ∃ x, isName E U x ∧ v x = s := by
    obtain ⟨x,nx,hx⟩ := s.property
    exact ⟨x,nx,Subtype.ext ((val x nx).trans hx.symm)⟩
  have eq (x y) (nx : isName E U x) (ny : isName E U y) : v x = v y ↔ e x y := by
    rw [Subtype.ext_iff,val x nx,val y ny]
    constructor
    · intro k
      exact (Set.ext_iff.mp k y).mpr (refl y)
    · intro k
      exact Set.ext fun _ => ⟨trans (symm k),trans k⟩
  let J : Y → Y → Prop := fun a b => ∃ x, isName E U x ∧ v x = b ∧
    ∃ p ∈ G, ∃ z, graphValue E x z p ∧ v z = a
  have fs : facts E C U V := ⟨d.V.1,conditionSet d.H _ U V,conditionSet d.H _ U V⟩
  have child (x y) (nx : isName E U x) (ny : isName E U y) :
      m x y ↔ ∃ p ∈ G, ∃ z, graphValue E y z p ∧ v z = v x := by
    refine (hitM fs d.ord.2.2 g x y (fun _ _ k => (Mixing.Context.childName (TwoStep.Data.ctx d) ny k).2)).trans ?_
    constructor
    · rintro ⟨z,p,k,hp,l⟩
      exact ⟨p,hp,z,k,(eq x z nx (Mixing.Context.childName (TwoStep.Data.ctx d) ny k).1).mpr l |>.symm⟩
    · rintro ⟨p,hp,z,k,l⟩
      exact ⟨z,p,k,hp,(eq x z nx (Mixing.Context.childName (TwoStep.Data.ctx d) ny k).1).mp l.symm⟩
  have mem (x y) (nx : isName E U x) (ny : isName E U y) : J (v x) (v y) ↔ m x y := by
    constructor
    · rintro ⟨z,nz,k,l⟩
      exact subst ((eq z y nz ny).mp k) ((child x z nx nz).mpr l)
    · exact fun k => ⟨y,ny,rfl,(child x y nx ny).mp k⟩
  refine ⟨Y,J,v,g,onto,?_,sound d g onto eq mem⟩
  intro y ny s
  obtain ⟨x,nx,rfl⟩ := onto s
  exact (mem x y nx ny).trans (child x y nx ny)

end
open FirstOrder FirstOrder.Language NameProof SyntaxProof
open private inductionOn useOne oneReal evaluate from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private atomAt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
variable {A : Type w} [Nonempty A] {E : A → A → Prop} {U V t : A} {N : Names.Codes}

private theorem matchChild (d : TwoStep.Data E C U V) (l : laws E N)
    (top : greatest E U V t) {x y a b p i : A}
    (cx : check E N t x a) (cy : check E N t y b) (hp : E p U)
    (eq : test E C.equal U V a b p) (hi : E i x) :
    ∃ j u v q, E j y ∧ check E N t i u ∧ check E N t j v ∧ E q U ∧
      test E C.equal U V u v q := by
  obtain ⟨u,cu,_⟩ := (l.2.2.1 t).1 i
  obtain ⟨z,k,_⟩ := pairExists E d.H u t
  have gu : graphValue E a u t := ⟨z,((l.2.2.1 t).2 x a cx z).mpr ⟨i,hi,u,cu,k⟩,k⟩
  have sub := (d.V.1.2.1 a b p).mp ((d.V.1.2.2 a b p hp).mp eq).1
  have mem := sub u t gu p hp (d.refl hp) (top.2 p hp)
  obtain ⟨q,hq,_,v,s,⟨w,hw,h⟩,_,e⟩ := (d.V.1.1 u b p).mp mem p hp (d.refl hp)
  obtain ⟨j,hj,v',cv,k'⟩ := ((l.2.2.1 t).2 y b cy w).mp hw
  obtain ⟨rfl,_⟩ := (pairEquality E d.H _ _ _ _ _ _ h k').mp rfl
  exact ⟨j,u,v,q,hj,cu,cv,hq,e⟩

/-- Induct in the ground, since its external membership relation need not be well founded. -/
theorem reflectCheck (d : TwoStep.Data E C U V) (l : laws E N)
    (top : greatest E U V t) (x : A) :
    ∀ y a b p, check E N t x a → check E N t y b → E p U →
      test E C.equal U V a b p → x = y := by
  let lift := fun i : Fin 3 => some (some (some (some (some i))))
  let X : Option (Option (Option (Option (Option (Fin 3))))) := some (some (some (some none)))
  let Y : Option (Option (Option (Option (Option (Fin 3))))) := some (some (some none))
  let I : Option (Option (Option (Option (Option (Fin 3))))) := some (some none)
  let J : Option (Option (Option (Option (Option (Fin 3))))) := some none
  refine inductionOn d.H (fun x => ∀ y a b p, check E N t x a → check E N t y b → E p U →
      test E C.equal U V a b p → x = y) (k := 3)
    (univ (univ (univ (univ ((useOne N.checkF (lift 2) X I).imp
      ((useOne N.checkF (lift 2) Y J).imp ((mem none (lift 0)).imp
        ((Formula.relabel ![lift 0,lift 1,I,J,none] C.equal).imp (Core.eq X Y)))))))))
    ![U,V,t] ?_ ?_ x
  · intro z
    let _ := interpret E
    simp only [ClassRec.point,Core.satisfies,univClause,Formula.realize_imp,memReal,
      eqReal,oneReal,atomAt,Option.elim,lift,X,Y,I,J]
    rfl
  intro z ih y a b p ca cb hp e
  apply extSet d.H
  intro i
  constructor
  · intro hi
    obtain ⟨j,u,v,q,hj,cu,cv,hq,eq⟩ := matchChild d l top ca cb hp e hi
    exact (ih i (.inl hi) j u v q cu cv hq eq).symm ▸ hj
  · intro hi
    obtain ⟨j,u,v,q,hj,cu,cv,hq,eq⟩ := matchChild d l top cb ca hp (d.symEq hp e) hi
    exact (ih j (.inl hj) i v u q cv cu hq (d.symEq hq eq)) ▸ hj

variable {Y : Type w} {J : Y → Y → Prop} {v : A → Y} {G : Set A}

structure Inclusion (E : A → A → Prop) (J : Y → Y → Prop) (j : A → Y) : Prop where
  inj : Function.Injective j
  elements : ∀ x a, J a (j x) ↔ ∃ y, E y x ∧ j y = a

namespace Inclusion
omit [Nonempty A]
variable {j : A → Y} (h : Inclusion E J j)
include h

theorem mem (x y) : J (j x) (j y) ↔ E x y := by
  rw [h.elements]
  exact ⟨fun ⟨_,hy,e⟩ => h.inj e ▸ hy,fun hx => ⟨_,hx,rfl⟩⟩

theorem two (x y z) : twoSet J (j x) (j y) (j z) ↔ twoSet E x y z := by
  constructor
  · intro k a
    rw [← h.mem,k,h.inj.eq_iff,h.inj.eq_iff]
  · intro k a
    rw [h.elements]
    constructor
    · rintro ⟨b,hb,rfl⟩
      rcases (k b).mp hb with rfl|rfl
      · exact .inl rfl
      · exact .inr rfl
    · rintro (rfl|rfl)
      · exact ⟨_,(k _).mpr (.inl rfl),rfl⟩
      · exact ⟨_,(k _).mpr (.inr rfl),rfl⟩

theorem pair (x y z) : kuratowski J (j x) (j y) (j z) ↔ kuratowski E x y z := by
  constructor
  · rintro ⟨a,ha,b,hb,hz⟩
    obtain ⟨u,_,rfl⟩ := (h.elements z a).mp ((hz _).mpr (.inl rfl))
    obtain ⟨w,_,rfl⟩ := (h.elements z b).mp ((hz _).mpr (.inr rfl))
    exact ⟨u,(h.two _ _ _).mp ha,w,(h.two _ _ _).mp hb,(h.two _ _ _).mp hz⟩
  · rintro ⟨a,ha,b,hb,hz⟩
    exact ⟨j a,(h.two _ _ _).mpr ha,j b,(h.two _ _ _).mpr hb,(h.two _ _ _).mpr hz⟩

theorem graph (f x y) : graphValue J (j f) (j x) (j y) ↔ graphValue E f x y := by
  constructor
  · rintro ⟨z,hz,k⟩
    obtain ⟨a,ha,rfl⟩ := (h.elements f z).mp hz
    exact ⟨a,ha,(h.pair _ _ _).mp k⟩
  · rintro ⟨z,hz,k⟩
    exact ⟨j z,(h.mem _ _).mpr hz,(h.pair _ _ _).mpr k⟩
end Inclusion

open Specs.JointFoundations.FND02.Decisions Specs.JointFoundations.FND02.Cover
open DecisionProof
open private code from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDecisions
open private collect apart from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CccCover
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

private def uniqueF : TupleForm 3 :=
  univ (univ (univ ((Core.eval (some (some (some 0))) (some (some none)) none).imp
    ((Core.eval (some (some (some 0))) (some none) none).imp
      (Core.eq (some (some none)) (some none))))))

private def revF : TupleForm 3 := Core.eval 0 2 1

private theorem uniqueSem [Nonempty Y] (J : Y → Y → Prop) (f : Y) :
    Core.truth J uniqueF ![f,f,f] ↔
    ∀ x y z, graphValue J f x z → graphValue J f y z → x = y := by
  let _ := interpret J
  simp only [Core.truth, uniqueF, univClause, Formula.realize_imp, realEval, eqReal, Option.elim]
  rfl

private theorem triple (s : TwoStep.View E C U V G J v) {f a b : A}
    (nf : isName E U f) (na : isName E U a) (nb : isName E U b) (φ : TupleForm 3) :
    Core.truth J φ ![v f,v a,v b] ↔ ∃ p ∈ G, forced E C φ U V f a b p := by
  have e : v ∘ ![f,a,b] = ![v f,v a,v b] := by funext i; fin_cases i <;> rfl
  have h := s.sound ![f,a,b] Fin.elim0 (by
    intro i; fin_cases i; exact nf; exact na; exact nb) (fun i => Fin.elim0 i) (parse φ)
  rw [e,Subsingleton.elim (v ∘ (Fin.elim0 : Fin 0 → A)) Fin.elim0] at h
  exact (parseCorrect J φ _ Fin.elim0).symm.trans h

private theorem checked (d : TwoStep.Data E C U V) (l : laws E N)
    (top : greatest E U V t) {x a} (c : check E N t x a) : isName E U a :=
  (l.1 U a).mp ((evaluate d.H l).1 U t top.1 x a c)

private theorem separate [Countable A] (d : TwoStep.Data E C U V) (l : laws E N)
    (top : greatest E U V t) {f p a b} (nf : isName E U f) (hp : E p U)
    (fp : forced E C uniqueF U V f f f p) :
    apart E C N revF U V t p f a b := by
  rintro x y z q r _ _ _ ⟨hq,qp,cx,cy,hx,hy,fq⟩
    ⟨hr,_,cx',cz,hx',hz,fr⟩ ⟨u,hu,uq,ur⟩
  have ex := ((l.2.2.1 t).1 x).unique hx' hx
  subst cx'
  let el := fun a : A => {x | E x a}
  let D := {a | dense E U V a}
  obtain ⟨K,sub,ug,up,dir,hits⟩ := Forcing.countableDenseFilter (el U)
    (stronger E V) d.ord.2.2.1 (fun x hx y hy z hz => d.ord.2.2.2 x y z hx hy hz)
    _ ((Set.to_countable D).image el) (by
      rintro _ ⟨a,ha,rfl⟩
      exact ⟨fun {_} h => ha.1 _ h,ha.2⟩) u hu
  have g : genericOver E U V K :=
    ⟨⟨fun _ h => sub h,⟨u,ug⟩,up,dir⟩,fun a ha => hits _ ⟨a,ha,rfl⟩⟩
  obtain ⟨Z,R,w,s⟩ := view d g ⟨f,nf⟩
  let _ : Nonempty Z := ⟨w f⟩
  have qg := up u ug q hq uq
  have uniq := (uniqueSem R (w f)).mp ((triple s nf nf nf uniqueF).mpr
    ⟨p,up q qg p hp qp,fp⟩)
  have nx := checked d l top hx
  have ny := checked d l top hy
  have nz := checked d l top hz
  have rev (b : A) : Core.truth R revF ![w f,w cx,w b] ↔ graphValue R (w f) (w b) (w cx) :=
    realEval (E := R) (0 : Fin 3) 2 1 ![w f,w cx,w b]
  have eq := uniq _ _ _ ((rev cy).mp ((triple s nf nx ny revF).mpr ⟨q,qg,fq⟩))
    ((rev cz).mp ((triple s nf nx nz revF).mpr ⟨r,up u ug r hr ur,fr⟩))
  obtain ⟨i,ig,hi⟩ := (s.eqIff ny nz).mp eq
  exact reflectCheck d l top y z cy cz i hy hz (sub ig) hi

-- Bound the fibers of the inverse relation of an alleged injection.
private theorem noCollapse [Countable A] [Nonempty Y] (d : TwoStep.Data E C U V) (l : laws E N)
    (top : greatest E U V t) (cc : ccc E U V)
    (s : TwoStep.View E C U V G J v) {j : A → Y} (inc : Inclusion E J j)
    (read : ∀ x c, check E N t x c → v c = j x)
    {o a b} (wo : Omega.leastInductive E o) (oa : setIncl E o a)
    (succ : isSuccessorCardinal E a b) : ¬ injectsInto J (j b) (j a) := by
  rintro ⟨F,graph,range,inj⟩
  obtain ⟨f,nf,rfl⟩ := s.onto F
  obtain ⟨p,pg,fp⟩ := (triple s nf nf nf uniqueF).mp ((uniqueSem J _).mpr inj)
  obtain ⟨_,c⟩ := code.{w} C revF
  obtain ⟨D,u,fam⟩ := collect (N := N) d.H d.ac c U V t p f a b ⟨d.ord,top⟩ cc
    (separate d l top nf (s.gen.1.1 _ pg) fp)
  have bound := fam.2.2.2.2 a o succ.1 wo oa (inclusionInjection d.H fun _ h => h)
  apply (successorBounds E d.H a b succ).1
  refine injectionTrans d.H (inclusionInjection d.H ?_) bound
  intro y hy
  obtain ⟨z,hz⟩ := (graph.1.1 _).mp ((inc.mem _ _).mpr hy)
  obtain ⟨x,hx,rfl⟩ := (inc.elements a z).mp (range _ _ hz)
  obtain ⟨cx,dx,_⟩ := (l.2.2.1 t).1 x
  obtain ⟨cy,dy,_⟩ := (l.2.2.1 t).1 y
  rw [← read x cx dx,← read y cy dy] at hz
  obtain ⟨q,qg,fq⟩ := (triple s nf (checked d l top dx) (checked d l top dy) revF).mp
    ((realEval (E := J) (0 : Fin 3) 2 1 ![v f,v cx,v cy]).mpr hz)
  obtain ⟨r,rg,rp,rq⟩ := s.gen.1.2.2.2 p pg q qg
  have hr := s.gen.1.1 r rg
  obtain ⟨B,hB⟩ := (fam.1.1.1 x).mp hx
  refine (fam.2.2.1 y).mpr ⟨x,B,hB,((fam.2.1 x B hB).2 y).mpr
    ⟨hy,r,hr,rp,cx,cy,dx,dy,?_⟩⟩
  exact (d.goodF ![f,cx,cy] (parse revF) Fin.elim0).1 q r (s.gen.1.1 _ qg) hr rq fq

namespace Inclusion
variable {j : A → Y} (h : Inclusion E J j) [Nonempty Y]
include h

omit [Nonempty A] in
theorem liftInjection (H : modelsZF J) {a b} (i : injectsInto E a b) :
    injectsInto J (j a) (j b) := by
  obtain ⟨f,g,r,k⟩ := i
  have back {x y} (v : graphValue J (j f) x y) :
      ∃ u w, x = j u ∧ y = j w ∧ graphValue E f u w := by
    obtain ⟨z,hz,p⟩ := v
    obtain ⟨d,hd,rfl⟩ := (h.elements f z).mp hz
    obtain ⟨u,_,w,q⟩ := g.2 d hd
    obtain ⟨rfl,rfl⟩ := (pairEquality J H _ _ _ _ _ _ p ((h.pair _ _ _).mpr q)).mp rfl
    exact ⟨u,w,rfl,rfl,d,hd,q⟩
  refine ⟨j f,⟨⟨?_,?_⟩,?_⟩,?_,?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨u,hu,rfl⟩ := (h.elements a x).mp hx
      obtain ⟨w,hw⟩ := (g.1.1 u).mp hu
      exact ⟨j w,(h.graph _ _ _).mpr hw⟩
    · rintro ⟨y,hy⟩
      obtain ⟨u,w,rfl,rfl,hw⟩ := back hy
      exact (h.mem _ _).mpr ((g.1.1 _).mpr ⟨w,hw⟩)
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := (h.elements a x).mp hx
    obtain ⟨w,hw,unique⟩ := g.1.2 u hu
    refine ⟨j w,(h.graph _ _ _).mpr hw,?_⟩
    intro y hy
    obtain ⟨u',w',e,rfl,hw'⟩ := back hy
    obtain rfl := h.inj e
    exact congrArg j (unique _ hw')
  · intro z hz
    obtain ⟨d,hd,rfl⟩ := (h.elements f z).mp hz
    obtain ⟨u,hu,w,q⟩ := g.2 d hd
    exact ⟨j u,(h.mem _ _).mpr hu,j w,(h.pair _ _ _).mpr q⟩
  · intro x y hy
    obtain ⟨u,w,rfl,rfl,hw⟩ := back hy
    exact (h.mem _ _).mpr (r _ _ hw)
  · intro x y z hx hy
    obtain ⟨u,w,rfl,rfl,hw⟩ := back hx
    obtain ⟨u',w',rfl,e,hw'⟩ := back hy
    obtain rfl := h.inj e
    exact congrArg j (k _ _ _ hw hw')

omit [Nonempty A] in
theorem ord (H : modelsZF J) {a} (o : isOrdSet E a) : isOrdSet J (j a) := by
  have tr {b} (t : transSet E b) : transSet J (j b) := by
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := (h.elements b x).mp hx
    obtain ⟨w,hw,rfl⟩ := (h.elements u y).mp hy
    exact (h.mem _ _).mpr (t _ hu _ hw)
  refine ordOfTransitiveMembers H (tr o.1) ?_
  intro x hx
  obtain ⟨u,hu,rfl⟩ := (h.elements a x).mp hx
  exact tr (ordMember o hu).1

omit [Nonempty A] [Nonempty Y] in
theorem inductiveIff (a) : Omega.inductiveSet J (j a) ↔ Omega.inductiveSet E a := by
  constructor
  · rintro ⟨⟨z,hz,void⟩,step⟩
    obtain ⟨u,hu,rfl⟩ := (h.elements a z).mp hz
    refine ⟨⟨u,hu,fun x hx => void _ ((h.mem _ _).mpr hx)⟩,?_⟩
    intro x hx
    obtain ⟨y,hy,n⟩ := step _ ((h.mem _ _).mpr hx)
    obtain ⟨w,hw,rfl⟩ := (h.elements a y).mp hy
    refine ⟨w,hw,fun i => ?_⟩
    rw [← h.mem,n,h.mem,h.inj.eq_iff]
  · rintro ⟨⟨z,hz,void⟩,step⟩
    refine ⟨⟨j z,(h.mem _ _).mpr hz,?_⟩,?_⟩
    · intro x hx
      obtain ⟨u,hu,_⟩ := (h.elements z x).mp hx
      exact void u hu
    intro x hx
    obtain ⟨u,hu,rfl⟩ := (h.elements a x).mp hx
    obtain ⟨w,hw,n⟩ := step u hu
    refine ⟨j w,(h.mem _ _).mpr hw,fun i => ?_⟩
    rw [h.elements,h.elements]
    constructor
    · rintro ⟨b,hb,rfl⟩
      rcases (n b).mp hb with l|l
      · exact .inl ⟨_,l,rfl⟩
      · exact .inr (congrArg j l)
    · rintro (⟨b,hb,rfl⟩|rfl)
      · exact ⟨_,(n _).mpr (.inl hb),rfl⟩
      · exact ⟨_,(n _).mpr (.inr rfl),rfl⟩

omit [Nonempty A] in
theorem omega (H : modelsZF J) (ac : Core.satisfies J choiceAx default)
    {o} (wo : Omega.leastInductive E o) (io : isInitial E o) :
    Omega.leastInductive J (j o) := by
  obtain ⟨a,⟨wa,_⟩,_⟩ := omegaExists J H
  have sub := wa.2 _ ((h.inductiveIff o).mpr wo.1)
  have cmp := ordinalComparison J H a (j o) (omegaInitial H ac wa).1 (h.ord H io.1)
  rcases cmp.2.2.2.1.mp sub with ha|ha
  · obtain ⟨b,hb,rfl⟩ := (h.elements o a).mp ha
    have bb := wo.2 b ((h.inductiveIff b).mp wa.1) b hb
    exact (io.1.2.2.1 b hb bb).elim
  · exact ha ▸ wa

theorem successor (H : modelsZF E) (K : modelsZF J) {a b}
    (s : isSuccessorCardinal E a b) (i : isInitial J (j a))
    (no : ¬ injectsInto J (j b) (j a)) :
    isSuccessorCardinal J (j a) (j b) := by
  obtain ⟨c,sc,_⟩ := hartogsSuccessor J K _ i
  have bd := successorBounds J K _ _ sc
  rcases bd.2.1 _ (h.ord K s.2.1.1) no with hc|hc
  · obtain ⟨x,hx,rfl⟩ := (h.elements b c).mp hc
    exact (bd.1 (h.liftInjection K (((successorBounds E H _ _ s).2.2 x).mp hx).2)).elim
  · exact hc ▸ sc

end Inclusion

theorem preserve : Specs.JointFoundations.FND02.MAViewCardinals.preserve_type.{w} := by
  intro A Y _ _ _ E J C N o l k H U V t pre top cc G v j gen onto ev sound inj elements read zf ac
  have d : TwoStep.Data E C U V := ⟨H.zf,H.ac,pre,H.valid U V pre⟩
  have s : TwoStep.View E C U V G J v := ⟨gen,onto,ev,sound⟩
  have h : Inclusion E J j := ⟨inj,elements⟩
  have wo := h.omega zf ac H.omega H.first.1
  have first := h.successor H.zf zf H.first (omegaInitial zf ac wo)
    (noCollapse d H.names top cc s h read H.omega (fun _ hx => hx) H.first)
  exact ⟨wo,first,h.successor H.zf zf H.second first.2.1
    (noCollapse d H.names top cc s h read H.omega
      (H.first.2.1.1.1 o H.first.2.2.1) H.second)⟩

end JointFoundations.FND02.MAViewCardinals
