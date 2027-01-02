import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalCuts
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CopyCut

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalStages
open JointFoundations.FND02 JointFoundations.FND02.Core
universe u
namespace PC2D1.FND06.InternalCuts
open InternalIteration InternalEvaluation Reflection ExtenderTruth.Codes

variable {M : Type u} [Nonempty M] {E : M → M → Prop}
variable {o t i j b k r g P : M}

theorem restrictNames (Z : modelsZF E) {A H : M} (large : setIncl E P A)
    (h : InternalIteration.Collapse E A k r g H) :
    ∃ C d, (∀ z, E z d ↔ ∃ f a, Rep E P k r f a ∧ kuratowski E f a z) ∧
      graphOn E C d ∧ ∀ f a x, Name E C f a x ↔ E f P ∧ Name E H f a x := by
  obtain ⟨_,D,_,_,dom,gh,_⟩ := h
  let test := fun z => ∃ f a, E f P ∧ kuratowski E f a z
  have dt : Reflection.D E (fun s : Unit → M => test (s ())) := by
    unfold test
    apply Reflection.D.ex
    apply Reflection.D.ex
    exact (memC E (some none) P).and (pairD E (some none) none (some (some ())))
  obtain ⟨_,q,v,hq⟩ := one (P := test) dt
  obtain ⟨d,hd,_⟩ := exactSubset E Z q v D
  simp_rw [hq] at hd
  have small (z) : E z d ↔ ∃ f a, Rep E P k r f a ∧ kuratowski E f a z := by
    rw [hd,dom]
    constructor
    · rintro ⟨⟨f,a,hf,u⟩,l,c,hl,w⟩
      obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique u w
      exact ⟨f,a,⟨hl,hf.2⟩,u⟩
    · rintro ⟨f,a,hf,u⟩
      exact ⟨⟨f,a,⟨large f hf.1,hf.2⟩,u⟩,f,a,hf.1,u⟩
  obtain ⟨_,p,w,hp⟩ := Reflection.D.binary (R := graphValue E H) (graphC E H true false)
  obtain ⟨C,hC,hv⟩ := (exactGraph E Z p w d (by
    simp_rw [hp]
    exact fun z hz => gh.1.2 z ((hd z).mp hz).1)).exists
  simp_rw [hp] at hv
  refine ⟨C,d,small,hC,fun f a x => ?_⟩
  constructor
  · rintro ⟨z,hz,hy⟩
    obtain ⟨l,c,hl,u⟩ := (small z).mp ((hv z x).mp hy).1
    obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique hz u
    exact ⟨hl.1,z,hz,((hv z x).mp hy).2⟩
  · rintro ⟨hf,z,hz,hy⟩
    exact ⟨z,hz,(hv z x).mpr ⟨(hd z).mpr ⟨(gh.1.1 z).mpr ⟨x,hy⟩,f,a,hf,hz⟩,hy⟩⟩

omit [Nonempty M] in
theorem activeUnique {d c l s h : M} (tree : graphOn E t d) (hi : E i d)
    (a : Active E t i b k r g) (a' : Active E t i c l s h) :
    b = c ∧ k = l ∧ r = s ∧ g = h := by
  obtain ⟨x,y,z,hx,u,v,w⟩ := a
  obtain ⟨x',y',z',hx',u',v',w'⟩ := a'
  obtain rfl := (tree.1.2 i hi).unique hx hx'
  obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique u u'
  obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique v v'
  exact ⟨rfl,rfl,ChangeBase.pairUnique w w'⟩

theorem nameGraph (Z : modelsZF E) (nice : OmegaTree E o t)
    (st : InternalStages.Result E o t o) (hi : E i o) (next : Next E i j)
    (act : Active E t i b k r g) (sub : ∀ f, E f P → Domain E o t b f) :
    ∃ C d, (∀ z, E z d ↔ ∃ f a, Rep E P k r f a ∧ kuratowski E f a z) ∧
      graphOn E C d ∧ ∀ f a x, Name E C f a x ↔ Rep E P k r f a ∧ QuotientName E o t i f a x := by
  have success := st.active i j b k r g hi next act
  have ev := success.realizes.extended.1
  have ij := (next i).mpr (.inr rfl)
  obtain ⟨v,D,U,calculation,cov,_⟩ := ev.bounds P
  obtain ⟨n,T,H,_,_,entry,step⟩ := calculation.2.2.2.2 i ij
  rcases step with ⟨⟨x,hx,empty⟩,_⟩|⟨c,l,s,h,A,a,_,_,_,_,ha,collapse,_⟩
  · obtain ⟨y,_,_,hy,⟨u,_,_,_,hu⟩,_⟩ := act
    obtain rfl := (nice.2.1.1.2 i hi).unique hx hy
    exact (empty u ((hu u).mpr (.inl rfl))).elim
  obtain ⟨rfl,rfl,rfl,rfl⟩ := activeUnique nice.2.1 hi act a
  have le : Le E b j := success.realizes.extended.2.1.2.2.1
  have incl : setIncl E P A := fun f hf => cov.2 b A le ha f hf (sub f hf)
  obtain ⟨C,d,dom,gr,eq⟩ := restrictNames Z incl collapse
  have lift := ev.restrictName v D U calculation i H ij entry
  refine ⟨C,d,dom,gr,fun f a x => ?_⟩
  rw [eq]
  constructor
  · rintro ⟨hf,hx⟩
    have q := lift f a x hx
    exact ⟨⟨hf,(success.realizes.legalNames f a x q).2⟩,q⟩
  · rintro ⟨hf,q⟩
    obtain ⟨_,L,_,_,hl,gh,_⟩ := collapse
    obtain ⟨z,hz⟩ := (pairExists E Z f a).exists
    obtain ⟨y,hy,_⟩ := gh.1.2 z ((hl z).mpr ⟨f,a,⟨incl f hf.1,hf.2⟩,hz⟩)
    have ny : Name E H f a y := ⟨z,hz,hy⟩
    obtain rfl := ev.functional i ij f a x y q (lift f a y ny)
    exact ⟨hf.1,ny⟩


/-- The set of values of all the restricted names exists even before
identifying its height in the next model. -/
theorem nameRange (Z : modelsZF E) {C d : M}
    (dom : ∀ z, E z d ↔ ∃ f a, Rep E P k r f a ∧ kuratowski E f a z)
    (gr : graphOn E C d) :
    ∃ U, ∀ x, E x U ↔ ∃ f a, Name E C f a x := by
  obtain ⟨U,hU⟩ := (existsRange E Z C).exists
  refine ⟨U,fun x => (hU x).trans ⟨?_,?_⟩⟩
  · rintro ⟨z,hz⟩
    obtain ⟨f,a,_,u⟩ := (dom z).mp ((gr.1.1 z).mpr ⟨x,hz⟩)
    exact ⟨f,a,z,u,hz⟩
  · rintro ⟨_,_,z,_,hz⟩
    exact ⟨z,hz⟩

omit [Nonempty M] in
theorem collapseOfTransitiveRange {C d U : M} (s : InternalStages.Success E o t i j b k r g)
    (dom : ∀ z, E z d ↔ ∃ f a, Rep E P k r f a ∧ kuratowski E f a z)
    (gr : graphOn E C d)
    (eq : ∀ f a x, Name E C f a x ↔ Rep E P k r f a ∧ QuotientName E o t i f a x)
    (rangeEq : ∀ x, E x U ↔ ∃ f a, Name E C f a x) (tr : transSet E U) :
    InternalIteration.Collapse E P k r g C := by
  obtain ⟨p,_,pk,pr,_⟩ := s.usable.1.2.2.2.2.2.2.2
  refine ⟨p,d,pk,pr,dom,gr,fun f a x hx => ⟨fun h c y hy => ?_,fun y hy => ?_⟩⟩
  · exact s.realizes.tests p pk pr f a x h c y ((eq f a x).mp hx).2 ((eq h c y).mp hy).2
  · exact (rangeEq y).mp (tr x ((rangeEq x).mpr ⟨f,a,hx⟩) y hy)

omit [Nonempty M] in
theorem Level.members {S : M → Prop} {a A : M} (lev : Level E S a A) :
    ∀ x, E x A → S x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,v,h⟩ := lev
  exact fun x hx => ((h a A v x).mp hx).1

omit [Nonempty M] in
theorem Level.container {S : M → Prop} {a A : M} (lev : Level E S a A)
    (lim : ∀ z, E z a → ∃ w, E w a ∧ E z w)
    (tr : ∀ x, S x → ∀ y, E y x → S y) :
    ∀ x, E x A → ∃ B, E B A ∧ E x B := by
  obtain ⟨_,_,_,d,H,_,sh,n,gh,v,h⟩ := lev
  intro x hx
  obtain ⟨sx,z,W,hz,hw,sub⟩ := (h a A v x).mp hx
  obtain ⟨w,wa,zw⟩ := lim z hz
  obtain ⟨B,hb,_⟩ := gh.1.2 w ((n w).mpr (.inl wa))
  have sb : S B := by
    obtain ⟨u,hu,_,_,p,hp,he⟩ := hb
    exact tr p (tr u (tr H sh u hu) p ((he p).mpr (.inr rfl))) B ((hp B).mpr (.inr rfl))
  exact ⟨B,(h a A v B).mpr ⟨sb,w,B,wa,hb,fun _ u => u⟩,
    (h w B hb x).mpr ⟨sx,z,W,zw,hw,sub⟩⟩

/-- The graph of the edge on the parent cut, read off the collapse
using constant names with seed k. -/
theorem edgeGraph (Z : modelsZF E) {C γ : M}
    (s : InternalStages.Success E o t i j b k r g)
    (lev : Level E (Domain E o t b) γ P)
    (lim : ∀ z, E z γ → ∃ w, E w γ ∧ E z w)
    (frag : Fragment E (Domain E o t b) P k)
    (eq : ∀ f a x, Name E C f a x ↔ Rep E P k r f a ∧ QuotientName E o t i f a x) :
    ∃ J, graphOn E J P ∧ ∀ x y, graphValue E J x y ↔ E x P ∧ Map E o t b j x y := by
  have ev := s.realizes.extended.1
  have anc := s.realizes.extended.2.1
  have cont := lev.container lim (ev.trans b anc.2.2.1)
  let R := fun x y => ∃ f, (∀ z, E z k → graphValue E f z x) ∧ Name E C f k y
  have dr : Def₂ E R := by
    intro α x y
    unfold R Name
    apply Reflection.D.ex
    refine Reflection.D.and ?_ ?_
    · apply Reflection.D.all
      exact (memC E none k).imp (graphD E (some none) none (some (some x)))
    · apply Reflection.D.ex
      exact ((pairD E (0 : Fin 3) 1 2).sub ![.inl (some none),.inr k,.inl none]).and
        (graphC E C none (some (some y)))
  have iffR (x) (hx : E x P) (y) : R x y ↔ Map E o t b j x y := by
    rw [s.realizes.constants]
    constructor
    · rintro ⟨f,c,n⟩
      obtain ⟨hf,q⟩ := (eq f k y).mp n
      exact ⟨f,hf.2.1,c,q⟩
    · rintro ⟨f,hf,c,q⟩
      obtain ⟨W,hw,xw⟩ := cont x hx
      have valid := s.realizes.legalNames f k y q
      obtain ⟨hk,_⟩ := frag.2.2.2
      refine ⟨f,c,(eq f k y).mpr ⟨⟨frag.2.2.1 k W f hk hw valid.1 ?_,valid.2⟩,q⟩⟩
      intro p hp
      obtain ⟨z,hz,w,uw⟩ := hf.2 p hp
      obtain rfl := (hf.1.2 z hz).unique (show graphValue E f z w from ⟨p,hp,uw⟩) (c z hz)
      exact ⟨z,hz,_,xw,uw⟩
  obtain ⟨_,p,v,hr⟩ := Reflection.D.binary (R := R) (dr true false)
  obtain ⟨J,hJ,hv⟩ := (exactGraph E Z p v P (by
    intro x hx
    simp_rw [hr,iffR x hx]
    exact ev.total b j (.inr rfl) anc x (lev.members x hx))).exists
  refine ⟨J,hJ,fun x y => (hv x y).trans ?_⟩
  rw [hr]
  exact and_congr_right fun hx => iffR x hx y

omit [Nonempty M] in
theorem Level.transitive {S : M → Prop} {a A : M} (lev : Level E S a A) :
    transSet E A := by
  obtain ⟨_,_,ord,_,_,_,_,_,_,v,h⟩ := lev
  intro x hx y hy
  obtain ⟨_,z,W,hz,hw,sub⟩ := (h a A v x).mp hx
  obtain ⟨sy,l,L,hl,hh,t⟩ := (h z W hw y).mp (sub y hy)
  exact (h a A v y).mpr ⟨sy,l,L,ord.1 _ hz _ hl,hh,t⟩

omit [Nonempty M] in
theorem rangeSubsetImage {C U : M} (s : InternalStages.Success E o t i j b k r g)
    (tr : transSet E P) (image : Map E o t b j P U)
    (eq : ∀ f a x, Name E C f a x ↔ Rep E P k r f a ∧ QuotientName E o t i f a x) :
    ∀ x, (∃ f a, Name E C f a x) → E x U := by
  rintro x ⟨f,a,n⟩
  obtain ⟨⟨fp,gf,ar⟩,q⟩ := (eq f a x).mp n
  obtain ⟨h,_,constant,qn⟩ := (s.realizes.constants P U).mp image
  obtain ⟨_,_,_,_,kr,_,_,p,_,pk,pr,pres,_⟩ := s.usable.1
  obtain ⟨z,hz,_⟩ := pr.2.1 a k ar kr
  refine ((s.realizes.tests p pk pr f a x h k U q qn).2).mpr
    ⟨k,r,z,pres.2.2.1,hz,pr.2.2.2.1 a k z ar kr hz,?_⟩
  intro u v w hu hv hw
  refine ⟨fun _ => ?_,fun _ => pk.2.2.2.1 u v w hu hv hw⟩
  obtain ⟨y,hy,_⟩ := gf.1.2 u hu
  obtain ⟨d,hd,_,_,e,he,uu⟩ := hy
  exact ⟨y,P,⟨d,hd,_,by assumption,e,he,uu⟩,constant v hv,
    tr e (tr d (tr f fp d hd) e ((uu e).mpr (.inr rfl))) y ((he y).mpr (.inr rfl))⟩

/-- The rank bound needed for the reverse inclusion, stated on the
parent domain and its actual critical point. -/
def ParentBound (E : M → M → Prop) (o t b k P : M) :=
  ∀ (S : Set M) (B : PreExtender.Base S {x // Domain E o t b x}),
    B.s = (fun x y => E x.val y.val) → B.cut.val = k →
    ∀ v : {x // Domain E o t b x}, v.val = P →
    ∃ α, Nonempty (DomainCopy.LimitRank B α v)

omit [Nonempty M] in
theorem imageSubsetRange {C U : M} (s : InternalStages.Success E o t i j b k r g)
    (bound : ParentBound E o t b k P) (hp : Domain E o t b P) (image : Map E o t b j P U)
    (eq : ∀ f a x, Name E C f a x ↔ Rep E P k r f a ∧ QuotientName E o t i f a x) :
    ∀ x, E x U → ∃ f a, Name E C f a x := by
  obtain ⟨ns,np,nt,A,_,_,cut,_,_,_,names,maps,_⟩ := s.presentation
  let V : {x // Domain E o t b x} := ⟨P,hp⟩
  obtain ⟨α,⟨L⟩⟩ := bound _ A.B A.parent cut V rfl
  have ev := s.realizes.extended.1
  have hu := ((maps V (A.map V)).mpr rfl)
  have same := (ev.total b j (.inr rfl) s.realizes.extended.2.1 P hp).unique image hu
  intro x hx
  rw [same] at hx
  let y : {z // Domain E o t j z} :=
    ⟨x,ev.trans j (.inr rfl) _ (A.map V).property _ hx⟩
  obtain ⟨w,hw⟩ := A.repr.surjective y
  have mem : ExtenderTruth.edge A.F A.rank w
      (ExtenderTruth.name A.F A.rank (A.const V,⟨A.B.κ,A.B.lt⟩)) := by
    apply (A.iso (Core.mem (0 : Fin 2) 1) ![w,
      ExtenderTruth.name A.F A.rank (A.const V,⟨A.B.κ,A.B.lt⟩)]).mpr
    change E (A.repr w).val (A.map V).val
    rw [hw]
    exact hx
  obtain ⟨f,a,rfl,hf⟩ := DomainCopy.boundedName A.fragment A.rank A.const A.constant
    mem (V := V) (by intro l; exact fun z h => (congrArg (A.B.s z) (A.constant V l)).mp h)
  have q := names f a
  rw [hw] at q
  have small := L.bound A.fragment f hf
  have inside : E f.val.val P := (congrFun (congrFun A.parent f.val) V).mp small
  exact ⟨_,_,(eq _ _ _).mpr ⟨⟨inside,(s.realizes.legalNames _ _ _ q).2⟩,q⟩⟩


open Core.ClassRec in
omit [Nonempty M] in
theorem parentBoundOfHierarchy {γ : M}
    (hp : Domain E o t b P) (hk : Domain E o t b k) (hγ : Domain E o t b γ)
    (ho : Domain E o t b o)
    (conditions :
      let Q := {x // Domain E o t b x}
      letI : Nonempty Q := ⟨⟨k,hk⟩⟩
      let R := fun x y : Q => E x.val y.val
      let β : Q := ⟨γ,hγ⟩
      let ω : Q := ⟨o,ho⟩
      modelsZF R ∧ Core.satisfies R Core.choiceAx default ∧
      isInitial R β ∧ Omega.leastInductive R ω ∧ setIncl R ω β ∧ isCofinality R β β ∧
      E k γ ∧ ∃ p q : Rel 0, hierarchy R (instanceRel R p Fin.elim0)
        (instanceRel R q Fin.elim0) ∧ instanceRel R q Fin.elim0 β ⟨P,hp⟩) :
    ParentBound E o t b k P := by
  let Q := {x // Domain E o t b x}
  let : Nonempty Q := ⟨⟨k,hk⟩⟩
  let β : Q := ⟨γ,hγ⟩
  let ω : Q := ⟨o,ho⟩
  intro S B rel cut v eq
  obtain ⟨z,ac,init,om,sub,cof,lt,p,q,hier,hv⟩ := conditions
  have ord : B.s B.cut β := (congrFun (congrFun rel B.cut) β).mpr (by
    change E B.cut.val γ
    rwa [cut])
  have e : (⟨P,hp⟩ : Q) = v := Subtype.ext eq.symm
  rw [e] at hv
  have result := CopyCut.hierarchy (B := B)
  rw [← rel] at z ac init om sub cof hier hv
  obtain ⟨L,_⟩ := result z ac β ω init om sub cof ord p q hier v hv
  exact ⟨β,⟨L⟩⟩

open FirstOrder.Language
open private realizeMember from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder

private theorem transReal (R : M → M → Prop) (s : Fin 1 → M) :
    Core.satisfies R (Core.membershipTransitive 0) s ↔ transSet R (s 0) := by
  let _ := Core.interpret R
  simp only [Core.satisfies, Core.membershipTransitive, Core.subset, Core.ball,
    univClause, Formula.realize_imp, realizeMember, Option.elim, transSet, setIncl]

/-- Assemble the two local graphs without choosing a representative
externally for each element of the ultrapower. -/
theorem localGraphs (Z : modelsZF E) (nice : OmegaTree E o t)
    (st : InternalStages.Result E o t o) (hi : E i o) (next : Next E i j)
    (act : Active E t i b k r g) {γ : M}
    (lev : Level E (Domain E o t b) γ P)
    (lim : ∀ z, E z γ → ∃ w, E w γ ∧ E z w)
    (frag : Fragment E (Domain E o t b) P k)
    (bound : ParentBound E o t b k P) :
    ∃ U C J, Map E o t b j P U ∧ InternalIteration.Collapse E P k r g C ∧
      (∀ f a x, Name E C f a x ↔ Rep E P k r f a ∧ QuotientName E o t i f a x) ∧
      (∀ x, E x U ↔ ∃ f a, Name E C f a x) ∧
      graphOn E J P ∧ ∀ x y, graphValue E J x y ↔ E x P ∧ Map E o t b j x y := by
  have s := st.active i j b k r g hi next act
  have ext := s.realizes.extended
  obtain ⟨U,im,_⟩ := ext.1.total b j (.inr rfl) ext.2.1 P lev.2.1
  obtain ⟨C,d,dom,gr,eq⟩ := nameGraph Z nice st hi next act lev.members
  obtain ⟨J,hJ⟩ := edgeGraph Z s lev lim frag eq
  have rangeEq (x) : E x U ↔ ∃ f a, Name E C f a x :=
    ⟨imageSubsetRange s bound lev.2.1 im eq x,rangeSubsetImage s lev.transitive im eq x⟩
  have tr : transSet E U := by
    obtain ⟨ns,np,nt,A,_,_,_,_,_,_,_,maps,el⟩ := s.presentation
    let V : {x // Domain E o t b x} := ⟨P,lev.2.1⟩
    have hu := (maps V (A.map V)).mpr rfl
    have same := (ext.1.total b j (.inr rfl) ext.2.1 P lev.2.1).unique im hu
    rw [same]
    have trP : transSet (stage E (Domain E o t b) np).r V :=
      fun x hx y hy => lev.transitive _ hx _ hy
    have moved := el (Core.membershipTransitive (0 : Fin 1)) ![V]
    intro x hx y hy
    have tx := ext.1.trans j (.inr rfl) _ (A.map V).property x hx
    have ty := ext.1.trans j (.inr rfl) x tx y hy
    have h : transSet (stage E (Domain E o t j) nt).r (A.map V) :=
      (transReal _ _).mp (moved.mp ((transReal _ _).mpr trP))
    exact h ⟨x,tx⟩ hx ⟨y,ty⟩ hy
  exact ⟨U,C,J,im,collapseOfTransitiveRange s dom gr eq rangeEq tr,eq,rangeEq,hJ⟩


/-- Evaluate a fixed indexing formula on the base, label and height. -/
def Index (E : M → M → Prop) (o t i : M) (p : TupleForm 3) (a x β : M) :=
  ∃ (ha : Domain E o t i a) (hx : Domain E o t i x) (hβ : Domain E o t i β),
    letI : Nonempty {z // Domain E o t i z} := ⟨⟨a,ha⟩⟩
    Core.satisfies (fun u v : {z // Domain E o t i z} => E u.val v.val)
      p ![⟨a,ha⟩,⟨x,hx⟩,⟨β,hβ⟩]

omit [Nonempty M] in
theorem indexMove (st : InternalStages.Result E o t o) {a x β a' x' : M} {p : TupleForm 3}
    (idx : Index E o t i p a x β) (ma : Map E o t i j a a') (mx : Map E o t i j x x') :
    ∃ y, Map E o t i j β y ∧ Index E o t j p a' x' y := by
  obtain ⟨ha,hx,hβ,h⟩ := idx
  obtain ⟨s,w,f,m,el⟩ := st.elementary i j ma.1
  let A : {z // Domain E o t i z} := ⟨a,ha⟩
  let X : {z // Domain E o t i z} := ⟨x,hx⟩
  let B : {z // Domain E o t i z} := ⟨β,hβ⟩
  have unique := (st.evaluated j ma.1.2.1).total i j (.inr rfl) ma.1
  have ea := (unique a ha).unique ma ((m A (f A)).mpr rfl)
  have ex := (unique x hx).unique mx ((m X (f X)).mpr rfl)
  subst a' x'
  refine ⟨_,(m B (f B)).mpr rfl,(f A).property,(f X).property,(f B).property,?_⟩
  have move := (el p ![A,X,B]).mp h
  have e : f ∘ ![A,X,B] = ![f A,f X,f B] := by
    funext z
    fin_cases z <;> rfl
  exact (congrArg (Core.satisfies (stage E (Domain E o t j) w).r p) e).mp move

/- Transport strict descent to indexed heights. The base at each node
is the image of a single root parameter. -/
omit [Nonempty M] in
theorem decreaseOfIndex (st : InternalStages.Result E o t o)
    {p : TupleForm 3} {z η a a' x x' β δ : M}
    (anc : Ancestor E o t i j)
    (base : Map E o t z i η a) (base' : Map E o t z j η a')
    (desc : ∃ y, Map E o t i j x y ∧ E x' y)
    (idx : Index E o t i p a x β) (idx' : Index E o t j p a' x' δ)
    (mono : ∀ u v l h, Index E o t j p a' u l → Index E o t j p a' v h → E u v → E l h) :
    ∃ y, Map E o t i j β y ∧ E δ y := by
  have ev := st.evaluated j anc.2.1
  obtain ⟨w,m,h⟩ := (ev.compose z i j (.inr rfl) base.1 anc η a').mp base'
  have domain : Domain E o t z η := by
    obtain ⟨_,_,_,_,_,v,_,d,_⟩ := base
    exact d z η v
  obtain rfl := (ev.total z i anc.2.2.1 base.1 η domain).unique base m
  obtain ⟨y,my,lt⟩ := desc
  obtain ⟨l,ml,il⟩ := indexMove st idx h my
  exact ⟨l,ml,mono x' y δ l idx' il lt⟩


namespace Heights
open Core.Recursion Core.ClassRec Core.OrdinalRec
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private higher selfCard selfCof from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences

def InfiniteSuccessor (E : M → M → Prop) (y : M) :=
  ∃ k, isSuccessorCardinal E k y ∧
    (isInitial E k ∧ ∃ o, Omega.leastInductive E o ∧ setIncl E o k)

theorem above (Z : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    {a : M} (ha : isOrdSet E a) : ∃ y, E a y ∧ InfiniteSuccessor E y := by
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E Z
  obtain ⟨t,⟨card,it⟩,_⟩ := cardinalExists E Z ac a
  have io := omegaInitial Z ac ho
  obtain ⟨k,ik,ok,tk⟩ : ∃ k, isInitial E k ∧ setIncl E o k ∧ setIncl E t k := by
    rcases (ordinalComparison E Z o t io.1 it.1).1 with h|h|h
    · exact ⟨t,it,it.1.1 _ h,fun _ x => x⟩
    · subst t
      exact ⟨o,io,fun _ x => x,fun _ x => x⟩
    · exact ⟨o,io,fun _ x => x,io.1.1 _ h⟩
  obtain ⟨y,sy,_⟩ := hartogsSuccessor E Z k ik
  have inj := injectionTrans Z (sizeInjections Z card.2.1).1 (inclusionInjection Z tk)
  exact ⟨y,((successorBounds E Z k y sy).2.2 a).mpr ⟨ha,inj⟩,k,sy,ik,o,ho,ok⟩

/-- A short internal graph cannot be unbounded in an infinite successor.
The union of its values still injects into the predecessor cardinal. -/
theorem bounded (Z : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    {y d f : M} (h : InfiniteSuccessor E y) (hd : E d y) (hf : Into E f d y) :
    ∃ b, E b y ∧ Into E f d b := by
  obtain ⟨k,sy,ik,o,ho,ok⟩ := h
  have iy := sy.2.1
  have oy : setIncl E o y := fun x hx => iy.1.1 _ sy.2.2.1 x (ok _ hx)
  have lim := infiniteInitialLimit E Z y o iy ho oy
  have small := (successorBounds E Z k y sy).2.2
  obtain ⟨u,hu,inj⟩ := boundedUnion E Z ac k o ik ho ok d f hf.1 ((small d).mp hd).2
    (fun i a v => ((small a).mp (hf.2 i a v)).2)
  have ord : isOrdSet E u := by
    apply ordOfTransitiveMembers Z
    · intro a ha z hz
      obtain ⟨i,l,v,al⟩ := (hu a).mp ha
      exact (hu z).mpr ⟨i,l,v,(ordMember iy.1 (hf.2 i l v)).1 a al z hz⟩
    · intro a ha
      obtain ⟨i,l,v,al⟩ := (hu a).mp ha
      exact (ordMember iy.1 (iy.1.1 _ (hf.2 i l v) _ al)).1
  obtain ⟨b,by',ub⟩ := higher iy.1 lim ((small u).mpr ⟨ord,inj⟩)
  refine ⟨b,by',hf.1,fun i a v => ?_⟩
  have sub : setIncl E a u := fun t ht => (hu t).mpr ⟨i,a,v,ht⟩
  rcases (ordinalComparison E Z a u (ordMember iy.1 (hf.2 i a v)) ord).1 with l|e|l
  · exact (ordMember iy.1 by').1 u ub a l
  · exact e.symm ▸ ub
  · exact (ord.2.2.1 u (sub u l) (sub u l)).elim

theorem cofinality (Z : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    {y : M} (h : InfiniteSuccessor E y) : isCofinality E y y := by
  have iy := h.choose_spec.1.2.1
  refine ⟨⟨y,selfCof iy.1,selfCard Z iy⟩,?_⟩
  rintro d hd ⟨s,co,card⟩
  obtain ⟨sd,ds⟩ := sizeInjections Z card.2.1
  obtain ⟨f,hf,rg,_⟩ := cantorBernstein E Z d s ds sd
  obtain ⟨b,hb,hfb⟩ := bounded Z ac h hd (f := f) ⟨hf,fun i a v => co.2.1 _ ((rg a).mpr ⟨i,v⟩)⟩
  obtain ⟨x,hx,le⟩ := co.2.2 b hb
  obtain ⟨i,v⟩ := (rg x).mp hx
  have xb := hfb.2 i x v
  rcases le with bx|rfl
  · exact iy.1.2.2.1 b hb ((ordMember iy.1 hb).1 x xb b bx)
  · exact iy.1.2.2.1 _ hb xb

variable {α : Type}

def Candidate (E : M → M → Prop) (a g y : M) :=
  E a y ∧ InfiniteSuccessor E y ∧
  ∀ z, isOrdSet E z → (∃ i, graphValue E g i z) → E z y

def candidateF (a g y : α) : Form α :=
  Core.mem a y ⊓ (Core.exist (Core.successorCardinal none (some y) ⊓
    Core.infiniteCardinal none) ⊓ Core.univ ((Core.ordinal none).imp
      ((Core.rangeEntry (some g) none).imp (Core.mem none (some y)))))

private theorem ordReal (z : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret E) α (Core.ordinal z) s ↔ isOrdSet E (s z) :=
  (ordinalRealize E s z).2.1

private theorem sucReal (k y : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret E) α (Core.successorCardinal k y) s ↔
      isSuccessorCardinal E (s k) (s y) := (successorRealize E s k y).1

private theorem infReal (k : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret E) α (Core.infiniteCardinal k) s ↔
      isInitial E (s k) ∧ ∃ o, Omega.leastInductive E o ∧ setIncl E o (s k) :=
  (sizeRealize E s k k).2.2.2

private theorem candReal (a g y : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret E) α (candidateF a g y) s ↔ Candidate E (s a) (s g) (s y) := by
  let _ := Core.interpret E
  simp only [candidateF,Candidate,InfiniteSuccessor,Formula.realize_inf,memReal,
    existClause,sucReal,infReal,univClause,Formula.realize_imp,ordReal,
    Core.rangeEntry,realEval,Option.elim]

def step : Rule 1 :=
  candidateF (some (some (some 0))) (some none) none ⊓
    Core.ball none (candidateF (some (some (some (some 0)))) (some (some none)) none).not

theorem stepReal (a i g y : M) :
    ruleValue E step ![a] i g y ↔ Candidate E a g y ∧ ∀ z, E z y → ¬ Candidate E a g z := by
  let _ := Core.interpret E
  simp only [ruleValue,Core.satisfies,step,Core.ball,univClause,Formula.realize_inf,
    Formula.realize_imp,Formula.realize_not,candReal,memReal,Option.elim,Matrix.cons_val_zero]

omit [Nonempty M] in
theorem Candidate.ord {a g y : M} (h : Candidate E a g y) : isOrdSet E y :=
  h.2.1.choose_spec.1.2.1.1

theorem stepTotal (Z : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    {a : M} (ha : isOrdSet E a) : OrdinalRec.total E step ![a] := by
  intro i _ g _
  obtain ⟨r,hr,_⟩ := existsRange E Z g
  obtain ⟨d,hd,_⟩ := exactSubset E Z (Core.ordinal (none : Option (Fin 0))) Fin.elim0 r
  have filt (x) : E x d ↔ (∃ j, graphValue E g j x) ∧ isOrdSet E x :=
    (hd x).trans (and_congr (hr x) (ordinalRealize E _ none).2.1)
  obtain ⟨_,u,_,hu,upper,_⟩ := ordinalFamily E Z d (fun x h => ((filt x).mp h).2)
  obtain ⟨w,hw,aw,uw⟩ := Reflection.common Z ha hu
  obtain ⟨b,wb,hb⟩ := above Z ac hw
  have ob := hb.choose_spec.1.2.1.1
  have cb : Candidate E a g b := by
    refine ⟨ob.1 w wb a aw,hb,fun z hz v => ob.1 w wb z ?_⟩
    rcases upper z ((filt z).mpr ⟨v,hz⟩) with l|e
    · exact hw.1 _ uw _ l
    · exact e.symm ▸ uw
  have defn : Reflection.D E (fun s : Unit → M => Candidate E a g (s ())) :=
    ⟨Fin 3,inferInstance,candidateF 0 1 2,![.inr a,.inr g,.inl ()],fun _ => candReal (E := E) (0 : Fin 3) 1 2 _⟩
  obtain ⟨y,⟨_,cy,m⟩,unique⟩ := Reflection.least Z (P := Candidate E a g) defn ⟨b,ob,cb⟩
  refine ⟨y,(stepReal a i g y).mpr ⟨cy,m⟩,fun z h => ?_⟩
  have c := (stepReal a i g z).mp h
  exact unique z ⟨c.1.ord,c⟩


def Applies (E : M → M → Prop) (p : TupleForm 3) (a x y : M) :=
  Core.satisfies E p ![a,x,y]

structure Enumeration (E : M → M → Prop) (p : TupleForm 3) (a : M) : Prop where
  total : ∀ x, isOrdSet E x → ∃! y, Applies E p a x y
  value : ∀ x y, Applies E p a x y → isOrdSet E x ∧ E a y ∧ InfiniteSuccessor E y
  mono : ∀ i j x y, Applies E p a i x → Applies E p a j y → E i j → E x y

def Uniform (p : TupleForm 3) : Prop :=
  ∀ {V : Type u} [Nonempty V] (r : V → V → Prop), SetTheory.models r Core.ZFC →
    ∀ a, isOrdSet r a → Enumeration r p a

/-- One formula in all models, including at internally infinite limit indices. -/
theorem uniformExists : ∃ p, Uniform.{u} p := by
  obtain ⟨q,hq⟩ := transfiniteRecursion.{u} step
  let p : TupleForm 3 := Formula.relabel (fun i => i.elim 2 (fun j => j.elim 1 (fun _ => 0))) q
  refine ⟨p,?_⟩
  intro V _ r Z a ha
  let _ := Core.interpret r
  have z : modelsZF r := fun σ h => Z σ (.inr h)
  have recn := (hq r z ![a] (stepTotal z (Z _ (.inl rfl)) ha)).1
  let F := instanceRel r q ![a]
  have eq (x y) : Applies r p a x y ↔ F x y := by
    unfold Applies p F instanceRel Core.satisfies
    refine Formula.realize_relabel.trans ?_
    apply iff_of_eq
    congr 1
    funext l
    rcases l with _|(_|n)
    · rfl
    · rfl
    · fin_cases n
      rfl
  have data (x y) (v : F x y) :
      ∃ g, Candidate r a g y ∧ ∀ t, r t x → ∀ w, F t w → graphValue r g t w := by
    obtain ⟨unique,g,_,ev,b,vb,hb⟩ := recn.2 x (recn.1 x y v)
    obtain rfl := unique.unique v vb
    exact ⟨g,((stepReal a x g y).mp hb).1,fun t ht w => (ev t ht w).mpr⟩
  constructor
  · intro x hx
    simp_rw [eq]
    exact (recn.2 x hx).1
  · intro x y v
    have f := (eq x y).mp v
    obtain ⟨_,cy,_⟩ := data x y f
    exact ⟨recn.1 x y f,cy.1,cy.2.1⟩
  · intro i j x y vx vy lt
    have fx := (eq i x).mp vx
    obtain ⟨_,cx,_⟩ := data i x fx
    obtain ⟨g,cy,prev⟩ := data j y ((eq j y).mp vy)
    exact cy.2.2 x cx.ord ⟨i,prev i lt x fx⟩

end Heights

section Absolute
variable {S T : Set M}

abbrev rel (E : M → M → Prop) (S : Set M) := fun x y : S => E x.val y.val

omit [Nonempty M] in
theorem inclusion (tr : Core.transitiveClass E S) :
    DomainCopy.Diagram (rel E S) E (fun x y => x.val = y) := by
  constructor
  · rintro a b x y rfl rfl
    exact Subtype.ext_iff
  · rintro a b x y rfl rfl
    rfl
  · exact fun _ a _ => ⟨a.val,rfl⟩
  · rintro x _ rfl b h
    exact ⟨⟨b,tr _ _ h x.property⟩,rfl⟩

omit [Nonempty M] in
theorem intoIff (tr : Core.transitiveClass E S) (f d a : S) :
    Into (rel E S) f d a ↔ Into E f.val d.val a.val := by
  have D := inclusion tr
  constructor
  · intro h
    refine ⟨D.graph rfl rfl h.1,fun i y v => ?_⟩
    obtain ⟨i',y',hi,hy,hv⟩ := D.rev.val (f := f.val) (g := f) rfl v
    change i'.val = i at hi
    change y'.val = y at hy
    subst i y
    exact h.2 i' y' hv
  · intro h
    refine ⟨D.rev.graph rfl rfl h.1,fun i y v => ?_⟩
    obtain ⟨_,_,rfl,rfl,hv⟩ := D.val (g := f.val) rfl v
    exact h.2 _ _ hv

omit [Nonempty M] in
theorem ordDown (tr : Core.transitiveClass E S) {a : S} (ha : isOrdSet E a.val) :
    isOrdSet (rel E S) a := by
  refine ⟨fun x hx y hy => ha.1 _ hx _ hy,?_,fun x h => ha.2.2.1 _ h,?_,?_⟩
  · rintro b sub ⟨x,hx⟩
    obtain ⟨z,hz,mn⟩ := ha.2.1 b.val (fun y h => sub ⟨y,tr _ _ h b.property⟩ h) ⟨x.val,hx⟩
    exact ⟨⟨z,tr _ _ hz b.property⟩,hz,fun y hy => mn y.val hy⟩
  · intro x hx y hy
    exact (ha.2.2.2.1 _ hx _ hy).imp Subtype.ext id
  · exact fun _ hx _ hy _ hz h => ha.2.2.2.2 _ hx _ hy _ hz h

theorem ordUp (Z : modelsZF E) (tr : Core.transitiveClass E S) {a : S}
    (ha : isOrdSet (rel E S) a) : isOrdSet E a.val := by
  have lift (x : S) (h : transSet (rel E S) x) : transSet E x.val := by
    intro y hy z hz
    have sy := tr _ _ hy x.property
    exact h ⟨y,sy⟩ hy ⟨z,tr _ _ hz sy⟩ hz
  apply ordOfTransitiveMembers Z (lift a ha.1)
  intro x hx
  exact lift ⟨x,tr _ _ hx a.property⟩ (ordMember ha hx).1

omit [Nonempty M] in
theorem omegaDown (tr : Core.transitiveClass E S) (ho : Omega.leastInductive E o) (so : o ∈ S) :
    Omega.leastInductive (rel E S) ⟨o,so⟩ := by
  constructor
  · obtain ⟨⟨z,hz,v⟩,succ⟩ := ho.1
    refine ⟨⟨⟨z,tr _ _ hz so⟩,hz,fun x => v x.val⟩,fun x hx => ?_⟩
    obtain ⟨y,hy,n⟩ := succ x.val hx
    exact ⟨⟨y,tr _ _ hy so⟩,hy,fun t => (n t.val).trans (or_congr Iff.rfl Subtype.ext_iff.symm)⟩
  · intro a ia x hx
    apply ho.2 a.val _ x.val hx
    obtain ⟨⟨z,hz,v⟩,succ⟩ := ia
    refine ⟨⟨z.val,hz,fun y hy => v ⟨y,tr _ _ hy z.property⟩ hy⟩,fun t ht => ?_⟩
    let t' : S := ⟨t,tr _ _ ht a.property⟩
    obtain ⟨y,hy,n⟩ := succ t' ht
    refine ⟨y.val,hy,fun u => ?_⟩
    constructor
    · intro h
      exact ((n ⟨u,tr _ _ h y.property⟩).mp h).imp id (congrArg Subtype.val)
    · rintro (h|rfl)
      · exact (n ⟨u,tr _ _ h t'.property⟩).mpr (.inl h)
      · exact (n t').mpr (.inr rfl)

omit [Nonempty M] in
theorem initialDown (_trS : Core.transitiveClass E S) (trT : Core.transitiveClass E T)
    (sub : T ⊆ S) {a : M} (at' : a ∈ T) (ord : isOrdSet E a)
    (init : isInitial (rel E S) ⟨a,sub at'⟩) : isInitial (rel E T) ⟨a,at'⟩ := by
  refine ⟨ordDown trT ord,?_⟩
  rintro t ht ⟨f,hf,rg,inj⟩
  let up : T → S := fun x => ⟨x.val,sub x.property⟩
  have dia : DomainCopy.Diagram (rel E T) (rel E S) (fun x y => up x = y) := by
    constructor
    · rintro x y a b rfl rfl
      exact ⟨congrArg up,fun e => Subtype.ext (congrArg (fun u : S => u.val) e)⟩
    · rintro x y a b rfl rfl
      rfl
    · exact fun _ x _ => ⟨up x,rfl⟩
    · rintro x y rfl b h
      exact ⟨⟨b.val,trT _ _ h x.property⟩,rfl⟩
  apply init.2 (up t) ht
  refine ⟨up f,dia.graph rfl rfl hf,fun y => ⟨fun hy => ?_,?_⟩,?_⟩
  · let z : T := ⟨y.val,trT _ _ hy t.property⟩
    obtain ⟨x,v⟩ := (rg z).mp hy
    obtain ⟨_,_,rfl,rfl,h⟩ := dia.val (g := up f) rfl v
    exact ⟨up x,h⟩
  · rintro ⟨x,v⟩
    obtain ⟨x',y',_,ey,h⟩ := dia.rev.val (g := f) rfl v
    change up y' = y at ey
    subst y
    exact (rg y').mpr ⟨x',h⟩
  · intro x y z v w
    obtain ⟨x',z',ex,ez,h⟩ := dia.rev.val (g := f) rfl v
    obtain ⟨y',l,ey,el,k⟩ := dia.rev.val (g := f) rfl w
    have e := (dia.eq ez el).mpr rfl
    subst l
    exact ex.symm.trans ((congrArg up (inj x' y' z' h k)).trans ey)

omit [Nonempty M] in
theorem regularDown (trS : Core.transitiveClass E S) (trT : Core.transitiveClass E T)
    (sub : T ⊆ S) {a : M} (at' : a ∈ T) (reg : Regular E S o a) : Regular E T o a := by
  obtain ⟨_,ord,oa,⟨_,init⟩,bound⟩ := reg
  exact ⟨at',ord,oa,⟨at',initialDown trS trT sub at' ord init⟩,
    fun d f hd hf => bound d f hd (sub hf)⟩

end Absolute

namespace Heights

variable {S : Set M} {p : TupleForm 3} {a β : M}

open private higher from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
omit [Nonempty M] in
theorem submodel [Nonempty S] (h : SetTheory.transitiveModel E S Core.ZFC) :
    SetTheory.models (rel E S) Core.ZFC := fun σ hσ => h.2.2 σ hσ

theorem regular (Z : modelsZF E) (ho : Omega.leastInductive E o) (so : o ∈ S)
    [Nonempty S] (h : SetTheory.transitiveModel E S Core.ZFC)
    (y : S) (sy : InfiniteSuccessor (rel E S) y) :
    Regular E S o y.val ∧ (∀ x, E x y.val → ∃ z, E z y.val ∧ E x z) ∧
      isCofinality (rel E S) y y := by
  have tr := h.2.1
  have zs : modelsZF (rel E S) := fun σ m => submodel h σ (.inr m)
  have ac := submodel h _ (.inl rfl)
  have cf := cofinality zs ac sy
  have bd := fun {d f} => bounded zs ac (d := d) (f := f) sy
  obtain ⟨k,sk,_,w,hw,wk⟩ := sy
  have om := omegaDown tr ho so
  have ow : (⟨o,so⟩ : S) = w :=
    (extensionalitySemantics (rel E S)).mp (zs _ ((memZF _).mpr (by simp))) _ _
      (fun t => ⟨om.2 w hw.1 t,hw.2 _ om.1 t⟩)
  subst w
  have ok : E o y.val := by
    have io := omegaInitial zs ac om
    rcases (ordinalComparison _ zs _ _ io.1 sk.1.1).1 with e|e|e
    · exact sk.2.1.1.1 _ sk.2.2.1 _ e
    · exact (congrArg (fun x : S => rel E S x y) e).mpr sk.2.2.1
    · exact (sk.1.1.2.2.1 k (wk k e) (wk k e)).elim
  have lim := infiniteInitialLimit _ zs y ⟨o,so⟩ sk.2.1 om (sk.2.1.1.1 _ ok)
  refine ⟨⟨y.property,ordUp Z tr sk.2.1.1,ok,⟨y.property,sk.2.1⟩,?_⟩,?_,cf⟩
  · intro d f hd sf hf
    let D : S := ⟨d,tr _ _ hd y.property⟩
    let F : S := ⟨f,sf⟩
    obtain ⟨b,hb,fb⟩ := bd (d := D) (f := F) hd ((intoIff tr F D y).mpr hf)
    exact ⟨b.val,hb,(intoIff tr F D b).mp fb⟩
  · intro x hx
    obtain ⟨z,hz,xz⟩ := higher sk.2.1.1 lim (x := ⟨x,tr _ _ hx y.property⟩) hx
    exact ⟨z.val,hz,xz⟩

theorem mapOrdinal (Z : modelsZF E) (st : InternalStages.Result E o t o)
    (ma : Map E o t i j a β) (oa : isOrdSet E a) : isOrdSet E β := by
  have anc := ma.1
  obtain ⟨s,w,f,m,el⟩ := st.elementary i j anc
  let A : {x // Domain E o t i x} := ⟨a,st.ordinals _ anc.1 a oa⟩
  have uni := (st.evaluated j anc.2.1).total i j (.inr rfl) anc a A.property
  have eq := uni.unique ma ((m A (f A)).mpr rfl)
  rw [eq]
  apply ordUp Z (st.models _ anc.2.1).2.1 (a := f A)
  have move := el (Core.ordinal (0 : Fin 1)) ![A]
  exact (ordinalRealize (stage E (Domain E o t j) w).r (f ∘ ![A]) 0).2.1.mp
    (move.mp ((ordinalRealize (stage E (Domain E o t i) s).r ![A] 0).2.1.mpr
      (ordDown (st.models _ anc.1).2.1 oa)))

def Selected (E : M → M → Prop) (o t z η F : M) (p : TupleForm 3) (i β : M) :=
  ∃ a x, Map E o t z i η a ∧ graphValue E F i x ∧ Index E o t i p a x β

variable {z η F : M}

theorem selectedTotal (Z : modelsZF E) (st : InternalStages.Result E o t o)
    (u : Uniform.{u} p) (anc : Ancestor E o t z i) (oe : isOrdSet E η)
    (gf : graphOn E F o) (lab : ∀ i x, graphValue E F i x → Domain E o t i x ∧ isOrdSet E x) :
    ∃! β, Selected E o t z η F p i β := by
  have node := anc.2.1
  have unique := (st.evaluated i node).total z i (.inr rfl) anc η (st.ordinals z anc.1 η oe)
  obtain ⟨a,ma,ua⟩ := unique
  obtain ⟨x,v,_⟩ := gf.1.2 i node.1
  have h := st.models i node
  let S : Set M := Domain E o t i
  let : Nonempty S := ⟨⟨x,(lab i x v).1⟩⟩
  have oa := mapOrdinal Z st ma oe
  let A : S := ⟨a,st.ordinals i node _ oa⟩
  let X : S := ⟨x,(lab i x v).1⟩
  have en := u (rel E S) (submodel h) A (ordDown h.2.1 oa)
  obtain ⟨y,hy,uy⟩ := en.total X (ordDown h.2.1 (lab i x v).2)
  refine ⟨y.val,⟨a,x,ma,v,A.property,X.property,y.property,hy⟩,?_⟩
  rintro b ⟨a',x',ma',v',_,_,sb,idx⟩
  have ea := ua a' ma'
  subst a'
  obtain rfl := (gf.1.2 i node.1).unique v v'
  exact congrArg Subtype.val (uy ⟨b,sb⟩ idx)

theorem selectedRegular (Z : modelsZF E) (st : InternalStages.Result E o t o)
    (ho : Omega.leastInductive E o) (oo : isOrdSet E o) (u : Uniform.{u} p) (oe : isOrdSet E η)
    (sel : Selected E o t z η F p i β) :
    Regular E (Domain E o t i) o β ∧ (∀ x, E x β → ∃ w, E w β ∧ E x w) ∧
    ∃ a, Map E o t z i η a ∧ E a β ∧
    ∃ h : Domain E o t i β, isCofinality (rel E (Domain E o t i)) ⟨β,h⟩ ⟨β,h⟩ := by
  obtain ⟨a,x,ma,_,sa,sx,sb,idx⟩ := sel
  have node := ma.1.2.1
  have h := st.models i node
  let S : Set M := Domain E o t i
  let : Nonempty S := ⟨⟨a,sa⟩⟩
  have en := u (rel E S) (submodel h) ⟨a,sa⟩ (ordDown h.2.1 (mapOrdinal Z st ma oe))
  obtain ⟨_,lt,sy⟩ := en.value ⟨x,sx⟩ ⟨β,sb⟩ idx
  have so := st.ordinals i node o oo
  obtain ⟨reg,lim,cf⟩ := regular Z ho so h ⟨β,sb⟩ sy
  exact ⟨reg,lim,a,ma,lt,sb,cf⟩

theorem selectedDecrease (Z : modelsZF E) (st : InternalStages.Result E o t o)
    (u : Uniform.{u} p) (oe : isOrdSet E η)
    (desc : ∀ i j a b, Ancestor E o t i j → i ≠ j → graphValue E F i a → graphValue E F j b →
      ∃ x, Map E o t i j a x ∧ E b x)
    {δ : M} (anc : Ancestor E o t i j) (ne : i ≠ j)
    (si : Selected E o t z η F p i β) (sj : Selected E o t z η F p j δ) :
    ∃ y, Map E o t i j β y ∧ E δ y := by
  obtain ⟨a,x,ma,v,idx⟩ := si
  obtain ⟨b,y,mb,w,idy⟩ := sj
  apply decreaseOfIndex st anc ma mb (desc i j x y anc ne v w) idx idy
  have h := st.models j anc.2.1
  let S : Set M := Domain E o t j
  have ob := mapOrdinal Z st mb oe
  let B : S := ⟨b,st.ordinals j anc.2.1 b ob⟩
  let : Nonempty S := ⟨B⟩
  have en := u (rel E S) (submodel h) B (ordDown h.2.1 ob)
  rintro l m r s ⟨_,sl,sr,il⟩ ⟨_,sm,ss,im⟩ lt
  exact en.mono ⟨l,sl⟩ ⟨m,sm⟩ ⟨r,sr⟩ ⟨s,ss⟩ il im lt

open private voidEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

theorem omegaOrdinal (Z : modelsZF E) (ho : Omega.leastInductive E o) : isOrdSet E o := by
  obtain ⟨tr,h⟩ := omegaOrder E Z o ho
  exact ordOfTransitiveMembers Z tr (fun x hx => (h x hx).1)

/-- Minimize inside a set of nodes. In particular this does not use
external induction on the internally finite ancestry chain. -/
theorem rootAncestor (Z : modelsZF E) (nice : OmegaTree E o t)
    (zo : E z o) (hz : Zero E z) (hi : E i o) : Ancestor E o t z i := by
  have facts := (omegaOrder E Z o nice.1).2
  have node : Node E o t i := by
    refine ⟨hi,?_⟩
    rcases (facts i hi).2.2.1 with v|⟨n,hn,nn⟩
    · exact .inl v
    obtain ⟨y,hy⟩ := (nice.2.1.1.1 n).mp hn
    exact .inr ⟨n,y,nn,hy⟩
  have zi : Le E z i := by
    rcases (facts i hi).2.2.2.1 z zo with l|e|l
    · exact .inl l
    · exact .inr e
    · exact (hz _ l).elim
  refine ⟨⟨zo,.inl hz⟩,node,zi,?_⟩
  intro A ia closed
  obtain ⟨s,_,ns⟩ := nice.1.1.2 i hi
  obtain ⟨_,q,v,hq⟩ := Reflection.one (P := fun x => E x A) (memC E () A)
  obtain ⟨B,hb,_⟩ := exactSubset E Z q v s
  unfold Omega.nextSet at ns
  simp_rw [hq,ns] at hb
  obtain ⟨n,hn,mn⟩ := (foundationSemantics E).mp (Z _ ((memZF _).mpr (by simp)))
    B ⟨i,(hb i).mpr ⟨.inr rfl,ia⟩⟩
  obtain ⟨le,na⟩ := (hb n).mp hn
  have no : E n o := le.elim (fun l => (omegaOrdinal Z nice.1).1 i hi n l) (fun e => e ▸ hi)
  rcases (facts n no).2.2.1 with empty|⟨m,mo,succ⟩
  · exact (voidEq Z empty hz) ▸ na
  obtain ⟨b,link,bm⟩ : ∃ b, Link E t b n ∧ Le E b m := by
    rcases nice.2.2 m mo with pad|⟨b,k,r,g,a,bm,_⟩
    · exact ⟨m,⟨m,succ,.inl ⟨pad,rfl⟩⟩,.inr rfl⟩
    · exact ⟨b,⟨m,succ,.inr ⟨k,r,g,a⟩⟩,bm⟩
  have bn := (succ b).mpr bm
  have bi : E b i := le.elim (fun l => (facts i hi).1 n l b bn) (fun e => e ▸ bn)
  exact (mn b bn ((hb b).mpr ⟨.inl bi,closed b n na le link⟩)).elim

end Heights

namespace Definability
open ExtenderTruth.Ambient
variable {α : Type} (E : M → M → Prop)
theorem graphOnD (f a : α) : D E (fun s => graphOn E (s f) (s a)) :=
  ⟨Bool,inferInstance,Core.functionGraph true false,
    fun b => .inl (if b then f else a),fun _ => (graphFormulas E _ true false true).2.2.1⟩

local macro "cut_logic" : tactic => `(tactic|
  first | apply D.mem | apply eqD | apply graphD | apply pairD | apply graphOnD
        | apply D.ord | apply D.and | apply orD | apply iffD | apply D.neg
        | apply D.imp | apply D.all | apply D.ex)

theorem nextD (x y : α) : D E (fun s => Next E (s x) (s y)) := by
  unfold Next
  repeat' cut_logic

theorem pairCodeD (p x y z : α) : D E (fun s => Pair E (s p) (s x) (s y) (s z)) := by
  unfold Pair
  repeat' cut_logic

theorem beforeD (x y a b : α) :
    D E (fun s => PreExtender.PairBefore E (s x) (s y) (s a) (s b)) := by
  unfold PreExtender.PairBefore PreExtender.Maximum
  repeat' cut_logic

set_option maxHeartbeats 1600000 in
theorem codingD (p a : α) : D E (fun s => Coding E (s p) (s a)) := by
  unfold Coding ExistsUnique
  repeat' first | apply pairCodeD | apply beforeD | cut_logic

set_option maxHeartbeats 2200000

theorem zeroD (x : α) :
    D E (fun s => Zero E (s x)) := by
  unfold InternalIteration.Zero
  repeat' first | cut_logic

theorem leD (x y : α) :
    D E (fun s => Le E (s x) (s y)) := by
  unfold Le
  repeat' first | cut_logic

theorem setInclD (x y : α) :
    D E (fun s => setIncl E (s x) (s y)) := by
  unfold setIncl
  repeat' first | cut_logic

theorem activeD (t i b k r g : α) :
    D E (fun s => Active E (s t) (s i) (s b) (s k) (s r) (s g)) := by
  unfold Active
  repeat' first | cut_logic

theorem padD (t i : α) :
    D E (fun s => Pad E (s t) (s i)) := by
  unfold Pad
  repeat' first | apply zeroD | cut_logic

theorem parentD (t i b : α) :
    D E (fun s => Parent E (s t) (s i) (s b)) := by
  unfold Parent
  repeat' first | apply padD | apply activeD | cut_logic

theorem nodeD (o t j : α) :
    D E (fun s => Node E (s o) (s t) (s j)) := by
  unfold Node
  repeat' first | apply zeroD | apply nextD | cut_logic

theorem linkD (t b j : α) :
    D E (fun s => Link E (s t) (s b) (s j)) := by
  unfold Link
  repeat' first | apply nextD | apply parentD | cut_logic

theorem ancestorD (o t i j : α) :
    D E (fun s => Ancestor E (s o) (s t) (s i) (s j)) := by
  unfold Ancestor
  repeat' first | apply nodeD | apply leD | apply linkD | cut_logic

theorem boundD (v : α) :
    D E (fun s => InternalIteration.Bound E (s v)) := by
  unfold InternalIteration.Bound
  repeat' first | apply zeroD | apply nextD | apply setInclD | cut_logic

theorem repD (P k r f a : α) :
    D E (fun s => Rep E (s P) (s k) (s r) (s f) (s a)) := by
  unfold Rep
  repeat' first | cut_logic

theorem nameD (C f a x : α) :
    D E (fun s => Name E (s C) (s f) (s a) (s x)) := by
  unfold Name
  repeat' first | cut_logic

theorem atomEqD (p k g f a h b : α) :
    D E (fun s => Atom E (s p) (s k) (s g) Eq (s f) (s a) (s h) (s b)) := by
  unfold Atom Binary
  repeat' first | apply pairCodeD | cut_logic

theorem atomED (p k g f a h b : α) :
    D E (fun s => Atom E (s p) (s k) (s g) E (s f) (s a) (s h) (s b)) := by
  unfold Atom Binary
  repeat' first | apply pairCodeD | cut_logic

theorem collapseD (P k r g C : α) :
    D E (fun s => InternalIteration.Collapse E (s P) (s k) (s r) (s g) (s C)) := by
  unfold InternalIteration.Collapse
  repeat' first | apply codingD | apply repD | apply nameD | apply atomEqD | apply atomED | cut_logic

theorem stepD (t v d i T C : α) :
    D E (fun s => InternalIteration.Step E (s t) (s v) (s d) (s i) (s T) (s C)) := by
  unfold InternalIteration.Step
  repeat' first | apply padD | apply zeroD | apply activeD | apply leD | apply collapseD | apply nameD | cut_logic

theorem calculationD (t j v d U : α) :
    D E (fun s => Calculation E (s t) (s j) (s v) (s d) (s U)) := by
  unfold Calculation
  repeat' first | apply boundD | apply nextD | apply zeroD | apply stepD | cut_logic

theorem domainD (o t j x : α) :
    D E (fun s => Domain E (s o) (s t) (s j) (s x)) := by
  unfold Domain
  repeat' first | apply nodeD | apply calculationD | cut_logic

theorem quotientNameD (o t i f a x : α) :
    D E (fun s => QuotientName E (s o) (s t) (s i) (s f) (s a) (s x)) := by
  unfold QuotientName
  repeat' first | apply nextD | apply nodeD | apply calculationD | apply nameD | cut_logic

theorem edgeD (o t b n x y : α) :
    D E (fun s => Edge E (s o) (s t) (s b) (s n) (s x) (s y)) := by
  unfold Edge
  repeat' first | apply nextD | apply padD | apply activeD | apply quotientNameD | cut_logic

theorem mapD (o t i j x y : α) :
    D E (fun s => Map E (s o) (s t) (s i) (s j) (s x) (s y)) := by
  unfold Map
  repeat' first | apply ancestorD | apply domainD | apply linkD | apply edgeD | cut_logic


theorem dom (o t : M) (i x : α) : D E (fun s => Domain E o t (s i) (s x)) :=
  (domainD E (0 : Fin 4) 1 2 3).sub ![.inr o,.inr t,.inl i,.inl x]

/-- Relativization with a variable node. The domain formula keeps
the node in its first argument and uses its second for the test. -/
theorem indexD (o t : M) (p : TupleForm 3) (i a x y : α) :
    D E (fun s => Index E o t (s i) p (s a) (s x) (s y)) := by
  obtain ⟨n,q,v,hq⟩ := D.binary (R := Domain E o t) (dom E o t true false)
  let _ := Core.interpret E
  let B := Fin 3 ⊕ Option (Fin n)
  let test : Form (Option B) := Formula.relabel (Option.map Sum.inr) q
  let u : B → α ⊕ M := Sum.elim (Sum.inl ∘ ![a,x,y]) (fun j => j.elim (.inl i) (Sum.inr ∘ v))
  let w := fun s : α → M => Sum.elim s id ∘ u
  have pred (s : α → M) (b : M) :
      Core.truth E test (fun j => j.elim b (w s)) ↔ Domain E o t (s i) b := by
    unfold Core.truth test
    refine Formula.realize_relabel.trans (Iff.trans ?_ (hq (s i) b))
    unfold instanceRel Core.satisfies
    apply iff_of_eq
    congr 1
    funext j
    rcases j with _|(_|l) <;> rfl
  have truthD : D E (fun s => Core.truth E (Core.translate test Sum.inl p) (w s)) :=
    ⟨B,inferInstance,_,u,fun _ => Iff.rfl⟩
  refine ((dom E o t i a).and ((dom E o t i x).and ((dom E o t i y).and truthD))).cong ?_
  intro s
  have move (ha : Domain E o t (s i) (s a)) (hx : Domain E o t (s i) (s x))
      (hy : Domain E o t (s i) (s y)) :=
    interpretation E (Domain E o t (s i)) test Sum.inl p
      ![⟨s a,ha⟩,⟨s x,hx⟩,⟨s y,hy⟩] (w s) (by intro l; fin_cases l <;> rfl) (pred s)
  exact ⟨fun ⟨ha,hx,hy,h⟩ => ⟨ha,hx,hy,(move ha hx hy).mpr h⟩,
    fun ⟨ha,hx,hy,h⟩ => ⟨ha,hx,hy,(move ha hx hy).mp h⟩⟩

theorem selectedD (o t z η F : M) (p : TupleForm 3) :
    Def₂ E (Heights.Selected E o t z η F p) := by
  intro α i y
  unfold Heights.Selected
  apply D.ex
  apply D.ex
  refine D.and ?_ ((graphC E F (some (some i)) none).and
    (indexD E o t p (some (some i)) (some none) none (some (some y))))
  exact (mapD E (0 : Fin 6) 1 2 3 4 5).sub
    ![.inr o,.inr t,.inr z,.inl (some (some i)),.inr η,.inl (some none)]

end Definability

namespace Heights
variable {a x y : M}

omit [Nonempty M] in
theorem mapMem (st : InternalStages.Result E o t o) {b : M}
    (mx : Map E o t i j x y) (ma : Map E o t i j a b) (xa : E x a) : E y b := by
  obtain ⟨s,w,f,m,el⟩ := st.elementary i j mx.1
  have dom {u v : M} (h : Map E o t i j u v) : Domain E o t i u := by
    obtain ⟨_,_,_,_,_,v,_,ok,_⟩ := h
    exact ok i u v
  let X : {z // Domain E o t i z} := ⟨x,dom mx⟩
  let A : {z // Domain E o t i z} := ⟨a,dom ma⟩
  have uni := (st.evaluated j mx.1.2.1).total i j (.inr rfl) mx.1
  have ex := (uni x X.property).unique mx ((m X (f X)).mpr rfl)
  have ea := (uni a A.property).unique ma ((m A (f A)).mpr rfl)
  rw [ex,ea]
  exact (el (Core.mem (0 : Fin 2) 1) ![X,A]).mp xa

/-- An internally definable tree map is nondecreasing on ordinals.
Minimize the class of counterexamples by its defining formula. -/
theorem mapLe (Z : modelsZF E) (st : InternalStages.Result E o t o)
    (mx : Map E o t i j x y) (ox : isOrdSet E x) : Le E x y := by
  have oy := mapOrdinal Z st mx ox
  rcases (ordinalComparison E Z x y ox oy).1 with lt|e|bad
  · exact .inl lt
  · exact .inr e
  let P := fun a => ∃ b, Map E o t i j a b ∧ E b a
  have d : D E (fun s : Unit → M => P (s ())) := by
    unfold P
    apply D.ex
    exact ((Definability.mapD E (0 : Fin 6) 1 2 3 4 5).sub
      ![.inr o,.inr t,.inr i,.inr j,.inl (some ()),.inl none]).and (D.mem E none (some ()))
  obtain ⟨a,⟨oa,⟨b,ma,ba⟩,mn⟩,_⟩ := Reflection.least Z (P := P) d ⟨x,ox,y,mx,bad⟩
  have anc := ma.1
  have sb := st.ordinals i anc.1 b (ordMember oa ba)
  obtain ⟨c,mb,_⟩ := (st.evaluated j anc.2.1).total i j (.inr rfl) anc b sb
  exact (mn b ba ⟨c,mb,mapMem st mb ma ba⟩).elim

/-- Simultaneous enlargement of an internal descending labelling,
for any prescribed ordinal lower bound. -/
structure Family (E : M → M → Prop) (o t η H : M) : Prop where
  graph : graphOn E H o
  bounds : ∀ i β, graphValue E H i β →
    E η β ∧ Regular E (Domain E o t i) o β ∧
    (∀ x, E x β → ∃ w, E w β ∧ E x w) ∧
    ∃ h : Domain E o t i β, isCofinality (rel E (Domain E o t i)) ⟨β,h⟩ ⟨β,h⟩
  decrease : ∀ i j β δ, Ancestor E o t i j → i ≠ j →
    graphValue E H i β → graphValue E H j δ → ∃ y, Map E o t i j β y ∧ E δ y

theorem enlarge (Z : modelsZF E) (st : InternalStages.Result E o t o)
    (nice : OmegaTree E o t) (descent : Descent E o t) (η : M) (oe : isOrdSet E η) :
    ∃ H, Family E o t η H := by
  obtain ⟨z,zo,hz⟩ := nice.1.1.1
  obtain ⟨F,gf,lab,desc⟩ := descent
  obtain ⟨p,u⟩ := uniformExists.{u}
  obtain ⟨_,q,v,hq⟩ := D.binary (R := Selected E o t z η F p)
    (Definability.selectedD E o t z η F p true false)
  obtain ⟨H,gh,lookup⟩ := (exactGraph E Z q v o (by
    intro i hi
    simp_rw [hq]
    exact selectedTotal Z st u (rootAncestor Z nice zo hz hi) oe gf lab)).exists
  simp_rw [hq] at lookup
  refine ⟨H,gh,?_,?_⟩
  · intro i β val
    obtain ⟨reg,lim,a,ma,lt,cf⟩ :=
      selectedRegular Z st nice.1 (omegaOrdinal Z nice.1) u oe ((lookup i β).mp val).2
    refine ⟨?_,reg,lim,cf⟩
    rcases mapLe Z st ma oe with ea|e
    · exact reg.2.1.1 a lt η ea
    · exact e.symm ▸ lt
  · intro i j β δ anc ne vi vj
    exact selectedDecrease Z st u oe desc anc ne ((lookup i β).mp vi).2 ((lookup j δ).mp vj).2

end Heights

namespace Levels
open Core.ClassRec

def Canonical (p q : Rel 0) : Prop :=
  ∀ {V : Type u} [Nonempty V] (R : V → V → Prop), modelsZF R →
    hierarchy R (instanceRel R p Fin.elim0) (instanceRel R q Fin.elim0)

theorem canonicalExists : ∃ p q, Canonical.{u} p q := by
  obtain ⟨p,q,h⟩ := cumulativeHierarchy.{u}
  exact ⟨p,q,fun R z => h R z Fin.elim0⟩

def binary (q : Rel 0) : TupleForm 3 :=
  Formula.relabel (fun i => i.elim 1 (fun j => j.elim 0 Fin.elim0)) q

def At (E : M → M → Prop) (o t i : M) (q : Rel 0) (x y : M) :=
  Index E o t i (binary q) x y y

theorem binaryReal (q : Rel 0) (x y : M) :
    Core.satisfies E (binary q) ![x,y,y] ↔ instanceRel E q Fin.elim0 x y := by
  let _ := Core.interpret E
  unfold Core.satisfies binary instanceRel
  refine Formula.realize_relabel.trans ?_
  unfold Core.satisfies
  apply iff_of_eq
  congr 1
  funext i
  rcases i with _|(_|l)
  · rfl
  · rfl
  · exact Fin.elim0 l

omit [Nonempty M] in
theorem atIff {q : Rel 0} {x y : M} (sx : Domain E o t i x) (sy : Domain E o t i y) :
    At E o t i q x y ↔
      letI : Nonempty ↥(show Set M from Domain E o t i) := ⟨⟨x,sx⟩⟩
      instanceRel (rel E (Domain E o t i)) q Fin.elim0 ⟨x,sx⟩ ⟨y,sy⟩ := by
  let S : Set M := Domain E o t i
  let : Nonempty S := ⟨⟨x,sx⟩⟩
  have h := binaryReal (E := rel E S) q ⟨x,sx⟩ ⟨y,sy⟩
  exact ⟨fun ⟨_,_,_,v⟩ => h.mp v,fun v => ⟨sx,sy,sy,h.mpr v⟩⟩

omit [Nonempty M] in
theorem successorIff {s : M} :
    Index E o t i (Core.successorCardinal 0 1) r s s ↔ Successor E (Domain E o t i) r s := by
  constructor
  · rintro ⟨hr,hs,_,h⟩
    let S : Set M := Domain E o t i
    let : Nonempty S := ⟨⟨r,hr⟩⟩
    exact ⟨hr,hs,((successorRealize (rel E S) ![⟨r,hr⟩,⟨s,hs⟩,⟨s,hs⟩] 0 1).1).mp h⟩
  · rintro ⟨hr,hs,h⟩
    let S : Set M := Domain E o t i
    let : Nonempty S := ⟨⟨r,hr⟩⟩
    exact ⟨hr,hs,hs,((successorRealize (rel E S) ![⟨r,hr⟩,⟨s,hs⟩,⟨s,hs⟩] 0 1).1).mpr h⟩

omit [Nonempty M] in
theorem initial {S : Set M} (tr : Core.transitiveClass E S) (hr : r ∈ S)
    (h : Inaccessible E S o r) : isInitial (rel E S) ⟨r,hr⟩ := by
  refine ⟨ordDown tr h.1,?_⟩
  rintro d hd ⟨f,hf,rangeEq,inj⟩
  have D := inclusion tr
  apply h.2.2.2 d.val hd
  refine ⟨f.val,f.property,D.graph rfl rfl hf,?_,?_⟩
  · intro x y v
    obtain ⟨a,b,ha,hb,w⟩ := D.rev.val (g := f) rfl v
    change b.val = y at hb
    subst y
    exact (ordMember h.1 hd).1 b.val ((rangeEq b).mpr ⟨a,w⟩)
  · intro x y z v w
    obtain ⟨a,b,ha,hb,u⟩ := D.rev.val (g := f) rfl v
    obtain ⟨c,l,hc,hl,u'⟩ := D.rev.val (g := f) rfl w
    obtain rfl := (D.eq hb hl).mpr rfl
    exact (D.eq ha hc).mp (inj a c b u u')

/-- The support itself and the two supplier bounds for an edge. -/
def Margin (E : M → M → Prop) (o t : M) (p : Rel 0) (i η : M) :=
  ∃ b k r g s h, Active E t i b k r g ∧ E r η ∧
    Successor E (Domain E o t i) r s ∧ E s η ∧ At E o t i p g h ∧ E h η

theorem marginD (o t : M) (p : Rel 0) : Def₂ E (Margin E o t p) := by
  intro α i η
  unfold Margin At
  simp_rw [← successorIff]
  have act (α : Type) (i b k r g : α) :
      D E (fun v => Active E t (v i) (v b) (v k) (v r) (v g)) :=
    (Definability.activeD E (0 : Fin 6) 1 2 3 4 5).sub
      ![.inr t,.inl i,.inl b,.inl k,.inl r,.inl g]
  repeat' first | apply act | apply Definability.indexD E o t | apply D.mem | apply D.and | apply D.ex

theorem commonBound (Z : modelsZF E) (st : InternalStages.Result E o t o)
    (nice : OmegaTree E o t) (active : ∀ i, E i o → ∃ b k r g, Active E t i b k r g)
    {p q : Rel 0} (can : Canonical.{u} p q) :
    ∃ η, isOrdSet E η ∧ ∀ i, E i o → Margin E o t p i η := by
  apply Reflection.collect Z o (marginD o t p)
  · intro i hi
    obtain ⟨b,k,r,g,a⟩ := active i hi
    obtain ⟨j,_,n⟩ := nice.1.1.2 i hi
    have suc := st.active i j b k r g hi n a
    obtain ⟨_,hr,hg,_,_,_,inacc,_⟩ := suc.usable.1
    have h := st.models i hr.1
    let S : Set M := Domain E o t i
    let : Nonempty S := ⟨⟨r,hr⟩⟩
    have z : modelsZF (rel E S) := fun σ m => Heights.submodel h σ (.inr m)
    obtain ⟨s,sc,_⟩ := hartogsSuccessor _ z ⟨r,hr⟩ (initial h.2.1 hr inacc)
    have ranks := (can _ z).1
    obtain ⟨l,hl,_⟩ := ranks.1 ⟨g,hg⟩
    have os := ordUp Z h.2.1 sc.2.1.1
    have ol := ordUp Z h.2.1 (ranks.2 _ _ hl).1
    obtain ⟨η,oe,se,le⟩ := Reflection.common Z os ol
    exact ⟨η,oe,b,k,r,g,s.val,l.val,a,oe.1 _ se r sc.2.2.1,
      ⟨hr,s.property,sc⟩,se,(atIff hg l.property).mpr hl,le⟩
  · rintro i _ x y _ oy xy ⟨b,k,r,g,s,l,a,rx,sc,sx,v,lx⟩
    exact ⟨b,k,r,g,s,l,a,oy.1 _ xy _ rx,sc,oy.1 _ xy _ sx,v,oy.1 _ xy _ lx⟩


variable {p q : Rel 0} {a A : M}

private theorem hierarchyStep (Z : modelsZF E) {R V : M → M → Prop} (h : hierarchy E R V)
    (v : V a A) (x : M) :
    E x A ↔ ∃ j W, E j a ∧ V j W ∧ setIncl E x W := by
  obtain ⟨r,rx,_⟩ := h.1.1 x
  have rank := h.1.2 x r rx
  rw [(h.2.2.2.1 a A v).2.2.2.2.2 x r rx]
  constructor
  · intro lt
    obtain ⟨W,w,_⟩ := h.2.2.1 r rank.1
    refine ⟨r,W,lt,w,fun y hy => ?_⟩
    obtain ⟨s,sy,_⟩ := h.1.1 y
    exact ((h.2.2.2.1 r W w).2.2.2.2.2 y s sy).mpr
      ((rank.2.1 s).mpr ⟨y,hy,s,sy,.inr rfl⟩)
  · rintro ⟨j,W,ja,w,sub⟩
    have rj := (rank.2.2.2 j (h.2.1 j W w)).mpr
      (fun y hy s sy => ((h.2.2.2.1 j W w).2.2.2.2.2 y s sy).mp (sub y hy))
    have oa := h.2.1 a A v
    rcases (ordinalComparison E Z r j rank.1 (h.2.1 j W w)).1 with l|e|l
    · exact oa.1 _ ja _ l
    · exact e.symm ▸ ja
    · exact ((h.2.1 j W w).2.2.1 j (rj j l) (rj j l)).elim

open private HierarchyProof.successorOrd from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05

private theorem table (Z : modelsZF E) (can : Canonical.{u} p q)
    (v : instanceRel E q Fin.elim0 a A) :
    ∃ d H, Next E a d ∧ graphOn E H d ∧ graphValue E H a A ∧
    (∀ i U, graphValue E H i U → instanceRel E q Fin.elim0 i U) ∧
    ∀ i U, graphValue E H i U → ∀ x, E x U ↔
      ∃ j W, E j i ∧ graphValue E H j W ∧ setIncl E x W := by
  have h := can E Z
  obtain ⟨d,od,nd⟩ := HierarchyProof.successorOrd Z (h.2.1 a A v)
  obtain ⟨H,gh,ev⟩ := (exactGraph E Z q Fin.elim0 d
    (fun i hi => h.2.2.1 i (ordMember od hi))).exists
  refine ⟨d,H,nd,gh,(ev a A).mpr ⟨(nd a).mpr (.inr rfl),v⟩,
    fun i U u => ((ev i U).mp u).2,fun i U u x => ?_⟩
  obtain ⟨id',iu⟩ := (ev i U).mp u
  rw [hierarchyStep Z h iu x]
  exact ⟨fun ⟨j,W,ji,w,sub⟩ => ⟨j,W,ji,(ev j W).mpr ⟨od.1 i id' j ji,w⟩,sub⟩,
    fun ⟨j,W,ji,w,sub⟩ => ⟨j,W,ji,((ev j W).mp w).2,sub⟩⟩

omit [Nonempty M] in
theorem level (st : InternalStages.Result E o t o) (can : Canonical.{u} p q)
    (oa : isOrdSet E a) (v : At E o t i q a A) :
    Level E (Domain E o t i) a A := by
  obtain ⟨sa,sA,_,idx⟩ := v
  have h := st.models i sa.1
  let S : Set M := Domain E o t i
  let : Nonempty S := ⟨⟨a,sa⟩⟩
  have Z : modelsZF (rel E S) := fun σ m => Heights.submodel h σ (.inr m)
  have tr := h.2.1
  have D := inclusion tr
  have w := (binaryReal (E := rel E S) q ⟨a,sa⟩ ⟨A,sA⟩).mp idx
  obtain ⟨d,H,n,g,e,_,calcH⟩ := table Z can w
  refine ⟨sa,sA,oa,d.val,H.val,d.property,H.property,?_,D.graph rfl rfl g,?_,?_⟩
  · intro x
    constructor
    · intro xd
      exact ((n ⟨x,tr _ _ xd d.property⟩).mp xd).imp id (congrArg Subtype.val)
    · rintro (xa|rfl)
      · exact (n ⟨x,tr _ _ xa sa⟩).mpr (.inl xa)
      · exact (n ⟨_,sa⟩).mpr (.inr rfl)
  · obtain ⟨_,_,rfl,rfl,hv⟩ := D.val (g := H.val) rfl e
    exact hv
  intro j U hv x
  obtain ⟨j',U',hj,hU,f⟩ := D.rev.val (g := H) rfl hv
  change j'.val = j at hj
  change U'.val = U at hU
  subst j U
  constructor
  · intro hx
    have sx := tr _ _ hx U'.property
    obtain ⟨l,W,lj,ev,sub⟩ := (calcH j' U' f ⟨x,sx⟩).mp hx
    obtain ⟨_,_,rfl,rfl,gv⟩ := D.val (g := H.val) rfl ev
    exact ⟨sx,l.val,W.val,lj,gv,fun y hy => sub ⟨y,tr _ _ hy sx⟩ hy⟩
  · rintro ⟨sx,l,W,lj,gv,sub⟩
    obtain ⟨l',W',el,ew,ev⟩ := D.rev.val (g := H) rfl gv
    change l'.val = l at el
    change W'.val = W at ew
    subst l W
    exact (calcH j' U' f ⟨x,sx⟩).mpr ⟨l',W',lj,ev,fun y hy => sub y.val hy⟩


/-- Choice and collection are only asserted at the critical point. -/
def LocalAxioms (R : M → M → Prop) (A k : M) :=
  (∀ a x, R a A → setIncl R x a → R x A) ∧
  (∀ a b e, R a A → R b A → CopyCut.RelationOn R a b e → R e A) ∧
  ∃ hk : R k A,
    letI : Nonempty {x // R x A} := ⟨⟨k,hk⟩⟩
    let T := fun x y : {x // R x A} => R x.val y.val
    CopyCut.Instances T ⟨k,hk⟩ ∧
    ∀ n (φ : Form (Option (Fin n))), Core.satisfies T (Core.separation φ) default

theorem localAxioms {N : Type u} (B : PreExtender.Base N M) (fr : ExtenderTruth.Fragment B)
    (z : modelsZF B.s) (ac : Core.satisfies B.s Core.choiceAx default)
    (init : isInitial B.s a) (ho : Omega.leastInductive B.s o) (oa : B.s o a)
    (cf : isCofinality B.s a a) (lt : B.s B.cut a) (can : Canonical.{u} p q)
    (v : instanceRel B.s q Fin.elim0 a A) : LocalAxioms B.s A B.cut := by
  obtain ⟨L,tr,_⟩ := CopyCut.hierarchy (B := B) z ac a o init ho (init.1.1 _ oa)
    cf lt p q (can B.s z) A v
  have ord : PreExtender.IsOrdinal B.s a :=
    (ordinalRealize B.s (fun _ => a) ()).2.1.mpr init.1
  obtain ⟨pw,bin⟩ := CopyCut.room (B := B) ord L tr
  have inst := CopyCut.regular fr a A L tr
  let c : {x // B.s x A} := ⟨B.cut,L.ordinals _ lt⟩
  let : Nonempty {x // B.s x A} := ⟨c⟩
  refine ⟨pw,bin,c.property,inst,fun n φ => ?_⟩
  apply (separationSemantics _ φ).mpr
  intro x u
  let guard : Form (Option (Option (Fin (n+1)))) := Core.mem none (some (some 0))
  let w : Fin (n+1) → M := Fin.cons A (Subtype.val ∘ u)
  obtain ⟨d,hd,_⟩ := exactSubset B.s z (Core.translate guard (Option.map Fin.succ) φ) w x.val
  refine ⟨⟨d,pw _ _ x.property (fun y hy => ((hd y).mp hy).1)⟩,fun y => ?_⟩
  refine (hd y.val).trans (and_congr_right' ?_)
  exact (interpretation B.s {v | B.s v A} guard (Option.map Fin.succ) φ
    (fun l => l.elim y u) (fun l => l.elim y.val w)
    (by rintro (_|j); · rfl
        simp [w]) (fun _ => Iff.rfl)).symm

omit [Nonempty M] in
theorem transferAxioms {S : Set M} (tr : Core.transitiveClass E S)
    (A k : S) (ta : transSet E A.val)
    (h : LocalAxioms (rel E S) A k) : Fragment E S A.val k.val := by
  obtain ⟨pw,bin,hk,inst,sep⟩ := h
  have D := inclusion tr
  let X := {x // E x A.val}
  let Y := {x : S // rel E S x A}
  let up : X → Y := fun x => ⟨⟨x.val,tr _ _ x.property A.property⟩,x.property⟩
  let : Nonempty X := ⟨⟨k.val,hk⟩⟩
  let : Nonempty Y := ⟨⟨k,hk⟩⟩
  let R := fun x y : X => E x.val y.val
  let T := fun x y : Y => E x.val.val y.val.val
  have el : SetTheory.elementary R T up := by
    let _ := Core.interpret R
    let _ := Core.interpret T
    let e : L.Equiv X Y := {
      toFun := up
      invFun := fun y => ⟨y.val.val,y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_fun' := fun f => nomatch f
      map_rel' := fun _ _ => Iff.rfl }
    intro n φ v
    exact (StrongHomClass.realize_formula e φ (v := v)).symm
  refine ⟨ta,?_,?_,hk,CopyCut.reflectInstances el ⟨k.val,hk⟩ inst,?_⟩
  · intro a x ha sx sub
    exact pw ⟨a,tr _ _ ha A.property⟩ ⟨x,sx⟩ ha (fun y hy => sub y.val hy)
  · intro a b e ha hb se he
    refine bin ⟨a,tr _ _ ha A.property⟩ ⟨b,tr _ _ hb A.property⟩ ⟨e,se⟩ ha hb ?_
    intro w hw
    obtain ⟨x,hx,y,hy,hp⟩ := he w.val hw
    obtain ⟨x',y',ex,ey,hp'⟩ := D.rev.pair (q := w) rfl hp
    change x'.val = x at ex
    change y'.val = y at ey
    subst x y
    exact ⟨x',hx,y',hy,hp'⟩
  · intro n φ
    apply (ChangeBase.elementaryFinite el (Core.separation φ) default).mpr
    rw [show up ∘ (default : Empty → X) = (default : Empty → Y) from Subsingleton.elim _ _]
    exact sep n φ


/-- The same rank and hierarchy formulas are used at every node. -/
structure Setup (E : M → M → Prop) (o t : M) (p q : Rel 0) (η H : M) : Prop where
  z : modelsZF E
  nice : OmegaTree E o t
  active : ∀ i, E i o → ∃ b k r g, Active E t i b k r g
  st : InternalStages.Result E o t o
  can : Canonical.{u} p q
  ord : isOrdSet E η
  margin : ∀ i, E i o → Margin E o t p i η
  heights : Heights.Family E o t η H

theorem setup (Z : modelsZF E) (nice : OmegaTree E o t)
    (act : ∀ i, E i o → ∃ b k r g, Active E t i b k r g)
    (st : InternalStages.Result E o t o) (desc : Descent E o t) :
    ∃ p q η H, Setup E o t p q η H := by
  obtain ⟨p,q,can⟩ := canonicalExists.{u}
  obtain ⟨η,ord,margin⟩ := commonBound Z st nice act can
  obtain ⟨H,heights⟩ := Heights.enlarge Z st nice desc η ord
  exact ⟨p,q,η,H,Z,nice,act,st,can,ord,margin,heights⟩

def Cut (E : M → M → Prop) (o t : M) (q : Rel 0) (H i a A : M) :=
  graphValue E H i a ∧ At E o t i q a A

namespace Setup
variable {η H : M} (d : Setup E o t p q η H)
include d

theorem cutExists (hi : E i o) : ∃ a A, Cut E o t q H i a A := by
  obtain ⟨β,v,_⟩ := d.heights.graph.1.2 i hi
  obtain ⟨_,⟨sβ,ord,_⟩,_⟩ := d.heights.bounds i β v
  have h := d.st.models i sβ.1
  let S : Set M := Domain E o t i
  let : Nonempty S := ⟨⟨β,sβ⟩⟩
  have z : modelsZF (rel E S) := fun σ m => Heights.submodel h σ (.inr m)
  obtain ⟨V,e,_⟩ := (d.can _ z).2.2.1 ⟨β,sβ⟩ (ordDown h.2.1 ord)
  exact ⟨β,V.val,v,(atIff sβ V.property).mpr e⟩

theorem cutUnique {a' A' : M} (c : Cut E o t q H i a A) (c' : Cut E o t q H i a' A') :
    a = a' ∧ A = A' := by
  have hi := (d.heights.graph.1.1 i).mpr ⟨a,c.1⟩
  obtain rfl := (d.heights.graph.1.2 i hi).unique c.1 c'.1
  obtain ⟨_,⟨sa,ord,_⟩,_⟩ := d.heights.bounds i a c.1
  have h := d.st.models i sa.1
  let S : Set M := Domain E o t i
  let : Nonempty S := ⟨⟨a,sa⟩⟩
  have z : modelsZF (rel E S) := fun σ m => Heights.submodel h σ (.inr m)
  have unique := (d.can _ z).2.2.1 ⟨a,sa⟩ (ordDown h.2.1 ord)
  have m := (level d.st d.can ord c.2).2.1
  have m' := (level d.st d.can ord c'.2).2.1
  exact ⟨rfl,congrArg Subtype.val (unique.unique ((atIff sa m).mp c.2) ((atIff sa m').mp c'.2))⟩

theorem cutLevel (c : Cut E o t q H i a A) : Level E (Domain E o t i) a A :=
  level d.st d.can (d.heights.bounds i a c.1).2.1.2.1 c.2

theorem rankMem {x l : M} (c : Cut E o t q H i a A) (w : At E o t i p x l) :
    E x A ↔ E l a := by
  have lev := d.cutLevel c
  have h := d.st.models i lev.1.1
  let S : Set M := Domain E o t i
  let : Nonempty S := ⟨⟨a,lev.1⟩⟩
  have z : modelsZF (rel E S) := fun σ m => Heights.submodel h σ (.inr m)
  obtain ⟨sx,sl,_⟩ := id w
  exact ((d.can _ z).2.2.2.1 _ _ ((atIff lev.1 lev.2.1).mp c.2)).2.2.2.2.2
    ⟨x,sx⟩ ⟨l,sl⟩ ((atIff sx sl).mp w)

theorem conditions (c : Cut E o t q H i a A)
    (sk : Domain E o t i k) (lt : E k a) :
    ParentBound E o t i k A ∧
    ∀ {N : Type u} (B : PreExtender.Base N {x // Domain E o t i x}),
      B.s = (fun x y => E x.val y.val) → B.cut.val = k →
      ExtenderTruth.Fragment B → Fragment E (Domain E o t i) A k := by
  have lev := d.cutLevel c
  have h := d.st.models i sk.1
  let S : Set M := Domain E o t i
  let : Nonempty S := ⟨⟨k,sk⟩⟩
  have z : modelsZF (rel E S) := fun σ m => Heights.submodel h σ (.inr m)
  have ac := Heights.submodel h _ (.inl rfl)
  have so := d.st.ordinals i sk.1 o (Heights.omegaOrdinal d.z d.nice.1)
  have om := omegaDown h.2.1 d.nice.1 so
  obtain ⟨_,⟨_,_,oa,⟨_,init⟩,_⟩,_,_,cf⟩ := d.heights.bounds i a c.1
  have v := (atIff lev.1 lev.2.1).mp c.2
  let : Nonempty {x // Domain E o t i x} := ⟨⟨k,sk⟩⟩
  constructor
  · exact parentBoundOfHierarchy lev.2.1 sk lev.1 so
      ⟨z,ac,init,om,init.1.1 _ oa,cf,lt,p,q,d.can _ z,v⟩
  intro N B R e fr
  have ka : B.s B.cut ⟨a,lev.1⟩ := by
    rw [R]
    change E B.cut.val a
    rwa [e]
  have axioms : LocalAxioms B.s ⟨A,lev.2.1⟩ B.cut := by
    apply localAxioms (a := ⟨a,lev.1⟩) (o := ⟨o,so⟩) B fr _ _ _ _ _ _ ka d.can
    all_goals rw [R]
    all_goals first | exact z | exact ac | exact init | exact om | exact oa | exact cf | exact v
  rw [R] at axioms
  rw [← e]
  exact transferAxioms h.2.1 ⟨A,lev.2.1⟩ B.cut lev.transitive axioms

theorem margins (hi : E i o) (act : Active E t i b k r g) :
    E r η ∧ ∃ s h, Successor E (Domain E o t i) r s ∧ E s η ∧ At E o t i p g h ∧ E h η := by
  obtain ⟨c,l,v,w,s,h,a',lt,suc,u,rk,y⟩ := d.margin i hi
  obtain ⟨rfl,rfl,rfl,rfl⟩ := activeUnique d.nice.2.1 hi act a'
  exact ⟨lt,s,h,suc,u,rk,y⟩

theorem fragments {γ : M} (hi : E i o) (n : Next E i j) (act : Active E t i b k r g)
    (c : Cut E o t q H i a A) (cp : Cut E o t q H b γ P) :
    Fragment E (Domain E o t i) A k ∧ Fragment E (Domain E o t b) P k ∧
    ParentBound E o t b k P ∧ E g A ∧ ∃ s, Successor E (Domain E o t i) r s ∧ E s a := by
  obtain ⟨rη,s,l,suc,sη,rk,lη⟩ := d.margins hi act
  have success := d.st.active i j b k r g hi n act
  obtain ⟨sk,_,_,pk,kr,_⟩ := success.usable.1
  have kη := d.ord.1 _ rη k kr
  obtain ⟨ea,reg,_⟩ := d.heights.bounds i a c.1
  obtain ⟨eγ,rγ,_⟩ := d.heights.bounds b γ cp.1
  obtain ⟨_,supplier⟩ := (d.conditions c sk (reg.2.1.1 _ ea k kη))
  obtain ⟨pb,parent⟩ := d.conditions cp pk (rγ.2.1.1 _ eγ k kη)
  obtain ⟨ns,np,nt,B,_,κ,cut,_⟩ := success.presentation
  let : Nonempty {x // Domain E o t i x} := ⟨⟨k,sk⟩⟩
  let : Nonempty ↥(show Set M from Domain E o t i) := ⟨⟨k,sk⟩⟩
  have zs : SetTheory.models B.B.r Core.ZFC := by
    rw [B.supply]
    exact Heights.submodel (d.st.models i sk.1)
  exact ⟨supplier (ChangeBase.supplier B.B) B.supply κ (ChangeBase.supplyingFragment (B := B.B) zs),
    parent B.B B.parent cut B.fragment,pb,(d.rankMem c rk).mpr (reg.2.1.1 _ ea _ lη),
    s,suc,reg.2.1.1 _ ea _ sη⟩

theorem graphs {γ : M} (hi : E i o) (n : Next E i j) (act : Active E t i b k r g)
    (c : Cut E o t q H i a A) (cp : Cut E o t q H b γ P) :
    ∃ U C J, Map E o t b j P U ∧ InternalIteration.Collapse E P k r g C ∧
      (∀ f a x, Name E C f a x ↔ Rep E P k r f a ∧ QuotientName E o t i f a x) ∧
      (∀ x, E x U ↔ ∃ f a, Name E C f a x) ∧
      graphOn E J P ∧ ∀ x y, graphValue E J x y ↔ E x P ∧ Map E o t b j x y := by
  obtain ⟨_,fr,pb,_⟩ := d.fragments hi n act c cp
  exact localGraphs d.z d.nice d.st hi n act (d.cutLevel cp)
    (d.heights.bounds b γ cp.1).2.2.1 fr pb

theorem image {γ δ Q U : M} (hi : E i o) (n : Next E i j) (act : Active E t i b k r g)
    (cp : Cut E o t q H b γ P) (cj : Cut E o t q H j δ Q) (im : Map E o t b j P U) :
    ∃ h, Map E o t b j γ h ∧ E δ h ∧ At E o t j q h U ∧ Level E (Domain E o t j) h U := by
  have anc := im.1
  have ne : b ≠ j := by
    intro e
    have ord := (Heights.omegaOrdinal d.z d.nice.1)
    have bj : E b j := by
      rcases d.nice.2.2 i hi with pad|⟨c,l,s,f,a',bi,_⟩
      · obtain ⟨x,hx,v⟩ := pad
        obtain ⟨y,_,_,hy,⟨u,_,_,_,hu⟩,_⟩ := act
        obtain rfl := (d.nice.2.1.1.2 i hi).unique hx hy
        exact (v u ((hu u).mpr (.inl rfl))).elim
      obtain ⟨rfl,_,_,_⟩ := activeUnique d.nice.2.1 hi act a'
      exact (n b).mpr bi
    exact ord.2.2.1 j anc.2.1.1 (e ▸ bj)
  obtain ⟨h,mh,lt⟩ := d.heights.decrease b j γ δ anc ne cp.1 cj.1
  obtain ⟨W,mw,idx⟩ := indexMove d.st cp.2 mh im
  have hp := (d.cutLevel cp).2.1
  obtain rfl := ((d.st.evaluated j anc.2.1).total b j (.inr rfl) anc P hp).unique im mw
  exact ⟨h,mh,lt,idx,level d.st d.can (Heights.mapOrdinal d.z d.st mh (d.cutLevel cp).2.2.1) idx⟩

end Setup

/-- First-order information to collect. Scheme instances are proved
from the resulting rows, so collection does not quantify over syntax. -/
def EdgeData (E : M → M → Prop) (o t i j b k r g P C U J : M) :=
  Map E o t b j P U ∧ InternalIteration.Collapse E P k r g C ∧
  (∀ f a x, Name E C f a x ↔ Rep E P k r f a ∧ QuotientName E o t i f a x) ∧
  (∀ x, E x U ↔ ∃ f a, Name E C f a x) ∧
  graphOn E J P ∧ ∀ x y, graphValue E J x y ↔ E x P ∧ Map E o t b j x y

def Data (E : M → M → Prop) (o t : M) (q : Rel 0) (H i a A C U J : M) :=
  Cut E o t q H i a A ∧ ∃ j b k r g γ P, Next E i j ∧ Active E t i b k r g ∧
    Cut E o t q H b γ P ∧ EdgeData E o t i j b k r g P C U J

def Packed (E : M → M → Prop) (o t : M) (q : Rel 0) (H i x : M) :=
  ∃ a A C U J y z w, kuratowski E a y x ∧ kuratowski E A z y ∧ kuratowski E C w z ∧
    kuratowski E U J w ∧ Data E o t q H i a A C U J

section
open Definability
variable (E : M → M → Prop) {α : Type}

theorem edgeDataD (o t i j b k r g P C U J : α) :
    D E (fun s => EdgeData E (s o) (s t) (s i) (s j) (s b) (s k) (s r) (s g)
      (s P) (s C) (s U) (s J)) := by
  unfold EdgeData
  repeat' first | apply mapD | apply collapseD | apply nameD | apply repD | apply quotientNameD
                | apply graphOnD | apply graphD | apply D.mem | apply D.and | apply iffD
                | apply D.all | apply D.ex

theorem cutD (o t : M) (q : Rel 0) (H i a A : α) :
    D E (fun s => Cut E o t q (s H) (s i) (s a) (s A)) :=
  (graphD E H i a).and (indexD E o t (binary q) i a A A)

set_option maxHeartbeats 2000000 in
theorem dataD (o t : M) (q : Rel 0) (H i a A C U J : α) :
    D E (fun s => Data E o t q (s H) (s i) (s a) (s A) (s C) (s U) (s J)) := by
  have step {β : Type} (i j b k r g P C U J : β) :
      D E (fun s => EdgeData E o t (s i) (s j) (s b) (s k) (s r) (s g)
        (s P) (s C) (s U) (s J)) :=
    (edgeDataD E (0 : Fin 12) 1 2 3 4 5 6 7 8 9 10 11).sub
      ![.inr o,.inr t,.inl i,.inl j,.inl b,.inl k,.inl r,.inl g,.inl P,.inl C,.inl U,.inl J]
  have act {β : Type} (i b k r g : β) :
      D E (fun v => Active E t (v i) (v b) (v k) (v r) (v g)) :=
    (activeD E (0 : Fin 6) 1 2 3 4 5).sub ![.inr t,.inl i,.inl b,.inl k,.inl r,.inl g]
  unfold Data
  repeat' first | apply cutD E o t q | apply nextD | apply act | apply step | apply D.and | apply D.ex

theorem packedD (o t : M) (q : Rel 0) (H : M) : Def₂ E (Packed E o t q H) := by
  have d {β : Type} (i x : β) (h : β) : D E (fun s => Packed E o t q (s h) (s i) (s x)) := by
    unfold Packed
    repeat' first | apply dataD E o t q | apply pairD | apply D.and | apply D.ex
  intro α i x
  exact (d (0 : Fin 3) 1 2).sub ![.inl i,.inl x,.inr H]
end

structure Collected (E : M → M → Prop) (o t : M) (q : Rel 0) (H D : M) : Prop where
  graph : graphOn E D o
  rows : ∀ i, E i o → ∃ a A C U J, Row E D i a A C U J
  data : ∀ i a A C U J, Row E D i a A C U J → Data E o t q H i a A C U J

namespace Setup
variable {η H : M} (d : Setup E o t p q η H)
include d

theorem packedExists (hi : E i o) : ∃ x, Packed E o t q H i x := by
  obtain ⟨a,A,c⟩ := d.cutExists hi
  obtain ⟨b,k,r,g,act⟩ := d.active i hi
  obtain ⟨j,_,n⟩ := d.nice.1.1.2 i hi
  have bo := (d.st.active i j b k r g hi n act).realizes.extended.2.1.1.1
  obtain ⟨γ,P,cp⟩ := d.cutExists bo
  obtain ⟨U,C,J,h⟩ := d.graphs hi n act c cp
  obtain ⟨w,hw⟩ := (pairExists E d.z U J).exists
  obtain ⟨z,hz⟩ := (pairExists E d.z C w).exists
  obtain ⟨y,hy⟩ := (pairExists E d.z A z).exists
  obtain ⟨x,hx⟩ := (pairExists E d.z a y).exists
  exact ⟨x,a,A,C,U,J,y,z,w,hx,hy,hz,hw,c,j,b,k,r,g,γ,P,n,act,cp,h⟩

theorem collectRows (ac : Core.satisfies E Core.choiceAx default) :
    ∃ D, Collected E o t q H D := by
  obtain ⟨_,φ,v,hφ⟩ := Reflection.D.binary (R := Packed E o t q H) (packedD E o t q H true false)
  obtain ⟨D,gd,w⟩ := Los.chooseGraph d.z ac φ v (I := o) (by
    intro i hi
    simp_rw [hφ]
    exact d.packedExists hi)
  simp_rw [hφ] at w
  refine ⟨D,gd,?_,?_⟩
  · intro i hi
    obtain ⟨x,hx,_⟩ := gd.1.2 i hi
    obtain ⟨a,A,C,U,J,y,z,l,hy,hz,hl,hj,_⟩ := w i hi x hx
    exact ⟨a,A,C,U,J,x,y,z,l,hx,hy,hz,hl,hj⟩
  · rintro i a A C U J ⟨x,y,z,l,hx,hy,hz,hl,hj⟩
    obtain ⟨a',A',C',U',J',y',z',l',hy',hz',hl',hj',h⟩ := w i ((gd.1.1 i).mpr ⟨x,hx⟩) x hx
    obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique hy hy'
    obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique hz hz'
    obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique hl hl'
    obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique hj hj'
    exact h

open private nextEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

theorem readEdge {D C U J γ F W K : M} (col : Collected E o t q H D)
    (hi : E i o) (n : Next E i j) (act : Active E t i b k r g)
    (row : Row E D i a A C U J) (par : Row E D b γ P F W K) :
    EdgeData E o t i j b k r g P C U J := by
  obtain ⟨_,j',b',k',r',g',γ',P',n',act',cp,e⟩ := col.data _ _ _ _ _ _ row
  obtain rfl := nextEq d.z n n'
  obtain ⟨rfl,rfl,rfl,rfl⟩ := activeUnique d.nice.2.1 hi act act'
  obtain ⟨rfl,rfl⟩ := d.cutUnique (col.data _ _ _ _ _ _ par).1 cp
  exact e

end Setup
end Levels

namespace Ladder
variable {S : Set M} {a A d H : M}

structure Table (E : M → M → Prop) (S : Set M) (a A d H : M) : Prop where
  ord : isOrdSet E a
  next : Next E a d
  graph : graphOn E H d
  top : graphValue E H a A
  rule : ∀ i U, graphValue E H i U → ∀ x, E x U ↔
      S x ∧ ∃ j W, E j i ∧ graphValue E H j W ∧ setIncl E x W

omit [Nonempty M] in
theorem tableOf (h : Level E S a A) : ∃ d H, S d ∧ S H ∧ Table E S a A d H := by
  obtain ⟨_,_,ord,d,H,sd,sh,n,g,v,w⟩ := h
  exact ⟨d,H,sd,sh,ord,n,g,v,w⟩

namespace Table
variable (L : Table E S a A d H) {i j U V : M}
include L
omit [Nonempty M] in
theorem atIndex (hi : E i a) : ∃! U, graphValue E H i U :=
  L.graph.1.2 i ((L.next i).mpr (.inl hi))

omit [Nonempty M] in
theorem lower (v : graphValue E H i U) : Le E i a :=
  (L.next i).mp ((L.graph.1.1 i).mpr ⟨U,v⟩)

omit [Nonempty M] in
theorem ordAt (v : graphValue E H i U) : isOrdSet E i := by
  rcases L.lower v with lt|e
  · exact ordMember L.ord lt
  · exact e.symm ▸ L.ord

omit [Nonempty M] in
theorem mono (v : graphValue E H i U) (w : graphValue E H j V) (ij : Le E i j) :
    setIncl E U V := by
  rcases ij with lt|rfl
  · intro x hx
    obtain ⟨sx,l,W,li,u,t⟩ := (L.rule i U v x).mp hx
    exact (L.rule j V w x).mpr ⟨sx,l,W,(L.ordAt w).1 _ lt _ li,u,t⟩
  · obtain rfl := (L.graph.1.2 i ((L.graph.1.1 i).mpr ⟨U,v⟩)).unique v w
    exact fun _ h => h

omit [Nonempty M] in
theorem subTop (v : graphValue E H i U) : setIncl E U A :=
  L.mono v L.top (L.lower v)

omit [Nonempty M] in
theorem trans (v : graphValue E H i U) : transSet E U := by
  intro x hx y hy
  obtain ⟨_,j,W,ji,w,s⟩ := (L.rule i U v x).mp hx
  exact L.mono w v (.inl ji) y (s y hy)

omit [Nonempty M] in
theorem subIndex (v : graphValue E H i U) {j : M} (ji : E j i) : E j a := by
  rcases L.lower v with lt|rfl
  · exact L.ord.1 _ lt _ ji
  · exact ji

/-- Induct on the first failing entry of a set table, with a definable
property on the index and value. -/
theorem induction (Z : modelsZF E) (P : M → M → Prop) (defn : Def₂ E P)
    (step : ∀ i U, graphValue E H i U →
      (∀ j W, E j i → graphValue E H j W → P j W) → P i U) :
    ∀ i U, graphValue E H i U → P i U := by
  intro i U v
  by_contra bad
  let F := fun j => ∃ W, graphValue E H j W ∧ ¬ P j W
  have df : D E (fun s : Unit → M => F (s ())) := by
    unfold F
    apply D.ex
    exact (graphC E H (some ()) none).and (defn (some ()) none).neg
  obtain ⟨l,⟨_,⟨W,w,fail⟩,mn⟩,_⟩ := Reflection.least Z (P := F) df ⟨i,L.ordAt v,U,v,bad⟩
  exact fail (step l W w fun j T jl u => by
    by_contra h
    exact mn j jl ⟨T,u,h⟩)

theorem ordinals (Z : modelsZF E) (allOrd : ∀ x, isOrdSet E x → S x) :
    ∀ i U, graphValue E H i U → setIncl E i U := by
  apply L.induction Z (setIncl E) (fun x y => Definability.setInclD E x y)
  intro i U v ih j ji
  obtain ⟨V,w,_⟩ := L.atIndex (L.subIndex v ji)
  exact (L.rule i U v j).mpr ⟨allOrd j (L.ordAt w),j,V,ji,w,ih j V ji w⟩

omit [Nonempty M] in
theorem pairRoom (lim : ∀ z, E z a → ∃ w, E w a ∧ E z w)
    (tr : Core.transitiveClass E S) {x y f : M} (hx : E x A) (hy : E y A)
    (sf : S f) (hf : CopyCut.RelationOn E x y f) : E f A := by
  obtain ⟨_,i,U,ia,v,sx⟩ := (L.rule a A L.top x).mp hx
  obtain ⟨_,j,V,ja,w,sy⟩ := (L.rule a A L.top y).mp hy
  obtain ⟨k,W,ka,u,px,py⟩ : ∃ k W, E k a ∧ graphValue E H k W ∧
      setIncl E x W ∧ setIncl E y W := by
    rcases L.ord.2.2.2.1 i ia j ja with e|l|l
    · exact ⟨j,V,ja,w,fun z hz => L.mono v w (.inr e) z (sx z hz),sy⟩
    · exact ⟨j,V,ja,w,fun z hz => L.mono v w (.inl l) z (sx z hz),sy⟩
    · exact ⟨i,U,ia,v,sx,fun z hz => L.mono w v (.inl l) z (sy z hz)⟩
  obtain ⟨m,ma,km⟩ := lim k ka
  obtain ⟨n,na,mn⟩ := lim m ma
  obtain ⟨M',vm,_⟩ := L.atIndex ma
  obtain ⟨N',vn,_⟩ := L.atIndex na
  refine (L.rule a A L.top f).mpr ⟨sf,n,N',na,vn,fun z hz => ?_⟩
  obtain ⟨l,hl,b,hb,c,hc,e,he,h⟩ := hf z hz
  have sz := tr z f hz sf
  refine (L.rule n N' vn z).mpr ⟨sz,m,M',mn,vm,fun t ht => ?_⟩
  refine (L.rule m M' vm t).mpr ⟨tr _ _ ht sz,k,W,km,u,fun v hv => ?_⟩
  rcases (h t).mp ht with rfl|rfl
  · rcases (hc v).mp hv with rfl|rfl <;> exact px _ hl
  · rcases (he v).mp hv with rfl|rfl
    · exact px _ hl
    · exact py _ hb
end Table


namespace Table
variable (L : Table E S a A d H) {T : Set M} {c B e G : M}
include L

theorem rankBound (Z : modelsZF E) {R : M → M → Prop} (ranks : Rank.ranks E R)
    (dr : Def₂ E R) : ∀ i U, graphValue E H i U → ∀ x r, E x U → R x r → E r i := by
  let P := fun i U => ∀ x r, E x U → R x r → E r i
  have dp : Def₂ E P := by
    intro α i U
    unfold P
    repeat' first | apply D.mem | apply dr | apply D.imp | apply D.all
  apply L.induction Z P dp
  intro i U v ih x r hx xr
  obtain ⟨_,j,W,ji,w,sub⟩ := (L.rule i U v x).mp hx
  have ord := L.ordAt w
  have rj := ((ranks.2 x r xr).2.2.2 j ord).mpr
    (fun y hy s sy => ih j W ji w y s (sub y hy) sy)
  rcases (ordinalComparison E Z r j (ranks.2 x r xr).1 ord).1 with lt|eq|lt
  · exact (L.ordAt v).1 _ ji _ lt
  · exact eq.symm ▸ ji
  · exact (ord.2.2.1 j (rj j lt) (rj j lt)).elim

theorem compare (Z : modelsZF E) (K : Table E T c B e G)
    (inc : ∀ x, E x A → T x) :
    ∀ i U, graphValue E H i U → ∀ V, graphValue E G i V → setIncl E U V := by
  let P := fun i U => ∀ V, graphValue E G i V → setIncl E U V
  have dp : Def₂ E P := by
    intro α i U
    unfold P
    apply D.all
    exact (graphC E G (some i) none).imp (Definability.setInclD E (some U) none)
  apply L.induction Z P dp
  intro i U v ih V w x hx
  obtain ⟨_,j,W,ji,u,s⟩ := (L.rule i U v x).mp hx
  obtain ⟨Y,y,_⟩ := K.atIndex (K.subIndex w ji)
  exact (K.rule i V w x).mpr ⟨inc x (L.subTop v x hx),j,Y,ji,y,
    fun z hz => ih j W ji u Y y z (s z hz)⟩
end Table

theorem agree (Z : modelsZF E) {T : Set M} {B : M}
    (h : Level E S a A) (k : Level E T a B) (ag : InternalStages.AgreeBelow E S T a) :
    A = B := by
  obtain ⟨_,_,_,_,L⟩ := tableOf h
  obtain ⟨_,_,_,_,K⟩ := tableOf k
  obtain ⟨R,_,hier,dr⟩ := hierarchyExists Z
  apply (extensionalitySemantics E).mp (Z _ ((memZF _).mpr (by simp)))
  intro x
  constructor
  · intro hx
    apply L.compare Z K _ a A L.top B K.top x hx
    intro y hy
    obtain ⟨r,v,_⟩ := hier.1.1 y
    exact (ag R hier.1 dr y r v (L.rankBound Z hier.1 dr a A L.top y r hy v)).mp (h.members y hy)
  · intro hx
    apply K.compare Z L _ a B K.top A L.top x hx
    intro y hy
    obtain ⟨r,v,_⟩ := hier.1.1 y
    exact (ag R hier.1 dr y r v (K.rankBound Z hier.1 dr a B K.top y r hy v)).mpr (k.members y hy)

/-- The lower table fits in the larger cut. Its domain is the successor
of the lower height, and all its values belong to the next level. -/
theorem restrict (Z : modelsZF E) (tr : Core.transitiveClass E S)
    (allOrd : ∀ x, isOrdSet E x → S x)
    (h : Level E S a A) (lim : ∀ x, E x a → ∃ z, E z a ∧ E x z)
    {b B : M} (ba : E b a) (k : Level E S b B) :
    E b A ∧ Level E (fun x => E x A) b B := by
  obtain ⟨d,H,_,sh,L⟩ := tableOf h
  obtain ⟨e,G,se,sg,K⟩ := tableOf k
  obtain ⟨v,va,bv⟩ := lim b ba
  obtain ⟨W,w,_⟩ := L.atIndex va
  obtain ⟨V,u,_⟩ := L.atIndex ba
  have bw : setIncl E B V :=
    K.compare Z L k.members b B K.top V u
  have ea : E e a := by
    have sub : setIncl E e v := by
      intro t ht
      rcases (K.next t).mp ht with l|rfl
      · exact (L.ordAt w).1 _ bv _ l
      · exact bv
    have oe : isOrdSet E e := by
      refine ordOfTransitiveMembers Z ?_ ?_
      · intro t ht x hx
        apply (K.next x).mpr
        rcases (K.next t).mp ht with l|rfl
        · exact .inl (K.ord.1 _ l _ hx)
        · exact .inl hx
      · intro x hx
        exact (ordMember (L.ordAt w) (sub x hx)).1
    rcases (ordinalComparison E Z e v oe (L.ordAt w)).1 with l|eq|l
    · exact L.ord.1 _ va _ l
    · exact eq.symm ▸ va
    · exact (L.ord.2.2.1 v va (sub v l)).elim
  have oo := L.ordinals Z allOrd a A L.top
  have sw : S W := by
    obtain ⟨x,y,_,ey,_⟩ := (inclusion tr).rev.val (g := ⟨H,sh⟩) rfl w
    exact (show y.val = W from ey) ▸ y.property
  have wa := (L.rule a A L.top W).mpr ⟨sw,v,W,va,w,fun _ hx => hx⟩
  have subG (j X : M) (gv : graphValue E G j X) : E X W := by
    obtain ⟨x,y,_,ey,_⟩ := (inclusion tr).rev.val (g := ⟨G,sg⟩) rfl gv
    have sx : S X := (show y.val = X from ey) ▸ y.property
    exact (L.rule v W w X).mpr ⟨sx,b,V,bv,u,fun z hz => bw z (K.subTop gv z hz)⟩
  have ga : E G A := by
    apply L.pairRoom lim tr (oo e ea) wa sg
    intro z hz
    obtain ⟨j,hj,X,p⟩ := K.graph.2 z hz
    exact ⟨j,hj,X,subG j X ⟨z,hz,p⟩,p⟩
  have mem := oo b ba
  refine ⟨mem,mem,L.trans L.top W wa B (subG b B K.top),K.ord,e,G,oo e ea,ga,K.next,K.graph,K.top,?_⟩
  intro i U v' x
  rw [K.rule i U v' x]
  exact ⟨fun ⟨sx,t⟩ => ⟨L.trans L.top U (L.trans L.top W wa U (subG i U v')) x ((K.rule i U v' x).mpr ⟨sx,t⟩),t⟩,
    fun ⟨hx,t⟩ => ⟨h.members x hx,t⟩⟩

end Ladder

namespace Levels.Setup
open Core.ClassRec
variable {p q : Rel 0} {η H a A : M}

def unboundedF : TupleForm 1 :=
  Core.ball 0 (Core.bex (some 0) (Core.mem (some none) none))

open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private higher from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences

private theorem unboundedReal (s : Fin 1 → M) :
    Core.satisfies E unboundedF s ↔ ∀ x, E x (s 0) → ∃ y, E y (s 0) ∧ E x y := by
  let _ := Core.interpret E
  simp only [Core.satisfies,unboundedF,Core.ball,Core.bex,univClause,existClause,
    Formula.realize_imp,Formula.realize_inf,memReal,Option.elim]

variable (d : Setup E o t p q η H)
include d

theorem imageLimit {h : M} (c : Cut E o t q H i a A) (m : Map E o t i j a h) :
    ∀ x, E x h → ∃ y, E y h ∧ E x y := by
  obtain ⟨s,w,f,maps,el⟩ := d.st.elementary i j m.1
  let V : {x // Domain E o t i x} := ⟨a,(d.cutLevel c).1⟩
  have eq := ((d.st.evaluated j m.1.2.1).total i j (.inr rfl) m.1 a V.property).unique
    m ((maps V (f V)).mpr rfl)
  have move := el unboundedF ![V]
  have out := (unboundedReal (E := (stage E (Domain E o t j) w).r) (f ∘ ![V])).mp
  have lim : Core.satisfies (stage E (Domain E o t i) s).r unboundedF ![V] := by
    apply (unboundedReal _).mpr
    intro x hx
    obtain ⟨y,hy,xy⟩ := (d.heights.bounds i a c.1).2.2.1 x.val hx
    exact ⟨⟨y,(d.st.models i m.1.1).2.1 _ _ hy V.property⟩,hy,xy⟩
  rw [eq]
  intro x hx
  obtain ⟨y,hy,xy⟩ := out (move.mp lim) ⟨x,(d.st.models j m.1.2.1).2.1 _ _ hx (f V).property⟩ hx
  exact ⟨y.val,hy,xy⟩

theorem levelAt (node : Node E o t i) (oa : isOrdSet E a) :
    ∃ V, Level E (Domain E o t i) a V := by
  have sa := d.st.ordinals i node a oa
  have h := d.st.models i node
  let S : Set M := Domain E o t i
  let : Nonempty S := ⟨⟨a,sa⟩⟩
  have z : modelsZF (rel E S) := fun σ m => Heights.submodel h σ (.inr m)
  obtain ⟨V,v,_⟩ := (d.can _ z).2.2.1 ⟨a,sa⟩ (ordDown h.2.1 oa)
  exact ⟨V.val,level d.st d.can oa ((atIff sa V.property).mpr v)⟩

theorem restrictCut {l V : M} (c : Cut E o t q H i a A) (le : E l η)
    (v : Level E (Domain E o t i) l V) :
    E l A ∧ Level E (fun x => E x A) l V := by
  have node := v.1.1
  obtain ⟨ea,reg,lim,_⟩ := d.heights.bounds i a c.1
  exact Ladder.restrict d.z (d.st.models i node).2.1 (d.st.ordinals i node)
    (d.cutLevel c) lim (reg.2.1.1 _ ea _ le) v

theorem common {δ Q l : M} (c : Cut E o t q H i a A) (cj : Cut E o t q H j δ Q)
    (le : E l η) (ag : InternalStages.AgreeBelow E (Domain E o t i) (Domain E o t j) l) :
    ∃ V, Level E (fun x => E x A) l V ∧ Level E (fun x => E x Q) l V := by
  obtain ⟨V,v⟩ := d.levelAt (d.cutLevel c).1.1 (ordMember d.ord le)
  obtain ⟨W,w⟩ := d.levelAt (d.cutLevel cj).1.1 (ordMember d.ord le)
  obtain rfl := Ladder.agree d.z v w ag
  exact ⟨V,(d.restrictCut c le v).2,(d.restrictCut cj le w).2⟩

theorem supportLimit (s : InternalStages.Success E o t i j b k r g) :
    ∀ x, E x r → ∃ y, E y r ∧ E x y := by
  obtain ⟨_,sr,_,_,_,_,inacc,_⟩ := s.usable.1
  have h := d.st.models i sr.1
  let S : Set M := Domain E o t i
  let : Nonempty S := ⟨⟨r,sr⟩⟩
  have z : modelsZF (rel E S) := fun σ m => Heights.submodel h σ (.inr m)
  have so := d.st.ordinals i sr.1 o (Heights.omegaOrdinal d.z d.nice.1)
  have om := omegaDown h.2.1 d.nice.1 so
  have init := initial h.2.1 sr inacc
  have lim := infiniteInitialLimit _ z _ _ init om (init.1.1 _ inacc.2.1)
  intro x hx
  obtain ⟨y,hy,xy⟩ := higher init.1 lim (x := ⟨x,h.2.1 _ _ hx sr⟩) hx
  exact ⟨y.val,hy,xy⟩

theorem shared {γ : M} (c : Cut E o t q H i a A) (cp : Cut E o t q H b γ P)
    (s : InternalStages.Success E o t i j b k r g) (re : E r η) :
    ∃ l V, isOrdSet E l ∧ E k l ∧ (∀ x, E x l → ∃ y, E y l ∧ E x y) ∧
    Level E (fun x => E x A) l V ∧ Level E (fun x => E x P) l V := by
  obtain ⟨l,ol,kl,lim,ag⟩ := s.small
  rcases (ordinalComparison E d.z l η ol d.ord).1 with lt|eq|gt
  · obtain ⟨V,h⟩ := d.common c cp lt ag
    exact ⟨l,V,ol,kl,lim,h⟩
  all_goals
    have rl : E r l := by first | exact eq.symm ▸ re | exact ol.1 η gt r re
    obtain ⟨V,h⟩ := d.common c cp re (fun R hr dr x α v ar => ag R hr dr x α v (ol.1 r rl α ar))
    exact ⟨r,V,ordMember d.ord re,s.usable.1.2.2.2.2.1,d.supportLimit s,h⟩

theorem strict {γ δ Q U : M} (hi : E i o) (n : Next E i j) (act : Active E t i b k r g)
    (cp : Cut E o t q H b γ P) (cj : Cut E o t q H j δ Q) (im : Map E o t b j P U) :
    E δ U ∧ E r δ ∧ Regular E (fun x => E x U) o δ ∧ Level E (fun x => E x U) δ Q := by
  obtain ⟨h,mh,lt,_,lev⟩ := d.image hi n act cp cj im
  have node := im.1.2.1
  have tr := (d.st.models j node).2.1
  obtain ⟨du,l⟩ := Ladder.restrict d.z tr (d.st.ordinals j node) lev
    (d.imageLimit cp mh) lt (d.cutLevel cj)
  obtain ⟨ed,reg,_⟩ := d.heights.bounds j δ cj.1
  refine ⟨du,reg.2.1.1 _ ed _ (d.margins hi act).1,?_,l⟩
  exact regularDown tr (T := {x | E x U}) (fun x y xy yu => lev.transitive y yu x xy)
    (fun {x} hx => lev.members x hx) du reg

end Levels.Setup

namespace SmallCollapse
open Core.ClassRec
open private rangeInj from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences

/-- The rank of a transitive set is exactly the range of ranks on
its elements. Minimize an ordinal in the range, without external
well-foundedness of the membership relation. -/
theorem rankRange (Z : modelsZF E) {R : M → M → Prop} (rank : Rank.ranks E R)
    {T Y B : M} (tr : transSet E T) (ty : R T Y)
    (hB : ∀ z, E z B ↔ ∃ y, E y T ∧ R y z) : Y = B := by
  apply (extensionalitySemantics E).mp (Z _ ((memZF _).mpr (by simp)))
  intro t
  rw [(rank.2 T Y ty).2.1 t]
  constructor
  · rintro ⟨x,hx,z,hz,tz⟩
    let P := fun w => E w B ∧ Le E t w
    have dp : D E (fun s : Unit → M => P (s ())) :=
      (memC E () B).and ((Definability.leD E true false).sub (fun b => if b then .inr t else .inl ()))
    obtain ⟨w,⟨_,⟨wb,le⟩,mn⟩,_⟩ := Reflection.least Z (P := P) dp
      ⟨z,(rank.2 x z hz).1,(hB z).mpr ⟨x,hx,hz⟩,tz⟩
    rcases le with lt|rfl
    · obtain ⟨y,hy,yr⟩ := (hB w).mp wb
      obtain ⟨u,uy,l,ul,tl⟩ := ((rank.2 y w yr).2.1 t).mp lt
      have lw := ((rank.2 y w yr).2.1 l).mpr ⟨u,uy,l,ul,.inr rfl⟩
      exact (mn l lw ⟨(hB l).mpr ⟨u,tr y hy u uy,ul⟩,tl⟩).elim
    · exact wb
  · intro h
    obtain ⟨x,hx,v⟩ := (hB t).mp h
    exact ⟨x,hx,t,v,.inr rfl⟩

/-- Ranks of a transitive range inject into the ordinal domain. -/
theorem rankSmall (Z : modelsZF E) {R : M → M → Prop} (rank : Rank.ranks E R)
    (dr : Def₂ E R) {T f r Y : M} (tr : transSet E T) (ty : R T Y)
    (ord : isOrdSet E r) (gf : graphOn E f r) (rg : isRange E f T) :
    injectsInto E Y r := by
  let P := fun i z => ∃ y, graphValue E f i y ∧ R y z
  have dp : Def₂ E P := by
    intro α i z
    unfold P
    apply D.ex
    exact (graphC E f (some i) none).and (dr none (some z))
  obtain ⟨g,hg,ev⟩ := restriction Z dp r (by
    intro i hi
    obtain ⟨y,v,uy⟩ := gf.1.2 i hi
    obtain ⟨z,w,uz⟩ := rank.1 y
    refine ⟨z,⟨y,v,w⟩,?_⟩
    rintro t ⟨x,vx,xt⟩
    obtain rfl := uy x vx
    exact uz t xt)
  obtain ⟨B,hB,_⟩ := existsRange E Z g
  have eq : Y = B := by
    apply rankRange Z rank tr ty
    intro z
    rw [hB]
    constructor
    · rintro ⟨i,v⟩
      obtain ⟨_,y,w,h⟩ := (ev i z).mp v
      exact ⟨y,(rg y).mpr ⟨i,w⟩,h⟩
    · rintro ⟨y,hy,h⟩
      obtain ⟨i,w⟩ := (rg y).mp hy
      exact ⟨i,(ev i z).mpr ⟨(gf.1.1 i).mpr ⟨y,w⟩,y,w,h⟩⟩
  rw [eq]
  exact rangeInj Z ord hg hB

theorem fits (Z : modelsZF E) {p q : Rel 0} (can : Levels.Canonical.{u} p q)
    {T f r s a A : M} (sc : isSuccessorCardinal E r s) (sa : E s a)
    (lev : instanceRel E q Fin.elim0 a A) (tr : transSet E T)
    (gf : graphOn E f r) (rg : isRange E f T) : E T A := by
  have h := can E Z
  have dr : Def₂ E (instanceRel E p Fin.elim0) := by
    intro α x y
    refine ⟨Fin 3,inferInstance,Levels.binary p,![.inl x,.inl y,.inl y],fun u => ?_⟩
    rw [show Sum.elim u (id : M → M) ∘ ![.inl x,.inl y,.inl y] = ![u x,u y,u y] by
      funext l; fin_cases l <;> rfl]
    exact Levels.binaryReal (E := E) p (u x) (u y)
  obtain ⟨Y,ty,_⟩ := h.1.1 T
  have small := rankSmall Z h.1 dr tr ty sc.1.1 gf rg
  have ys := ((successorBounds E Z r s sc).2.2 Y).mpr ⟨(h.1.2 T Y ty).1,small⟩
  exact ((h.2.2.2.1 a A lev).2.2.2.2.2 T Y ty).mpr ((h.2.1 a A lev).1 s sa Y ys)


section Transfer
variable {X : Type u} {R : X → X → Prop} {f : X → M}
  (D : DomainCopy.Diagram R E (fun x y => f x = y))

include D
omit [Nonempty M] in
private theorem gv (g x y : X) :
    graphValue R g x y ↔ graphValue E (f g) (f x) (f y) := by
  constructor
  · intro h
    obtain ⟨_,_,rfl,rfl,v⟩ := D.val (g := f g) rfl h
    exact v
  · intro h
    obtain ⟨a,b,v,w,u⟩ := D.rev.val (g := g) rfl h
    obtain rfl := (D.eq v (show f x = f x from rfl)).mpr rfl
    obtain rfl := (D.eq w (show f y = f y from rfl)).mpr rfl
    exact u

omit [Nonempty M] in
private theorem mem (a b : X) : R a b ↔ E (f a) (f b) :=
  D.mem (show f a = f a from rfl) (show f b = f b from rfl)

omit [Nonempty M] in
private theorem liftMinimal {a e : X}
    (sub : ∀ b, setIncl E b (f a) → ∃ x, f x = b)
    (mn : Core.Recursion.minimalProperty R a e) :
    Core.Recursion.minimalProperty E (f a) (f e) := by
  rintro b ba ⟨x,xb⟩
  obtain ⟨v,rfl⟩ := sub b ba
  obtain ⟨u,rfl⟩ := D.right (x := v) rfl x xb
  obtain ⟨z,hz,m⟩ := mn v (fun y hy => (mem D y a).mpr (ba _ ((mem D y v).mp hy)))
    ⟨u,(mem D u v).mpr xb⟩
  refine ⟨f z,(mem D z v).mp hz,?_⟩
  intro y hy h
  obtain ⟨l,rfl⟩ := D.right (x := v) rfl y hy
  exact m l ((mem D l v).mpr hy) ((gv D e l z).mpr h)

omit [Nonempty M] in
private theorem liftExt {a e : X}
    (ext : Core.Collapse.extensional (fun x => R x a) (graphValue R e)) :
    Core.Collapse.extensional (fun x => E x (f a)) (graphValue E (f e)) := by
  intro x hx y hy eq
  obtain ⟨u,rfl⟩ := D.right (x := a) rfl x hx
  obtain ⟨v,rfl⟩ := D.right (x := a) rfl y hy
  apply congrArg f
  apply ext u ((mem D u a).mpr hx) v ((mem D v a).mpr hy)
  intro z hz
  rw [gv D e z u,gv D e z v]
  exact eq _ ((mem D z a).mp hz)

omit [Nonempty M] in
private theorem descend {a e T g : X}
    (iso : Core.Collapse.setIso E (f a) (f e) (f T) (f g))
    (eq : Core.Collapse.equation E (fun x => E x (f a)) (graphValue E (f e)) (graphValue E (f g))) :
    Core.Collapse.setIso R a e T g ∧
    Core.Collapse.equation R (fun x => R x a) (graphValue R e) (graphValue R g) := by
  obtain ⟨hg,tr,dom,_,rg,inj,edge⟩ := iso
  have gg : graphOn R g a := D.rev.graph rfl rfl hg
  refine ⟨⟨gg,?_,?_,gg.1.2,?_,?_,?_⟩,?_⟩
  · intro z hz b hb
    exact (mem D b T).mpr (tr _ ((mem D z T).mp hz) _ ((mem D b z).mp hb))
  · intro x y v
    exact (mem D x a).mpr (dom _ _ ((gv D g x y).mp v))
  · intro z
    refine (mem D z T).trans ((rg (f z)).trans ?_)
    constructor
    · rintro ⟨x,v⟩
      obtain ⟨y,rfl⟩ := D.right (x := a) rfl x (dom _ _ v)
      exact ⟨y,(gv D g y z).mpr v⟩
    · rintro ⟨x,v⟩
      exact ⟨_,(gv D g x z).mp v⟩
  · intro x y z v w
    exact (D.eq (show f x = f x from rfl) (show f y = f y from rfl)).mpr
      (inj _ _ _ ((gv D g x z).mp v) ((gv D g y z).mp w))
  · intro x y b c v w
    exact (gv D e x y).trans ((edge _ _ _ _ ((gv D g x b).mp v)
      ((gv D g y c).mp w)).trans (mem D b c).symm)
  · intro x z v b
    rw [mem D b z,eq _ _ ((gv D g x z).mp v)]
    constructor
    · rintro ⟨t,ht,u,w⟩
      obtain ⟨y,rfl⟩ := D.right (x := a) rfl t ht
      exact ⟨y,(mem D y a).mpr ht,(gv D e y x).mpr u,(gv D g y b).mpr w⟩
    · rintro ⟨y,hy,u,w⟩
      exact ⟨f y,(mem D y a).mp hy,(gv D e y x).mp u,(gv D g y b).mp w⟩
end Transfer


omit [Nonempty M] in
theorem room {p q : Rel 0} (can : Levels.Canonical.{u} p q)
    (h : SetTheory.transitiveModel E (Domain E o t i) Core.ZFC)
    {a A s : M} (v : Levels.At E o t i q a A)
    (fr : Fragment E (Domain E o t i) A k) (ra : E r A)
    (sc : Successor E (Domain E o t i) r s) (sa : E s a) :
    CollapseRoom E A r := by
  obtain ⟨sr,ss,sc⟩ := sc
  let S : Set M := Domain E o t i
  let : Nonempty S := ⟨⟨r,sr⟩⟩
  have Z : modelsZF (rel E S) := fun σ m => Heights.submodel h σ (.inr m)
  have tr := h.2.1
  obtain ⟨ha,hA,_⟩ := id v
  have lev := (Levels.atIff ha hA).mp v
  let X := {x // E x A}
  let R := fun x y : X => E x.val y.val
  let up : X → S := fun x => ⟨x.val,tr _ _ x.property hA⟩
  let ρ : X := ⟨r,ra⟩
  have D : DomainCopy.Diagram R (rel E S) (fun x y => up x = y) := by
    constructor
    · rintro x y u w rfl rfl
      exact ⟨congrArg up,fun e => Subtype.ext (congrArg (fun b : S => b.val) e)⟩
    · rintro x y u w rfl rfl
      rfl
    · exact fun _ x _ => ⟨up x,rfl⟩
    · rintro x y rfl b hb
      exact ⟨⟨b.val,fr.1 x.val x.property _ hb⟩,rfl⟩
  have sub (b : S) (hb : setIncl (rel E S) b (up ρ)) : ∃ x, up x = b := by
    refine ⟨⟨b.val,fr.2.1 r b.val ra b.property ?_⟩,rfl⟩
    exact fun x hx => hb ⟨x,tr _ _ hx b.property⟩ hx
  refine ⟨ra,?_⟩
  dsimp only
  intro e mn ext
  obtain ⟨T,f,iso,eq,_⟩ := mostowski _ Z (up ρ) (up e)
    (liftMinimal D sub mn) (liftExt D ext)
  have rg : isRange (rel E S) f T := iso.2.2.2.2.1
  have tA : E T.val A := fits Z can sc sa lev iso.2.1 iso.1 rg
  have fA : E f.val A := by
    apply fr.2.2.1 r T.val f.val ra tA f.property
    intro z hz
    let z' : S := ⟨z,tr _ _ hz f.property⟩
    obtain ⟨x,hx,y,pair⟩ := iso.1.2 z' hz
    have yt := (rg y).mpr ⟨x,z',hz,pair⟩
    obtain ⟨_,_,rfl,rfl,hp⟩ := (inclusion tr).pair (q := z) rfl pair
    exact ⟨x.val,hx,y.val,yt,hp⟩
  exact ⟨⟨T.val,tA⟩,⟨f.val,fA⟩,descend D
    (T := ⟨T.val,tA⟩) (g := ⟨f.val,fA⟩) (a := ρ) (e := e) iso eq⟩

end SmallCollapse

namespace Levels.Setup
open Core.ClassRec
variable {p q : Rel 0} {η H D : M} (d : Setup E o t p q η H)
include d

theorem diagram (col : Collected E o t q H D) : Diagram E o t D := by
  refine ⟨col.graph,col.rows,?_,?_,?_⟩
  · intro i β B C U J row
    have c := (col.data _ _ _ _ _ _ row).1
    exact ⟨(d.heights.bounds i β c.1).2.1,d.cutLevel c⟩
  · intro i j β B C U J δ Q F W K anc ne row row'
    exact d.heights.decrease i j β δ anc ne (col.data _ _ _ _ _ _ row).1.1
      (col.data _ _ _ _ _ _ row').1.1
  intro i j b k r g β B C U J γ P F W K δ Q G X L hi n act row par child
  have c := (col.data _ _ _ _ _ _ row).1
  have cp := (col.data _ _ _ _ _ _ par).1
  have cj := (col.data _ _ _ _ _ _ child).1
  obtain ⟨im,collapse,ag,rg,map⟩ := d.readEdge col hi n act row par
  obtain ⟨sf,pf,_,gb,s,sc,lt⟩ := d.fragments hi n act c cp
  have suc := d.st.active i j b k r g hi n act
  have re := (d.margins hi act).1
  have node := (d.cutLevel c).1.1
  obtain ⟨V,v⟩ := d.levelAt node (ordMember d.ord re)
  have rb := (d.restrictCut c re v).1
  obtain ⟨h,mh,dh,_,u⟩ := d.image hi n act cp cj im
  exact ⟨sf,pf,⟨gb,rb,s,sc,lt⟩,
    SmallCollapse.room d.can (d.st.models i node) c.2 sf rb sc lt,
    d.shared c cp suc re,collapse,ag,rg,⟨h,mh,dh,u⟩,map,d.strict hi n act cp cj im,
    d.common c cj re suc.agreement⟩

end Levels.Setup

theorem truncate_conditional : InternalStages.Expected.stages.{u} → Expected.truncate.{u} := by
  intro stages V _ R Z o ho t nice active desc
  have st := stages R Z o ho t o (.inr rfl) nice
  obtain ⟨_,_,_,_,d⟩ := Levels.setup (fun σ h => Z σ (.inr h)) nice active st desc
  obtain ⟨D,col⟩ := d.collectRows (Z _ (.inl rfl))
  exact ⟨D,d.diagram col⟩

end PC2D1.FND06.InternalCuts

universe v8_closure_7087eca71d7b2f3f_u0
theorem _root_.«PC2D1».«FND06».«InternalCuts».«truncate» : _root_.«PC2D1».«FND06».«InternalCuts».«Expected».«truncate».{v8_closure_7087eca71d7b2f3f_u0} :=
  @_root_.«PC2D1».«FND06».«InternalCuts».«truncate_conditional».{v8_closure_7087eca71d7b2f3f_u0} (@_root_.«PC2D1».«FND06».«InternalStages».«stages».{v8_closure_7087eca71d7b2f3f_u0})
