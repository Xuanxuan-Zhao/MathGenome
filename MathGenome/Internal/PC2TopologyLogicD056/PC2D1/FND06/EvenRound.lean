import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09a3
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.EvenRound
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.EvenFlat
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.EvenCollapse
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ResponseTree
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09c4
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.PrefixAgreement
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.SeedOrdinal

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.EvenCollapse
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.EvenFlat
open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Reflection
namespace PC2D1.FND06.EvenRound
open TypeRecords LiftData ResponseTree D01_09e1 PreExtender OddRound D01_09c2 D01_09c5
universe u
variable {M : Type u} [Nonempty M] {W : World M}
set_option maxHeartbeats 1200000

theorem keepCode (F : modelsZF W.r) {k : ℕ} {p}
    (hp : initialSlots W (W.num k) (W.num (k+1)) p) :
    p = injectionCode W (keep k) := by
  refine vecExt F hp.1.1 hp.1.2.2.1 (injectionValid F (keep k)).2.2.1 ?_
  intro i hi
  obtain ⟨j,rfl⟩ := numIndex hi
  exact ⟨_,hp.2 _ hi,vectorGet F (fun i => W.num (keep k i).val) j⟩

theorem elasticCode (F : modelsZF W.r) {k : ℕ} {r}
    (h : Internal.Elastic W (W.num k) r) (κ : M) :
    TypeRecords.Elastic W (⟨κ,r⟩ : Fields M k) := by
  obtain ⟨hn,t,lab,mem⟩ := h
  let f := fun i : Fin k => W.pair (W.num 0) (W.num i.val)
  have eq : t = vectorCode W k f := by
    refine vecExt F hn lab.1 (vectorVec F f) ?_
    intro i hi
    obtain ⟨j,rfl⟩ := numIndex hi
    exact ⟨_,lab.2 _ hi,vectorGet F f j⟩
  subst t
  exact mem

/-- Convert the initial slot map and the elastic formula to the labelled
codes in the one-step lemma, keeping its change-of-model comparison. -/
theorem supply_conditional : supplyExpected.{u} := by
  intro M _ W Z H k δ κ r τ d p β hp el ex td bd
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  obtain rfl := keepCode F hp
  obtain ⟨l,g,e,ev,cut,hb,hl,ia,st,y,_,_,_,_,_,_,ch⟩ :=
    D01_09c4.oneStep.{u,u} W Z H δ (keep k) ⟨τ,d⟩ ⟨κ,r⟩ (elasticCode F el κ) ex td β bd
  exact ⟨rfl,l,g,e,ev,cut,hb,hl,ia,st,y,ch⟩

theorem truncateTuple (F : modelsZF W.r) {η n l x}
    (tu : Internal.Tuple W η n x) (hl : Internal.NatCode W l) (ln : Internal.Succ W l n) :
    ∃ y, Internal.Vec W l y ∧ ∀ i, W.r i l → ∀ z, Internal.Get W x i z → Internal.Get W y i z := by
  obtain ⟨v,vv,iv⟩ := indices F hl
  have dr : Def₂ W.r (Internal.Get W x) :=
    fun i j => (dGet F none (some i) (some j)).sub (fun k => k.elim (.inr x) Sum.inl)
  obtain ⟨y,_,vy,gy⟩ := argsBuild F dr hl vv (by
    intro i hi
    obtain ⟨z,gz,_⟩ := tu.2.2 i ((ln i).mpr (.inl hi))
    exact ⟨i,z,iv i hi,gz⟩)
  refine ⟨y,vy,?_⟩
  intro i hi z gz
  obtain ⟨j,w,gj,gw,gx⟩ := gy i hi
  obtain rfl := getUnique F (iv i hi) gj
  obtain rfl := getUnique F gz gx
  exact gw

/-- The restriction of the request has a realization at the specified
higher top. The common tuple and injection work for every new domain. -/
theorem commonSlots {P : Data M} {H : {D // Hierarchy W D}} {A β L J L₁ L₃ J₁}
    (h : assumptions W P A) (sb : inV W P.S β)
    (top : InternalTops W H P.δ β L J L₁ L₃ J₁)
    {s t k g κ b l n r} (real : realized W P H s t k L L₁ g κ b)
    (kl : Internal.Succ W k l) (fl : flat W n κ b l r) (kd : W.r κ P.δ) :
    ∃ x y p, entries W P.S L k l g x ∧ Internal.Realizes W H.val L₁ P.δ n x κ b ∧
      initialSlots W l n p ∧ Internal.Realizes W H.val J₁ P.δ l y κ r ∧
      Internal.Match W l p y x ∧
      ∀ τ, Domain W τ → W.r κ τ → W.r τ P.δ →
        ∃ d, Internal.Realizes W H.val L₃ P.δ n x τ d ∧
          Internal.Exceeds W H P.δ l n p τ d κ r := by
  have F := zf h
  obtain ⟨sec,l',n',x,kl',ln',ent,rx⟩ := real
  obtain rfl := succEq F kl kl'
  obtain rfl := succEq F fl.1 ln'
  have nl := natural h (succNat h sec.1 kl)
  obtain ⟨y,vy,pres⟩ := truncateTuple F rx.2.2.2.1 nl fl.1
  have zl : W.r (W.num 0) l := by
    rcases ((omegaOrder W.r F _ (omega h)).2 k sec.1).2.2.2.1 _ (zeroNat h) with e|e|e
    · exact (kl _).mpr (.inl e)
    · exact (kl _).mpr (.inr e)
    · exact (W.zero _ e).elim
  have ds : dataSlots W P.S k g l y := by
    refine ⟨natural h sec.1,ent.1,kl,vy,pres _ zl _ ent.2.1,?_⟩
    intro i hi
    obtain ⟨j,v,ij,jl,gv,gj⟩ := ent.2.2.2 i hi
    exact ⟨j,v,ij,gv,pres j jl _ gj⟩
  have ty := dataTuple h sec ds sb
  obtain ⟨m,p,z,w,b',r',lm,ip,gp,mt,_,gz,_,rz,_,eq,_,high,ex⟩ :=
    top _ _ ty κ rx.1 kd
  obtain rfl := succEq F fl.1 lm
  have zx : z = x := by
    refine vecExt F ip.2.1 rz.2.2.2.1.2.1 rx.2.2.2.1.2.1 ?_
    intro i hi
    rcases (fl.1 i).mp hi with il|rfl
    · obtain ⟨j,v,gj,gv,gt⟩ := mt i il
      obtain rfl := getUnique F (gp i il) gj
      obtain ⟨u,gu,_⟩ := rx.2.2.2.1.2.2 i hi
      obtain rfl := getUnique F gv (pres _ il _ gu)
      exact ⟨_,gt,gu⟩
    exact ⟨L,gz,ent.2.2.1⟩
  subst z
  have eb : b' = b := setExt F fun i => Set.ext_iff.mp (rz.2.2.2.2.trans rx.2.2.2.2.symm) i
  subst b'
  have er := (flatUnique F fl (show flat W n κ b l r' from ⟨fl.1,p,⟨ip,gp⟩,eq⟩)).2
  subst r'
  exact ⟨x,y,p,ent,rx,⟨ip,gp⟩,high,mt,ex⟩

theorem entriesUnique (F : modelsZF W.r) (k : ℕ) {S L g x z}
    (e : entries W S L (W.num k) (W.num (k+1)) g x)
    (e' : entries W S L (W.num k) (W.num (k+1)) g z)
    (vx : Internal.Vec W (W.num (k+2)) x) (vz : Internal.Vec W (W.num (k+2)) z) :
    x = z := by
  refine vecExt F (numNat F _) vx vz ?_
  intro i hi
  rcases (W.succ _ _).mp hi with hi|rfl
  · obtain ⟨⟨j,hj⟩,rfl⟩ := numIndex hi
    cases j with
    | zero => exact ⟨S,e.2.1,e'.2.1⟩
    | succ j =>
      have hj' := numMem W (Nat.lt_of_succ_lt_succ hj)
      obtain ⟨_,a,sa,_,ga,va⟩ := e.2.2.2 _ hj'
      obtain ⟨_,b,sb,_,gb,vb⟩ := e'.2.2.2 _ hj'
      obtain rfl := succEq F (W.succ j) sa
      obtain rfl := succEq F (W.succ j) sb
      obtain rfl := vals e.1 ga gb
      exact ⟨_,va,vb⟩
  exact ⟨L,e.2.2.1,e'.2.2.1⟩

/-- Delete the last slot at the higher realization. The original tuple
at height L + 2 is the input to the elastic-domain lemma for L + 3. -/
theorem choose_conditional : chooseExpected.{u} := by
  intro M _ W P H A h L L₁ tops k s t g κ b l n r real kl fl kd
  have F := zf h
  obtain ⟨β,C,J,gap,L₂,L₃,J₁,ob,db,_,sc,cb,hl,hj,bl,_,_,_,_,a,a₂,a₃,j₁,lt,top⟩ := tops
  obtain ⟨x,y,p,ent,rx,ip,high,mt,ex⟩ := commonSlots h (inVMono F ob cb sc) top real kl fl kd
  obtain ⟨_,o₂,s₂,h₂⟩ := nextOrd F rx.2.2.1.1
  obtain rfl := succEq F a₂ s₂
  obtain ⟨_,o₃,s₃,_⟩ := nextOrd F o₂
  obtain rfl := succEq F a₃ s₃
  have tx : Internal.Tuple W L₂ n x := by
    refine ⟨rx.2.2.2.1.1,rx.2.2.2.1.2.1,?_⟩
    intro i hi
    obtain ⟨v,gv,hv⟩ := rx.2.2.2.1.2.2 i hi
    exact ⟨v,gv,inVMono F o₂ h₂ hv⟩
  obtain ⟨_,u,_,du,ku,_,ud⟩ :=
    D01_09c4.bounds (zfc h) (WoodinSize.size W.r (zfc h) _ h.1).1 rx.1 kd kd
  have dl := transOrd o₂ (transOrd rx.2.2.1.1 (transOrd hl.1 db bl)
    ((a L).mpr (.inr rfl))) h₂
  obtain ⟨τ,d,ut,td,it,rd,el⟩ := makeElastic (H := H) (zfc h) h.1 o₂ dl a₃ o₃ tx ud
  obtain ⟨e,re,he⟩ := ex τ rd.1 (transOrd rd.1.1 ku ut) td
  have ed : e = d := setExt F fun i => Set.ext_iff.mp (re.2.2.2.2.trans rd.2.2.2.2.symm) i
  subst e
  exact ⟨τ,d,L₃,⟨hl.1,L₁,L₂,a,a₂,a₃⟩,⟨u,du,ku,ut⟩,td,it,el,x,ent,rd,
    p,ip,he,J,J₁,y,hj,j₁,lt,high,mt⟩

open private extendGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

/-- Once the tests have been transferred, the same answer works for every letter. -/
theorem appendResponse (F : modelsZF W.r) {P : Data M} {H : {A // Hierarchy W A}}
    {T L L₁ R Γ q i j n l κ b r τ d}
    (tree : construction W P H T L L₁ R Γ) (qr : W.r q R) (gq : graphOn W.r q i)
    (req : graphValue W.r Γ q (Internal.pack W n κ b)) (fl : flat W n κ b l r)
    (ans : response W P H l n κ r τ d) (ij : Internal.Succ W i j) :
    ∀ x, W.r x P.X → ∃ v, Homogeneity.cut W.r v i q ∧ graphOn W.r v j ∧
      graphValue W.r v i (W.pair x (Internal.pack W n τ d)) ∧ W.r v R := by
  obtain ⟨_,_,_,_,gg,law⟩ := tree
  obtain ⟨_,_,_,m,a,σ,c,e,_,_,_,_,val,rq,_,_,_,_,ext⟩ := law q i qr gq
  obtain ⟨hk,hp⟩ := W.pair_injective (vals gg req val)
  subst σ
  obtain ⟨ha,hc⟩ := W.pair_injective hp
  subst a c
  obtain ⟨rfl,rfl⟩ := flatUnique F fl rq.2.2.2.1
  intro x hx
  let w := Internal.pack W n τ d
  obtain ⟨v,ap,gv⟩ := extendGraph F gq ij (W.pair x w)
  have cv : Homogeneity.cut W.r v i q := ⟨gq,fun z hz => (ap z).mpr (.inl hz)⟩
  have gx : graphValue W.r v i (W.pair x w) :=
    ⟨_,(ap _).mpr (.inr (W.pairs i _)),W.pairs i _⟩
  exact ⟨v,cv,gv,gx,(ext j v x w ij cv gv gx).mpr ⟨hx,τ,d,rfl,ans⟩⟩

namespace Last
open ResponseTree.Test
variable {E : Env W} {a b x y s t : M}

theorem rankTest (p : valid E s t a x) (q : valid E s t b y) :
    showsAt E s t (rankAtom W a b) (inV W x y) := by
  obtain ⟨i,sign,eq⟩ := signed W (Internal.holds W E.st (rankAtom W x y))
  refine ⟨deriveAtom fun _ => .inl (.inr (.inl
    ⟨_,_,_,_,_,.inr (.inr rfl),rfl,p.1,q.1,rfl⟩)),i,?_,eq.trans rankHolds⟩
  exact deriveAtom fun _ => .inl ⟨_,.inr (.inl
    ⟨_,_,_,_,_,.inr (.inr rfl),rfl,p.2.1,q.2.1,rfl⟩),sign⟩

def successorCode (W : World M) (a b : M) :=
  let z := W.num 0
  let lhs := atom W 2 z (up W b)
  let rhs := disj W (atom W 2 z (up W a)) (atom W 1 z (up W a))
  univ W (conj W (impl W lhs rhs) (impl W rhs lhs))

theorem successorTest (F : modelsZF W.r) (p : valid E s t a x) (q : valid E s t b y) :
    showsAt E s t (successorCode W a b) (Internal.Succ W x y) := by
  refine (allTest F (P := fun z => W.r z y ↔ W.r z x ∨ z = x) (a := conj W
    (impl W (atom W 2 (W.num 0) (up W b)) (disj W (atom W 2 (W.num 0) (up W a))
      (atom W 1 (W.num 0) (up W a))))
    (impl W (disj W (atom W 2 (W.num 0) (up W a)) (atom W 1 (W.num 0) (up W a)))
      (atom W 2 (W.num 0) (up W b)))) (fun z hz => ?_) ⟨x,p.2.2⟩).congr ?_
  · have v := valid.head (E := E) s t hz
    have r := orTest F (memTest v (p.lift F z)) (eqTest v (p.lift F z))
    have l := memTest v (q.lift F z)
    exact (andTest F (impTest F l r) (impTest F r l)).congr iff_iff_implies_and_implies.symm
  · refine ⟨fun h z => ⟨fun g => (h z (down F q.2.2 g)).mp g,fun g => ?_⟩,fun h z _ => h z⟩
    exact (h z (g.elim (down F p.2.2) (fun e => e.symm ▸ p.2.2))).mpr g

def lastCode (W : World M) (a : M) :=
  univ W (neg W (rankAtom W (up W a) (W.num 0)))

theorem lastTest (F : modelsZF W.r) (p : valid E s t a x) (ox : IsOrdinal W.r x) :
    showsAt E s t (lastCode W a) (Internal.Succ W x E.η) := by
  have lt := ordLt F ox p.2.2
  have o := D01_09e1.ord E.ord
  refine (allTest F (P := fun z => ¬inV W x z)
    (fun z hz => negTest F (rankTest (p.lift F z) (valid.head s t hz))) ⟨x,p.2.2⟩).congr ?_
  constructor
  · intro h i
    refine ⟨fun hi => ?_,fun e => e.elim (o.1 _ lt _) (fun e => e.symm ▸ lt)⟩
    rcases o.2.2.2.1 i hi x lt with e|e|e
    · exact .inr e
    · exact .inl e
    exact (h i (ordinalInV F E.ord hi) (ordinalInV F (asOrd.mpr (ordMember o hi)) e)).elim
  intro h z hz vx
  have xz := ordLt F ox vx
  rcases (h z).mp (ordLt F vx.1 hz) with zx|rfl
  · exact irreflSet F _ ((D01_09e1.ord ox).1 _ zx _ xz)
  exact irreflSet F _ xz

def twiceCode (W : World M) (a : M) :=
  let z := W.num 0
  someV W (conj W (successorCode W (up W a) z)
    (someV W (conj W (successorCode W (up W z) z) (lastCode W z))))

def ceiling (W : World M) (η z : M) := ∀ u, inV W u η → ¬ inV W z u

theorem rawLast (F : modelsZF W.r) (p : valid E s t a x) :
    showsAt E s t (lastCode W a) (ceiling W E.η x) :=
  allTest F (P := fun z => ¬inV W x z)
    (fun z hz => negTest F (rankTest (p.lift F z) (valid.head s t hz))) ⟨x,p.2.2⟩

theorem ceilingIff (F : modelsZF W.r) (p : valid E s t a x) (ox : IsOrdinal W.r x) :
    ceiling W E.η x ↔ Internal.Succ W x E.η :=
  (true_iff F (rawLast F p)).symm.trans (true_iff F (lastTest F p ox))

def near (W : World M) (η x : M) :=
  ∃ i, inV W i η ∧ Internal.Succ W x i ∧
    ∃ j, inV W j η ∧ Internal.Succ W i j ∧ ceiling W η j

theorem twiceTest (F : modelsZF W.r) (p : valid E s t a x) :
    showsAt E s t (twiceCode W a) (near W E.η x) := by
  refine exTest F (P := fun i => Internal.Succ W x i ∧
    ∃ j, inV W j E.η ∧ Internal.Succ W i j ∧ ceiling W E.η j) ?_ ⟨x,p.2.2⟩
  intro i hi
  have pi := valid.head (E := E) s t hi
  refine andTest F (successorTest F (p.lift F i) pi)
    (exTest F (P := fun j => Internal.Succ W i j ∧ ceiling W E.η j) ?_ ⟨i,hi⟩)
  intro j hj
  have pj := valid.head (E := E) (push W s) (W.pair i t) hj
  exact andTest F (successorTest F (pi.lift F j) pj) (rawLast F pj)

theorem nearIff (F : modelsZF W.r) (_p : valid E s t a x) (ox : IsOrdinal W.r x) :
    near W E.η x ↔ twoBelow W E.η x := by
  obtain ⟨i,oi,xi,_⟩ := nextOrd F ox
  obtain ⟨j,oj,ij,lt⟩ := nextOrd F oi
  constructor
  · rintro ⟨i',_,xi',j',vj,ij',c⟩
    obtain rfl := succEq F xi xi'
    obtain rfl := succEq F ij ij'
    exact ⟨ox,i,j,xi,ij,(ceilingIff F (valid.head (E := E) s t vj) oj).mp c⟩
  rintro ⟨_,i',j',xi',ij',je⟩
  obtain rfl := succEq F xi xi'
  obtain rfl := succEq F ij ij'
  have je' := (je j).mpr (.inr rfl)
  have vj := ordinalInV F E.ord je'
  exact ⟨i,ordinalInV F E.ord (transOrd E.ord lt je'),xi,j,vj,ij,
    (ceilingIff F (valid.head (E := E) s t vj) oj).mpr je⟩

def assertionCode (W : World M) (l : M) :=
  conj W (rankAtom W (W.pair (W.num 1) (W.num 0)) (push W l))
    (conj W (rankAtom W (push W (W.num 0)) (push W l)) (twiceCode W (push W l)))

variable {P : Data M} {H : {B // Hierarchy W B}} {η n l κ d S : M}

theorem assertion (F : modelsZF W.r) (od : IsOrdinal W.r P.δ)
    (r : Internal.Realizes W H.val η P.δ n x κ d) (ln : W.r l n) (zn : W.r (W.num 0) n)
    (ga : Internal.Get W x l a) (gs : Internal.Get W x (W.num 0) S) :
    W.r (assertionCode W l) d ↔ W.r P.δ a ∧ inV W S a ∧ twoBelow W η a := by
  have va := validSlot F (P := P) (H := H) r ln ga
  have vs := validSlot F (P := P) (H := H) r zn gs
  have vd : valid (envOf (H := H) (P := P) r) (W.num 0) (W.num 0)
      (W.pair (W.num 1) (W.num 0)) P.δ :=
    ⟨baseTerm (.inr (.inl ⟨rfl,rfl⟩)),baseTerm (.inr (.inl ⟨rfl,rfl⟩)),r.2.2.1⟩
  have test := andTest F (rankTest vd va) (andTest F (rankTest vs va) (twiceTest F va))
  constructor
  · intro mem
    obtain ⟨v,w,h⟩ := (true_iff F test).mp (r.mem_iff.mp mem).2
    exact ⟨ordLt F od v,w,(nearIff F va v.1).mp h⟩
  rintro ⟨da,v,t⟩
  exact r.mem_iff.mpr ⟨test.1,(true_iff F test).mpr
    ⟨ordinalInV F t.1 da,v,(nearIff F va t.1).mpr t⟩⟩

theorem readResponse (F : modelsZF W.r) (od : IsOrdinal W.r P.δ)
    {K b} (ln : W.r l n) (zn : W.r (W.num 0) n) (ad : admissible W P n κ d)
    (el : Internal.Elastic W n d) (low : bareLower W n κ d l K b)
    (mem : W.r (assertionCode W l) d) :
    response W P H l n K b κ d := by
  refine ⟨ad,el,low,?_⟩
  intro ν z rz v u gv gu
  exact (assertion (H := H) (P := P) F od rz ln zn gv gu).mp mem

omit [Nonempty M] in
theorem mapAssertion {N : Type u} (V : World N) (j : M → N)
    (pair : ∀ a b, j (W.pair a b) = V.pair (j a) (j b))
    (num : ∀ k, j (W.num k) = V.num k) (l : M) :
    j (assertionCode W l) = assertionCode V (j l) := by
  simp only [assertionCode,twiceCode,lastCode,successorCode,rankAtom,conj,disj,
    someV,Test.univ,impl,neg,atom,push,up,pair,num]

end Last

/-- Record the assertion about the last slot before selecting the extender.
This choice only needs the realization of the request and its restriction. -/
theorem answerWithAssertion {P : Data M} {H : {B // Hierarchy W B}} {A L L₁ s t g κ b r}
    (h : assumptions W P A) (tops : indiscernibles W P H L L₁) (k : ℕ)
    (real : realized W P H s t (W.num k) L L₁ g κ b)
    (fl : flat W (W.num (k+2)) κ b (W.num (k+1)) r)
    (kd : W.r κ P.δ) :
    ∃ τ d η, twoBelow W η L ∧ aboveOmega W κ τ ∧ W.r τ P.δ ∧ Inacc W τ ∧
      Internal.Elastic W (W.num (k+2)) d ∧
      realized W P H s t (W.num k) L η g τ d ∧
      W.r (Last.assertionCode W (W.num (k+1))) d ∧
      TypeRecords.Exceeds W H P.δ (keep (k+1)) ⟨τ,d⟩ ⟨κ,r⟩ := by
  obtain ⟨τ,d,η,ht,ab,td,it,ed,x,ent,rx,p,ip,ex,_⟩ :=
    choose_conditional W P H A h L L₁ tops _ s t g κ b _ _ r real (W.succ k) fl kd
  obtain rfl := keepCode (zf h) ip
  refine ⟨τ,d,η,ht,ab,td,it,ed,⟨real.1,_,_,x,W.succ k,W.succ (k+1),ent,rx⟩,?_,ex⟩
  obtain ⟨_,_,_,_,_,_,_,ob,db,_,sc,cb,hl,_,bl,_⟩ := tops
  have od : IsOrdinal W.r P.δ := asOrd.mpr h.1.1.1
  exact (Last.assertion (H := H) (P := P) (zf h) od rx (numMem W (Nat.lt_succ_self _))
    (numMem W (Nat.zero_lt_succ _)) ent.2.2.1 ent.2.1).mpr
    ⟨transOrd hl.1 db bl,inVMono (zf h) hl.1 bl (inVMono (zf h) ob cb sc),ht⟩

theorem keepInitial (F : modelsZF W.r) (k : ℕ) :
    initialSlots W (W.num k) (W.num (k+1)) (injectionCode W (keep k)) := by
  refine ⟨injectionValid F _,?_⟩
  intro i hi
  obtain ⟨j,rfl⟩ := numIndex hi
  exact vectorGet F (fun i => W.num (keep k i).val) j

theorem standardLabels (F : modelsZF W.r) (k : ℕ) :
    Internal.labels W (W.num k) (vectorCode W k (nameCode W ∘ Name.slot)) := by
  refine ⟨vectorVec F _,?_⟩
  intro i hi
  obtain ⟨j,rfl⟩ := numIndex hi
  exact vectorGet F (nameCode W ∘ Name.slot) j

theorem lowerInternal (F : modelsZF W.r) {k : ℕ} {τ d κ b}
    (lo : TypeRecords.Lower W (keep k) ⟨τ,d⟩ ⟨κ,b⟩) :
    bareLower W (W.num (k+1)) τ d (W.num k) κ b :=
  ⟨_,keepInitial F k,lo.1,injectionValid F (keep k),_,standardLabels F k,lo.2⟩

theorem elasticInternal (F : modelsZF W.r) {k : ℕ} {τ d}
    (el : TypeRecords.Elastic W (⟨τ,d⟩ : Fields M k)) :
    Internal.Elastic W (W.num k) d :=
  ⟨numNat F _,_,standardLabels F k,el⟩

/-- Recover legality of every formula in the answer directly from a lower
realization inside the receiving model. -/
theorem lowerRealization {P : Data M} {H : {B // Hierarchy W B}} {A k s t l n κ b r τ d}
    (h : assumptions W P A) (req : request W P H k s t l n κ b r)
    (lo : bareLower W n τ d l κ r) :
    ∃ ν z, Internal.Realizes W H.val ν P.δ n z τ d := by
  obtain ⟨_,_,ht⟩ := requestWitness h req.2.2.1
  obtain ⟨m,j,v,p,x,a,ds,mj,ip,mt,_,_,_,real⟩ := ht.2.1
  have F := zf h
  obtain rfl := succEq F req.1 ds.2.2.1
  obtain rfl := succEq F req.2.1 mj
  obtain ⟨e,se,rv⟩ := subtuple W (zfc h) _ _ _ _ _ _ _ _ _ _ real ip.1 ds.2.2.2.1 mt
  have eq := (flatUnique F req.2.2.2.1 (show flat W n κ b l e from ⟨mj,p,ip,se⟩)).2
  subst e
  obtain ⟨_,_,low⟩ := lo
  obtain ⟨_,_,_,rz,_⟩ := D01_09c2.lowerInternal W (zfc h) _ H.property _ _
    real.2.2.1.1 _ _ _ _ _ _ _ _ rv low
  exact ⟨_,_,rz⟩

theorem receive {P : Data M} {H : {B // Hierarchy W B}} {A T L L₁ R Γ q i j κ b r τ d}
    (h : assumptions W P A) (tree : construction W P H T L L₁ R Γ)
    (qr : W.r q R) (gq : graphOn W.r q i) (k : ℕ)
    (val : graphValue W.r Γ q (Internal.pack W (W.num (k+2)) κ b))
    (fl : flat W (W.num (k+2)) κ b (W.num (k+1)) r)
    (low : TypeRecords.Lower W (keep (k+1)) ⟨τ,d⟩ ⟨κ,r⟩) (bd : W.r P.θ τ)
    (el : TypeRecords.Elastic W (⟨τ,d⟩ : Fields M (k+2)))
    (mem : W.r (Last.assertionCode W (W.num (k+1))) d) (ij : Internal.Succ W i j) :
    response W P H (W.num (k+1)) (W.num (k+2)) κ r τ d ∧
    ∀ x, W.r x P.X → ∃ v, Homogeneity.cut W.r v i q ∧ graphOn W.r v j ∧
      graphValue W.r v i (W.pair x (Internal.pack W (W.num (k+2)) τ d)) ∧ W.r v R := by
  have F := zf h
  have tr := tree
  obtain ⟨_,_,_,_,gg,law⟩ := tree
  obtain ⟨_,_,_,m,a,σ,c,e,_,_,_,_,val',rq,_⟩ := law q i qr gq
  obtain ⟨hk,hp⟩ := W.pair_injective (vals gg val val')
  obtain ⟨ha,hc⟩ := W.pair_injective hp
  subst σ a c
  obtain ⟨hm,he⟩ := flatUnique F fl rq.2.2.2.1
  subst m e
  have lo := lowerInternal F low
  have ad := requestAdmissible F rq
  have td := h.1.1.1.1 _ ad.2.2.2 _ low.1
  obtain ⟨ν,z,rz⟩ := lowerRealization h rq lo
  obtain ⟨u,rfl⟩ := vecRead F rz.2.2.2.1.2.1
  have ia := ((elasticTest W (zfc h) H.val H.property ν P.δ rz.2.2.1.1
    (⟨τ,d⟩ : Fields M (k+2)) u rz).mp el).2.1
  have ans := Last.readResponse (P := P) (H := H) F (asOrd.mpr h.1.1.1)
    (numMem W (Nat.lt_succ_self _)) (numMem W (Nat.zero_lt_succ _))
    ⟨rz.record,ia,bd,td⟩ (elasticInternal F el) lo mem
  exact ⟨ans,appendResponse F tr qr gq val fl ans ij⟩

namespace Transfer
variable {N : Type u} [Nonempty N] {V : World N} {j : N → M}

theorem codes (F : modelsZF W.r) (v : FixedDelta.View (base W) (base V) j) :
    (∀ x y, j (V.pair x y) = W.pair (j x) (j y)) ∧
    (∀ k, j (V.num k) = W.num k) := by
  have mem (x z) : W.r z (j x) ↔ ∃ y, V.r y x ∧ j y = z := v.members x z
  have two {a b c} (h : twoSet V.r a b c) : twoSet W.r (j a) (j b) (j c) := by
    intro z
    unfold twoSet at h
    simp only [mem,h,or_and_right,exists_or,exists_eq_left,eq_comm (a := z)]
  constructor
  · intro x y
    obtain ⟨p,hp,q,hq,h⟩ := V.pairs x y
    exact (pairExists W.r F _ _).unique ⟨_,two hp,_,two hq,two h⟩ (W.pairs _ _)
  intro k
  induction k with
  | zero =>
    exact setExt F fun z => iff_of_false
      (fun hz => by obtain ⟨y,hy,_⟩ := (mem _ _).mp hz; exact V.zero y hy) (W.zero z)
  | succ k ih =>
    apply setExt F
    intro z
    rw [mem,W.succ,← ih,mem]
    simp only [V.succ,or_and_right,exists_or,exists_eq_left,eq_comm (a := z)]

theorem lastIff (F : modelsZF W.r) (v : FixedDelta.View (base W) (base V) j)
    (k : ℕ) (d : N) :
    V.r (Last.assertionCode V (V.num k)) d ↔ W.r (Last.assertionCode W (W.num k)) (j d) := by
  obtain ⟨hp,hn⟩ := codes F v
  rw [← hn k,← Last.mapAssertion W j hp hn]
  change _ ↔ (base W).r _ _
  rw [v.members]
  exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,e⟩ => v.inj e ▸ h⟩

theorem elasticIff (G : modelsZF V.r) (Z : SetTheory.models W.r Core.ZFC)
    (v : FixedDelta.View (base W) (base V) j) (k : ℕ) (d : N) :
    Internal.Elastic V (V.num k) d ↔ Internal.Elastic W (W.num k) (j d) := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  have ae := (absolute V W Z ⟨j,v.inj⟩ v.members (keep k) ⟨d,d⟩ ⟨d,d⟩).1
  constructor
  · exact fun h => elasticInternal F (ae.mp (elasticCode G h d))
  · intro h
    exact elasticInternal G (ae.mpr (elasticCode F h (j d)))

end Transfer

/-- Both the letter and the old response have rank below the current
critical point. Extract the response rule at the cut of length j+1. -/
theorem priorSmall {P : Data M} {H : {B // Hierarchy W B}} {A T L L₁ R Γ q i n κ b}
    (h : assumptions W P A) (tree : construction W P H T L L₁ R Γ)
    (qr : W.r q R) (gq : graphOn W.r q i)
    (val : graphValue W.r Γ q (Internal.pack W n κ b)) :
    ∀ j, W.r j i → ∃ x w, graphValue W.r q j (W.pair x w) ∧ inV W x κ ∧ inV W w κ := by
  have F := zf h
  obtain ⟨V,v,tre,_,gg,law⟩ := tree
  obtain ⟨i',hi,gi,entries⟩ := tre.1 q qr
  obtain rfl := graphDomain F gq gi
  obtain ⟨_,Y,_,_,vy,prod,_⟩ := historySpaces h
  have sq : Omega.finiteSeq W.r Y i q := by
    refine ⟨gq,?_⟩
    intro j c gv
    obtain ⟨x,w,hx,hw,hp⟩ := entries j c gv
    exact (prod c).mpr ⟨x,hx,w,(vy w).mpr ((v w).mp hw),hp⟩
  obtain ⟨_,_,_,_,m,σ,c,_,_,_,_,_,gv,rq,_,_,tr,_⟩ := law q i qr gq
  obtain ⟨hk,hp⟩ := W.pair_injective (vals gg val gv)
  subst σ
  have ad := requestAdmissible F rq
  intro j ji
  have ho := D01_09e1.omega h
  have fac := omegaOrder W.r F _ ho
  obtain ⟨u,cu⟩ := getCut h hi sq ji
  obtain ⟨l,hl,jl⟩ := ho.1.2 j (fac.1 i hi j ji)
  have le : W.r l i ∨ l = i := by
    rcases (fac.2 i hi).2.2.2.1 l hl with e|e|e
    · exact .inl e
    · exact .inr e
    rcases (jl i).mp e with ij|e
    · exact (irreflSet F i ((fac.2 i hi).1 _ ji _ ij)).elim
    exact (irreflSet F j (e ▸ ji)).elim
  obtain ⟨z,cz,zr⟩ : ∃ z, Homogeneity.cut W.r q l z ∧ W.r z R := by
    rcases le with li|rfl
    · obtain ⟨z,cz⟩ := getCut h hi sq li
      exact ⟨z,cz,tre.2 q qr i gq l li z cz⟩
    exact ⟨q,⟨gq,fun _ h => h⟩,qr⟩
  have uz : Homogeneity.cut W.r z j u := by
    refine ⟨cu.1,graphSub F cu.1 ?_⟩
    intro a aj y gy
    obtain ⟨w,gw⟩ := (cz.1.1.1 a).mp ((jl a).mpr (.inl aj))
    rwa [vals gq (gvSub cu.2 gy) (gvSub cz.2 gw)]
  obtain ⟨y,gy⟩ := (cz.1.1.1 j).mp ((jl j).mpr (.inr rfl))
  obtain ⟨x,w,hx,_,xy⟩ := entries _ _ (gvSub cz.2 gy)
  obtain rfl := (pairExists W.r F x w).unique xy (W.pairs _ _)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,gu,_,_,_,_,_,ext⟩ :=
    law u j (tre.2 q qr i gq j ji u cu) cu.1
  obtain ⟨_,τ,d,rfl,ans⟩ := (ext l z x w jl uz cz.1 gy).mp zr
  have g := gvSub cz.2 gy
  obtain ⟨_,o,do',to',ok⟩ := (tr (fun e => W.zero j (e ▸ ji))).1 _ _ _ _ _ _ _ _ _ ji cu gu g
  have bd : bounds W P := h.2.2.2.2.2.2.2.2.2
  obtain ⟨a,at',xa,_⟩ := bd.2.2.2.2.2.2
  have ordκ := ad.1.2.1.1
  exact ⟨x,_,g,inVMono F ordκ (transOrd ordκ at' ad.2.2.1) (down F xa hx),
    inVMono F ordκ ok ((ranks W (zfc h) _ _ _ ans.1.1).2 o do' to')⟩

theorem finiteBound (F : modelsZF W.r) {κ : M} (dom : Domain W κ) (D : M → M → Prop)
    (n : ℕ) (small : ∀ i, W.r i (W.num n) → ∃ y, D i y ∧ inV W y κ) :
    ∃ a, W.r a κ ∧ ∀ i, W.r i (W.num n) → ∃ y, D i y ∧ inV W y a := by
  have o := D01_09e1.ord dom.1
  induction n with
  | zero =>
    obtain ⟨a,_,ha⟩ := dom.2.1
    exact ⟨a,ha,fun i hi => (W.zero i hi).elim⟩
  | succ n ih =>
    obtain ⟨a,ha,old⟩ := ih (fun i hi => small i ((W.succ n i).mpr (.inl hi)))
    obtain ⟨y,dy,_,u,f,hu,gf,tr,st,b,gb,hb⟩ :=
      small _ ((W.succ n _).mpr (.inr rfl))
    obtain ⟨m,hm,mx⟩ := TypeArchive.maxOf o ha hb
    obtain ⟨c,mc,hc⟩ := dom.2.2 m hm
    have oc : IsOrdinal W.r c := asOrd.mpr (ordMember o hc)
    have below {x} (h : W.r x m ∨ x = m) : W.r x c :=
      h.elim (fun e => transOrd oc e mc) (fun e => e.symm ▸ mc)
    refine ⟨c,hc,fun i hi => ?_⟩
    rcases (W.succ n i).mp hi with e|rfl
    · obtain ⟨z,dz,vz⟩ := old i e
      exact ⟨z,dz,inVMono F oc (below (TypeArchive.maxBounds mx).1) vz⟩
    exact ⟨y,dy,oc,u,f,hu,gf,tr,st,b,gb,below (TypeArchive.maxBounds mx).2⟩

theorem prefixSmall {P : Data M} {H : {B // Hierarchy W B}} {A T L L₁ R Γ q n κ b}
    (h : assumptions W P A) (tree : construction W P H T L L₁ R Γ)
    (qr : W.r q R) (i : ℕ) (gq : graphOn W.r q (W.num i))
    (val : graphValue W.r Γ q (Internal.pack W n κ b)) :
    inV W q κ ∧ ∀ j x w, graphValue W.r q j (W.pair x w) → inV W w κ := by
  have F := zf h
  have sm := priorSmall h tree qr gq val
  obtain ⟨_,_,_,_,gg,law⟩ := tree
  obtain ⟨_,_,_,_,_,σ,_,_,_,_,_,_,gv,rq,_⟩ := law q _ qr gq
  have eq := (W.pair_injective (vals gg val gv)).1
  subst σ
  have dom := (requestAdmissible F rq).1.2.1
  obtain ⟨K,c⟩ := closedLevel F dom
  constructor
  · obtain ⟨a,ha,bd⟩ := finiteBound F dom (fun j z => ∃ y, graphValue W.r q j y ∧
        z = W.pair j y) i (by
      intro j hj
      obtain ⟨x,w,g,hx,hw⟩ := sm j hj
      obtain ⟨u,rfl⟩ := numIndex hj
      exact ⟨_,⟨_,g,rfl⟩,(c.level _).mpr (c.pair (c.nat (numNat F _))
        (c.pair ((c.level _).mp hx) ((c.level _).mp hw)))⟩)
    refine buildV F dom.1 ha ?_
    intro z hz
    obtain ⟨j,hj,y,p⟩ := gq.2 z hz
    obtain ⟨_,⟨y',g,rfl⟩,v⟩ := bd j hj
    obtain rfl := vals gq g (show graphValue W.r q j y from ⟨z,hz,p⟩)
    rwa [(pairExists W.r F _ _).unique p (W.pairs _ _)]
  intro j x w g
  obtain ⟨_,_,gv,_,hw⟩ := sm j ((gq.1.1 j).mpr ⟨_,g⟩)
  exact (W.pair_injective (vals gq gv g)).2 ▸ hw

namespace Fix
open FixedDelta
variable {N Q : Type u} [Nonempty N] [Nonempty Q] {U : World N} {V : World Q}
  {p : N → M} {y : Q → M} {f : N → Q}

def index (W : World M) (a l g : M) :=
  (∀ x, W.r x a → ∃ i, W.r i l ∧ graphValue W.r g x i) ∧
  ∀ x z i, graphValue W.r g x i → graphValue W.r g z i → x = z

theorem uIndex : Uniform.U.{u} (fun W (s : Fin 3 → _) => index W (s 0) (s 1) (s 2)) := by
  unfold index
  repeat' first | refine Uniform.mem _ _ | refine Uniform.gv _ _ _ | refine Uniform.eq _ _ | apply Uniform.U.all | apply Uniform.U.imp | apply Uniform.U.and | apply Uniform.U.ex

theorem move {n : ℕ} {P : Uniform.Family.{u} (Fin n)}
    (Z : SetTheory.models U.r Core.ZFC) (T : SetTheory.models V.r Core.ZFC)
    (el : SetTheory.elementary U.r V.r f) (h : Uniform.U P) (s : Fin n → N) :
    P U s ↔ P V (f ∘ s) := by
  obtain ⟨φ,r⟩ := h
  exact (r U Z s).symm.trans ((el φ s).trans (r V T _))

theorem memIff (v : View (base W) (base U) p) (a b : N) :
    W.r (p a) (p b) ↔ U.r a b :=
  (v.members b _).trans ⟨fun ⟨_,h,e⟩ => v.inj e ▸ h,fun h => ⟨_,h,rfl⟩⟩

theorem smallOnto (Z : SetTheory.models U.r Core.ZFC) (T : SetTheory.models V.r Core.ZFC)
    (el : SetTheory.elementary U.r V.r f) (vp : View (base W) (base U) p)
    (vy : View (base W) (base V) y) {κ : N}
    (ok : isOrdSet U.r κ) (fix : ∀ i, U.r i κ → y (f i) = p i)
    {a l : N} (lt : U.r l κ) (sz : sameSize U.r a l) :
    ∀ b, V.r b (f a) → ∃ c, U.r c a ∧ f c = b := by
  obtain ⟨g,hg,rg,inj⟩ := sz
  have ix : index U a l g := by
    refine ⟨fun x hx => ?_,inj⟩
    obtain ⟨i,gi⟩ := (hg.1.1 x).mp hx
    exact ⟨i,(rg i).mpr ⟨x,gi⟩,gi⟩
  have iy : index V (f a) (f l) (f g) := (move Z T el uIndex ![a,l,g]).mp ix
  intro b hb
  obtain ⟨i,hi,gi⟩ := iy.1 b hb
  have ip := (memIff vy _ _).mpr hi
  rw [fix l lt] at ip
  obtain ⟨j,hj,eq⟩ := (vp.members l _).mp ip
  have jl : U.r j l := hj
  have jk : U.r j κ := by
    -- l is an ordinal below the critical ordinal
    exact (ok.1 _ lt _ jl)
  have e : f j = i := vy.inj ((fix j jk).trans eq)
  subst i
  obtain ⟨c,gc⟩ := (rg j).mp jl
  exact ⟨c,(hg.1.1 c).mpr ⟨_,gc⟩,iy.2 _ _ _ ((move Z T el
    (Uniform.gv (0 : Fin 3) 1 2) ![g,c,j]).mp gc) gi⟩

theorem belowCritical (F : modelsZF W.r)
    (Z : SetTheory.models U.r Core.ZFC) (T : SetTheory.models V.r Core.ZFC)
    (el : SetTheory.elementary U.r V.r f) (vp : View (base W) (base U) p)
    (vy : View (base W) (base V) y)
    (df : Def₂ W.r (fun x z => ∃ a, p a = x ∧ y (f a) = z))
    {κ : N} (ia : Inacc U κ) (fix : ∀ i, U.r i κ → y (f i) = p i) :
    ∀ a, inV U a κ → y (f a) = p a := by
  have G : modelsZF U.r := fun _ h => Z _ (.inr h)
  have ok := (TypeArchive.cardinalOfInacc ia).1.1
  obtain ⟨r,q,hier⟩ := cumulativeHierarchy.{u}
  have H := hier U.r G Fin.elim0
  obtain ⟨K,hK⟩ := (H.2.2.1 κ ok).exists
  have facts := D01_09c1.stageFacts Z ia H (drel (W := U) r) hK
  let D := fun z => W.r z (p K) → ∃ a, p a = z ∧ y (f a) = z
  have ind : ∀ z, D z := by
    apply setInduction F (P := D) (Reflection.D.imp (dparam () (p K)) (df () ()))
    intro z ih hz
    obtain ⟨a,ha,rfl⟩ := (vp.members K _).mp hz
    obtain ⟨l,sz,lt⟩ := facts.small a ha
    have onto := smallOnto Z T el vp vy ok fix lt sz.2.1
    have prev (c) (hc : U.r c a) : y (f c) = p c := by
      have ck := (inVIff G H hK c).mp (down G ((inVIff G H hK a).mpr ha) hc)
      obtain ⟨x,hx,e⟩ := ih _ ((memIff vp _ _).mpr hc) ((memIff vp _ _).mpr ck)
      rw [vp.inj hx] at e
      exact e
    refine ⟨a,rfl,setExt F fun w => ?_⟩
    refine (vy.members _ _).trans (Iff.trans ?_ (vp.members _ _).symm)
    constructor
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨c,hc,rfl⟩ := onto b hb
      exact ⟨c,hc,(prev c hc).symm⟩
    rintro ⟨c,hc,rfl⟩
    exact ⟨f c,(move Z T el (Uniform.mem (0 : Fin 2) 1) ![c,a]).mp hc,prev c hc⟩
  intro a ha
  obtain ⟨b,e,hb⟩ := ind _ ((memIff vp a K).mpr ((inVIff G H hK a).mp ha))
  rw [vp.inj e] at hb
  exact hb

open ExtenderTruth
theorem seedFix {S P Y : Iteration.Stage.{u}} (e : Iteration.Active S P Y)
    {s : S.X → M} {p : P.X → M} {y : Y.X → M}
    (real : RealStep (V := base W) e s p y) :
    ∀ i, P.r i e.B.cut → y (e.map i) = p i := by
  obtain ⟨I,hI⟩ := SeedOrdinal.identityFn e.fragment
  let j := fun x => name e.F e.rank (e.const x,⟨e.B.κ,e.B.lt⟩)
  have hj (x) (b : e.B.Lg) : j x = name e.F e.rank (e.const x,b) := by
    unfold j
    rw [same e.fragment,eqIff e.fragment]
    exact (bigTrue e.F).mono fun w _ => (e.constant x _).trans (e.constant x _).symm
  intro i hi
  rw [← e.parent] at hi
  obtain ⟨a,eq⟩ := e.B.identify.surjective ⟨i,hi⟩
  have ea : ground a = i := congrArg Subtype.val eq
  subst i
  change y (e.repr (j (ground a))) = _
  rw [SeedOrdinal.fixedSeed e.fragment e.F e.rank I hI e.const j e.constant hj a,
    real.seeds I hI,real.coord]
  rfl

end Fix

namespace Marks
open FixedDelta Iteration
variable {S T : Iteration.Stage.{u}} {p : S.X → M} {q : T.X → M}

theorem mem (v : View (base W) S p) (a b : S.X) :
    W.r (p a) (p b) ↔ S.r a b :=
  (v.members b _).trans ⟨fun ⟨_,h,e⟩ => v.inj e ▸ h,fun h => ⟨_,h,rfl⟩⟩

noncomputable def segment (v : View (base W) S p) (a : S.X) :
    Below S.r a ≃ Below W.r (p a) :=
  Equiv.ofBijective (fun x => ⟨p x.val,(mem v _ _).mpr x.property⟩)
    ⟨fun _ _ h => Subtype.ext (v.inj (congrArg Subtype.val h)),by
      intro x
      obtain ⟨b,hb,e⟩ := (v.members a x.val).mp x.property
      exact ⟨⟨b,hb⟩,Subtype.ext e⟩⟩

theorem compare (v : View (base W) S p) (w : View (base W) T q) {a : S.X} {b : T.X}
    (h : W.r (p a) (q b)) : Smaller (S := S) (T := T) a b := by
  obtain ⟨c,hc,e⟩ := (w.members b _).mp h
  have eq : p a = q c := e.symm
  let d := Equiv.cast (congrArg (Below W.r) eq)
  let f := ((segment v a).trans d).trans (segment w c).symm
  have val (x : Below S.r a) : q (f x).val = p x.val := by
    change ((segment w c) (f x)).val = _
    simp only [f,Equiv.trans_apply,Equiv.apply_symm_apply]
    have keep (z z' : M) (h : z = z') (u : Below W.r z) :
        (Equiv.cast (congrArg (Below W.r) h) u).val = u.val := by subst z'; rfl
    exact keep _ _ eq _
  exact ⟨c,hc,f,fun x y => by rw [← mem v,← mem w,val,val]⟩

variable {P : Data M} {n : ℕ}

/-- Represent the old maximum by pulling its root coordinate back along
the view of the supplier. At the first round the bound is empty. -/
theorem previousBound (D : ThroughOdd W P n) {A} (h : assumptions W P A) :
    ∃ β, previous D β ∧ (D.t.M (2*n+1)).r β (D.j (2*n+1) P.δ) := by
  have bound : ∃ b, W.r b P.δ ∧ (n = 0 → b = W.num 0) ∧
      (∀ c, D.t.At (2*n) c → b = D.p (2*n) c.B.support) ∧
      ∀ j c, D.t.At j c → D.p j c.B.support = b ∨ W.r (D.p j c.B.support) b := by
    by_cases hn : n = 0
    · have empty (j) (c) (hc : D.t.At j c) : False := by
        have lt : j < 2*n+1 := hc.choose
        have pos := (D.history.2 j lt).mp ⟨c,hc⟩
        omega
      have z := (TypeArchive.inaccDomain (zf h) (WoodinSize.size W.r (zfc h) _ h.1).1
        (numNat (zf h) 0)).2
      exact ⟨_,z,fun _ => rfl,fun c hc => (empty _ c hc).elim,
        fun j c hc => (empty j c hc).elim⟩
    obtain ⟨b,hb⟩ := D.active (2*n) (by omega) (by omega)
    have eq (c) (hc : D.t.At (2*n) c) : b = c :=
      Option.some.inj (hb.choose_spec.symm.trans hc.choose_spec)
    refine ⟨_,(D.steps _ b hb).2.2.1,fun e => (hn e).elim,fun c hc => by rw [eq c hc],?_⟩
    intro j c hc
    have lt : j < 2*n+1 := hc.choose
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l|e
    · exact Or.inr (D.history.1.increasing _ _ l c b hc hb)
    subst j
    exact Or.inl (by rw [eq c hc])
  obtain ⟨b,bd,b₀,b₁,old⟩ := bound
  obtain ⟨β,hβ,e⟩ := ((D.view _ le_rfl).members (D.j _ P.δ) b).mp (by
    change W.r b (D.p _ (D.j _ P.δ))
    rwa [D.delta _ le_rfl])
  subst b
  exact ⟨β,⟨bd,b₀,b₁,old⟩,hβ⟩

theorem increases (D : ThroughOdd W P n) {A} (h : assumptions W P A)
    {β ρ} (old : previous D β) (br : (D.t.M (2*n+1)).r β ρ)
    (rd : W.r (D.p (2*n+1) ρ) P.δ) :
    ∀ j c, D.t.At j c → W.r (D.p j c.B.support) (D.p (2*n+1) ρ) := by
  have m := (mem (D.view _ le_rfl) _ _).mpr br
  intro j c hc
  rcases old.2.2.2 j c hc with e|e
  · rwa [e]
  exact (ordMember h.1.1.1 rd).1 _ m _ e

theorem jumpBound (D : ThroughOdd W P n) (U : World (D.t.M (2*n)).X)
    (hr : U.r = (D.t.M (2*n)).r) {κ K} (eq : D.p (2*n+1) K = D.p (2*n) κ)
    (gap : ∀ c, D.t.At (2*n) c → aboveOmega U κ c.B.support) :
    ∀ c, D.t.At (2*n) c → W.r (D.p (2*n+1) K) (D.p (2*n) c.B.support) := by
  intro c hc
  obtain ⟨l,_,kl,ls⟩ := gap c hc
  rw [hr] at kl ls
  rw [eq,mem (D.view _ (Nat.le_succ _))]
  exact SeedOrdinal.transitive (D.nice.1 _ _ hc).1.1 _ ls _ kl

end Marks

namespace Movement
open D01_09c2.Uniform
variable {α : Type}

local macro "slotLogic" : tactic =>
  `(tactic| first
    | refine Uniform.mem _ _
    | refine Uniform.eq _ _
    | refine Uniform.level _ _
    | refine Uniform.inj _ _ _
    | refine Uniform.natural _
    | refine Uniform.vec _ _
    | refine Uniform.get _ _ _
    | refine Uniform.teq ?_ ?_
    | refine Uniform.tmem ?_ ?_
    | refine Uniform.var _
    | refine Uniform.numeral _
    | apply Uniform.tpair
    | apply U.all
    | apply U.ex
    | apply U.and
    | apply U.or
    | apply U.iff
    | apply U.neg
    | apply U.imp)

theorem slotTerm (n k p t i j : α) : U.{u} (fun W s =>
    Internal.term W false (Internal.free W (s n) (s k) (some (s p)) none)
      (s t) (s i) (s j)) := by
  unfold Internal.term Internal.derive Internal.free
  simp only [Option.elim, Bool.false_eq_true, ite_false]
  repeat' slotLogic

theorem slotAtom (n k p t i j : α) : U.{u} (fun W s =>
    Internal.atom W (Internal.term W false (Internal.free W (s n) (s k) (some (s p)) none)
      (s t)) (s i) (s j)) := by
  unfold Internal.atom Internal.args
  repeat' first | refine slotTerm _ _ _ _ _ _ | slotLogic

theorem slotRename (n k p c d : α) : U.{u} (fun W s =>
    Internal.rename W (s n) (s k) (some (s p)) none (s c) (s d)) := by
  unfold Internal.rename Internal.derive
  dsimp only
  repeat' first | refine slotAtom _ _ _ _ _ _ | slotLogic

theorem uFlat (n k b l r : α) : U.{u} (fun W s => flat W (s n) (s k) (s b) (s l) (s r)) := by
  unfold flat initialSlots Internal.Succ Internal.slots
  simp only [Set.ext_iff,Set.mem_ofPred_eq]
  repeat' first | refine slotRename _ _ _ _ _ | slotLogic

variable {N : Type u} [Nonempty N] {V : World N} {j : M → N}

theorem requestImage (Z : SetTheory.models W.r Core.ZFC) (T : SetTheory.models V.r Core.ZFC)
    (el : SetTheory.elementary W.r V.r j) {Γ q κ b r} {k : ℕ}
    (val : graphValue W.r Γ q (Internal.pack W (W.num (k+2)) κ b))
    (fl : flat W (W.num (k+2)) κ b (W.num (k+1)) r) :
    graphValue V.r (j Γ) (j q) (Internal.pack V (V.num (k+2)) (j κ) (j b)) ∧
    flat V (V.num (k+2)) (j κ) (j b) (V.num (k+1)) (j r) := by
  have num (n : ℕ) : j (W.num n) = V.num n :=
    (Fix.move Z T el (Uniform.numeral n (id : Fin 1 → Fin 1) 0) ![W.num n]).mp rfl
  have pair (x y) : j (W.pair x y) = V.pair (j x) (j y) :=
    (Fix.move Z T el (Uniform.pair (0 : Fin 3) 1 2) ![x,y,W.pair x y]).mp rfl
  have g : graphValue V.r (j Γ) (j q) (j (Internal.pack W (W.num (k+2)) κ b)) :=
    (Fix.move Z T el (Uniform.gv (0 : Fin 3) 1 2) ![Γ,q,_]).mp val
  have f : flat V (j (W.num (k+2))) (j κ) (j b) (j (W.num (k+1))) (j r) :=
    (Fix.move Z T el (uFlat (0 : Fin 5) 1 2 3 4) ![_,κ,b,_,r]).mp fl
  simp only [Internal.pack,pair,num] at g f ⊢
  exact ⟨g,f⟩
end Movement

namespace Classes
open FixedDelta

theorem restrictions (F : modelsZF W.r) {S : Iteration.Stage.{u}} {p f : S.X → M}
    (vp : View (base W) S p)
    (df : Def₂ W.r (fun x z => ∃ a, p a = x ∧ f a = z)) :
    Restrictions (base W) S p f := by
  obtain ⟨_,φ,s,r⟩ := D.binary (R := fun x z => ∃ a, p a = x ∧ f a = z) (df true false)
  intro a
  obtain ⟨g,hg,eq⟩ := (exactGraph W.r F φ s (p a) (by
    intro i hi
    obtain ⟨x,_,rfl⟩ := (vp.members a _).mp hi
    refine ⟨f x,(r _ _).mpr ⟨x,rfl,rfl⟩,fun z hz => ?_⟩
    obtain ⟨t,e,rfl⟩ := (r _ _).mp hz
    rw [vp.inj e])).exists
  refine ⟨g,hg,fun x hx => (eq _ _).mpr ⟨(vp.members _ _).mpr ⟨x,hx,rfl⟩,?_⟩⟩
  exact (r _ _).mpr ⟨x,rfl,rfl⟩

theorem composite (F : modelsZF W.r) {S : Iteration.Stage.{u}} {p f : S.X → M}
    (vp : View (base W) S p) {j : M → S.X}
    (dj : Def₂ W.r (fun x z => p (j x) = z))
    (df : Def₂ W.r (fun x z => ∃ a, p a = x ∧ f a = z)) :
    Def₂ W.r (fun x z => f (j x) = z) ∧ Restrictions (base W) (base W) id (f ∘ j) := by
  have d : Def₂ W.r (fun x z => f (j x) = z) := by
    intro α i k
    have eq (x z : M) : f (j x) = z ↔ ∃ b, p (j x) = b ∧ ∃ a, p a = b ∧ f a = z := by
      refine ⟨fun e => ⟨_,rfl,_,rfl,e⟩,?_⟩
      rintro ⟨_,rfl,a,h,e⟩
      rwa [← vp.inj h]
    simp only [eq]
    exact D.ex (D.and (dj (some i) none) (df none (some k)))
  refine ⟨d,restrictions F ⟨Function.injective_id,fun x z => ?_⟩ ?_⟩
  · change W.r z x ↔ ∃ y, W.r y x ∧ y = z
    simp
  intro α i k
  simp only [id_eq,exists_eq_left,Function.comp_apply]
  exact d i k

end Classes

namespace Presentation
open FixedDelta Iteration ExtenderTruth DomainCopy
variable {S P Y : Iteration.Stage.{u}} {s : S.X → M} {p : P.X → M} {y : Y.X → M}

theorem diagram (v : View (base W) P p) :
    Diagram P.r W.r (fun a b => p a = b) := by
  constructor
  · rintro a _ x _ rfl rfl
    exact v.inj.eq_iff.symm
  · rintro a _ x _ rfl rfl
    exact (Marks.mem v a x).symm
  · exact fun _ a _ => ⟨p a,rfl⟩
  · rintro x _ rfl b h
    obtain ⟨a,_,e⟩ := (v.members _ _).mp h
    exact ⟨a,e⟩

theorem evaluation (e : Active S P Y) (real : RealStep (V := base W) e s p y)
    (f : Fn e.B) (b : e.B.Lg) (z : M) :
    graphValue W.r (y (e.map f.val)) (s b.val) z ↔
      y (e.repr (name e.F e.rank (f,b))) = z := by
  let j := fun x => name e.F e.rank (e.const x,⟨e.B.κ,e.B.lt⟩)
  have hj (x) (a : e.B.Lg) : j x = name e.F e.rank (e.const x,a) := by
    unfold j
    rw [same e.fragment,eqIff e.fragment]
    exact (bigTrue e.F).mono fun w _ => (e.constant x _).trans (e.constant x _).symm
  obtain ⟨I,hI⟩ := SeedOrdinal.seeds e.fragment e.F e.rank e.const j e.constant hj
  let seed := name e.F e.rank (I,b)
  let : Nonempty (Ult e.F e.rank) := ⟨seed⟩
  have ev (w) : graphValue Y.r (e.map f.val) (e.repr seed) (e.repr w) ↔
      w = name e.F e.rank (f,b) := by
    have q := e.iso (Core.eval (0 : Fin 3) 1 2) ![j f.val,seed,w]
    simp only [Core.truth,evalReal] at q
    exact q.symm.trans (hI.evaluation f b w)
  have D := diagram real.target
  have hs : y (e.repr seed) = s b.val := real.seeds I hI.identity b
  constructor
  · intro hz
    obtain ⟨a,c,ha,hc,h⟩ := D.rev.val (f := y (e.map f.val)) (g := e.map f.val) rfl hz
    change y a = s b.val at ha
    rw [real.target.inj (ha.trans hs.symm)] at h
    obtain ⟨w,rfl⟩ := e.repr.surjective c
    rw [(ev w).mp h] at hc
    exact hc
  · rintro rfl
    obtain ⟨a,c,ha,hc,h⟩ := D.val (f := e.map f.val) (g := y (e.map f.val)) rfl
      ((ev _).mpr rfl)
    change y (e.repr seed) = a at ha
    subst a
    rw [hs] at h
    exact hc.symm ▸ h

theorem names (e : Active S P Y) (real : RealStep (V := base W) e s p y)
    (df : Def₂ W.r (fun x z => ∃ a, p a = x ∧ y (e.map a) = z)) :
    Def₂ W.r (fun x z => ∃ f : Fn e.B, ∃ b : e.B.Lg,
      kuratowski W.r (p f.val) (s b.val) x ∧ y (e.repr (name e.F e.rank (f,b))) = z) := by
  intro α i k
  have dg {β : Type} (a : β) : D W.r (fun t => graphOn W.r (t a) (p e.B.cut)) :=
    ⟨Bool,inferInstance,Core.functionGraph true false,fun j => if j then .inl a else .inr (p e.B.cut),
      fun _ => (graphFormulas W.r _ true false false).2.2.1⟩
  have d : D W.r (fun t : α → M => ∃ a b c, kuratowski W.r a b (t i) ∧
      graphOn W.r a (p e.B.cut) ∧ W.r b (s e.B.support) ∧
      (∃ u, p u = a ∧ y (e.map u) = c) ∧ graphValue W.r c b (t k)) := by
    apply D.ex
    apply D.ex
    apply D.ex
    exact (dKur (W := W) (some (some none)) (some none) (some (some (some i)))).and
      ((dg _).and ((dparam _ _).and ((df _ _).and (graphD _ _ _ _))))
  apply d.cong
  intro t
  have G := diagram real.parent
  constructor
  · rintro ⟨_,b,_,h,g,hb,⟨a,rfl,rfl⟩,v⟩
    obtain ⟨l,hl,rfl⟩ := (real.supplier.members _ _).mp hb
    have ga : graphOn e.B.s a e.B.cut := by
      rw [e.parent]
      exact G.rev.graph rfl rfl g
    refine ⟨⟨a,ga⟩,⟨l,by rw [e.supply]; exact hl⟩,h,?_⟩
    exact (evaluation e real _ _ _).mp v
  · rintro ⟨f,b,h,hv⟩
    refine ⟨_,_,_,h,G.graph rfl rfl ?_,(Marks.mem real.supplier _ _).mpr ?_,
      ⟨_,rfl,rfl⟩,(evaluation e real f b _).mpr hv⟩
    · rw [← e.parent]
      exact f.property
    · rw [← e.supply]
      exact b.property

end Presentation

namespace Comparison
open ExtenderTruth DomainCopy D01_09c4
variable {N : Type u} [Nonempty N] {V : World N} {v : N → M}
  {e : Over V} {σ : ExtenderTruth.Rep e.B → Ordinal.{0}}

omit [Nonempty N] in
/-- Restrict a predecessor to two transitive bounds simultaneously. -/
theorem restrictBoth (fr : Fragment e.B) (c : N → Fn e.B)
    (hc : ∀ q i, value (c q) i = q) {f : Fn e.B} {b : e.B.Lg} {x}
    (hx : edge e.E.toShort σ x (name e.E.toShort σ (f,b)))
    {a U} (ta : Trans e.B.s a) (tu : Trans e.B.s U) (fa : Within f a) (fu : Within f U) :
    ∃ g : Fn e.B, ∃ i, x = name e.E.toShort σ (g,i) ∧ Within g a ∧ Within g U := by
  obtain ⟨_,⟨m,l⟩,rfl⟩ := x
  obtain ⟨w,h⟩ := ((memIff fr e.E.toShort (m,l) (f,b)).mp
    ((member fr e.E.toShort σ _ _).mp hx)).point
  obtain ⟨g,i,r,p⟩ := SeedOrdinal.restrictRep fr e.E.toShort σ c hc f b _ hx (value m (w l))
  have small {t} (tr : Trans e.B.s t) (ft : Within f t) : Within g t := by
    intro j
    rcases p j with eq|⟨k,hk⟩
    · rw [eq]
      exact tr _ (ft _) _ h
    exact tr _ (ft k) _ hk
  exact ⟨g,i,r,small ta fa,small tu fu⟩

/-- The comparison is only used on shared names. The predicate for
ambient induction quantifies over raw input pairs, never over a quotient. -/
def raw (V : World N) (e : Over V) (a U C p z : N) :=
  ∃ f i, kuratowski V.r f i p ∧ TypeRecords.Rep V e.B.κ a f ∧
    TypeRecords.Rep V e.B.κ U f ∧ V.r i e.B.support ∧ graphValue V.r C p z

theorem rawIff (F : modelsZF V.r) {a U C p z} :
    raw V e a U C p z ↔
    ∃ (g : Fn e.B) (i : e.B.Lg), Within g a ∧ Within g U ∧
      V.pair g.val i.val = p ∧ graphValue V.r C p z := by
  constructor
  · rintro ⟨f,i,k,hf,hu,hi,h⟩
    let g : Fn e.B := ⟨f,by rw [e.ground,e.cut]; exact hf.1⟩
    exact ⟨g,⟨i,by rwa [e.ambient]⟩,(repWithin (e := e) g a).mp hf,
      (repWithin (e := e) g U).mp hu,(pairExists V.r F _ _).unique (V.pairs _ _) k,h⟩
  · rintro ⟨g,i,ha,hu,rfl,h⟩
    exact ⟨_,_,V.pairs _ _,(repWithin (e := e) g a).mpr ha,
      (repWithin (e := e) g U).mpr hu,by rw [← e.ambient]; exact i.property,h⟩

def checkValues (V : World N) (v : N → M) (e : Over V) (a U C : N)
    (eval : M → M → Prop) (z : M) :=
  ∀ p t, (∃ q r, v q = p ∧ v r = z ∧ raw V e a U C q r) → eval p t → t = z

theorem checkDef (F : modelsZF W.r) (G : modelsZF V.r)
    (vv : FixedDelta.View (base W) (base V) v)
    {eval : M → M → Prop} (de : Def₂ W.r eval) (a U C : N) :
    D W.r (fun s : Unit → M => checkValues V v e a U C eval (s ())) := by
  have J : TypeArchive.Inclusion V W ⟨v,vv.inj⟩ := ⟨G,F,vv.members⟩
  have Dv := Presentation.diagram vv
  have rep {f t} : TypeRecords.Rep V e.B.κ t f ↔ TypeRecords.Rep W (v e.B.κ) (v t) (v f) := by
    constructor
    · rintro ⟨g,h⟩
      refine ⟨J.graph g,?_⟩
      intro i y hy
      obtain ⟨j,b,rfl,rfl,hb⟩ := Dv.rev.val (g := f) rfl hy
      exact (Fix.memIff vv _ _).mpr (h j b hb)
    · rintro ⟨g,h⟩
      exact ⟨Dv.rev.graph rfl rfl g,fun i y hy => (Fix.memIff vv _ _).mp
        (h _ _ ((J.gv _ _ _).mpr hy))⟩
  have dr {α : Type} (p z : α) : D W.r (fun s =>
      ∃ q r, v q = s p ∧ v r = s z ∧ raw V e a U C q r) := by
    have d : D W.r (fun s : α → M => ∃ f i, kuratowski W.r f i (s p) ∧
        TypeRecords.Rep W (v e.B.κ) (v a) f ∧ TypeRecords.Rep W (v e.B.κ) (v U) f ∧
        W.r i (v e.B.support) ∧ graphValue W.r (v C) (s p) (s z)) := by
      unfold TypeRecords.Rep
      repeat' first | apply Codes.fnD | apply Codes.memC | apply graphD | apply Codes.graphC |
        apply Codes.pairD | apply D.and | apply D.all | apply D.imp | apply D.ex
    apply d.cong
    intro s
    constructor
    · rintro ⟨f,i,k,hf,hu,hi,h⟩
      obtain ⟨q,r,hq,hr,hv⟩ := Dv.rev.val (g := C) rfl h
      obtain ⟨g,b,hg,hb,k'⟩ := Dv.rev.pair hq k
      change v g = f at hg
      change v b = i at hb
      subst f i
      exact ⟨q,r,hq,hr,g,b,k',rep.mpr hf,rep.mpr hu,(Fix.memIff vv _ _).mp hi,hv⟩
    · rintro ⟨q,r,hq,hr,g,b,k,hg,hu,hb,h⟩
      rw [← hq,← hr]
      obtain ⟨f,i,rfl,rfl,k'⟩ := Dv.pair (x := g) (y := b) (q := v q) rfl k
      exact ⟨_,_,k',rep.mp hg,rep.mp hu,(Fix.memIff vv _ _).mpr hb,(J.gv _ _ _).mpr h⟩
  unfold checkValues
  apply D.all
  apply D.all
  exact (dr (some none) (some (some ()))).imp ((de _ _).imp (deq _ _ _))

/-- On the common low names, the comparison agrees with the supplier's
set collapse. Only raw evaluation has to be definable, even when the
ambient relation is externally ill-founded. -/
theorem identify (F : modelsZF W.r) (G : modelsZF V.r)
    (vv : FixedDelta.View (base W) (base V) v)
    (fr : Fragment e.B) (c : N → Fn e.B) (hc : ∀ q i, value (c q) i = q)
    {a U C field} (cv : Cover V e a C field) (tu : Trans e.B.s U)
    (L : Diagram (edge e.E.toShort σ) V.r (links e σ a C))
    {R : M → Ult e.E.toShort σ → Prop} (Dg : Diagram W.r (edge e.E.toShort σ) R)
    {eval : M → M → Prop} (de : Def₂ W.r eval)
    (reads : ∀ (g : Fn e.B) (i : e.B.Lg), Within g U →
      (∃ t, eval (v (V.pair g.val i.val)) t) ∧
      ∀ t, eval (v (V.pair g.val i.val)) t → R t (name e.E.toShort σ (g,i)))
    (g : Fn e.B) (i : e.B.Lg) (ga : Within g a) (gu : Within g U)
    {z t} (lz : links e σ a C (name e.E.toShort σ (g,i)) z)
    (rt : R t (name e.E.toShort σ (g,i))) : t = v z := by
  have ta : Trans e.B.s a := by rw [e.ground]; exact cv.2.1
  have full (f : Fn e.B) (b : e.B.Lg) (fa : Within f a) :
      ∃ x, graphValue V.r C (V.pair f.val b.val) x :=
    (cv.2.2 _ ((repWithin (e := e) f a).mpr fa) b).1.exists
  have ind : ∀ z, checkValues V v e a U C eval z := by
    apply setInduction F (checkDef (e := e) F G vv de a U C)
    rintro _ ih _ y ⟨p,r,rfl,rfl,h⟩ hy
    obtain ⟨f,b,fa,fu,rfl,hv⟩ := (rawIff G).mp h
    have lr : links e σ a C (name e.E.toShort σ (f,b)) r := ⟨f,b,fa,rfl,hv⟩
    have ry := (reads f b fu).2 _ hy
    have prev (x) (hx : edge e.E.toShort σ x (name e.E.toShort σ (f,b))) :
        ∃ w, R (v w) x ∧ links e σ a C x w := by
      obtain ⟨m,l,rfl,ma,mu⟩ := restrictBoth fr c hc hx ta tu fa fu
      obtain ⟨w,hw⟩ := full m l ma
      have lw : links e σ a C (name e.E.toShort σ (m,l)) w := ⟨m,l,ma,rfl,hw⟩
      obtain ⟨⟨u,hu⟩,rel⟩ := reads m l mu
      have eq := ih _ ((Fix.memIff vv _ _).mpr ((L.mem lw lr).mp hx)) _ u
        ⟨_,_,rfl,rfl,(rawIff G).mpr ⟨m,l,ma,mu,rfl,hw⟩⟩ hu
      exact ⟨w,eq ▸ rel u hu,lw⟩
    apply setExt F
    intro u
    constructor
    · intro h
      obtain ⟨x,rx⟩ := Dg.left ry _ h
      have hx := (Dg.mem rx ry).mp h
      obtain ⟨w,rw,lw⟩ := prev x hx
      rw [(Dg.eq rx rw).mpr rfl,Fix.memIff vv]
      exact (L.mem lw lr).mp hx
    · intro h
      obtain ⟨w,hw,rfl⟩ := (vv.members _ _).mp h
      obtain ⟨x,lx⟩ := L.right lr _ hw
      have hx := (L.mem lx lr).mpr hw
      obtain ⟨w',rw',lw'⟩ := prev x hx
      rw [(L.eq lx lw').mp rfl]
      exact (Dg.mem rw' ry).mpr hx
  obtain ⟨w,hw⟩ := full g i ga
  have lw : links e σ a C (name e.E.toShort σ (g,i)) w := ⟨g,i,ga,rfl,hw⟩
  obtain ⟨⟨u,hu⟩,rel⟩ := reads g i gu
  rw [(L.eq lz lw).mp rfl,(Dg.eq rt (rel u hu)).mpr rfl]
  exact ind _ _ _ ⟨_,_,rfl,rfl,(rawIff G).mpr ⟨g,i,ga,gu,rfl,hw⟩⟩ hu

theorem lowerFields {Q : Type u} [Nonempty Q] {Y : World Q} {y : Q → M}
    (Z : SetTheory.models W.r Core.ZFC)
    (vv : FixedDelta.View (base W) (base V) v)
    (vy : FixedDelta.View (base W) (base Y) y)
    {n m : ℕ} {p : Fin n ↪ Fin m} {w : Fields N m} {a : Fields N n}
    {κ b} (kd : y κ = v a.dom) (bd : y b = v a.body)
    (lo : TypeRecords.Lower V p w a) :
    ∃ τ d, y τ = v w.dom ∧ y d = v w.body ∧ TypeRecords.Lower Y p ⟨τ,d⟩ ⟨κ,b⟩ := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  have l : TypeRecords.Lower W p ⟨v w.dom,v w.body⟩ ⟨y κ,y b⟩ := by
    rw [kd,bd]
    exact (absolute V W Z ⟨v,vv.inj⟩ vv.members p w a).2.mp lo
  obtain ⟨τ,_,et⟩ := (vy.members κ _).mp l.1
  have inv {x z} (h : ∃ t, y t = W.pair x z) : (∃ t, y t = x) ∧ (∃ t, y t = z) := by
    obtain ⟨t,ht⟩ := h
    obtain ⟨i,j,hi,hj,k⟩ := (Presentation.diagram vy).rev.pair ht (W.pairs x z)
    exact ⟨⟨_,hi⟩,⟨_,hj⟩⟩
  have h := (vy.members b _).mp l.2
  obtain ⟨t,_,ht⟩ := h
  simp only [code,nameCode,TypeRecords.pack] at ht
  obtain ⟨d,ed⟩ := (inv (inv (inv (inv (inv (inv (inv (inv ⟨t,ht⟩).2).2).2).2).1).2).2).2
  refine ⟨τ,d,et,ed,(absolute Y W Z ⟨y,vy.inj⟩ vy.members p ⟨τ,d⟩ ⟨κ,b⟩).2.mpr ?_⟩
  change TypeRecords.Lower W p ⟨y τ,y d⟩ ⟨y κ,y b⟩
  rwa [et,ed]

open Iteration FixedDelta
variable {S P Y : Iteration.Stage.{u}} {s : S.X → M} {p : P.X → M} {y : Y.X → M}

/-- Compare actual names to names made with a small Scott rank. -/
def namesAt (A : Active S P Y) (y : Y.X → M) (ρ : ExtenderTruth.Rep A.B → Ordinal.{0})
    (z : M) (x : Ult A.F ρ) :=
  ∃ r, y (A.repr (name A.F A.rank r)) = z ∧ name A.F ρ r = x

theorem ranks (A : Active S P Y) (vy : View (base W) Y y)
    (ρ : ExtenderTruth.Rep A.B → Ordinal.{0}) :
    Diagram W.r (edge A.F ρ) (namesAt A y ρ) := by
  constructor
  · rintro _ _ _ _ ⟨r,rfl,rfl⟩ ⟨q,rfl,rfl⟩
    rw [vy.inj.eq_iff,A.repr.injective.eq_iff,same A.fragment,same A.fragment]
  · rintro _ _ _ _ ⟨r,rfl,rfl⟩ ⟨q,rfl,rfl⟩
    have h : edge A.F A.rank (name A.F A.rank r) (name A.F A.rank q) ↔
        Y.r (A.repr (name A.F A.rank r)) (A.repr (name A.F A.rank q)) :=
      A.iso (Core.mem (0 : Fin 2) 1) ![name A.F A.rank r,name A.F A.rank q]
    rw [Marks.mem vy,← h,member A.fragment,member A.fragment]
  · rintro _ _ ⟨r,rfl,rfl⟩ z hz
    obtain ⟨a,_,rfl⟩ := (vy.members _ _).mp hz
    obtain ⟨⟨_,q,rfl⟩,rfl⟩ := A.repr.surjective a
    exact ⟨_,q,rfl,rfl⟩
  · rintro _ _ _ ⟨_,r,rfl⟩ _
    exact ⟨_,r,rfl,rfl⟩

omit [Nonempty M] in
theorem compose {X T : Type u} {r : X → X → Prop} {t : T → T → Prop}
    {B : M → X → Prop} {C : X → T → Prop}
    (h : Diagram W.r r B) (k : Diagram r t C)
    (onto : ∀ x, ∃ z, B z x) :
    Diagram W.r t (fun z w => ∃ x, B z x ∧ C x w) := by
  constructor
  · rintro _ _ _ _ ⟨_,a,b⟩ ⟨_,c,d⟩
    exact (h.eq a c).trans (k.eq b d)
  · rintro _ _ _ _ ⟨_,a,b⟩ ⟨_,c,d⟩
    exact (h.mem a c).trans (k.mem b d)
  · rintro _ _ ⟨_,a,b⟩ i hi
    obtain ⟨x,hx⟩ := h.left a i hi
    obtain ⟨j,hj⟩ := k.left b x ((h.mem hx a).mp hi)
    exact ⟨j,x,hx,hj⟩
  · rintro _ _ ⟨_,_,b⟩ j hj
    obtain ⟨x,hx⟩ := k.right b j hj
    obtain ⟨i,hi⟩ := onto x
    exact ⟨i,x,hi,hx⟩

def readName (W : World M) (A : Active S P Y) (s : S.X → M) (p : P.X → M) (y : Y.X → M)
    (x z : M) :=
  ∃ f : Fn A.B, ∃ b : A.B.Lg, kuratowski W.r (p f.val) (s b.val) x ∧
    y (A.repr (name A.F A.rank (f,b))) = z

variable {O : World S.X} {E : Over O} {A : Active S P Y}
  {ρ : ExtenderTruth.Rep A.B → Ordinal.{0}} {δ : ExtenderTruth.Rep E.B → Ordinal.{0}}
  {L : ℕ → P.X} {U : ℕ → S.X}

theorem readShared (F : modelsZF W.r) (vv : View (base W) (base O) s)
    (real : RealStep (V := base W) A s p y)
    (H : Shared A.F E.E.toShort (fun x z => p x = s z))
    (seed : ∀ i, (H.l i).val = i.val)
    (tu : Tower E.B U)
    (common : ∀ n, Segment A.B E.B (fun x z => p x = s z) (L n) (U n))
    {D : Ult A.F ρ → Ult E.E.toShort δ → Prop}
    (matchAll : ∀ (f : Fn A.B) (g : Fn E.B), Within f (L 1) →
      (∀ i, p (value f i) = s (value g (H.k i))) →
      ∀ i, D (name A.F ρ (f,i)) (name E.E.toShort δ (g,H.l i)))
    (g : Fn E.B) (i : E.B.Lg) (gu : Within g (U 1)) :
    (∃ t, readName W A s p y (s (O.pair g.val i.val)) t) ∧
    ∀ t, readName W A s p y (s (O.pair g.val i.val)) t →
      ∃ x, namesAt A y ρ t x ∧ D x (name E.E.toShort δ (g,i)) := by
  obtain ⟨b,rfl⟩ := H.l.surjective i
  obtain ⟨a,ha⟩ := H.common.right (common 4).related _ (tu.bound 1 g gu)
  let f : Fn A.B := ⟨a,H.common.rev.graph ha H.cut g.property⟩
  have vals (i) : p (value f i) = s (value g (H.k i)) := by
    obtain ⟨x,z,hx,hz,h⟩ := H.common.val ha (readVal f i)
    rw [(H.common.eq hx (H.coord i)).mp rfl] at h
    rwa [← (g.property.1.2 _ (E.B.identify (H.k i)).property).unique h (readVal g _)]
  have fl : Within f (L 1) := fun i =>
    (H.common.mem (vals i) (common 1).related).mpr (gu _)
  have pair : kuratowski W.r (p f.val) (s b.val) (s (O.pair g.val (H.l b).val)) := by
    rw [(Transfer.codes F vv).1,seed,← ha]
    exact W.pairs _ _
  refine ⟨⟨_,f,b,pair,rfl⟩,?_⟩
  rintro _ ⟨f',b',k,rfl⟩
  obtain ⟨u,v⟩ := Arithmetic.coords F k pair
  obtain rfl : f' = f := Subtype.ext (real.parent.inj u)
  obtain rfl : b' = b := Subtype.ext (real.supplier.inj v)
  exact ⟨_,⟨_,rfl,rfl⟩,matchAll f g fl vals b'⟩

/-- Apply the changed-base clause at the actual stage, identifying the
two moved fields through the ambient class of names. -/
theorem moved (F : modelsZF W.r) (G : modelsZF O.r)
    (vv : View (base W) (base O) s)
    (real : RealStep (V := base W) A s p y)
    (df : Def₂ W.r (fun x z => ∃ a, p a = x ∧ y (A.map a) = z))
    (H : Shared A.F E.E.toShort (fun x z => p x = s z))
    (seed : ∀ i, (H.l i).val = i.val)
    (tl : Tower A.B L) (tu : Tower E.B U)
    (common : ∀ n, Segment A.B E.B (fun x z => p x = s z) (L n) (U n))
    (fr : Fragment E.B) {n m : ℕ} {a a' : Fields S.X n} {w : Fields S.X m}
    {inj : Fin n ↪ Fin m} (ch : Changed.{u,u} O E a inj w a')
    (baseU : ∀ x, E.B.s x (U 0) ↔ inV O x a.dom)
    (cut : E.B.cut = a.dom) {r} (body : p r = s a.body)
    (small : ∀ x, O.r x a.body → inV O x a.dom) :
    y (A.map A.B.cut) = s a'.dom ∧ y (A.map r) = s a'.body := by
  let α : ExtenderTruth.Rep A.B → Ordinal.{0} := fun _ => 0
  let β : ExtenderTruth.Rep E.B → Ordinal.{0} := fun _ => 0
  let j := fun q => name A.F α (A.const q,⟨A.B.κ,A.B.lt⟩)
  have hj (x) (b : A.B.Lg) : j x = name A.F α (A.const x,b) := by
    unfold j
    rw [same A.fragment,eqIff A.fragment]
    exact (bigTrue A.F).mono fun w _ => (A.constant x _).trans (A.constant x _).symm
  obtain ⟨c,k,hc,hk,_⟩ := (ultrapower fr E.E.toShort β).embedding
  obtain ⟨b,hb,h⟩ := ch.2.2.2 H A.fragment L U tl tu common baseU
  obtain rfl : b = r := real.parent.inj (hb.trans body.symm)
  obtain ⟨D,d,dom,bd,tr,tr',all⟩ := h α β A.const c j k A.constant hj hc hk
  have comp := compose (ranks A real.target α) d (by
    rintro ⟨_,q,rfl⟩
    exact ⟨_,q,rfl,rfl⟩)
  have field {q x z u} (rel : D (j q) (k x)) (ux : E.B.s x (U 1))
      (t : Transported O (edge A.F α) E β D (j q) (k x) x z u) :
      y (A.map q) = s z := by
    obtain ⟨B,C,cv,di,link,_⟩ := t
    let i : E.B.Lg := ⟨E.B.κ,E.B.lt⟩
    have rl : ∃ l, namesAt A y α (y (A.map q)) l ∧ D l (k x) := ⟨j q,⟨_,rfl,rfl⟩,rel⟩
    rw [hk x i] at link rl
    apply identify F G vv fr c hc cv (common 1).trans' di comp
      (eval := readName W A s p y) (Presentation.names A real df)
      (readShared F vv real H seed tu common all) (c x) i _ _ link rl
    · intro l
      rw [hc,E.ground]
      exact cv.1
    · intro l
      rwa [hc]
  refine ⟨field dom ?_ tr,field bd (tu.power 0 _ ?_) tr'⟩
  · rw [← cut]
    exact tu.power 0 _ tu.start
  · intro x hx
    exact (baseU x).mpr (small _ (by rwa [← E.ground]))

theorem subtypeTest (Z : SetTheory.models W.r Core.ZFC) (T : SetTheory.models O.r Core.ZFC)
    (vv : View (base W) (base O) s) {B : World Y.X}
    (vy : View (base W) (base B) y) (real : RealStep (V := base W) A s p y)
    (df : Def₂ W.r (fun x z => ∃ a, p a = x ∧ y (A.map a) = z))
    (H : Shared A.F E.E.toShort (fun x z => p x = s z))
    (seed : ∀ i, (H.l i).val = i.val)
    (tl : Tower A.B L) (tu : Tower E.B U)
    (common : ∀ n, Segment A.B E.B (fun x z => p x = s z) (L n) (U n))
    {n m : ℕ} {a a' : Fields S.X n} {w : Fields S.X m}
    {inj : Fin n ↪ Fin m} (ch : Changed.{u,u} O E a inj w a')
    {C : {D // Hierarchy O D}} {d} (exc : TypeRecords.Exceeds O C d inj w a)
    (baseU : ∀ x, E.B.s x (U 0) ↔ inV O x a.dom)
    (crit : E.B.κ = a.dom) {r} (body : p r = s a.body) :
    ∃ τ b, y τ = s w.dom ∧ y b = s w.body ∧ TypeRecords.Lower B inj ⟨τ,b⟩ ⟨A.map A.B.cut,A.map r⟩ := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  have G : modelsZF O.r := fun _ h => T _ (.inr h)
  have fr : Fragment E.B := (classUltrapower.{u,0} (ub E)
    (by rw [E.ambient]; exact T) E.E.toShort E.E.graph E.E.codes).1
  obtain ⟨_,_,_,_,_,_,_,_,_,ra,_⟩ := exc
  have recA : Internal.Record O (O.num n) a.dom a.body :=
    ⟨numNat G _,ra.1,fun c hc => ((Set.ext_iff.mp ra.2.2.2.2 c).mp hc).1⟩
  obtain ⟨kd,bd⟩ := moved F G vv real df H seed tl tu common fr ch baseU
    (E.cut.trans crit) body (D01_09c2.ranks O T _ _ _ recA).1
  exact lowerFields Z vv vy kd bd ch.2.2.1

end Comparison

namespace Bounds
open FixedDelta

theorem noRegression {N : Type u} [Nonempty N] {U : World N} {p : N → M} {j : M → N}
    (F : modelsZF W.r) (vp : View (base W) (base U) p)
    (el : SetTheory.elementary W.r U.r j) (df : Def₂ W.r (fun x z => p (j x) = z)) :
    ∀ x, ¬ W.r (p (j x)) x := by
  have h : D W.r (fun s : Unit → M => ∃ z, p (j (s ())) = z ∧ W.r z (s ())) :=
    D.ex ((df (some ()) none).and (D.mem _ none (some ())))
  apply setInduction F (P := fun x => ¬ W.r (p (j x)) x) (h.neg.cong fun _ => by simp)
  intro x ih m
  apply ih _ m
  exact (Fix.memIff vp _ _).mpr ((el (Core.mem (0 : Fin 2) 1) ![p (j x),x]).mp m)

theorem requestBody {P : Data M} {H : {B // Hierarchy W B}} {A T L L₁ R Γ q i κ b}
    (h : assumptions W P A) (tree : construction W P H T L L₁ R Γ)
    (qr : W.r q R) (gq : graphOn W.r q i) (k : ℕ)
    (val : graphValue W.r Γ q (Internal.pack W (W.num (k+2)) κ b)) :
    admissible W P (W.num (k+2)) κ b ∧ ∃ r,
      flat W (W.num (k+2)) κ b (W.num (k+1)) r ∧ Internal.Elastic W (W.num (k+1)) r := by
  obtain ⟨_,_,_,_,gg,law⟩ := tree
  obtain ⟨_,_,_,l,n,a,c,r,_,_,_,_,gv,rq,_⟩ := law q i qr gq
  obtain ⟨e,eq⟩ := W.pair_injective (vals gg val gv)
  obtain ⟨u,v⟩ := W.pair_injective eq
  subst a n c
  obtain rfl := uniquePred (zf h) rq.2.1 (W.succ (k+1))
  exact ⟨requestAdmissible (zf h) rq,r,rq.2.2.2.1,rq.2.2.2.2.1⟩

theorem interval {P : Data M} {A} (h : assumptions W P A)
    {N : Type u} [Nonempty N] {U : World N} {p : N → M} {j : M → N}
    (vp : View (base W) (base U) p) (el : SetTheory.elementary W.r U.r j)
    (df : Def₂ W.r (fun x z => p (j x) = z)) (delta : p (j P.δ) = P.δ)
    {κ} (lo : U.r (j P.θ) κ) (hi : U.r κ (j P.δ)) :
    W.r P.θ (p κ) ∧ W.r (p κ) P.δ := by
  have hd := (Fix.memIff vp _ _).mpr hi
  rw [delta] at hd
  have hl := (Fix.memIff vp _ _).mpr lo
  have bd : bounds W P := h.2.2.2.2.2.2.2.2.2
  have ord := ordMember h.1.1.1 hd
  refine ⟨?_,hd⟩
  rcases (ordinalComparison W.r (zf h) _ _ (asOrd.mp bd.2.2.1) (ordMember ord hl)).1 with t|t|t
  · exact ord.1 _ hl _ t
  · rwa [t]
  · exact (noRegression (zf h) vp el df _ t).elim

end Bounds

namespace Canonical
variable {H G : {A // Hierarchy W A}} {η : M}

/-- Only the indexed rows of a stage are prescribed. Extra elements
of the two coding sets are never queried by a translated atom. -/
def Rows (W : World M) (A B : TypeRecords.Stage M) :=
  (∀ n m p c d x, Internal.L W A n m p c d x ↔ Internal.L W B n m p c d x) ∧
  (∀ n d k x, Internal.D W A n d k x ↔ Internal.D W B n d k x)

theorem holds {A B : TypeRecords.Stage M} (h : Rows W A B)
    {P : M → M → Prop} {f b} (atb : Internal.atom W P f b) :
    Internal.holds W A b ↔ Internal.holds W B b := by
  rcases atb with ⟨_,rfl⟩|⟨t,v,w,y,z,ht,_,_,_,rfl⟩|
    ⟨i,j,p,v,w,x,y,z,u,_,_,_,_,_,rfl⟩|⟨i,v,w,x,y,z,u,_,_,_,_,_,rfl⟩
  · simp [Internal.holds,zero_ne_pair]
  · rcases ht with rfl|rfl|rfl <;> simp [Internal.holds,pairEq,numEq]
  · have q := h.1 i j p y z u
    unfold Internal.L at q
    simp [Internal.holds,pairEq,numEq,q]
  · have q := h.2 i y z u
    unfold Internal.D at q
    simp [Internal.holds,pairEq,numEq,q]

theorem truth {A B : TypeRecords.Stage M} (h : Rows W A B)
    (η n k d x c : M) :
    Internal.truth W A η n k d x c ↔ Internal.truth W B η n k d x c := by
  have ch (s f z : M) :
      (∃ b, Internal.atom W (Internal.term W true (Internal.value W n k d x) s) f b ∧
        Sign W z (Internal.holds W A b)) ↔
      (∃ b, Internal.atom W (Internal.term W true (Internal.value W n k d x) s) f b ∧
        Sign W z (Internal.holds W B b)) := by
    apply exists_congr
    intro b
    apply and_congr_right
    intro hb
    rw [holds h hb]
  change Eval W _ A η _ _ _ ↔ Eval W _ B η _ _ _
  unfold Eval Internal.derive EvalStep
  simp only [ch]

def Same (W : World M) (A B : M → TypeRecords.Stage M) (η : M) :=
  IsOrdinal W.r η → ∀ n k d x c,
    Internal.truth W (A η) η n k d x c ↔ Internal.truth W (B η) η n k d x c

omit [Nonempty M] in
theorem complete (h : Same W H.val G.val η) (o : IsOrdinal W.r η)
    (n k d x : M) :
    Internal.completeType W H.val η n k d x = Internal.completeType W G.val η n k d x := by
  ext c
  exact and_congr_right fun _ => h o n k d x c

omit [Nonempty M] in
theorem realizes (h : Same W H.val G.val η) (n k d x b : M) :
    Internal.Realizes W H.val η d n x k b ↔ Internal.Realizes W G.val η d n x k b := by
  unfold Internal.Realizes
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hd => ?_
  rw [complete h hd.1]

theorem previous (ih : ∀ ν, W.r ν η → Same W H.val G.val ν)
    (o : IsOrdinal W.r η) : Rows W (H.val η) (G.val η) := by
  constructor
  · intro n m p c d x
    rw [(H.property η o).1,(G.property η o).1]
    unfold Internal.LowerClause
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => ?_
    apply exists_congr
    intro ν
    apply exists_congr
    intro τ
    apply exists_congr
    intro b
    apply exists_congr
    intro z
    exact and_congr_right fun hv => and_congr_right fun _ =>
      and_congr (realizes (ih ν hv) _ _ _ _ _) Iff.rfl
  · intro n d k x
    rw [(H.property η o).2,(G.property η o).2]
    unfold Internal.ElasticClause
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    apply exists_congr
    intro ζ
    apply and_congr_right
    intro sc
    have h := ih ζ ((sc ζ).mpr (.inr rfl))
    have oz := asOrd.mpr (ordMember (asOrd.mp o) ((sc ζ).mpr (.inr rfl)))
    simp only [realizes h,complete h oz]

theorem dSame (Z : SetTheory.models W.r Core.ZFC) (h : Defined W H) (g : Defined W G) :
    D W.r (fun s : Unit → M => Same W H.val G.val (s ())) := by
  have dt (A : {A // Hierarchy W A}) (ha : Defined W A) {α : Type}
      (e n k d x c : α) : D W.r (fun s => IsOrdinal W.r (s e) ∧
      Internal.truth W (A.val (s e)) (s e) (s n) (s k) (s d) (s x) (s c)) := by
    obtain ⟨φ,hφ⟩ := ha
    obtain ⟨ψ,hψ⟩ := Uniform.truth.{u} (0 : Fin 8) 1 2 3 4 5 6 7
    have aux : D W.r (fun s : α → M => ∃ l b, Core.satisfies W.r φ ![s e,l,b] ∧
        Internal.truth W ⟨l,b⟩ (s e) (s n) (s k) (s d) (s x) (s c)) := by
      apply D.ex
      apply D.ex
      apply D.and
      · exact ⟨_,inferInstance,φ,![.inl (some (some e)),.inl (some none),.inl none],fun _ => by
          apply iff_of_eq; congr 1; funext r; fin_cases r <;> rfl⟩
      · exact ⟨_,inferInstance,ψ,![.inl (some none),.inl none,.inl (some (some e)),
          .inl (some (some n)),.inl (some (some k)),.inl (some (some d)),
          .inl (some (some x)),.inl (some (some c))],fun _ => hψ W Z _⟩
    apply ((dOrdinal (W := W) e).and aux).cong
    intro s
    refine and_congr_right fun o => ?_
    simp only [hφ _ o]
    constructor
    · rintro ⟨_,_,⟨rfl,rfl⟩,t⟩
      exact t
    · exact fun t => ⟨_,_,⟨rfl,rfl⟩,t⟩
  have q : D W.r (fun s : Unit → M => ∀ n k d x c,
      (IsOrdinal W.r (s ()) ∧ Internal.truth W (H.val (s ())) (s ()) n k d x c) ↔
      (IsOrdinal W.r (s ()) ∧ Internal.truth W (G.val (s ())) (s ()) n k d x c)) := by
    repeat' first | refine dt H h _ _ _ _ _ _ | refine dt G g _ _ _ _ _ _ | apply D.all | apply diff
  apply q.cong
  intro s
  constructor
  · exact fun t o n k d x c => ⟨fun e => ((t n k d x c).mp ⟨o,e⟩).2,
      fun e => ((t n k d x c).mpr ⟨o,e⟩).2⟩
  · exact fun t n k d x c => and_congr_right fun o => t o n k d x c

theorem unique (Z : SetTheory.models W.r Core.ZFC) (h : Defined W H) (g : Defined W G) :
    ∀ η, Same W H.val G.val η :=
  setInduction (fun _ r => Z _ (.inr r)) (dSame Z h g)
    (fun η ih o => truth (previous ih o) η)

open D01_09c2.Uniform
variable {α : Type}

def realizesAt (W : World M) (η d n x k b : M) :=
  letI : Nonempty M := ⟨η⟩
  ∃ l e, Core.satisfies W.r D01_09c2.uniform.{u}.choose ![η,l,e] ∧
    Uniform.Real W l e η d n x k b

theorem realizesAt_iff (Z : SetTheory.models W.r Core.ZFC) (h : Defined W H)
    (η d n x k b : M) :
    realizesAt W η d n x k b ↔ Internal.Realizes W H.val η d n x k b := by
  obtain ⟨A,hA,φ⟩ := D01_09c2.uniform.{u}.choose_spec W Z
  let G : {B // Hierarchy W B} := ⟨A,hA⟩
  rw [realizes (unique Z h (G := G) ⟨_,φ⟩ η)]
  constructor
  · rintro ⟨l,e,st,r⟩
    obtain ⟨rfl,rfl⟩ := (φ _ r.2.2.1.1 _ _).mp st
    exact (Uniform.real_iff (A := A) (η := η) (L := (A η).lower)
      (D := (A η).elastic) rfl).mp r
  · intro r
    exact ⟨_,_,(φ _ r.2.2.1.1 _ _).mpr ⟨rfl,rfl⟩,
      (Uniform.real_iff (A := A) (η := η) (L := (A η).lower)
        (D := (A η).elastic) rfl).mpr r⟩

theorem uRealizes (η d n x k b : α) : U.{u} (fun W s =>
    realizesAt W (s η) (s d) (s n) (s x) (s k) (s b)) := by
  unfold realizesAt
  apply U.ex
  apply U.ex
  apply U.and
  · have a : U.{u} (fun {M} W s =>
        letI : Nonempty M := ⟨s (0 : Fin 3)⟩
        Core.satisfies W.r D01_09c2.uniform.{u}.choose s) :=
      ⟨_,fun _ _ _ => Iff.rfl⟩
    apply (a.sub ![some (some η),some none,none]).congr
    intro M _ W Z s
    apply iff_of_eq
    congr 1
    funext i
    fin_cases i <;> rfl
  · exact Uniform.uReal _ _ _ _ _ _ _ _

theorem models {N : Type u} [Nonempty N] {r : M → M → Prop} {t : N → N → Prop} {j : M → N}
    (Z : SetTheory.models r Core.ZFC) (el : SetTheory.elementary r t j) :
    SetTheory.models t Core.ZFC := by
  intro σ h
  have m := (el (n := 0) (FirstOrder.Language.Formula.relabel Empty.elim σ) default)
  let _ := Core.interpret r
  let _ := Core.interpret t
  simp only [Core.satisfies, FirstOrder.Language.Formula.realize_relabel] at m
  have a := Z σ h
  unfold Core.satisfies at a ⊢
  rw [Subsingleton.elim (default ∘ Empty.elim : Empty → M) default,
    Subsingleton.elim ((j ∘ default) ∘ Empty.elim : Empty → N) default] at m
  exact m.mp a

theorem uGet {f g : ∀ {M : Type u}, World M → (α → M) → M}
    (i : α) (hf : T f) (hg : T g) :
    U (fun W s => Internal.Get W (s i) (f W s) (g W s)) := by
  have h : U (fun W s => ∃ x, x = f W s ∧ ∃ y, y = g W s ∧ Internal.Get W (s i) x y) := by
    apply U.ex
    apply U.and
    · exact hf some none
    apply U.ex
    exact (hg (some ∘ some) none).and (Uniform.get (some (some i)) (some none) none)
  exact h.congr fun _ _ _ => by simp

theorem uVal {f : ∀ {M : Type u}, World M → (α → M) → M}
    (i j : α) (hf : T f) : U (fun W s => graphValue W.r (s i) (s j) (f W s)) := by
  have h : U (fun W s => ∃ x, x = f W s ∧ graphValue W.r (s i) (s j) x) := by
    apply U.ex
    exact (hf some none).and (Uniform.gv (some i) (some j) none)
  exact h.congr fun _ _ _ => by simp

theorem uKur (i j k : α) : U.{u} (fun W s => kuratowski W.r (s i) (s j) (s k)) :=
  ⟨Core.pair i j k,fun W _ s => (graphFormulas W.r s i j k).1⟩

local macro "uniformLogic" : tactic =>
  `(tactic| first
    | refine Uniform.mem _ _
    | refine Uniform.eq _ _
    | refine Uniform.level _ _
    | refine Uniform.graph _ _
    | refine Uniform.gv _ _ _
    | refine Uniform.inj _ _ _
    | refine Uniform.matching _ _ _ _
    | refine Uniform.natural _
    | refine Uniform.domain _
    | refine Uniform.inaccessible _
    | refine Uniform.ord _
    | refine Uniform.vec _ _
    | refine Uniform.get _ _ _
    | refine uKur _ _ _
    | refine uRealizes _ _ _ _ _ _
    | refine uVal _ _ ?_
    | refine uGet _ ?_ ?_
    | refine Uniform.teq ?_ ?_
    | refine Uniform.tmem ?_ ?_
    | refine Uniform.var _
    | refine Uniform.numeral _
    | apply Uniform.tpair
    | apply U.all
    | apply U.ex
    | apply U.and
    | apply U.or
    | apply U.iff
    | apply U.neg
    | apply U.imp)

theorem uEntries (S L k l f x : α) :
    U.{u} (fun W s => entries W (s S) (s L) (s k) (s l) (s f) (s x)) := by
  unfold entries Internal.Succ
  repeat' uniformLogic

def sectionAt (W : World M) (ω X Y γ S k s t g : M) :=
  sectionMem W ⟨ω,ω,X,Y,γ,ω,S,ω,ω,ω⟩ k s t g

theorem uSection (ω X Y γ S k a b g : α) :
    U.{u} (fun W s => sectionAt W (s ω) (s X) (s Y) (s γ) (s S) (s k) (s a) (s b) (s g)) := by
  unfold sectionAt sectionMem sync Homogeneity.node Omega.finiteSeq
  dsimp only
  repeat' uniformLogic

theorem uElastic (n b : α) : U.{u} (fun W s => Internal.Elastic W (s n) (s b)) := by
  unfold Internal.Elastic Internal.labels
  repeat' uniformLogic

def excess (W : World M) (δ n m τ d κ b : M) :=
  ∃ p, initialSlots W n m p ∧ W.r κ τ ∧ Internal.Inj W n m p ∧
    ∃ η ν ξ x z, W.r ν ξ ∧ W.r ξ η ∧
    realizesAt W η δ n x κ b ∧ realizesAt W ν δ m z τ d ∧ Internal.Match W n p x z

theorem uExcess (δ n m τ d κ b : α) : U.{u} (fun W s =>
    excess W (s δ) (s n) (s m) (s τ) (s d) (s κ) (s b)) := by
  unfold excess initialSlots
  repeat' uniformLogic

theorem excess_iff (Z : SetTheory.models W.r Core.ZFC) (h : Defined W H)
    (δ τ d κ b : M) (k : ℕ) :
    excess W δ (W.num k) (W.num (k+1)) τ d κ b ↔
      TypeRecords.Exceeds W H δ (keep k) ⟨τ,d⟩ ⟨κ,b⟩ := by
  have F : modelsZF W.r := fun _ t => Z _ (.inr t)
  simp only [excess,realizesAt_iff Z h]
  constructor
  · rintro ⟨p,hp,t⟩
    obtain rfl := keepCode F hp
    exact t
  · exact fun t => ⟨_,keepInitial F k,t⟩

def witnessAt (W : World M) (S δ k L η g κ b : M) :=
  ∃ l n x, Internal.Succ W k l ∧ Internal.Succ W l n ∧
    entries W S L k l g x ∧ realizesAt W η δ n x κ b

theorem uWitness (S δ k L η g κ b : α) : U.{u} (fun W s =>
    witnessAt W (s S) (s δ) (s k) (s L) (s η) (s g) (s κ) (s b)) := by
  unfold witnessAt Internal.Succ
  repeat' first | refine uEntries _ _ _ _ _ _ | uniformLogic

theorem realized_iff (Z : SetTheory.models W.r Core.ZFC) (h : Defined W H)
    (P : Data M) (s t k L η g κ b : M) :
    realized W P H s t k L η g κ b ↔
    sectionAt W P.ω P.X P.Y P.γ P.S k s t g ∧ witnessAt W P.S P.δ k L η g κ b := by
  simp only [realized,witnessAt,realizesAt_iff Z h]
  rfl

/-- The statement moved to the odd model is universal in its local
witness and request. No uniform definition of Woodinness is needed. -/
def answerLaw (W : World M) (ω δ X Y γ S L L₁ k l n c : M) :=
  ∀ s t g κ b r, sectionAt W ω X Y γ S k s t g →
    witnessAt W S δ k L L₁ g κ b → flat W n κ b l r → W.r κ δ →
    ∃ τ d η, twoBelow W η L ∧ aboveOmega W κ τ ∧ W.r τ δ ∧ Inacc W τ ∧
      Internal.Elastic W n d ∧ witnessAt W S δ k L η g τ d ∧ W.r c d ∧
      excess W δ l n τ d κ r

theorem uAnswer : U.{u} (fun W (s : Fin 12 → _) =>
    answerLaw W (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10) (s 11)) := by
  unfold answerLaw twoBelow aboveOmega Internal.Succ
  repeat' first
    | refine uSection _ _ _ _ _ _ _ _ _ | refine uWitness _ _ _ _ _ _ _ _
    | refine Movement.uFlat _ _ _ _ _ | refine uElastic _ _ | refine uExcess _ _ _ _ _ _ _
    | uniformLogic

theorem answer {P : Data M} {A L L₁} (dh : Defined W H) (h : assumptions W P A)
    (tops : indiscernibles W P H L L₁) (k : ℕ) :
    answerLaw W P.ω P.δ P.X P.Y P.γ P.S L L₁ (W.num k) (W.num (k+1)) (W.num (k+2))
      (Last.assertionCode W (W.num (k+1))) := by
  intro s t g κ b r sec wh fl kd
  have iff := realized_iff (zfc h) dh P s t (W.num k) L
  obtain ⟨τ,d,η,ht,ab,td,it,ed,rd,last,ex⟩ :=
    answerWithAssertion h tops k ((iff _ _ _ _).mpr ⟨sec,wh⟩) fl kd
  exact ⟨τ,d,η,ht,ab,td,it,ed,((iff _ _ _ _).mp rd).2,last,
    (excess_iff (zfc h) dh _ _ _ _ _ (k+1)).mpr ex⟩

variable {N : Type u} [Nonempty N] {V : World N} {j : M → N}

theorem numbers (Z : SetTheory.models W.r Core.ZFC) (el : SetTheory.elementary W.r V.r j)
    (n : ℕ) : j (W.num n) = V.num n :=
  (Fix.move Z (models Z el) el (Uniform.numeral n (id : Fin 1 → Fin 1) 0) ![W.num n]).mp rfl

theorem pairs (Z : SetTheory.models W.r Core.ZFC) (el : SetTheory.elementary W.r V.r j)
    (x y) : j (W.pair x y) = V.pair (j x) (j y) :=
  (Fix.move Z (models Z el) el (Uniform.pair (0 : Fin 3) 1 2) ![x,y,W.pair x y]).mp rfl

theorem oddAnswer {P : Data M} {A L L₁} (dh : Defined W H) (h : assumptions W P A)
    (tops : indiscernibles W P H L L₁) (k : ℕ) (el : SetTheory.elementary W.r V.r j)
    {C : {B // Hierarchy V B}} (dc : Defined V C) {s t g κ b r}
    (wh : realized V (image P j) C s t (V.num k) (j L) (j L₁) g κ b)
    (fl : flat V (V.num (k+2)) κ b (V.num (k+1)) r)
    (kd : V.r κ (j P.δ)) :
    ∃ τ d η, twoBelow V η (j L) ∧ aboveOmega V κ τ ∧ V.r τ (j P.δ) ∧ Inacc V τ ∧
      Internal.Elastic V (V.num (k+2)) d ∧
      realized V (image P j) C s t (V.num k) (j L) η g τ d ∧
      V.r (Last.assertionCode V (V.num (k+1))) d ∧
      TypeRecords.Exceeds V C (j P.δ) (keep (k+1)) ⟨τ,d⟩ ⟨κ,r⟩ := by
  have Z := zfc h
  have T := models Z el
  have law : answerLaw V (j P.ω) (j P.δ) (j P.X) (j P.Y) (j P.γ) (j P.S) (j L) (j L₁)
      (j (W.num k)) (j (W.num (k+1))) (j (W.num (k+2)))
      (j (Last.assertionCode W (W.num (k+1)))) :=
    (Fix.move Z T el uAnswer ![P.ω,P.δ,P.X,P.Y,P.γ,P.S,L,L₁,W.num k,W.num (k+1),
      W.num (k+2),Last.assertionCode W (W.num (k+1))]).mp (answer dh h tops k)
  rw [Last.mapAssertion V j (pairs Z el) (numbers Z el),numbers Z el,numbers Z el,
    numbers Z el] at law
  have iff := realized_iff T dc (image P j) s t (V.num k) (j L)
  obtain ⟨sec,w⟩ := (iff _ _ _ _).mp wh
  obtain ⟨τ,d,η,ht,ab,td,it,ed,rd,last,ex⟩ := law s t g κ b r sec w fl kd
  exact ⟨τ,d,η,ht,ab,td,it,ed,(iff _ _ _ _).mpr ⟨sec,rd⟩,last,
    (excess_iff T dc _ _ _ _ _ (k+1)).mp ex⟩

theorem uRecord (n κ b : α) : U.{u} (fun W s => Internal.Record W (s n) (s κ) (s b)) := by
  unfold Internal.Record
  repeat' first | refine Uniform.legal _ _ _ | uniformLogic

theorem uBare (m τ d n κ b : α) : U.{u} (fun W s =>
    bareLower W (s m) (s τ) (s d) (s n) (s κ) (s b)) := by
  unfold bareLower initialSlots Internal.Lower Internal.labels Internal.pack
  repeat' uniformLogic

theorem lowerRead (F : modelsZF W.r) {k : ℕ} {τ d κ b}
    (lo : bareLower W (W.num (k+1)) τ d (W.num k) κ b) :
    TypeRecords.Lower W (keep k) ⟨τ,d⟩ ⟨κ,b⟩ := by
  obtain ⟨p,hp,lt,_,t,hl,mem⟩ := lo
  obtain rfl := keepCode F hp
  have l := standardLabels F k
  have eq : t = vectorCode W k (nameCode W ∘ Name.slot) :=
    vecExt F (numNat F _) hl.1 l.1 (fun i hi => ⟨_,hl.2 i hi,l.2 i hi⟩)
  subst t
  exact ⟨lt,mem⟩

def prefixLaw (W : World M) (θ δ R Γ i l n : M) :=
  ∀ q κ b, W.r q R → graphOn W.r q i → graphValue W.r Γ q (Internal.pack W n κ b) →
    Inacc W κ ∧ W.r θ κ ∧ W.r κ δ ∧ Internal.Record W n κ b ∧ inV W q κ ∧
    (∀ j x w, graphValue W.r q j (W.pair x w) → inV W w κ) ∧
    ∃ r, flat W n κ b l r ∧ Internal.Elastic W l r

theorem uPrefix : U.{u} (fun W (s : Fin 7 → _) =>
    prefixLaw W (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6)) := by
  unfold prefixLaw Internal.pack
  repeat' first | refine uRecord _ _ _ | refine Movement.uFlat _ _ _ _ _ | refine uElastic _ _ | uniformLogic

theorem evenRequest {P : Data M} {A T L L₁ R Γ} (h : assumptions W P A)
    (tree : construction W P H T L L₁ R Γ) (n k : ℕ) (el : SetTheory.elementary W.r V.r j) :
    prefixLaw V (j P.θ) (j P.δ) (j R) (j Γ) (V.num n) (V.num (k+1)) (V.num (k+2)) := by
  have Z := zfc h
  have law : prefixLaw W P.θ P.δ R Γ (W.num n) (W.num (k+1)) (W.num (k+2)) := by
    intro q κ b qr gq val
    obtain ⟨ad,r⟩ := Bounds.requestBody h tree qr gq k val
    obtain ⟨sm,old⟩ := prefixSmall h tree qr n gq val
    exact ⟨ad.2.1,ad.2.2.1,ad.2.2.2,ad.1,sm,old,r⟩
  rw [← numbers Z el n,← numbers Z el (k+1),← numbers Z el (k+2)]
  exact (Fix.move Z (models Z el) el uPrefix ![P.θ,P.δ,R,Γ,W.num n,W.num (k+1),W.num (k+2)]).mp law

def admitLaw (W : World M) (θ δ X R Γ i i' l n c : M) :=
  ∀ q κ b r τ d, W.r q R → graphOn W.r q i → graphValue W.r Γ q (Internal.pack W n κ b) →
    flat W n κ b l r → bareLower W n τ d l κ r → W.r θ τ → Internal.Elastic W n d → W.r c d →
    (Internal.Record W n τ d ∧ Inacc W τ ∧ W.r θ τ ∧ W.r τ δ) ∧
    ∀ x, W.r x X → ∃ v, Homogeneity.cut W.r v i q ∧ graphOn W.r v i' ∧
      graphValue W.r v i (W.pair x (Internal.pack W n τ d)) ∧ W.r v R

theorem uAdmit : U.{u} (fun W (s : Fin 10 → _) =>
    admitLaw W (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9)) := by
  unfold admitLaw Internal.pack Homogeneity.cut setIncl
  repeat' first
    | refine Movement.uFlat _ _ _ _ _ | refine uElastic _ _ | refine uRecord _ _ _
    | refine uBare _ _ _ _ _ _ | uniformLogic

theorem moveAdmission {P : Data M} {A T L L₁ R Γ} (h : assumptions W P A)
    (tree : construction W P H T L L₁ R Γ) (n k : ℕ) (el : SetTheory.elementary W.r V.r j) :
    admitLaw V (j P.θ) (j P.δ) (j P.X) (j R) (j Γ) (V.num n) (V.num (n+1))
      (V.num (k+1)) (V.num (k+2)) (Last.assertionCode V (V.num (k+1))) := by
  have Z := zfc h
  have law : admitLaw W P.θ P.δ P.X R Γ (W.num n) (W.num (n+1))
      (W.num (k+1)) (W.num (k+2)) (Last.assertionCode W (W.num (k+1))) := by
    intro q κ b r τ d qr gq val fl lo bd er mem
    obtain ⟨ans,app⟩ := receive h tree qr gq k val fl (lowerRead (zf h) lo) bd
      (elasticCode (zf h) er τ) mem (W.succ n)
    exact ⟨ans.1,app⟩
  rw [← numbers Z el n,← numbers Z el (n+1),← numbers Z el (k+1),← numbers Z el (k+2),
    ← Last.mapAssertion V j (pairs Z el) (numbers Z el)]
  exact (Fix.move Z (models Z el) el uAdmit ![P.θ,P.δ,P.X,R,Γ,W.num n,W.num (n+1),
    W.num (k+1),W.num (k+2),Last.assertionCode W (W.num (k+1))]).mp law

theorem finish {N Q B : Type u} [Nonempty N] [Nonempty Q] [Nonempty B]
    {I : M → N}
    {U : World N} {V : World Q} {Y : World B}
    {p : N → M} {v : Q → M} {y : B → M}
    (vp : FixedDelta.View (base W) (base U) p)
    (vv : FixedDelta.View (base W) (base V) v)
    (vy : FixedDelta.View (base W) (base Y) y)
    (G : modelsZF V.r) {j : N → B}
    (ei : SetTheory.elementary W.r U.r I)
    (el : SetTheory.elementary U.r Y.r j)
    (df : Def₂ W.r (fun x z => ∃ a, p a = x ∧ y (j a) = z))
    {P : Data M} {H : {C // Hierarchy W C}} {A T L L₁ R Γ} {q κ b r : N}
    (h : assumptions W P A) (tree : construction W P H T L L₁ R Γ)
    (n k : ℕ) (qr : U.r q (I R)) (gq : graphOn U.r q (U.num n))
    (val : graphValue U.r (I Γ) q (Internal.pack U (U.num (k+2)) κ b))
    (fl : flat U (U.num (k+2)) κ b (U.num (k+1)) r)
    (fix : ∀ i, U.r i κ → y (j i) = p i)
    {C : {D // Hierarchy Y D}}
    {τ d τ' d'} (et : y τ' = v τ) (ed : y d' = v d)
    {K} (ek : v K = p κ) (kt : V.r K τ) (ot : Inacc V τ)
    (lo : TypeRecords.Lower Y (keep (k+1)) ⟨τ',d'⟩ ⟨j κ,j r⟩)
    (elastic : Internal.Elastic V (V.num (k+2)) d)
    (last : V.r (Last.assertionCode V (V.num (k+1))) d) :
    y (j q) = p q ∧
    (∀ i x w, graphValue U.r q i (U.pair x w) → y (j w) = p w) ∧
    graphValue Y.r (j (I Γ)) (j q) (Internal.pack Y (Y.num (k+2)) (j κ) (j b)) ∧
    flat Y (Y.num (k+2)) (j κ) (j b) (Y.num (k+1)) (j r) ∧
    response Y (image P (j ∘ I)) C (Y.num (k+1)) (Y.num (k+2)) (j κ) (j r) τ' d' ∧
    ∀ x, W.r x P.X → ∃ q', Homogeneity.cut Y.r q' (Y.num n) (j q) ∧
      graphOn Y.r q' (Y.num (n+1)) ∧
      graphValue Y.r q' (Y.num n) (Y.pair (j (I x)) (Internal.pack Y (Y.num (k+2)) τ' d')) ∧
      Y.r q' (j (I R)) := by
  have Z := zfc h
  have F := zf h
  have ZU := models Z ei
  have ZY := models ZU el
  have FY : modelsZF Y.r := fun _ t => ZY _ (.inr t)
  have ej : SetTheory.elementary W.r Y.r (j ∘ I) :=
    fun φ v => (ei φ v).trans (el φ _)
  obtain ⟨ia,hθ,_,_,sm,old,_⟩ := evenRequest h tree n k ei q κ b qr gq val
  have fx := Fix.belowCritical F ZU ZY el vp vy df ia fix
  obtain ⟨val',fl'⟩ := Movement.requestImage ZU ZY el val fl
  refine ⟨fx _ sm,fun i x w g => fx _ (old i x w g),val',fl',?_⟩
  have q' : Y.r (j q) (j (I R)) := (Fix.move ZU ZY el
    (Uniform.mem (0 : Fin 2) 1) ![q,I R]).mp qr
  have gq' : graphOn Y.r (j q) (j (U.num n)) := (Fix.move ZU ZY el
    (Uniform.graph (0 : Fin 2) 1) ![q,U.num n]).mp gq
  rw [numbers ZU el] at gq'
  have mem := (Transfer.lastIff F vv _ _).mp last
  rw [← ed] at mem
  have ee := (absolute V W Z ⟨v,vv.inj⟩ vv.members (keep (k+2)) ⟨τ,d⟩ ⟨τ,d⟩).1.mp
    (elasticCode G elastic τ)
  change TypeRecords.Elastic W (⟨v τ,v d⟩ : Fields M (k+2)) at ee
  rw [← et,← ed] at ee
  have ey := (absolute Y W Z ⟨y,vy.inj⟩ vy.members (keep (k+2)) ⟨τ',d'⟩ ⟨τ',d'⟩).1.mpr ee
  have bd : Y.r (j (I P.θ)) τ' := by
    rw [← Fix.memIff vy,fix _ hθ,et]
    have hθ := (Fix.memIff vp _ _).mpr hθ
    rw [← ek] at hθ
    obtain ⟨z,hz,eq⟩ := (vv.members _ _).mp hθ
    rw [← eq,Fix.memIff vv]
    exact (TypeArchive.cardinalOfInacc ot).1.1.1 _ kt _ hz
  have last' := (Transfer.lastIff F vy _ _).mpr mem
  have low := lowerInternal FY lo
  have er := elasticInternal FY ey
  obtain ⟨ad,app⟩ := moveAdmission h tree n k ej _ _ _ _ _ _ q' gq' val' fl' low bd er last'
  have od : IsOrdinal Y.r ((j ∘ I) P.δ) := (Fix.move Z ZY ej
    (Uniform.ord (0 : Fin 1)) ![P.δ]).mp (asOrd.mpr h.1.1.1)
  refine ⟨Last.readResponse (P := image P (j ∘ I)) FY od (numMem Y (Nat.lt_succ_self _))
    (numMem Y (Nat.zero_lt_succ _)) ad er low last',fun x hx => app _ ?_⟩
  exact (Fix.move Z ZY ej (Uniform.mem (0 : Fin 2) 1) ![x,P.X]).mp hx

theorem support {δ} (Z : SetTheory.models W.r Core.ZFC) (wd : Inacc W δ)
    (e : Over W) (he : inV W e.E.graph δ) : W.r e.B.support δ := by
  have F : modelsZF W.r := fun _ h => Z _ (.inr h)
  obtain ⟨r,q,hier⟩ := cumulativeHierarchy.{u}
  have H := hier W.r F Fin.elim0
  obtain ⟨K,hK⟩ := (H.2.2.1 δ (TypeArchive.cardinalOfInacc wd).1.1).exists
  have facts := D01_09c1.stageFacts Z wd H (drel (W := W) r) hK
  have mem := (inVIff F H hK _).mp he
  rw [← e.ambient]
  exact D01_09c1.supportSmall (by rw [e.ambient]; exact F) (δ := δ) (K := K)
    (by rw [e.ambient]; exact (TypeArchive.cardinalOfInacc wd).1) (by rw [e.ambient]; exact facts) e.E
    (by rw [e.ambient]; exact mem)

/-- Keep the higher ordinal as a parameter when transferring the law.
The two input realizations are local to the receiving model. -/
def highLaw (W : World M) (ω δ X Y γ S L L₁ L₃ J₁ k l n c : M) :=
  ∀ s t g κ b r τ d η, sectionAt W ω X Y γ S k s t g →
    witnessAt W S δ k L L₁ g κ b → flat W n κ b l r → W.r κ δ →
    twoBelow W η L → aboveOmega W κ τ → W.r τ δ → witnessAt W S δ k L η g τ d →
    η = L₃ ∧ W.r η J₁ ∧ W.r c d ∧ excess W δ l n τ d κ r ∧
    ∃ x z p, initialSlots W l n p ∧ entries W S L k l g z ∧
      realizesAt W η δ n z τ d ∧ realizesAt W J₁ δ l x κ r ∧ Internal.Match W l p x z

theorem uHigh : U.{u} (fun W (s : Fin 14 → _) =>
    highLaw W (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9)
      (s 10) (s 11) (s 12) (s 13)) := by
  unfold highLaw twoBelow aboveOmega Internal.Succ initialSlots
  repeat' first
    | refine uSection _ _ _ _ _ _ _ _ _ | refine uWitness _ _ _ _ _ _ _ _
    | refine Movement.uFlat _ _ _ _ _ | refine uEntries _ _ _ _ _ _ | refine uExcess _ _ _ _ _ _ _
    | refine uRealizes _ _ _ _ _ _ | refine Uniform.matching _ _ _ _
    | refine Uniform.mem _ _ | refine Uniform.eq _ _ | refine Uniform.ord _
    | refine Uniform.domain _ | refine Uniform.inj _ _ _ | refine Uniform.get _ _ _
    | apply U.all | apply U.ex | apply U.imp | apply U.and | apply U.iff | apply U.or

theorem high {P : Data M} {H : {B // Hierarchy W B}} {A β L J L₁ L₂ L₃ J₁}
    (dh : Defined W H) (h : assumptions W P A) (sb : inV W P.S β) (db : W.r P.δ β)
    (hl : Domain W L) (bl : W.r β L) (a : Internal.Succ W L L₁)
    (a₂ : Internal.Succ W L₁ L₂) (a₃ : Internal.Succ W L₂ L₃) (lt : W.r L₃ J₁)
    (top : InternalTops W H P.δ β L J L₁ L₃ J₁) (k : ℕ) :
    highLaw W P.ω P.δ P.X P.Y P.γ P.S L L₁ L₃ J₁ (W.num k) (W.num (k+1)) (W.num (k+2))
      (Last.assertionCode W (W.num (k+1))) := by
  intro s t g κ b r τ d η sec wh fl kd ht ab td rd
  have Z := zfc h
  have F := zf h
  have re := realized_iff Z dh P s t (W.num k) L
  obtain ⟨z,x,p,ez,rz,ip,hx,mt,ex⟩ :=
    commonSlots h sb top ((re _ _ _ _).mpr ⟨sec,wh⟩) (W.succ k) fl kd
  obtain rfl := keepCode F ip
  have idη : η = L₃ := by
    obtain ⟨_,_,_,a',b',c'⟩ := ht
    obtain rfl := succEq F a a'
    obtain rfl := succEq F a₂ b'
    exact succEq F c' a₃
  subst η
  obtain ⟨_,_,_,z',kl,ln,ez',rz'⟩ := (re _ _ _ _).mpr ⟨sec,rd⟩
  obtain rfl := succEq F (W.succ k) kl
  obtain rfl := succEq F (W.succ (k+1)) ln
  obtain rfl := entriesUnique F k ez ez' rz.2.2.2.1.2.1 rz'.2.2.2.1.2.1
  obtain ⟨u,_,ku,ut⟩ := ab
  obtain ⟨d',r',ex'⟩ := ex τ rz'.1 (transOrd rz'.1.1 ku ut) td
  have ed : d' = d := setExt F fun i => Set.ext_iff.mp (r'.2.2.2.2.trans rz'.2.2.2.2.symm) i
  subst d'
  refine ⟨rfl,lt,?_,(excess_iff Z dh _ _ _ _ _ (k+1)).mpr ex',x,z,_,ip,ez,
    (realizesAt_iff Z dh _ _ _ _ _ _).mpr rz',(realizesAt_iff Z dh _ _ _ _ _ _).mpr hx,mt⟩
  exact (Last.assertion (H := H) (P := P) F (asOrd.mpr h.1.1.1) rz'
    (numMem W (Nat.lt_succ_self _)) (numMem W (Nat.zero_lt_succ _)) ez.2.2.1 ez.2.1).mpr
    ⟨transOrd hl.1 db bl,inVMono F hl.1 bl sb,ht⟩

theorem oddHigh {P : Data M} {H : {B // Hierarchy W B}} {A β L J L₁ L₂ L₃ J₁}
    (dh : Defined W H) (h : assumptions W P A) (sb : inV W P.S β) (db : W.r P.δ β)
    (hl : Domain W L) (bl : W.r β L) (a : Internal.Succ W L L₁)
    (a₂ : Internal.Succ W L₁ L₂) (a₃ : Internal.Succ W L₂ L₃) (lt : W.r L₃ J₁)
    (top : InternalTops W H P.δ β L J L₁ L₃ J₁) (k : ℕ)
    {N : Type u} [Nonempty N] {V : World N} {j : M → N}
    (el : SetTheory.elementary W.r V.r j) {C : {B // Hierarchy V B}} (dc : Defined V C)
    {s t g κ b r τ d η}
    (wh : realized V (image P j) C s t (V.num k) (j L) (j L₁) g κ b)
    (fl : flat V (V.num (k+2)) κ b (V.num (k+1)) r)
    (kd : V.r κ (j P.δ)) (ht : twoBelow V η (j L)) (ab : aboveOmega V κ τ)
    (td : V.r τ (j P.δ)) (rd : realized V (image P j) C s t (V.num k) (j L) η g τ d) :
    V.r (Last.assertionCode V (V.num (k+1))) d ∧
    TypeRecords.Exceeds V C (j P.δ) (keep (k+1)) ⟨τ,d⟩ ⟨κ,r⟩ ∧
    η = j L₃ ∧ V.r η (j J₁) ∧ ∃ x z,
      entries V (j P.S) (j L) (V.num k) (V.num (k+1)) g z ∧
      Internal.Realizes V C.val η (j P.δ) (V.num (k+2)) z τ d ∧
      Internal.Realizes V C.val (j J₁) (j P.δ) (V.num (k+1)) x κ r ∧
      Internal.Match V (V.num (k+1)) (injectionCode V (keep (k+1))) x z := by
  have Z := zfc h
  have T := models Z el
  have law : highLaw V (j P.ω) (j P.δ) (j P.X) (j P.Y) (j P.γ) (j P.S)
      (j L) (j L₁) (j L₃) (j J₁) (j (W.num k)) (j (W.num (k+1))) (j (W.num (k+2)))
      (j (Last.assertionCode W (W.num (k+1)))) :=
    (Fix.move Z T el uHigh ![P.ω,P.δ,P.X,P.Y,P.γ,P.S,L,L₁,L₃,J₁,W.num k,W.num (k+1),
      W.num (k+2),Last.assertionCode W (W.num (k+1))]).mp
      (high dh h sb db hl bl a a₂ a₃ lt top k)
  rw [Last.mapAssertion V j (pairs Z el) (numbers Z el),numbers Z el,numbers Z el,
    numbers Z el] at law
  have re := realized_iff T dc (image P j) s t (V.num k) (j L)
  obtain ⟨sec,w⟩ := (re _ _ _ _).mp wh
  obtain ⟨eq,lt',last,ex,x,z,p,ip,ent,rτ,rκ,mt⟩ :=
    law s t g κ b r τ d η sec w fl kd ht ab td ((re _ _ _ _).mp rd).2
  obtain rfl := keepCode (fun _ t => T _ (.inr t)) ip
  exact ⟨last,(excess_iff T dc _ _ _ _ _ (k+1)).mp ex,eq,lt',x,z,ent,
    (realizesAt_iff T dc _ _ _ _ _ _).mp rτ,(realizesAt_iff T dc _ _ _ _ _ _).mp rκ,mt⟩

end Canonical

namespace Strength
open ExtenderTruth

omit [Nonempty M] in
theorem present {B : Base M M} {E : Short B} (fr : Fragment B)
    {ρ : ExtenderTruth.Rep B → Ordinal.{0}} {i I}
    (S : SeedOrdinal.Conclusions E ρ i I) (x : M) :
    Iteration.Present E x ↔ Factor.Present E ρ I x := by
  constructor
  · rintro ⟨J,y,hJ,hy⟩
    refine ⟨name E ρ y,?_⟩
    rintro ⟨_,z,rfl⟩
    change edge E ρ (name E ρ z) (name E ρ y) ↔ _
    rw [member fr,hy]
    apply exists_congr
    intro a
    apply and_congr_right
    intro _
    change _ ↔ name E ρ z = name E ρ (I,a)
    have eq : name E ρ (J,a) = name E ρ (I,a) := by
      rw [same fr,eqIff fr]
      exact (bigTrue E).mono fun w _ => (hJ _).trans (S.identity _).symm
    rw [← eq,same fr]
  · rintro ⟨⟨_,y,rfl⟩,hy⟩
    refine ⟨I,y,S.identity,fun z => ?_⟩
    rw [← member fr E ρ]
    exact (hy (name E ρ z)).trans (exists_congr fun a => and_congr_right fun _ =>
      same fr E ρ z (I,a))

theorem missing (Z : SetTheory.models W.r Core.ZFC) (e : Over W)
    (st : ExactStrength W e e.B.support) :
    Iteration.Missing e.E.toShort e.B.support ∧
    ∀ d, e.B.r d e.B.support → ¬ Iteration.Missing e.E.toShort d := by
  have ZB : SetTheory.models e.B.r Core.ZFC := e.ambient.symm ▸ Z
  have F : modelsZF e.B.r := fun _ t => ZB _ (.inr t)
  let ρ : ExtenderTruth.Rep e.B → Ordinal.{0} := fun _ => 0
  have fr := (classUltrapower.{u,0} (D01_09c4.ub e) ZB e.E.toShort e.E.graph e.E.codes).1
  obtain ⟨N,j,c,real⟩ := D01_09c1.realizes (D01_09c4.ub e) ZB e.E ρ
  obtain ⟨f,i,hf,hi,_⟩ := (ultrapower fr e.E.toShort ρ).embedding
  obtain ⟨I,S⟩ := SeedOrdinal.seeds fr e.E.toShort ρ f i hf hi
  have iff (x : M) (sub : setIncl e.B.r x e.B.support) :
      Iteration.Present e.E.toShort x ↔ ∃ a b, Image W e a b ∧ W.r x b :=
    (present fr S x).trans ((D01_09c1.presentIff F real S sub).trans
      (D01_09c3.present (E := e) Z real x).symm)
  obtain ⟨ord,below,x,hx,no⟩ := st
  rw [← e.ambient] at hx ord
  constructor
  · exact ⟨x,hx,fun h => no ((iff x hx).mp h)⟩
  · rintro d hd ⟨z,hz,nz⟩
    apply nz
    apply (iff z (fun t ht => SeedOrdinal.transitive ord d hd t (hz t ht))).mpr
    rw [e.ambient] at hd hz
    exact below d hd z hz

open private power memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realOmegaSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize
theorem inaccessible {S : Iteration.Stage.{u}} (V : World S.X) (vr : V.r = S.r)
    (Z : SetTheory.models V.r Core.ZFC) {k} (ia : Inacc V k) :
    Iteration.Inaccessible S k := by
  have H : modelsZF V.r := fun _ h => Z _ (.inr h)
  have ac := Z _ (.inl rfl)
  obtain ⟨r,q,hier⟩ := cumulativeHierarchy.{u}
  have hh := hier V.r H Fin.elim0
  have ok := (TypeArchive.cardinalOfInacc ia).1
  obtain ⟨K,hK⟩ := (hh.2.2.1 k ok.1).exists
  have facts := D01_09c1.stageFacts Z ia hh (drel (W := V) r) hK
  unfold Iteration.Inaccessible
  rw [← vr]
  let _ := Core.interpret V.r
  simp only [Inacc,Core.satisfies,Core.stronglyInaccessible,Core.uncountableRegular,
    FirstOrder.Language.Formula.realize_inf] at ia
  obtain ⟨inf,reg⟩ := (cofinalRealize V.r (fun _ => k) () ()).2.2.mp ia.1.1
  obtain ⟨ini,o,ho,so⟩ := (sizeRealize V.r (fun _ => k) () ()).2.2.2.mp inf
  refine ⟨asOrd.mpr ini.1,?_,?_,?_⟩
  · have h := ia.1.2
    simp only [Core.bex,existClause,FirstOrder.Language.Formula.realize_inf,memReal,
      realOmegaSet,Option.elim] at h
    obtain ⟨w,hw,ow⟩ := h
    exact ⟨w,ow,hw⟩
  · intro d hd f hf into
    obtain ⟨b,hb,bound⟩ := shortSequenceBound V.r H ac k o ini ho so reg d f hd hf
      (fun x y h => into x y ((hf.1.1 x).mpr ⟨y,h⟩) h)
    exact ⟨b,hb,fun i y _ h => bound i y h⟩
  · rintro d hd ⟨f,hf,into,inj⟩
    obtain ⟨p,hp⟩ := power H d
    apply D01_09c1.noCover H ini facts (facts.closed.pow (facts.incl d hd) hp)
    exact ⟨f,hf,fun x y h => (hp y).mpr (into x y ((hf.1.1 x).mpr ⟨y,h⟩) h),
      fun x y z h g => inj x y z ((hf.1.1 x).mpr ⟨z,h⟩) ((hf.1.1 y).mpr ⟨z,g⟩) h g⟩

theorem nice {S P T : Iteration.Stage.{u}} (V : World S.X) (vr : V.r = S.r)
    (Z : SetTheory.models V.r Core.ZFC) (e : Over V)
    (ia : Inacc V e.B.support) (st : ExactStrength V e e.B.support)
    (f : Iteration.Active S P T) (eq : ChangeBase.supplier f.B = e.B)
    (he : HEq f.E e.E) : f.Nice := by
  have supp : f.B.support = e.B.support := congrArg Base.support eq
  refine ⟨inaccessible V vr Z (supp.symm ▸ ia),?_⟩
  rw [← f.supply]
  let law := fun (B : Base S.X S.X) (E : Extender B) =>
    Iteration.Missing E.toShort B.support ∧
      ∀ d, B.r d B.support → ¬ Iteration.Missing E.toShort d
  change law (ChangeBase.supplier f.B) f.E
  have transport {B C : Base S.X S.X} (E : Extender B) (G : Extender C)
      (h : B = C) (g : HEq E G) : law C G → law B E := by
    subst C
    cases eq_of_heq g
    exact id
  exact transport _ _ eq he (missing Z e st)

omit [Nonempty M] in
theorem graphEq {B C : Base M M} {E : Extender B} {G : Extender C}
    (h : B = C) (g : HEq E G) : E.graph = G.graph := by
  subst C
  cases eq_of_heq g
  rfl

end Strength

namespace Return
open FixedDelta Iteration DomainCopy

theorem viewWorld {S : Iteration.Stage.{u}} {p : S.X → M}
    (h : View (base W) S p) (U : World S.X) (r : U.r = S.r) :
    View (base W) (base U) p := by
  refine ⟨h.inj,?_⟩
  intro x z
  change W.r z (p x) ↔ ∃ a, U.r a x ∧ p a = z
  rw [r]
  exact h.members x z

theorem rootFlat (Z : SetTheory.models W.r Core.ZFC) {P : Data M}
    (D : ThroughOdd W P 0) (U : World (D.t.M 0).X) (V : World (D.t.M 1).X)
    (ur : U.r = (D.t.M 0).r) (vr : V.r = (D.t.M 1).r)
    {k : ℕ} {κ b K B r} (ek : D.p 1 K = D.p 0 κ) (eb : D.p 1 B = D.p 0 b)
    (fl : flat U (U.num (k+2)) κ b (U.num (k+1)) r) :
    ∃ r', D.p 0 r = D.p 1 r' ∧ flat V (V.num (k+2)) K B (V.num (k+1)) r' := by
  have ei : SetTheory.elementary W.r U.r (D.j 0) := by
    rw [ur]
    exact D.elem 0 (by decide)
  have ej : SetTheory.elementary W.r V.r (D.j 1) := by
    rw [vr]
    exact D.elem 1 (by decide)
  have left (x) : D.j 0 (D.p 0 x) = x := (D.view 0 (by decide)).inj (D.root _)
  have right (x) : D.j 1 (D.p 1 x) = x := (D.view 1 (by decide)).inj (D.duplicate _)
  have original : flat W (W.num (k+2)) (D.p 0 κ) (D.p 0 b) (W.num (k+1)) (D.p 0 r) := by
    apply (Fix.move Z (Canonical.models Z ei) ei (Movement.uFlat (0 : Fin 5) 1 2 3 4)
      ![W.num (k+2),D.p 0 κ,D.p 0 b,W.num (k+1),D.p 0 r]).mpr
    change flat U (D.j 0 (W.num (k+2))) (D.j 0 (D.p 0 κ)) (D.j 0 (D.p 0 b))
      (D.j 0 (W.num (k+1))) (D.j 0 (D.p 0 r))
    simpa only [Canonical.numbers Z ei,left] using fl
  rw [← ek,← eb] at original
  have moved : flat V (D.j 1 (W.num (k+2))) (D.j 1 (D.p 1 K)) (D.j 1 (D.p 1 B))
      (D.j 1 (W.num (k+1))) (D.j 1 (D.p 0 r)) :=
    (Fix.move Z (Canonical.models Z ej) ej (Movement.uFlat (0 : Fin 5) 1 2 3 4)
      ![W.num (k+2),D.p 1 K,D.p 1 B,W.num (k+1),D.p 0 r]).mp original
  exact ⟨D.j 1 (D.p 0 r),(D.duplicate _).symm,by simpa only [Canonical.numbers Z ej,right] using moved⟩

end Return

namespace Install
open FixedDelta Iteration

/-- Collect a stage and both of its coordinate maps so that a change of index
transports all three simultaneously. -/
structure Vertex (M : Type u) where
  stage : Iteration.Stage.{u}
  p : stage.X → M
  j : M → stage.X

variable {P : Data M} {n : ℕ}

def vertex (D : ThroughOdd W P n) (i : ℕ) : Vertex M := ⟨D.t.M i,D.p i,D.j i⟩

structure Valid (W : World M) (P : Data M) (v : Vertex M) : Prop where
  view : View (base W) v.stage v.p
  elem : SetTheory.elementary W.r v.stage.r v.j
  classes : Def₂ W.r (fun x z => v.p (v.j x) = z)
  domain : Reflection.D W.r (fun s : Unit → M => ∃ x, v.p x = s ())
  delta : v.p (v.j P.δ) = P.δ

structure Edge (W : World M) (P : Data M) (s p t : Vertex M)
    {i k : ℕ} (e : Step i k s.stage p.stage t.stage) : Prop where
  coherent : ∀ x, e.map (p.j x) = t.j x
  pads : e.data = none → ∀ x, t.p (e.map x) = p.p x
  active : ∀ f, e.data = some f →
    RealStep (V := base W) f s.p p.p t.p ∧
    W.r P.θ (s.p f.B.κ) ∧ W.r (s.p f.B.support) P.δ ∧
    Def₂ W.r (fun x z => ∃ a, p.p a = x ∧ t.p (f.map a) = z)
  nice : ∀ f, e.data = some f → f.Nice

theorem parentLe {i k : ℕ} {S B T : Iteration.Stage.{u}} (e : Step i k S B T) :
    k ≤ i := by
  cases e with
  | pad => exact le_rfl
  | use h _ => exact h

theorem padParent {i k : ℕ} {S B T : Iteration.Stage.{u}} (e : Step i k S B T)
    (h : e.data = none) : i = k := by
  cases e with
  | pad => rfl
  | use => contradiction

omit [Nonempty M] in
theorem padVertex {i k : ℕ} (s p t : Vertex M)
    (e : Step i k s.stage p.stage t.stage) (h : e.data = none)
    (ch : ∀ x, t.p (e.map x) = p.p x) (co : ∀ x, e.map (p.j x) = t.j x) : t = p := by
  cases s; cases p; cases t
  cases e with
  | pad =>
    simp only [Step.map, id_eq] at ch co
    rw [funext ch,funext co]
  | use => contradiction

theorem duplicate (D : ThroughOdd W P n) : vertex D 1 = vertex D 0 := by
  have h : 0 < 2*n+1 := by omega
  have eq := padVertex (vertex D 0) (vertex D (D.t.parent 0)) (vertex D 1)
    (D.t.step 0 h) (D.pad h) (D.history.1.pads 0 h (D.pad h)) (D.coherent 0 h)
  rwa [← padParent (D.t.step 0 h) (D.pad h)] at eq

def Mark {i k : ℕ} (s : Vertex M) {B T : Iteration.Stage.{u}}
    (e : Step i k s.stage B T) (x z : M) :=
  ∃ f, e.data = some f ∧ s.p f.B.κ = x ∧ s.p f.B.support = z

def Prior (n : ℕ) := if n = 0 then 1 else 2*n

variable (D : ThroughOdd W P n) {Y : Iteration.Stage.{u}}
    (f : Active (D.t.M (2*n+1)) (D.t.M (2*n)) Y) (y : Y.X → M)

def next : Vertex M := ⟨Y,y,f.map ∘ D.j (2*n)⟩

def nodes (i : ℕ) := if i ≤ 2*n+1 then vertex D i else next D f y

def parent (i : ℕ) := if i < 2*n+1 then D.t.parent i else Prior n

theorem old (i : ℕ) (h : i ≤ 2*n+1) : nodes D f y i = vertex D i := ite_eq_left h

theorem last : nodes D f y (2*n+2) = next D f y := ite_eq_right (by omega)

theorem pred : nodes D f y (parent D (2*n+1)) = vertex D (2*n) := by
  rw [parent,ite_eq_right (lt_irrefl _),Prior]
  split
  · subst n
    rw [old _ _ _ _ (by omega)]
    exact duplicate D
  · exact old _ _ _ _ (by omega)

theorem oldEdge (i : ℕ) (h : i < 2*n+1) :
    Edge W P (vertex D i) (vertex D (D.t.parent i)) (vertex D (i+1)) (D.t.step i h) := by
  exact ⟨D.coherent i h,D.history.1.pads i h,fun a ha => D.steps i a ⟨h,ha⟩,
    fun a ha => D.nice.1 i a ⟨h,ha⟩⟩

theorem edges
    (r : RealStep (V := base W) f (D.p (2*n+1)) (D.p (2*n)) y)
    (nf : f.Nice)
    (lo : W.r P.θ (D.p (2*n+1) f.B.κ)) (hi : W.r (D.p (2*n+1) f.B.support) P.δ)
    (df : Def₂ W.r (fun x z => ∃ a, D.p (2*n) a = x ∧ y (f.map a) = z))
    (i : ℕ) (h : i < 2*(n+1)) :
    ∃ e : Step i (parent D i) (nodes D f y i).stage (nodes D f y (parent D i)).stage
        (nodes D f y (i+1)).stage,
      Edge W P (nodes D f y i) (nodes D f y (parent D i)) (nodes D f y (i+1)) e ∧
      (∀ a : i < 2*n+1, HEq e (D.t.step i a) ∧
        ∀ x z, Mark (nodes D f y i) e x z ↔ Mark (vertex D i) (D.t.step i a) x z) ∧
      (i = 2*n+1 →
        (∃ c, e.data = some c ∧ HEq c f ∧ HEq c.map f.map) ∧
        ∀ x z, Mark (nodes D f y i) e x z ↔
          D.p (2*n+1) f.B.κ = x ∧ D.p (2*n+1) f.B.support = z) := by
  by_cases a : i < 2*n+1
  · have le := parentLe (D.t.step i a)
    have pi : parent D i = D.t.parent i := ite_eq_left a
    rw [pi,old _ _ _ i (by omega),old _ _ _ (D.t.parent i) (by omega),
      old _ _ _ (i+1) (by omega)]
    exact ⟨_,oldEdge D i a,fun _ => ⟨HEq.rfl, fun _ _ => Iff.rfl⟩,
      fun eq => (a.ne eq).elim⟩
  have eq : i = 2*n+1 := by omega
  subst i
  rw [pred,old _ _ _ _ le_rfl,last]
  have le : parent D (2*n+1) ≤ 2*n+1 := by
    rw [parent,ite_eq_right (lt_irrefl _),Prior]
    split <;> omega
  refine ⟨.use le f,⟨fun _ => rfl,fun e => by contradiction,?_,?_⟩,
    fun a' => (a a').elim,fun _ => ⟨⟨f,rfl,HEq.rfl,HEq.rfl⟩,?_⟩⟩
  · intro c hc
    obtain rfl := Option.some.inj hc
    exact ⟨r,lo,hi,df⟩
  · intro c hc
    obtain rfl := Option.some.inj hc
    exact nf
  · intro x z
    constructor
    · rintro ⟨c,eq,hk,hs⟩
      obtain rfl := Option.some.inj eq
      exact ⟨hk,hs⟩
    · exact fun h => ⟨f,rfl,h⟩

theorem stepMap {i k : ℕ} {S B T : Iteration.Stage.{u}} (e : Step i k S B T)
    (b : Active S B T) (h : e.data = some b) : e.map = b.map := by
  cases e with
  | pad => contradiction
  | use _ c =>
    obtain rfl := Option.some.inj h
    rfl

theorem codes {A} (h : assumptions W P A) (C : Prefix W P n) (i) (hi : i ≤ 2*n) :
    Restrictions (base W) (base W) id (C.p i ∘ C.j i) := by
  apply Classes.restrictions (zf h)
  · refine ⟨Function.injective_id,fun x z => ?_⟩
    change W.r z x ↔ ∃ y, W.r y x ∧ y = z
    simp
  intro α j k
  simp only [id_eq,exists_eq_left,Function.comp_apply]
  exact C.classes i hi j k

theorem ordinals {A} (h : assumptions W P A) (C : Prefix W P n)
    (H : PrefixAgreement.Rounds W C.t C.p) (i : ℕ) (hi : i ≤ 2*n) :
    ∀ x, W.r x P.θ ∨ x = P.θ → C.p i (C.j i x) = x := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => exact fun x _ => C.root x
    | succ i =>
      let e := C.t.step i hi
      have pk : C.t.parent i ≤ i := parentLe e
      intro x hx
      have fix := ih _ (Nat.lt_succ_of_le pk) (by omega) x hx
      rw [← C.coherent i hi]
      cases he : e.data with
      | none => exact (H.1.pads i hi he _).trans fix
      | some c =>
        have atc : C.t.At i c := ⟨hi,he⟩
        obtain ⟨real,theta,sd,_⟩ := C.steps i c atc
        have ok := ordMember (ordMember h.1.1.1 sd) (real.supplier.mem.mpr
          (show (C.t.M i).r c.B.κ c.B.support by rw [← c.supply]; exact c.B.lt))
        rw [stepMap _ _ he]
        apply Eq.trans _ fix
        apply Fix.seedFix c real
        rw [← real.parent.mem,real.cut,fix]
        exact hx.elim (fun u => ok.1 _ theta _ u) (fun u => u.symm ▸ theta)

theorem fixed {A} (h : assumptions W P A) (C : Prefix W P n)
    (H : PrefixAgreement.Rounds W C.t C.p) (i) (hi : i ≤ 2*n)
    (θ') (s : Internal.Succ W P.θ θ') (x) (hx : inV W x θ') : C.p i (C.j i x) = x := by
  have F := zf h
  have bd : bounds W P := h.2.2.2.2.2.2.2.2.2
  obtain ⟨r,l,hier⟩ := cumulativeHierarchy.{u}
  have hh := hier W.r F Fin.elim0
  obtain ⟨K,hK⟩ := (hh.2.2.1 θ' (asOrd.mp hx.1)).exists
  obtain ⟨b,hb⟩ := (hh.1.1 x).exists
  have bt := ((hh.2.2.2.1 _ _ hK).2.2.2.2.2 _ _ hb).mp ((inVIff F hh hK x).mp hx)
  exact rootLow (C.view i hi) F (C.elem i hi) (codes h C i hi) h.1.1.1 bd.2.2.2.1
    (ordinals h C H i hi) hh (D01_09c2.drel (W := W) r) hb ((s b).mp bt)

theorem validVertices (r : RealStep (V := base W) f (D.p (2*n+1)) (D.p (2*n)) y)
    (F : modelsZF W.r)
    (df : Def₂ W.r (fun x z => ∃ a, D.p (2*n) a = x ∧ y (f.map a) = z))
    (dy : Reflection.D W.r (fun s : Unit → M => ∃ a, y a = s ()))
    (δ : y (f.map (D.j (2*n) P.δ)) = P.δ)
    (el : SetTheory.elementary (D.t.M (2*n)).r Y.r f.map)
    (i : ℕ) : Valid W P (nodes D f y i) := by
  unfold nodes
  split
  · rename_i hi
    exact ⟨D.view i hi,D.elem i hi,D.classes i hi,D.domains i hi,D.delta i hi⟩
  · have le := Nat.le_succ (2*n)
    exact ⟨r.target,fun φ w => (D.elem _ le φ w).trans (el φ _),
      (Classes.composite F r.parent (D.classes _ le) df).1,dy,δ⟩

omit [Nonempty M] in
theorem vertexEq {v w : Vertex M} (h : v = w) :
    v.stage = w.stage ∧ HEq v.p w.p ∧ HEq v.j w.j := by
  subst w
  exact ⟨rfl,HEq.rfl,HEq.rfl⟩

theorem install {A} (h : assumptions W P A)
    (r : RealStep (V := base W) f (D.p (2*n+1)) (D.p (2*n)) y)
    (nf : f.Nice)
    (lo : W.r P.θ (D.p (2*n+1) f.B.κ)) (hi : W.r (D.p (2*n+1) f.B.support) P.δ)
    (df : Def₂ W.r (fun x z => ∃ a, D.p (2*n) a = x ∧ y (f.map a) = z))
    (dy : Reflection.D W.r (fun s : Unit → M => ∃ a, y a = s ()))
    (δ : y (f.map (D.j (2*n) P.δ)) = P.δ)
    (el : SetTheory.elementary (D.t.M (2*n)).r Y.r f.map)
    (inc : ∀ j c, D.t.At j c → W.r (D.p j c.B.support) (D.p (2*n+1) f.B.support))
    (jump : ∀ c, D.t.At (2*n) c → W.r (D.p (2*n+1) f.B.κ) (D.p (2*n) c.B.support)) :
    ∃ C : Prefix W P (n+1), Extended D f y C := by
  have valid := validVertices D f y r (zf h) df dy δ el
  choose e data using edges D f y r nf lo hi df
  let v := nodes D f y
  let t : FiniteTree.{u} (2*(n+1)) := ⟨fun i => (v i).stage,parent D,e⟩
  let p : ∀ i, (t.M i).X → M := fun i => (v i).p
  let j : ∀ i, M → (t.M i).X := fun i => (v i).j
  have root : ∀ x, p 0 (j 0 x) = x := by
    change ∀ x, (nodes D f y 0).p ((nodes D f y 0).j x) = x
    rw [old _ _ _ _ (by omega)]
    exact D.root
  have pars (i) (a : i < 2*n+1) : t.parent i = D.t.parent i := ite_eq_left a
  have par : t.parent (2*n+1) = Prior n := ite_eq_right (lt_irrefl _)
  have forward (i) (a : i < 2*n+1) (c) (hc : t.At i c) :
      ∃ d, D.t.At i d ∧ D.p i d.B.κ = p i c.B.κ ∧ D.p i d.B.support = p i c.B.support := by
    obtain ⟨b,hb⟩ := hc
    obtain ⟨d,hd,hk,hs⟩ := ((data i b).2.1 a).2 _ _ |>.mp ⟨c,hb,rfl,rfl⟩
    exact ⟨d,⟨a,hd⟩,hk,hs⟩
  have reverse (i) (a : i < 2*n+1) (d) (hd : D.t.At i d) :
      ∃ c, t.At i c ∧ p i c.B.κ = D.p i d.B.κ ∧ p i c.B.support = D.p i d.B.support := by
    have b : i < 2*(n+1) := by omega
    obtain ⟨c,hc,hk,hs⟩ := ((data i b).2.1 a).2 _ _ |>.mpr ⟨d,hd.choose_spec,rfl,rfl⟩
    exact ⟨c,⟨b,hc⟩,hk,hs⟩
  have final (c) (hc : t.At (2*n+1) c) :
      D.p (2*n+1) f.B.κ = p (2*n+1) c.B.κ ∧
      D.p (2*n+1) f.B.support = p (2*n+1) c.B.support :=
    (((data _ hc.choose).2.2 rfl).2 _ _).mp ⟨c,hc.choose_spec,rfl,rfl⟩
  obtain ⟨c,hc,ec,em⟩ := ((data (2*n+1) (by omega)).2.2 rfl).1
  have ct : t.At (2*n+1) c := ⟨by omega,hc⟩
  have acts : ∀ i, i < 2*(n+1) → ((∃ b, t.At i b) ↔ 0 < i) := by
    intro i a
    by_cases b : i < 2*n+1
    · rw [← D.history.2 i b]
      constructor
      · rintro ⟨d,hd⟩
        obtain ⟨g,hg,_⟩ := forward i b d hd
        exact ⟨g,hg⟩
      · rintro ⟨d,hd⟩
        obtain ⟨g,hg,_⟩ := reverse i b d hd
        exact ⟨g,hg⟩
    have eq : i = 2*n+1 := by omega
    subst i
    exact iff_of_true ⟨c,ct⟩ (by omega)
  have act (i) (d) (hd : t.At i d) :=
    (data i hd.choose).1.active d hd.choose_spec
  have hist : PrefixAgreement.History W t p := by
    refine ⟨fun x => ⟨j 0 x,root x⟩,fun i _ => (valid i).view,
      fun i _ => Canonical.models (zfc h) (valid i).elem,fun i _ => (valid i).domain,
      fun i a => (data i a).1.pads,fun i d hd => (act i d hd).1,
      fun i d hd => (data i hd.choose).1.nice d hd.choose_spec,
      fun i d hd => Presentation.names d (act i d hd).1 (act i d hd).2.2.2,?_,?_⟩
    · intro i k ik b d hb hd
      have kl : k < 2*(n+1) := hd.choose
      obtain ⟨b',hb',_,es⟩ := forward i (by omega) b hb
      rw [← es]
      by_cases a : k < 2*n+1
      · obtain ⟨d',hd',_,et⟩ := forward k a d hd
        rw [← et]
        exact D.history.1.increasing _ _ ik b' d' hb' hd'
      have eq : k = 2*n+1 := by omega
      subst k
      rw [← (final _ hd).2]
      exact inc i b' hb'
    · intro k d hd lt
      have kl : k < 2*(n+1) := hd.choose
      by_cases a : k < 2*n+1
      · obtain ⟨d',hd',ek,_⟩ := forward k a d hd
        rw [← ek]
        rw [pars k a] at lt ⊢
        obtain ⟨i,pi,ik,b,hb,first,m⟩ := D.history.1.jump k d' hd' lt
        obtain ⟨b',hb',_,es⟩ := reverse i (by omega) b hb
        refine ⟨i,pi,ik,b',hb',?_,by rw [es]; exact m⟩
        intro l pl li u hu
        obtain ⟨u',hu',_⟩ := forward l (by omega) u hu
        exact first l pl li u' hu'
      have eq : k = 2*n+1 := by omega
      subst k
      rw [← (final d hd).1]
      rw [par,Prior] at lt ⊢
      split at lt
      · omega
      rename_i hn
      rw [ite_eq_right hn]
      obtain ⟨b,hb⟩ := D.active (2*n) (by omega) (by omega)
      obtain ⟨b',hb',_,es⟩ := reverse (2*n) (by omega) b hb
      exact ⟨2*n,le_rfl,by omega,b',hb',fun l pl lt => (Nat.not_lt.mpr pl lt).elim,
        by rw [es]; exact jump b hb⟩
  obtain ⟨nice,marked,_⟩ := PrefixAgreement.presentation W (zfc h) t p hist
  have pad : ∀ a, (t.step 0 a).data = none := by
    intro a
    cases h0 : (t.step 0 a).data with
    | none => rfl
    | some b => exact (Nat.lt_irrefl 0 ((acts 0 a).mp ⟨b,a,h0⟩)).elim
  let C : Prefix W P (n+1) := ⟨t,p,j,hist.view,root,fun i _ => (valid i).elem,
    fun i _ => (valid i).classes,hist.domain,nice,marked,pad,fun i z a => (acts i a).mpr z,
    act,fun i a => (data i a).1.coherent,fun i _ => (valid i).delta⟩
  have rounds : PrefixAgreement.Rounds W C.t C.p := ⟨hist,acts⟩
  have endEq := vertexEq (last D f y)
  refine ⟨C,rounds,fun i a => (vertexEq (old D f y i a)).1,
    fun i a => (vertexEq (old D f y i a)).2.1,fun i a => (vertexEq (old D f y i a)).2.2,
    pars,fun i a => ((data i (by omega)).2.1 a).1,par,endEq.1,endEq.2.1,endEq.2.2,
    ⟨c,ct,ec,em⟩,fun i a => codes h C i (by omega),fun i a => fixed h C rounds i (by omega)⟩

end Install

namespace Return
open FixedDelta Iteration DomainCopy

private theorem allChoices {X : Type u} {eligible finish : X → X → X → Prop}
    (existsChoice : ∃ τ d η, eligible τ d η)
    (all : ∀ τ d η, eligible τ d η → finish τ d η) :
    (∃ τ d η, eligible τ d η ∧ finish τ d η) ∧ ∀ τ d η, eligible τ d η → finish τ d η := by
  obtain ⟨τ,d,η,h⟩ := existsChoice
  exact ⟨⟨τ,d,η,h,all τ d η h⟩,all⟩

set_option maxHeartbeats 4000000 in
/-- Use the duplicate root at round zero. At a positive round, the previous
support gap gives agreement on the restriction to the common slots. -/
theorem withHistory (agree : EvenFlat.agreementExpected.{u})
    (applyOver : EvenCollapse.applicationExpected.{u}) :
    PC2D1.FND06.EvenRound.Expected.extendWithHistory.{u} := by
  intro M _ W P H dh A h T L L₁ R Γ _ tops tree n k D
  dsimp only
  intro U V ur vr G dg q κ b K B s t g qr gq val ek eb gap wh
  have Z := zfc h
  have F := zf h
  have vp := viewWorld (D.view (2*n) (Nat.le_succ _)) U ur
  have vv := viewWorld (D.view (2*n+1) le_rfl) V vr
  have ei : SetTheory.elementary W.r U.r (D.j (2*n)) := by
    rw [ur]
    exact D.elem _ (Nat.le_succ _)
  have ej : SetTheory.elementary W.r V.r (D.j (2*n+1)) := by
    rw [vr]
    exact D.elem _ le_rfl
  have ZU := Canonical.models Z ei
  have ZV := Canonical.models Z ej
  obtain ⟨ik,hθ,hd,recb,_,_,r,fl,el⟩ := Canonical.evenRequest h tree n k ei _ _ _ qr gq val
  obtain ⟨lo,hi⟩ := Bounds.interval h vp ei (D.classes _ (Nat.le_succ _))
    (D.delta _ (Nat.le_succ _)) hθ hd
  have sameFlat : ∃ r', D.p (2*n) r = D.p (2*n+1) r' ∧
      flat V (V.num (k+2)) K B (V.num (k+1)) r' := by
    cases n with
    | zero => exact rootFlat Z D U V ur vr ek eb fl
    | succ m => exact agree W P A h _ k D (Nat.succ_pos m) U V ur vr κ b K B r ik recb ek eb gap fl
  obtain ⟨r',eq,fl'⟩ := sameFlat
  have er := (Transfer.elasticIff (fun _ t => ZU _ (.inr t)) Z vp _ _).mp el
  rw [eq] at er
  have er' := (Transfer.elasticIff (fun _ t => ZV _ (.inr t)) Z vv _ _).mpr er
  have kd : V.r K (D.j (2*n+1) P.δ) := by
    rw [vr,← Marks.mem (D.view _ le_rfl),ek,D.delta _ le_rfl]
    exact hi
  refine ⟨r,r',fl,eq,fl',er',?_⟩
  apply allChoices
  · obtain ⟨τ,d,η,ht,ab,td,it,ed,rd,_⟩ := Canonical.oddAnswer dh h tops k ej dg wh fl' kd
    exact ⟨τ,d,η,ht,ab,td,it,ed,rd⟩
  intro τ d η eligible
  obtain ⟨ht,ab,td,it,ed,rd⟩ := eligible
  obtain ⟨β,C₀,J,l₀,L₂,L₃,J₁,ob,db,dc₀,sc,cb,hl,hj,bl,lj,hg,lg,gj,a,a₂,a₃,j₁,lt,htop⟩ := tops
  obtain ⟨last,ex,high⟩ := Canonical.oddHigh dh h (inVMono F ob cb sc) db hl bl a a₂ a₃ lt
    htop k ej dg wh fl' kd ht ab td rd
  refine ⟨⟨β,C₀,J,l₀,L₂,L₃,J₁,ob,db,dc₀,sc,cb,hl,hj,bl,lj,hg,lg,gj,a,a₂,a₃,j₁,lt,htop,high⟩,
    ex,?_⟩
  obtain ⟨m,prev,md⟩ := Marks.previousBound D h
  obtain ⟨_,t₀,pl,e,ev,crit,bs,ls,ia,st,a',ch⟩ :=
    supply_conditional V ZV G (k+1) _ K r' τ d _ m (keepInitial (fun _ t => ZV _ (.inr t)) _)
      er' ex td (by rw [vr]; exact md)
  have ts : aboveOmega V τ e.B.support := ⟨t₀,pl.1,pl.2.1,ls⟩
  have idelta : Inacc V (D.j (2*n+1) P.δ) := (Fix.move Z ZV ej
    (Uniform.inaccessible (0 : Fin 1)) ![P.δ]).mp (WoodinSize.size W.r Z _ h.1).1
  have top : W.r (D.p (2*n+1) e.B.support) P.δ := by
    rw [← D.delta (2*n+1) le_rfl,Marks.mem (D.view _ le_rfl),← vr]
    exact Canonical.support ZV idelta e ev
  have bot : W.r P.θ (D.p (2*n+1) e.B.κ) := by rwa [crit,ek]
  have inc := Marks.increases D h prev (by rw [← vr]; exact bs) top
  have jump := Marks.jumpBound D U ur (show D.p (2*n+1) e.B.κ = D.p (2*n) κ by rwa [crit]) gap
  have bound (j c) (hc : D.t.At j c) :=
    Marks.compare (D.view j (Nat.le_of_lt hc.choose)) (D.view _ le_rfl) (inc j c hc)
  have mark (c) (hc : D.t.At (2*n) c) :=
    Marks.compare (D.view _ le_rfl) (D.view _ (Nat.le_succ _)) (jump c hc)
  obtain ⟨Y,f,y,real,be,ee,cut,df,dy,fixδ,S,seed,l,u,tl,tu,common,baseU⟩ :=
    applyOver W P A h n D U V ur vr κ e ik (by rwa [crit]) gap ev ia st bot top bound
  have nice := Strength.nice V vr ZV e ia st f be ee
  have fg : f.E.graph = e.E.graph := Strength.graphEq be ee
  have fk : f.B.κ = e.B.κ := congrArg Base.κ be
  have fs : f.B.support = e.B.support := congrArg Base.support be
  have elem : SetTheory.elementary (D.t.M (2*n)).r Y.r f.map :=
    Iteration.elementary (Iteration.Step.use (n := 0) le_rfl f)
  have rest := (Classes.composite F real.parent (D.classes _ (Nat.le_succ _)) df).2
  have ZY : SetTheory.models Y.r Core.ZFC := Canonical.models (by rwa [← ur]) elem
  obtain ⟨B',br⟩ := D01_09c3.worldOf (r := Y.r) (fun _ t => ZY _ (.inr t))
  have vy := viewWorld real.target B' br
  have el' : SetTheory.elementary U.r B'.r f.map := by rw [ur,br]; exact elem
  obtain ⟨C,dc⟩ := D01_09e1.available B' (Canonical.models ZU el')
  obtain ⟨τ',d',et,ed',low⟩ := Comparison.subtypeTest Z ZV vv vy real df S seed tl tu
    common ch ex (by rw [crit] at baseU; exact baseU) crit eq
  rw [cut] at low
  have fix : ∀ i, U.r i κ → y (f.map i) = D.p (2*n) i := by
    rw [ur,← cut]
    exact Fix.seedFix f real
  obtain ⟨fq,old,vg,flatg,ans,app⟩ := Canonical.finish (C := C) vp vv vy
    (fun _ t => ZV _ (.inr t)) ei el' df h tree n k qr gq val fl fix et ed' ek ex.1 it low ed last
  have gt : W.r P.θ (D.p (2*n+1) f.B.κ) := by rwa [fk]
  have sd : W.r (D.p (2*n+1) f.B.support) P.δ := by rwa [fs]
  have bigger : ∀ i c, D.t.At i c → W.r (D.p i c.B.support) (D.p (2*n+1) f.B.support) := by
    rw [fs]
    exact inc
  have below : ∀ c, D.t.At (2*n) c → W.r (D.p (2*n+1) f.B.κ) (D.p (2*n) c.B.support) := by
    rw [fk]
    exact jump
  have extension := Install.install D f y h real nice gt sd df dy fixδ elem bigger below
  refine ⟨Y,f,y,extension,⟨m,prev,by rwa [fs]⟩,bigger,below,real,nice,?_,cut,fk.trans crit,
    ?_,gt,sd,?_,?_,elem,df,dy,fixδ,rest,fq,old,B',br,C,dc,τ',d',ans.1.2.1,
    et,ed',vg,flatg,ans,app⟩
  · rwa [fg]
  · rwa [fs]
  · rw [fs]
    exact bound
  · rw [fk]
    exact mark

end Return

/-- Choose one response and admit every eligible response using the same
earlier diagram and the specified higher top. -/
theorem extendWithHistory_conditional (agree : EvenFlat.agreementExpected.{u})
    (applyOver : EvenCollapse.applicationExpected.{u}) :
    PC2D1.FND06.EvenRound.Expected.extendWithHistory.{u} :=
  Return.withHistory agree applyOver

theorem projectStep (joint : PC2D1.FND06.EvenRound.Expected.extendWithHistory.{u}) :
    stepExpected.{u} := by
  intro M _ W P H dh A h T L L₁ R Γ list tops tree n k D
  dsimp only
  intro U V ur vr G dg q κ b K B s t g qr gq val ek eb gap wh
  obtain ⟨r,r',fl,eq,_,er',⟨τ,d,η,⟨ht,ab,td,it,ed,rd⟩,_,ex,Y,f,y,_,_,_,_,
    real,nice,ev,cut,crit,ts,bot,top,bound,mark,elem,df,dy,fixδ,rest,fq,old,B',br,C,dc,
    τ',d',_,et,ed',tail⟩,_⟩ :=
    joint W P H dh A h T L L₁ R Γ list tops tree n k D U V ur vr G dg
      q κ b K B s t g qr gq val ek eb gap wh
  exact ⟨r,r',τ,d,η,fl,eq,er',ht,ab,td,it,ed,rd,ex,Y,f,y,real,nice,ev,cut,crit,ts,bot,top,
    bound,mark,elem,df,dy,fixδ,rest,fq,old,B',br,C,dc,τ',d',et,ed',tail⟩

/-- The original one-step handoff is the existential projection of the
joint extension, with exactly the same supplier and application. -/
theorem step_conditional (agree : EvenFlat.agreementExpected.{u})
    (applyOver : EvenCollapse.applicationExpected.{u}) : stepExpected.{u} :=
  projectStep (extendWithHistory_conditional agree applyOver)

end PC2D1.FND06.EvenRound

universe v8_closure_65a81820ea7461ae_u0
theorem _root_.«PC2D1».«FND06».«EvenRound».«choose» : _root_.«PC2D1».«FND06».«EvenRound».«chooseExpected».{v8_closure_65a81820ea7461ae_u0} :=
  @_root_.«PC2D1».«FND06».«EvenRound».«choose_conditional».{v8_closure_65a81820ea7461ae_u0}
theorem _root_.«PC2D1».«FND06».«EvenRound».«extendWithHistory» : _root_.«PC2D1».«FND06».«EvenRound».«Expected».«extendWithHistory».{v8_closure_65a81820ea7461ae_u0} :=
  @_root_.«PC2D1».«FND06».«EvenRound».«extendWithHistory_conditional».{v8_closure_65a81820ea7461ae_u0} (@_root_.«PC2D1».«FND06».«EvenFlat».«agreement».{v8_closure_65a81820ea7461ae_u0}) (@_root_.«PC2D1».«FND06».«EvenCollapse».«application».{v8_closure_65a81820ea7461ae_u0})
theorem _root_.«PC2D1».«FND06».«EvenRound».«step» : _root_.«PC2D1».«FND06».«EvenRound».«stepExpected».{v8_closure_65a81820ea7461ae_u0} :=
  @_root_.«PC2D1».«FND06».«EvenRound».«step_conditional».{v8_closure_65a81820ea7461ae_u0} (@_root_.«PC2D1».«FND06».«EvenFlat».«agreement».{v8_closure_65a81820ea7461ae_u0}) (@_root_.«PC2D1».«FND06».«EvenCollapse».«application».{v8_closure_65a81820ea7461ae_u0})
theorem _root_.«PC2D1».«FND06».«EvenRound».«supply» : _root_.«PC2D1».«FND06».«EvenRound».«supplyExpected».{v8_closure_65a81820ea7461ae_u0} :=
  @_root_.«PC2D1».«FND06».«EvenRound».«supply_conditional».{v8_closure_65a81820ea7461ae_u0}
