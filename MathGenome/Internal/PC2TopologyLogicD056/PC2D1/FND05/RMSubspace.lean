import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMSubspace
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D03_01

/-! FND05-D03-09, forward directions. Number quantifiers are interpreted in
the arbitrary Henkin world of RMRecords. Set witnesses are introduced and
eliminated by the two-sorted Hilbert rules. -/
namespace PC2D1.FND05.RMSubspace
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs RMVector RMTrees Function
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable (w : World)
local notation "N" => w.Num
local notation "get" => RMGraphs.entry w

def M (i : Nat) (x : N) := w.holds (.mem (rep w x) i)
def R (g : Nat) (x y z : N) := M w g (pairN w (pairN w x y) z)
theorem sm (r : Env w) (t : Tm) (i : Nat) : S w r (.mem t i) ↔ M w i (E w r t) := by
  let u := t.subst (rep w ∘ r)
  have h := congSat w (.mem (v 0) i) (fun _ => u) (fun _ => rep w (w.val u)) (by simp)
  exact h

theorem sh (r : Env w) (i j) : S w r (holds i j) ↔ M w i (r j) := by
  simp [holds,sm]
theorem so (r : Env w) (g i j k) : S w r (op g i j k) ↔ R w g (r i) (r j) (r k) := by
  simp [op,graphAt,pairMem,sm,ep,R]

def Graph (g s t u : Nat) := ∀ x, M w s x → ∀ y, M w t y →
  ∃ z, R w g x y z ∧ M w u z ∧ ∀ a, R w g x y a → z = a
theorem sg (r : Env w) (g s t u) : S w r (binaryGraph g s t u) ↔ Graph w g s t u := by
  simp [binaryGraph,bothIn,within,witness,sameCode,sAll,sImp,sEx,sAnd,sh,so,sEq,Graph]

theorem Graph.out {g s t u} (h : Graph w g s t u) {x y z}
    (hx : M w s x) (hy : M w t y) (hz : R w g x y z) :
    M w u z ∧ ∀ a, R w g x y a → z = a := by
  obtain ⟨b,_,m,e⟩ := h x hx y hy
  rw [← e z hz]
  exact ⟨m,e⟩

/-- A predicate on codes. Its extension need not be available as a set in RCA₀. -/
def Line (x y : N) := ∃ a, M w 0 a ∧ R w 5 a x y
def Good (P : N → Prop) (z x y : N) :=
  (∀ a, P a → M w 1 a) ∧ P z ∧
  (∀ a, P a → ∀ b, P b → ∀ c, R w 4 a b c → P c) ∧
  (∀ a, M w 0 a → ∀ b, P b → ∀ c, R w 5 a b c → P c) ∧
  P x ∧ ¬ P y

structure Facts (r : Env w) : Prop where
  good : Good w (Line w (r 3)) (r 2) (r 3) (r 4)
  ne : r 3 ≠ r 2
  outside : M w 1 (r 4)
  independent : ∀ a, M w 0 a → R w 5 a (r 3) (r 2) → a = r 0
  plus : Graph w 4 1 1 1
  leftId : ∀ x, M w 1 x → R w 4 (r 2) x x
  act : Graph w 5 0 1 1

theorem facts (r : Env w) (h : S w r givenSpace) : Facts w r := by
  simp only [givenSpace,vectorSpace,fieldPresentation,additiveGroup,sAnd,sg] at h
  rcases h with ⟨_,⟨⟨⟨ka,kz,_,_,ki⟩,km,ku,kn,_,_,_,_⟩,⟨va,vz,vc,vs,vi⟩,ac,unit,assoc,_,dist⟩,ind⟩
  simp [independentPair,within,sAll,sImp,sAnd,so,sh,sameCode,sEq] at ind
  simp [within,witness,sAll,sImp,sAnd,so,sh,sEx,commutative,bothIn] at ki vi vc unit
  simp [associative,tripleIn,bothIn,within,witness,sAll,sImp,sAnd,so,sh,sEx] at assoc vs
  simp [tripleIn,bothIn,within,witness,sAll,sImp,sAnd,so,sh,sEx] at dist
  simp [sh,sameCode,sNeg,sEq] at kz ku kn vz
  obtain ⟨vx,vy,lin⟩ := ind
  have left (x) (hx : M w 1 x) := vc x hx _ vz _ (vi x hx).1
  have sum (a b x u v') (ha : M w 0 a) (hb : M w 0 b) (hx : M w 1 x)
      (hu : R w 5 a x u) (hv : R w 5 b x v') :
      ∃ c z, R w 2 a b c ∧ R w 5 c x z ∧ R w 4 u v' z := by
    obtain ⟨c,hc,p,hp,q,hq,z,hz,e⟩ := dist a ha b hb x hx
    rw [(Graph.out w ac ha hx hp).2 _ hu,(Graph.out w ac hb hx hq).2 _ hv] at e
    exact ⟨c,z,hc,hz,e⟩
  have zeroAct (x) (hx : M w 1 x) : R w 5 (r 0) x (r 2) := by
    obtain ⟨u,hu,mu,_⟩ := ac _ kz x hx
    obtain ⟨c,z,hc,hz,e⟩ := sum _ _ _ _ _ kz kz hx hu hu
    rw [(Graph.out w ka kz kz hc).2 _ (ki _ kz).1] at hz
    have ez := (Graph.out w ac kz hx hz).2 _ hu
    subst z
    obtain ⟨b,mb,eb⟩ := (vi u mu).2
    obtain ⟨p,hp,q,hq,t,ht,ht'⟩ := vs u mu u mu b mb
    rw [(Graph.out w va mu mu hp).2 _ e] at ht
    rw [(Graph.out w va mu mb hq).2 _ eb] at ht'
    have et := (Graph.out w va mu mb ht).2 _ eb
    have eu := (Graph.out w va mu vz ht').2 _ (vi _ mu).1
    rw [← et, eu]
    exact hu
  have ix (a) (ha : M w 0 a) (e : R w 5 a (r 3) (r 2)) :=
    (lin _ ha _ kz _ _ e (zeroAct _ vy) (left _ vz)).1
  have nx : r 3 ≠ r 2 := by
    intro e
    exact kn (ix _ ku (by rw [← e]; exact unit _ vx)).symm
  have mem : ∀ x, Line w (r 3) x → M w 1 x := by
    rintro x ⟨a,ha,e⟩
    exact (Graph.out w ac ha vx e).1
  refine ⟨⟨mem,⟨_,kz,zeroAct _ vx⟩,?_,?_,⟨_,ku,unit _ vx⟩,?_⟩,nx,vy,ix,va,left,ac⟩
  · rintro u ⟨a,ha,hu⟩ b ⟨d,hd,hb⟩ c hc
    obtain ⟨s,z,hs,hz,e⟩ := sum _ _ _ _ _ ha hd vx hu hb
    rw [← (Graph.out w va (Graph.out w ac ha vx hu).1 (Graph.out w ac hd vx hb).1 e).2 _ hc]
    exact ⟨s,(Graph.out w ka ha hd hs).1,hz⟩
  · rintro a ha b ⟨d,hd,hb⟩ c hc
    obtain ⟨s,hs,t,ht,z,hz,e⟩ := assoc a ha d hd _ vx
    rw [(Graph.out w ac hd vx ht).2 _ hb] at e
    rw [← (Graph.out w ac ha (Graph.out w ac hd vx hb).1 e).2 _ hc]
    exact ⟨s,(Graph.out w km ha hd hs).1,hz⟩
  · rintro ⟨a,ha,e⟩
    obtain ⟨b,hb,eb⟩ := (ki _ ha).2
    obtain ⟨s,z,hs,hz,add⟩ := sum _ _ _ _ _ ha hb vx e (ac _ hb _ vx).choose_spec.1
    rw [(Graph.out w ka ha hb hs).2 _ eb] at hz
    rw [(Graph.out w ac kz vx hz).2 _ (zeroAct _ vx)] at add
    exact kn (lin _ hb _ ku _ _ (ac _ hb _ vx).choose_spec.1 (unit _ vy)
      (vc _ vy _ (ac _ hb _ vx).choose_spec.2.1 _ add)).2.symm

/- Decode the shifted strings used for singleton lists. The partial sums in
a combination use beta records, with positions zero and one for this list. -/
def Len (l n : N) := ∃ b d, D03.Pack w false n b d l
def Item (l i x : N) := ∃ n b d, D03.Pack w false n b d l ∧ i < n ∧ x = get b d i
def Listed (s : Nat) (l n : N) := Len w l n ∧ ∀ i, i < n → ∃ x, Item w l i x ∧ M w s x

theorem sl (r : Env w) (l n) (hl : l < 16) (hn : n < 16) :
    S w r (lengthIs l n) ↔ Len w (r l) (r n) := by
  simp [lengthIs,sEx,D03.sPack _ _ false n 17 18 l (by omega) (by decide) (by decide) (by omega),
    Len,show n ≠ 17 by omega,show n ≠ 18 by omega,show l ≠ 17 by omega,show l ≠ 18 by omega]
theorem si (r : Env w) (l i x) (hl : l < 16) (hi : i < 16) (hx : x < 16) :
    S w r (RMVector.entry l i x) ↔ Item w (r l) (r i) (r x) := by
  simp [RMVector.entry,sEx,sAnd,sLt,sRead,Item,
    D03.sPack _ _ false 16 17 18 l (by decide) (by decide) (by decide) (by omega),
    show l ≠ 16 by omega,show l ≠ 17 by omega,show l ≠ 18 by omega,
    show i ≠ 16 by omega,show i ≠ 17 by omega,show i ≠ 18 by omega,
    show x ≠ 16 by omega,show x ≠ 17 by omega,show x ≠ 18 by omega]
theorem sList (r : Env w) (s l) (hl : l < 10) :
    S w r (listIn s l 9) ↔ Listed w s (r l) (r 9) := by
  simp [listIn,witness,sl _ _ l 9 (by omega) (by decide),sAnd,sLoop _ _ 10 9 _ (by decide),
    sEx,si _ _ l 10 11 (by omega) (by decide) (by decide),sh,Listed,
    show l ≠ 10 by omega,show l ≠ 11 by omega]

theorem singleton (x : N) : ∃ l, Len w l 1 ∧ Item w l 0 x := by
  obtain ⟨b,d,_,e⟩ := push w 0 0 0 x
  obtain ⟨l,h⟩ := D03.encode w false 1 b d
  exact ⟨l,⟨b,d,h⟩,1,b,d,h,zero_lt_one,e.symm⟩
theorem singleEq {l i x y : N} (hx : Item w l 0 x) (hy : Item w l i y) (hl : Len w l 1) :
    i = 0 ∧ y = x := by
  obtain ⟨n,b,d,h,_,rfl⟩ := hx
  obtain ⟨m,c,e,k,hi,rfl⟩ := hy
  obtain ⟨a,f,g⟩ := hl
  rw [D03.lenEq w k g] at hi
  have iz := le_antisymm (le_of_add_le_add_right ((w.discrete ..).mpr
    (show i < 0 + 1 by simpa using hi))) (w.nn i)
  subst i
  exact ⟨rfl,D03.dataEq w k h _ (by rwa [D03.lenEq w k g])⟩
theorem singleList {l x : N} {s} (hx : Item w l 0 x) (hl : Len w l 1) (m : M w s x) :
    Listed w s l 1 := by
  refine ⟨hl,fun i hi => ?_⟩
  have iz : i = 0 := le_antisymm (le_of_add_le_add_right ((w.discrete ..).mpr
    (show i < 0 + 1 by simpa using hi))) (w.nn i)
  exact ⟨x,iz.symm ▸ hx,m⟩

def Comb (z l c x : N) := ∃ n, Listed w 1 l n ∧ Listed w 0 c n ∧ M w 1 x ∧
  ∃ b d, z = get b d 0 ∧ (∀ i, i < n → ∃ u, Item w l i u ∧ ∃ a, Item w c i a ∧
    ∃ y, R w 5 a u y ∧ R w 4 (get b d i) y (get b d (i+1))) ∧ x = get b d n

theorem sc (r : Env w) : S w r combination ↔ Comb w (r 2) (r 6) (r 7) (r 8) := by
  simp [combination,witness,sumStep,sEx,sAnd,sList _ _ _ 6 (by decide),
    sList _ _ _ 7 (by decide),sLoop _ _ 10 9 _ (by decide),sh,so,sRead,
    si _ _ 6 10 3 (by decide) (by decide) (by decide),
    si _ _ 7 10 4 (by decide) (by decide) (by decide),Comb]

theorem combOne {r : Env w} (f : Facts w r) {l c x} (hl : Len w l 1)
    (hv : Item w l 0 (r 3)) (h : Comb w (r 2) l c x) :
    Len w c 1 ∧ ∃ a, Item w c 0 a ∧ M w 0 a ∧ R w 5 a (r 3) x := by
  obtain ⟨n,⟨⟨b,d,hb⟩,_⟩,hc,_,B,D',e,step,ex⟩ := h
  obtain ⟨p,q,k⟩ := hl
  have en := D03.lenEq w hb k
  subst n
  obtain ⟨a,ha,ma⟩ := hc.2 0 zero_lt_one
  obtain ⟨u,hu,t,ht,y,hy,add⟩ := step 0 zero_lt_one
  rw [(singleEq w hv hu ⟨p,q,k⟩).2,(singleEq w ha ht hc.1).2] at hy
  rw [← e,zero_add,← ex] at add
  have my := (Graph.out w f.act ma (f.good.1 _ f.good.2.2.2.2.1) hy).1
  have eq := (Graph.out w f.plus (f.good.1 _ f.good.2.1) my add).2 _ (f.leftId _ my)
  exact ⟨hc.1,a,ha,ma,eq.symm ▸ hy⟩

theorem makeComb {r : Env w} (f : Facts w r) {l x} (hl : Len w l 1)
    (hv : Item w l 0 (r 3)) (h : Line w (r 3) x) : ∃ c, Comb w (r 2) l c x := by
  have mx := f.good.1 _ h
  obtain ⟨a,ma,ha⟩ := h
  obtain ⟨c,hc,ca⟩ := singleton w a
  obtain ⟨b,d,_,e⟩ := push w 0 0 0 (r 2)
  obtain ⟨p,q,u,v'⟩ := push w b d 1 x
  have ep := (u 0 zero_lt_one).trans e
  refine ⟨c,1,singleList w hv hl (f.good.1 _ f.good.2.2.2.2.1),singleList w ca hc ma,
    mx,p,q,ep.symm,?_,v'.symm⟩
  intro i hi
  have iz : i = 0 := le_antisymm (le_of_add_le_add_right ((w.discrete ..).mpr
    (show i < 0 + 1 by simpa using hi))) (w.nn i)
  subst i
  exact ⟨_,hv,_,ca,x,ha,by rw [ep,zero_add,v']; exact f.leftId _ mx⟩

theorem sep {r : Env w} (f : Facts w r) (g : Good w (M w 6) (r 2) (r 3) (r 4)) :
    S w r separates := by
  simp [separates,nonzeroProper,subspace,closedUnder,bothIn,within,witness,sameCode,
    sAnd,sEx,sAll,sImp,sNeg,sEq,sh,so]
  obtain ⟨a,b,c,d,e,k⟩ := g
  exact ⟨⟨⟨a,b,c,d⟩,⟨_,e,f.ne⟩,_,f.outside,k⟩,e,k⟩

def result := Formula.conj separates (.conj multiples singletonBasis)

theorem lineCore : Derives RCA0 (.imp givenSpace (.imp multiples result)) := by
  apply prove
  intro W r
  rw [sImp,sImp]
  intro h m
  have f := facts W r h
  have eq : M W 6 = Line W (r 3) := by
    simp [multiples,witness,sAll,sIff,sAnd,sEx,so,sh] at m
    exact funext fun x => propext (m x)
  have g := f.good
  rw [← eq] at g
  have hs := sep W f g
  refine (sAnd ..).mpr ⟨hs,(sAnd ..).mpr ⟨m,?_⟩⟩
  obtain ⟨l,hl,hv⟩ := singleton W (r 3)
  have vl := singleList W hv hl (g.1 _ g.2.2.2.2.1)
  have wl := singleList W hv hl g.2.2.2.2.1
  have sub := (sAnd ..).mp ((sAnd ..).mp hs).1
  rw [singletonBasis,sEx]
  refine ⟨l,?_⟩
  have ss : S W (update r 6 l) subspace := by
    simpa [subspace,within,closedUnder,bothIn,sAnd,sAll,sImp,sh,so] using sub.1
  simp only [finiteBasis,sAnd,ss,true_and]
  simp [RMVector.independent,spans,inSpan,sEx,sAnd,sAll,sImp,sEq,sameCode,within,sc,sh,
    sList _ _ _ 6 (by decide),sl _ _ 6 9 (by decide) (by decide),
    si _ _ 7 10 11 (by decide) (by decide) (by decide),
    si _ _ 6 10 3 (by decide) (by decide) (by decide)]
  refine ⟨⟨⟨⟨1,vl⟩,?_⟩,⟨1,wl⟩,?_⟩,hl,hv⟩
  · intro c x hc ex i y hy
    subst x
    obtain ⟨cl,a,ca,ma,ha⟩ := combOne W f hl hv hc
    exact (singleEq W ca hy cl).2.trans (f.independent a ma ha)
  · intro x hx
    rw [eq] at hx
    exact makeComb W f hl hv hx

open private unchanged updateId from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLogicDerivation
variable {T : Theory} {a b c : Formula} {i : Nat}
theorem cut (h : Derives T (.imp a b)) (k : Derives T a) : Derives T b :=
  ⟨.mp h.some k.some⟩

theorem existsIntro (i : Nat) (a : Formula) : Derives RCA0 (.imp a (.exSet i a)) := by
  have inst : Derives RCA0 (.imp (.allSet i a.neg) a.neg) :=
    ⟨.instSet i a.neg i a.neg (by rw [Formula.instSet,updateId,unchanged]; rfl)⟩
  apply prove
  intro W r
  have h := (sImp ..).mp (sound W r inst)
  simp only [Formula.exSet,sImp,sNeg] at *
  exact fun x y => h y x

/-- Eliminate a witness for set slot i while keeping the context and conclusion fixed. -/
theorem useSet (base : RCA0 ⊆ T) (ha : i ∉ a.fs) (hc : i ∉ c.fs)
    (d : Derives T (.imp a (.imp b c))) : Derives T (.imp a (.imp (.exSet i b) c)) := by
  have p : Derives RCA0 (.imp (.imp a (.imp b c)) (.imp (.conj a c.neg) b.neg)) := by
    apply prove
    intro W r
    simp only [sImp,sAnd,sNeg]
    exact fun h ⟨x,y⟩ z => y (h x z)
  have q := cut (RMLogic.weaken base p) d
  have u : Derives T (.imp (.conj a c.neg) (.allSet i b.neg)) :=
    ⟨.mp (.distSet i _ _ (by simp [Formula.conj,Formula.fs,ha,hc])) (.genSet i q.some)⟩
  refine cut (RMLogic.weaken base (prove _ ?_)) u
  intro W r
  simp only [Formula.exSet,sImp,sAnd,sNeg]
  exact fun h x y => Classical.byContradiction fun z => y (h ⟨x,z⟩)

theorem line : Expected.line := by
  have base : RCA0 ⊆ ACA0 := Set.subset_union_left
  have comp : Derives ACA0 (.exSet 6 multiples) := by
    let p := witness 5 (holds 0 5) (op 5 5 3 8)
    exact RMLogic.specializeClosure (a := .exSet 6 multiples)
      ⟨.premise (comprehension 8 6 p) (Or.inr ⟨8,6,p,by exact ⟨trivial,trivial⟩,by decide,rfl⟩)⟩
  have d : Derives RCA0 (.imp givenSpace (.imp multiples (.exSet 6 result))) :=
    by
      apply prove
      intro W r
      have u := sound W r (existsIntro 6 result)
      have v1 := sound W r lineCore
      simp only [sImp] at *
      exact fun h m => u (v1 h m)
  have k := useSet base (i := 6) (a := givenSpace) (c := .exSet 6 result)
    (by decide) (by simp [Formula.exSet,Formula.fs]) (RMLogic.weaken base d)
  refine cut (cut (RMLogic.weaken base (prove _ ?_)) k) comp
  intro W r
  simp only [sImp]
  exact fun h x y => h y x

@[local simp] theorem cmpT (r : Env w) (i : Nat) (t : Tm) :
    S w r (comparison true (.var i) t) ↔ r i < E w r t := by
  change S w r (lt (v i) t) ↔ _
  rw [sLt,ev]
@[local simp] theorem cmpF (r : Env w) (i : Nat) (t : Tm) :
    S w r (comparison false (.var i) t) ↔ r i ≤ E w r t := by
  change S w r (le (v i) t) ↔ _
  rw [sLe,ev]
def matrix := Formula.conj (holds 0 5) (op 5 5 3 8)
def test := boundedEx true 5 (v 11) matrix
def recBits := Formula.ex 12 (.ex 13 (boundedAll true 8 (v 10)
  (.conj (.imp test (read (v 12) (v 13) (v 8) one))
    (.imp test.neg (read (v 12) (v 13) (v 8) Arithmetic.zero)))))

theorem matrixD : Delta0 matrix := dc (.mem ..) (.mem ..)
theorem testD : Delta0 test := .ex true _ _ (by decide) matrixD
theorem recBitsS : Sigma1 recBits := sx _ (sx _ (sd (dl (by decide)
  (dc (.imp testD (readD ..)) (.imp (.neg testD) (readD ..))))))

def Bits (k b d : N) (P : N → Prop) := ∀ i, i < k →
  (P i → 1 = get b d i) ∧ (¬ P i → 0 = get b d i)

/-- The D03-01 table supplies a scalar bound for this particular k.
Use it in bounded tests while appending bits by internal induction. -/
theorem bits (r : Env w) (k : N) : ∃ b d, Bits w k b d (Line w (r 3)) := by
  have fr : RMTables.Fresh 10 8 [5] matrix := by
    refine ⟨by decide,by simp,?_⟩
    simp [matrix,holds,op,graphAt,pairMem,Formula.conj,Formula.fv,pair,v,
      Arithmetic.succ,Arithmetic.add,Arithmetic.mul,FirstOrder.Language.Term.varFinset]; intros; omega
  have ht := sound w (update r 10 k) (RMTables.tables 10 8 [5] matrix fr matrixD)
  simp only [RMTables.table,List.foldr,sEx,sAnd] at ht
  obtain ⟨u,j,b,d,_,_,e⟩ := ht
  let P := fun i => ∃ a, a < u ∧ M w 0 a ∧ R w 5 a (r 3) i
  have eq (i) (hi : i < k) : Line w (r 3) i ↔ P i := by
    have z := (sLoop w _ 8 10 _ (by decide)).mp e i (by simpa using hi)
    have z' := ((sAnd ..).mp z).2
    simp [RMTables.limited,boundedEx,matrix,sImp,sEx,sAnd,sh,so] at z'
    exact ⟨fun ⟨a,m,h⟩ => z' a m h,fun ⟨a,_,m,h⟩ => ⟨a,m,h⟩⟩
  have repB (n) : S w (update (update r 11 u) 10 n) recBits ↔ ∃ B D, Bits w n B D P := by
    simp [recBits,sEx,sLoop _ _ 8 10 _ (by decide),test,boundedEx,matrix,sAnd,sImp,sNeg,
      sh,so,sRead,Bits,P]
  have allB : ∃ B D, Bits w k B D P := by
    refine inductionS w (update r 11 u) 10 recBits recBitsS _ repB
      ⟨0,0,fun i h => ((w.nn i).not_gt h).elim⟩ ?_ k
    rintro n ⟨B,D,h⟩
    classical
    obtain ⟨C,F,a,z⟩ := push w B D n (if P n then 1 else 0)
    refine ⟨C,F,fun i hi => ?_⟩
    rcases below w hi with hi|rfl
    · rw [a i hi]; exact h i hi
    · rw [z]; split <;> simp_all only [not_true_eq_false,not_false_eq_true,
        true_implies, false_implies, and_self]
  obtain ⟨B,D,h⟩ := allB
  exact ⟨B,D,fun i hi => by rw [eq i hi]; exact h i hi⟩

def code (l b d : N) := pairN w l (pairN w b d)
def Match (l b d B D : N) := ∀ i, i < l → get b d i = get B D i
def Least (l b d : N) := ∀ B, B ≤ code w l b d → ∀ D, D ≤ code w l b d →
  Match w l b d B D → code w l b d ≤ code w l B D

theorem codeBound (l b d : N) : l ≤ code w l b d ∧ b ≤ code w l b d ∧ d ≤ code w l b d :=
  ⟨(pBound w l _).1,(pBound w b d).1.trans (pBound w l _).2,
    (pBound w b d).2.trans (pBound w l _).2⟩

theorem mat (l b d B D : N) :
    (∀ i, i < l → ∀ y, y ≤ b → y = get b d i → y = get B D i) ↔ Match w l b d B D :=
  ⟨fun h i hi => h i hi _ (remEntry w b d i).le rfl,
   fun h i hi _ _ e => e.trans (h i hi)⟩

theorem match124 (r : Env w) :
    S w r (agrees (v 1) (v 2) (v 3) (v 4) (v 5)) ↔ Match w (r 1) (r 2) (r 3) (r 4) (r 5) := by
  unfold agrees
  rw [show fresh ((v 1).varFinset ∪ (v 2).varFinset ∪ (v 3).varFinset ∪ (v 4).varFinset ∪ (v 5).varFinset) = 6 by decide]
  simp [boundedAll,sAll,sImp,sRead,← mat]

theorem least1 (r : Env w) :
    S w r (canonical (v 1) (v 2) (v 3)) ↔ Least w (r 1) (r 2) (r 3) := by
  unfold canonical
  rw [show fresh ((v 1).varFinset ∪ (v 2).varFinset ∪ (v 3).varFinset) = 4 by decide]
  simp [boundedAll,sAll,sImp,sLe,match124,recordCode,ep,Least,code]

theorem match457 (r : Env w) :
    S w r (agrees (v 4) (v 5) (v 6) (v 7) (v 8)) ↔ Match w (r 4) (r 5) (r 6) (r 7) (r 8) := by
  unfold agrees
  rw [show fresh ((v 4).varFinset ∪ (v 5).varFinset ∪ (v 6).varFinset ∪ (v 7).varFinset ∪ (v 8).varFinset) = 9 by decide]
  simp [boundedAll,sAll,sImp,sRead,← mat]

theorem least4 (r : Env w) :
    S w r (canonical (v 4) (v 5) (v 6)) ↔ Least w (r 4) (r 5) (r 6) := by
  unfold canonical
  rw [show fresh ((v 4).varFinset ∪ (v 5).varFinset ∪ (v 6).varFinset) = 7 by decide]
  simp [boundedAll,sAll,sImp,sLe,match457,recordCode,ep,Least,code]

theorem match013 (r : Env w) :
    S w r (agrees (v 0) (v 1) (v 2) (v 3) (v 4)) ↔ Match w (r 0) (r 1) (r 2) (r 3) (r 4) := by
  unfold agrees
  rw [show fresh ((v 0).varFinset ∪ (v 1).varFinset ∪ (v 2).varFinset ∪ (v 3).varFinset ∪ (v 4).varFinset) = 5 by decide]
  simp [boundedAll,sAll,sImp,sRead,← mat]

theorem least0 (r : Env w) :
    S w r (canonical (v 0) (v 1) (v 2)) ↔ Least w (r 0) (r 1) (r 2) := by
  unfold canonical
  rw [show fresh ((v 0).varFinset ∪ (v 1).varFinset ∪ (v 2).varFinset) = 3 by decide]
  simp [boundedAll,sAll,sImp,sLe,match013,recordCode,ep,Least,code]

theorem match425 (r : Env w) :
    S w r (agrees (v 4) (v 2) (v 3) (v 5) (v 6)) ↔ Match w (r 4) (r 2) (r 3) (r 5) (r 6) := by
  unfold agrees
  rw [show fresh ((v 4).varFinset ∪ (v 2).varFinset ∪ (v 3).varFinset ∪ (v 5).varFinset ∪ (v 6).varFinset) = 7 by decide]
  simp [boundedAll,sAll,sImp,sRead,← mat]

theorem match125 (r : Env w) :
    S w r (agrees (v 1) (v 2) (v 3) (v 5) (v 6)) ↔ Match w (r 1) (r 2) (r 3) (r 5) (r 6) := by
  unfold agrees
  rw [show fresh ((v 1).varFinset ∪ (v 2).varFinset ∪ (v 3).varFinset ∪ (v 5).varFinset ∪ (v 6).varFinset) = 7 by decide]
  simp [boundedAll,sAll,sImp,sRead,← mat]

def smaller := boundedEx true 5 (v 7) (boundedEx true 6 (v 7)
  (.conj (agrees (v 1) (v 2) (v 3) (v 5) (v 6))
    (lt (recordCode (v 1) (v 5) (v 6)) (v 7))))

/-- If no equivalent record were least, bounded induction would exclude
every code up to and including the code we started from. -/
theorem canon (l b d : N) : ∃ B D, Least w l B D ∧ Match w l b d B D := by
  let P := fun n => ¬ ∃ B D, Match w l b d B D ∧ code w l B D < n
  let r : Env w := update (update (update (fun _ => 0) 1 l) 2 b) 3 d
  have s : Sigma1 smaller.neg := sd (.neg (.ex true _ _ (by decide)
    (.ex true _ _ (by decide) (dc (agreesD ..) (.cmp true ..)))))
  have e (n) : S w (update r 7 n) smaller.neg ↔ P n := by
    simp only [sNeg,P]
    apply not_congr
    simp [smaller,boundedEx,sEx,sAnd,sLt,match125,r,recordCode,ep]
    exact ⟨fun ⟨B,_,D,_,m,h⟩ => ⟨B,D,m,h⟩,
      fun ⟨B,D,m,h⟩ => ⟨B,lt_of_le_of_lt (codeBound w l B D).2.1 h,D,
        lt_of_le_of_lt (codeBound w l B D).2.2 h,m,h⟩⟩
  by_contra bad
  have base : P 0 := fun ⟨_,_,_,h⟩ => (w.nn _).not_gt h
  have step (n) (hn : P n) : P (n+1) := by
    rintro ⟨B,D,m,h⟩
    apply bad
    refine ⟨B,D,?_,m⟩
    intro C _ F _ a
    exact le_trans ((RMTables.ltNext.mp h)) (le_of_not_gt fun g =>
      hn ⟨C,F,fun i hi => (m i hi).trans (a i hi),g⟩)
  exact inductionS w r 7 _ s P e base step (code w l b d + 1)
    ⟨b,d,fun _ _ => rfl,RMTables.ltNext.mpr le_rfl⟩

theorem match101113 (r : Env w) :
    S w r (agrees (v 10) (v 11) (v 12) (v 13) (v 14)) ↔ Match w (r 10) (r 11) (r 12) (r 13) (r 14) := by
  unfold agrees
  rw [show fresh ((v 10).varFinset ∪ (v 11).varFinset ∪ (v 12).varFinset ∪ (v 13).varFinset ∪ (v 14).varFinset) = 15 by decide]
  simp [boundedAll,sAll,sImp,sRead,← mat]

theorem least10 (r : Env w) :
    S w r (canonical (v 10) (v 11) (v 12)) ↔ Least w (r 10) (r 11) (r 12) := by
  unfold canonical
  rw [show fresh ((v 10).varFinset ∪ (v 11).varFinset ∪ (v 12).varFinset) = 13 by decide]
  simp [boundedAll,sAll,sImp,sLe,match101113,recordCode,ep,Least,code]

/- Slots 10, 11, 12 describe a node of the tree in set slot 7.
The graph of the path uses set slot 8. All closure tests include the output bound. -/
def bit (i : Nat) := read (v 11) (v 12) (v i) one
def closeTest (scalar : Bool) := boundedAll true 14 (v 10) (boundedAll true 15 (v 10)
  (boundedAll true 16 (v 10) (.imp (if scalar then holds 0 14 else bit 14)
    (.imp (bit 15) (.imp (op (if scalar then 5 else 4) 14 15 16) (bit 16))))))

def check := Formula.conj (boundedAll true 14 (v 10)
  (.conj (.disj (read (v 11) (v 12) (v 14) Arithmetic.zero) (bit 14))
    (.imp (bit 14) (holds 1 14))))
  (.conj (.imp (lt (v 2) (v 10)) (bit 2))
    (.conj (.imp (lt (v 3) (v 10)) (bit 3))
      (.conj (.imp (lt (v 4) (v 10)) (bit 4).neg)
        (.conj (closeTest false) (closeTest true)))))

def accept := boundedEx false 10 (v 13) (boundedEx false 11 (v 13) (boundedEx false 12 (v 13)
  (.conj (.equal (v 13) (recordCode (v 10) (v 11) (v 12)))
    (.conj (canonical (v 10) (v 11) (v 12)) check))))
def treeEq := Formula.all 13 (.iff (holds 7 13) accept)

theorem closeD (p) : Delta0 (closeTest p) := by
  cases p
  · exact dl (by decide) (dl (by decide) (dl (by decide)
      (.imp (readD ..) (.imp (readD ..) (.imp (.mem ..) (readD ..))))))
  · exact dl (by decide) (dl (by decide) (dl (by decide)
      (.imp (.mem ..) (.imp (readD ..) (.imp (.mem ..) (readD ..))))))

theorem acceptD : Delta0 accept := by
  have ca : Delta0 (canonical (v 10) (v 11) (v 12)) :=
    .all false _ _ (by decide) (.all false _ _ (by decide)
      (.imp (agreesD ..) (.cmp false ..)))
  have ch : Delta0 check :=
    dc (dl (by decide) (dc (.imp (.neg (readD ..)) (readD ..)) (.imp (readD ..) (.mem ..))))
      (dc (.imp (.cmp true ..) (readD ..)) (dc (.imp (.cmp true ..) (readD ..))
        (dc (.imp (.cmp true ..) (.neg (readD ..))) (dc (closeD false) (closeD true)))))
  exact .ex false _ _ (by decide) (.ex false _ _ (by decide)
    (.ex false _ _ (by decide) (dc (.equal ..) (dc ca ch))))

def On (b d i : N) := 1 = get b d i
def Checks (r : Env w) (l b d : N) :=
  (∀ i, i < l → (0 = get b d i ∨ On w b d i) ∧ (On w b d i → M w 1 i)) ∧
  (r 2 < l → On w b d (r 2)) ∧ (r 3 < l → On w b d (r 3)) ∧
  (r 4 < l → ¬On w b d (r 4)) ∧
  (∀ i, i < l → ∀ j, j < l → ∀ k, k < l → On w b d i → On w b d j → R w 4 i j k → On w b d k) ∧
  (∀ i, i < l → ∀ j, j < l → ∀ k, k < l → M w 0 i → On w b d j → R w 5 i j k → On w b d k)

def ValidTree (r : Env w) := ∀ n, M w 7 n ↔
  ∃ l b d, n = code w l b d ∧ Least w l b d ∧ Checks w r l b d

theorem valid (r : Env w) (h : S w r treeEq) : ValidTree w r := by
  simp [treeEq,sAll,sIff,sh,accept,boundedEx,sEx,sAnd,sEq,recordCode,ep,least10,check,
    boundedAll,sImp,sLt,bit,sRead,sOr,sNeg,closeTest,so] at h
  intro n
  rw [h n]
  constructor
  · rintro ⟨l,_,b,_,d,_,e,a,c⟩
    exact ⟨l,b,d,e,a,c⟩
  · rintro ⟨l,b,d,rfl,a,c⟩
    obtain ⟨u,v',z⟩ := codeBound w l b d
    exact ⟨l,u,b,v',d,z,rfl,a,c⟩

theorem prefixChecks {r : Env w} {l b d m B D} (g : Checks w r l b d) (h : m ≤ l)
    (a : Match w m b d B D) : Checks w r m B D := by
  have t (i) (hi : i < m) : On w B D i ↔ On w b d i := by rw [On,On,a i hi]
  obtain ⟨u,v',x,y,p,q⟩ := g
  refine ⟨fun i hi => ?_,fun e => (t _ e).mpr (v' (e.trans_le h)),
    fun e => (t _ e).mpr (x (e.trans_le h)),fun e z => y (e.trans_le h) ((t _ e).mp z),
    fun i hi j hj k hk s z e => (t _ hk).mpr (p i (hi.trans_le h) j (hj.trans_le h)
      k (hk.trans_le h) ((t _ hi).mp s) ((t _ hj).mp z) e),
    fun i hi j hj k hk s z e => (t _ hk).mpr (q i (hi.trans_le h) j (hj.trans_le h)
      k (hk.trans_le h) s ((t _ hj).mp z) e)⟩
  rw [t i hi,← a i hi]
  exact u i (hi.trans_le h)

theorem level {r : Env w} (f : Facts w r) (l : N) : ∃ b d, Least w l b d ∧ Checks w r l b d := by
  obtain ⟨b,d,h⟩ := bits w r l
  obtain ⟨B,D,a,t⟩ := canon w l b d
  refine ⟨B,D,a,prefixChecks w ?_ le_rfl t⟩
  obtain ⟨u,v',p,q,x,y⟩ := f.good
  have e (i) (hi : i < l) : On w b d i ↔ Line w (r 3) i :=
    ⟨fun z => Classical.byContradiction fun k => zero_ne_one ((h i hi).2 k |>.trans (Eq.symm z)),
      (h i hi).1⟩
  refine ⟨fun i hi => ⟨?_,fun z => u i ((e i hi).mp z)⟩,fun k => (e _ k).mpr v',
    fun k => (e _ k).mpr x,fun k z => y ((e _ k).mp z),
    fun i hi j hj k hk s z o => (e _ hk).mpr (p _ ((e i hi).mp s) _ ((e j hj).mp z) _ o),
    fun i _ j hj k hk s z o => (e _ hk).mpr (q i s _ ((e j hj).mp z) _ o)⟩
  by_cases z : Line w (r 3) i
  · exact Or.inr ((e i hi).mpr z)
  · exact Or.inl ((h i hi).2 z)

theorem lookup {r : Env w} (t : ValidTree w r) {l b d} (h : M w 7 (code w l b d)) :
    Checks w r l b d := by
  obtain ⟨m,B,D,e,_,g⟩ := (t _).mp h
  obtain ⟨rfl,k⟩ := pInj w e
  obtain ⟨rfl,rfl⟩ := pInj w k
  exact g

def bigTree := Formula.conj (infiniteTree 7) (binaryTree 7)

theorem big : Derives RCA0 (.imp givenSpace (.imp treeEq bigTree)) := by
  apply prove
  intro W r
  rw [sImp,sImp]
  intro h eq
  have f := facts W r h
  have t := valid W r eq
  have tr : S W r (tree 7) := by
    simp [tree,sAll,sImp,sEx,sAnd,sEq,sm,recordCode,ep,least1,least4,boundedAll,
      RMTrees.node,match425]
    intro n hn
    obtain ⟨l,b,d,e,a,g⟩ := (t n).mp hn
    refine ⟨l,b,d,e,a,fun m hm => ?_⟩
    obtain ⟨B,D,c,k⟩ := canon W m b d
    exact ⟨B,D,⟨c,(t _).mpr ⟨m,B,D,rfl,c,prefixChecks W g hm k⟩⟩,k⟩
  simp only [bigTree,infiniteTree,binaryTree,sAnd,tr,true_and]
  constructor
  · simp [sAll,sEx,RMTrees.node,sAnd,least0,sm,recordCode,ep]
    intro l
    obtain ⟨b,d,a,g⟩ := level W f l
    exact ⟨b,d,a,(t _).mpr ⟨l,b,d,rfl,a,g⟩⟩
  · simp [allNodes,RMTrees.node,sAll,sImp,sAnd,least0,sm,recordCode,ep,
      boundedAll,sOr,sRead]
    exact fun l b d _ z i hi => ((lookup W t z).1 i hi).1

def acceptsPath := graphAt 8 (v 9) one
def pathEq := Formula.all 9 (.iff (holds 6 9) acceptsPath)

/-- For an operation instance use a prefix longer than every code involved.
Graph uniqueness identifies its bits with the set read out from the path. -/
theorem fromPath : Derives RCA0 (.imp (.conj givenSpace (.conj treeEq (path 7 8)))
    (.imp pathEq separates)) := by
  apply prove
  intro W r
  simp only [sImp,sAnd]
  rintro ⟨h,e,p⟩ m
  have t := valid W r e
  have f := facts W r h
  have ev' (r : Env W) (i : Nat) : E W r (.var i) = r i := ev ..
  simp [pathEq,sAll,sIff,sh,acceptsPath,graphAt,pairMem,sm,ep] at m
  rw [path,sAnd] at p
  obtain ⟨fn,p⟩ := p
  simp [totalGraph,functionOn,sAll,sImp,sEq,sEx,sAnd,graphAt,pairMem,sm,ep,ev'] at fn
  simp [sAll,sEx,sAnd,RMTrees.node,least0,recordCode,sm,ep,boundedAll,sImp,sRead,
    graphAt,pairMem] at p
  have levelP (l : W.Num) : ∃ b d, Checks W r l b d ∧
      ∀ i, i < l → (M W 6 i ↔ On W b d i) := by
    obtain ⟨b,d,⟨_,z⟩,g⟩ := p l
    refine ⟨b,d,lookup W t z,fun i hi => ?_⟩
    have a := g i hi _ (remEntry W b d i).le rfl
    obtain ⟨y,_,u⟩ := fn i
    rw [m i]
    exact ⟨fun k => (u _ k).trans (u _ a).symm,fun k => by rw [show 1 = RMGraphs.entry W b d i from k]; exact a⟩
  have top (i : W.Num) : i < i + 1 := RMTables.ltNext.mpr le_rfl
  apply sep W f
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨b,d,g,u⟩ := levelP (i+1)
    exact (g.1 i (top i)).2 ((u i (top i)).mp hi)
  · obtain ⟨b,d,g,u⟩ := levelP (r 2+1)
    exact (u _ (top _)).mpr (g.2.1 (top _))
  · intro i a j b k e'
    obtain ⟨B,D,g,u⟩ := levelP (max i (max j k)+1)
    have x := (le_max_left i (max j k)).trans_lt (top _)
    have y := ((le_max_left j k).trans (le_max_right i _)).trans_lt (top _)
    have z := ((le_max_right j k).trans (le_max_right i _)).trans_lt (top _)
    exact (u k z).mpr (g.2.2.2.2.1 i x j y k z ((u i x).mp a) ((u j y).mp b) e')
  · intro i a j b k e'
    obtain ⟨B,D,g,u⟩ := levelP (max i (max j k)+1)
    have x := (le_max_left i (max j k)).trans_lt (top _)
    have y := ((le_max_left j k).trans (le_max_right i _)).trans_lt (top _)
    have z := ((le_max_right j k).trans (le_max_right i _)).trans_lt (top _)
    exact (u k z).mpr (g.2.2.2.2.2 i x j y k z a ((u j y).mp b) e')
  · obtain ⟨b,d,g,u⟩ := levelP (r 3+1)
    exact (u _ (top _)).mpr (g.2.2.1 (top _))
  · obtain ⟨b,d,g,u⟩ := levelP (r 4+1)
    exact fun k => g.2.2.2.1 (top _) ((u _ (top _)).mp k)

theorem boundedSet (i j : Nat) (p : Formula) (d : Delta0 p) (u : j ∉ p.fs) :
    Derives RCA0 (.exSet j (.all i (.iff (holds j i) p))) := by
  have h : deltaInstance i j p p.neg ∈ RCA0 :=
    Or.inr ⟨i,j,p,p.neg,sd d,sd (.neg d),u,u,rfl⟩
  refine cut (RMLogic.specializeClosure (a := .imp (.all i (.iff p p.neg.neg))
    (.exSet j (.all i (.iff (holds j i) p)))) ⟨.premise _ h⟩) (prove _ ?_)
  intro W r
  simp [sAll,sIff,sNeg]

/-- Rename the WKL tree and path so slots 0 and 1 remain available for K and V. -/
theorem wkl : Derives WKL0 (.imp bigTree (.exSet 8 (path 7 8))) := by
  have d := RMLogic.specializeClosure (T := WKL0)
    (a := .imp (.conj (infiniteTree 0) (binaryTree 0)) (.exSet 1 (path 0 1)))
    ⟨.premise weakKonig (Or.inr rfl)⟩
  apply RMLogic.instantiateSet 0 7 ⟨.genSet 0 d.some⟩
  have ra (i : Nat) (a : Formula) (t : Nat → Nat) :
      (Formula.all i a).subst v t = .all i (a.subst v t) := by
    simp [Formula.subst,v,Formula.binder]
    rw [show update v i (.var i) = v from update_eq_self i v]
  have mem (x : Tm) (i : Nat) (t : Nat → Nat) :
      (Formula.mem x i).subst v t = .mem x (t i) := by
    have e := unchanged (.mem x (t i))
    exact e
  have eq (x y : Tm) (t : Nat → Nat) :
      (Formula.equal x y).subst v t = .equal x y := unchanged (.equal x y)
  have rename (t : Nat → Nat) (a b : Formula) :
      (a.imp b).subst v t = .imp (a.subst v t) (b.subst v t) := rfl
  have rn (t : Nat → Nat) (a : Formula) :
      a.neg.subst v t = (a.subst v t).neg := rfl
  have rp : (Formula.exSet 1 (path 0 1)).subst v (update id 0 7) =
      .exSet 1 ((path 0 1).subst v (update (update id 0 7) 1 1)) := by
    have k : Formula.binder 1 ((((path 0 1).neg.fs.erase 1).image (update id 0 7))) = 1 := by decide
    simp only [Formula.exSet, Formula.subst, k]
  change (Formula.subst _ v (update id 0 7)).Alpha _
  rw [rename,rp]
  have c (s u : Tm) (b : Bool) (t : Nat → Nat) :
      (comparison b s u).subst v t = comparison b s u := by
    cases b <;> simp [comparison,Arithmetic.comparison,Arithmetic.lt,Arithmetic.le,HilbertSyntax.Formula.ex,ofArithmetic,ra,eq,rn]
  have ren (t : Nat → Nat) (l b d : Tm) :
      (canonical l b d).subst v t = canonical l b d := by
    simp only [canonical,agrees,boundedAll,boundedEx,RMRecords.read,residue,division,Formula.conj,
      Formula.ex,ra,eq,rn,rename,c,show lt = comparison true from rfl,
      show le = comparison false from rfl]
  simp only [bigTree,infiniteTree,binaryTree,tree,allNodes,path,totalGraph,functionOn,
    RMTrees.node,graphAt,pairMem,agrees,boundedAll,boundedEx,RMRecords.read,residue,division,
    Formula.conj,Formula.disj,Formula.ex,ra,eq,rn,rename,c,mem,ren,
    show lt = comparison true from rfl,show le = comparison false from rfl]
  unfold Formula.Alpha
  rfl

theorem binary : Expected.binary := by
  have base : RCA0 ⊆ WKL0 := Set.subset_union_left
  let A := givenSpace.conj treeEq
  let C := Formula.exSet 6 separates
  have readout : Derives RCA0 (.imp A (.imp (path 7 8) C)) := by
    let B := givenSpace.conj (treeEq.conj (path 7 8))
    have d : Derives RCA0 (.imp B (.imp pathEq C)) := by
      apply prove
      intro W r
      have g := sound W r fromPath
      have k := sound W r (existsIntro 6 separates)
      simp only [sImp] at *
      exact fun h m => k (g h m)
    have u := useSet (T := RCA0) (i := 6) (a := B) (c := C)
      (Set.Subset.refl _) (by decide) (by simp [C,Formula.exSet,Formula.fs]) d
    have p : Derives RCA0 (.exSet 6 pathEq) := boundedSet 9 6 acceptsPath (.mem ..) (by decide)
    apply prove
    intro W r
    have h := sound W r u
    simp only [A,B,sImp,sAnd] at *
    exact fun ⟨g,t⟩ y => h ⟨g,t,y⟩ (sound W r p)
  have elimPath := useSet (T := RCA0) (i := 8) (a := A) (c := C)
    (Set.Subset.refl _) (by decide) (by decide) readout
  have transfer : Derives RCA0 (.imp (.imp bigTree (.exSet 8 (path 7 8)))
      (.imp givenSpace (.imp treeEq C))) := by
    apply prove
    intro W r
    have e := sound W r elimPath
    have g := sound W r big
    simp only [A,sImp,sAnd] at *
    exact fun h a t => e ⟨a,t⟩ (h (g a t))
  have elimTree := useSet base (i := 7) (a := givenSpace) (c := C)
    (by decide) (by decide) (cut (RMLogic.weaken base transfer) wkl)
  have t : Derives RCA0 (.exSet 7 treeEq) := boundedSet 13 7 accept acceptD (by decide)
  change Derives WKL0 (.imp givenSpace C)
  refine cut (RMLogic.weaken base (prove _ ?_)) elimTree
  intro W r
  simp only [sImp]
  exact fun h a => h a (sound W r t)

end
end PC2D1.FND05.RMSubspace
