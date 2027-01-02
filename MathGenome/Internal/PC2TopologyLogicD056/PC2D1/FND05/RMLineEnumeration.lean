import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMLineEnumeration
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMGraphs

namespace PC2D1.FND05.RMLineEnumeration
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs RMVector Function
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem bounded : Delta0 test :=
  .ex false 5 (v 8) (by decide) (.ex false 6 (v 8) (by decide)
    (dc (.equal ..) (.imp (.neg (dc (.mem ..) (.mem ..))) (dc (.neg (.mem ..)) (.equal ..)))))

theorem existsGraph : Derives RCA0 (.exSet 7 exactGraph) := by
  have m : deltaInstance 8 7 test test.neg ∈ RCA0 :=
    Or.inr ⟨8,7,test,test.neg,sd bounded,sd (.neg bounded),by decide,by decide,rfl⟩
  have c : Derives RCA0 (.all 8 (.iff test test.neg.neg)) := by
    apply prove
    intro w r
    simp [sAll,sIff,sNeg]
  exact ⟨.mp (RMLogic.specializeClosure ⟨.premise _ m⟩).some c.some⟩

variable (w : World)
local notation "N" => w.Num
def M (s : Nat) (x : N) := w.holds (.mem (rep w x) s)
def R (s : Nat) (x y z : N) := M w s (pairN w (pairN w x y) z)

theorem sMem (r : Env w) (t : Tm) (s : Nat) : S w r (.mem t s) ↔ M w s (E w r t) := by
  let u := t.subst (rep w ∘ r)
  let z := rep w (w.val u)
  have h (x y : Tm) (e : w.val x = w.val y) :
      w.holds (.mem x s) → w.holds (.mem y s) := by
    have d : Derives RCA0 (.imp (.equal x y) (.imp (.mem x s) (.mem y s))) :=
      ⟨.replace 0 (.mem (v 0) s) x y _ _ rfl rfl⟩
    exact (w.imp ..).mp ((w.imp ..).mp (w.sound d) ((w.eq ..).mpr e))
  exact ⟨h u z (vr ..).symm,h z u (vr ..)⟩

theorem sOp (r : Env w) (s i j k : Nat) :
    S w r (op s i j k) ↔ R w s (r i) (r j) (r k) := by
  simp [op,graphAt,pairMem,sMem,ep,R]

theorem sExact (r : Env w) (h : S w r exactGraph) (i x : N) :
    M w 7 (pairN w i x) ↔ (M w 0 i ∧ R w 5 i (r 3) x) ∨ (¬ M w 0 i ∧ x = r 2) := by
  simp [exactGraph,sAll,sIff,holds,sMem,test,sBound _ _ 5 8 _ (by decide),
    sBound _ _ 6 8 _ (by decide),sAnd,sEq,ep,output,sOr,sNeg,sameCode,sOp] at h
  rw [h]
  constructor
  · rintro ⟨a,_,b,_,e,k⟩
    obtain ⟨rfl,rfl⟩ := pInj w e
    exact k
  · exact fun k => ⟨i,(pBound w i x).1,x,(pBound w i x).2,rfl,k⟩

def Total {α : Type} (A B C : α → Prop) (f : α → α → α → Prop) :=
  ∀ x, A x → ∀ y, B y → ∃ z, f x y z ∧ C z ∧ ∀ u, f x y u → z = u

variable {α : Type} {A B C : α → Prop} {f : α → α → α → Prop}
theorem Total.unique (h : Total A B C f) {x y z u} (a : A x) (b : B y)
    (p : f x y z) (q : f x y u) : z = u := by
  obtain ⟨_,_,_,e⟩ := h x a y b
  exact (e _ p).symm.trans (e _ q)

theorem Total.closed (h : Total A B C f) {x y z} (a : A x) (b : B y)
    (p : f x y z) : C z := by
  obtain ⟨_,_,c,e⟩ := h x a y b
  exact e _ p ▸ c

theorem sBinary (r : Env w) (g s t u : Nat) :
    S w r (binaryGraph g s t u) ↔ Total (M w s) (M w t) (M w u) (R w g) := by
  simp [binaryGraph,bothIn,within,holds,witness,sameCode,sAll,sEx,sImp,sAnd,sMem,sOp,sEq,Total]

structure Laws (r : Env w) : Prop where
  kv : M w 1 (r 3)
  nz : r 3 ≠ r 2
  k0 : M w 0 (r 0)
  k1 : M w 0 (r 1)
  diff : r 0 ≠ r 1
  v0 : M w 1 (r 2)
  plus : Total (M w 0) (M w 0) (M w 0) (R w 2)
  prod : Total (M w 0) (M w 0) (M w 0) (R w 3)
  add : Total (M w 1) (M w 1) (M w 1) (R w 4)
  act : Total (M w 0) (M w 1) (M w 1) (R w 5)
  swap : ∀ a, M w 0 a → ∀ b, M w 0 b → ∀ c, R w 2 a b c → R w 2 b a c
  kid : ∀ a, M w 0 a → R w 2 a (r 0) a ∧ ∃ b, M w 0 b ∧ R w 2 a b (r 0)
  vid : ∀ a, M w 1 a → R w 4 a (r 2) a ∧ ∃ b, M w 1 b ∧ R w 4 a b (r 2)
  unit : ∀ a, M w 1 a → R w 5 (r 1) a a
  assoc : ∀ a, M w 1 a → ∀ b, M w 1 b → ∀ c, M w 1 c →
    ∃ d, R w 4 a b d ∧ ∃ e, R w 4 b c e ∧ ∃ f, R w 4 d c f ∧ R w 4 a e f
  scale : ∀ a, M w 0 a → ∀ b, M w 0 b → ∀ c, M w 1 c →
    ∃ d, R w 3 a b d ∧ ∃ e, R w 5 b c e ∧ ∃ f, R w 5 d c f ∧ R w 5 a e f
  dist : ∀ a, M w 0 a → ∀ b, M w 0 b → ∀ c, M w 1 c →
    ∃ d, R w 2 a b d ∧ ∃ e, R w 5 a c e ∧ ∃ f, R w 5 b c f ∧
      ∃ g, R w 5 d c g ∧ R w 4 e f g

theorem laws (r : Env w) (h : S w r hypothesis) : Laws w r := by
  simp only [hypothesis,vectorSpace,fieldPresentation,additiveGroup,sAnd,sBinary,
    sNeg,sameCode,sEq,ev,holds,sMem] at h
  rcases h with ⟨⟨⟨⟨p,k,comm,_,ki⟩,m,u,d,_⟩,⟨a,z,_,aa,vi⟩,s,one,sc,_,di⟩,v,n⟩
  simp [commutative,associative,tripleIn,bothIn,within,witness,holds,sAll,sImp,sAnd,sEx,sOp,sMem]
      at comm ki vi one aa sc di
  refine ⟨v,n,k,u,d,z,p,m,a,s,comm,?_,?_,?_,?_,?_,?_⟩
  all_goals assumption

namespace Laws
variable {w} {r : Env w} (l : Laws w r)
include l

theorem sum {a b x y : N} (ha : M w 0 a) (hb : M w 0 b)
    (hx : R w 5 a (r 3) x) (hy : R w 5 b (r 3) y) :
    ∃ d, R w 2 a b d ∧ ∃ z, R w 5 d (r 3) z ∧ R w 4 x y z := by
  obtain ⟨d,p,e,q,f,t,z,g,h⟩ := l.dist _ ha _ hb _ l.kv
  obtain rfl := l.act.unique ha l.kv hx q
  obtain rfl := l.act.unique hb l.kv hy t
  exact ⟨d,p,z,g,h⟩

theorem zero : R w 5 (r 0) (r 3) (r 2) := by
  obtain ⟨x,hx,vx,_⟩ := l.act _ l.k0 _ l.kv
  obtain ⟨d,p,z,g,h⟩ := l.sum l.k0 l.k0 hx hx
  have e := l.plus.unique l.k0 l.k0 p (l.kid _ l.k0).1
  subst d
  have e := l.act.unique l.k0 l.kv g hx
  subst z
  obtain ⟨y,vy,hy⟩ := (l.vid _ vx).2
  obtain ⟨b,hb,c,hc,f,hf,ht⟩ := l.assoc _ vx _ vx _ vy
  have e := l.add.unique vx vx hb h
  subst b
  have e := l.add.unique vx vy hc hy
  subst c
  have e := (l.add.unique vx l.v0 (l.vid _ vx).1 ht).trans (l.add.unique vx vy hf hy)
  rw [e] at hx
  exact hx
end Laws

theorem evalVar (r : Env w) (i : Nat) : E w r (.var i) = r i := ev ..

theorem enumeration : Expected.enumeration := by
  refine ⟨bounded,existsGraph,prove _ ?_⟩
  intro W r
  rw [sImp]
  intro h
  rw [sImp]
  intro hg
  have l := laws W r h
  have e := sExact W r hg
  simp [correct,functionOn,rangeLaw,projected,multiple,witness,atPair,output,
    holds,sameCode,sAll,sImp,sIff,sAnd,sOr,sEx,sNeg,sEq,sOp,graphAt,pairMem,sMem,ep,evalVar]
  refine ⟨?_,e,?_,?_⟩
  · intro i
    by_cases hi : M W 0 i
    · obtain ⟨x,hx,_,u⟩ := l.act _ hi _ l.kv
      refine ⟨x,(e ..).mpr (.inl ⟨hi,hx⟩),?_⟩
      intro y hy
      exact (u y (((e ..).mp hy).resolve_right (fun k => k.1 hi)).2).symm
    · refine ⟨r 2,(e ..).mpr (.inr ⟨hi,rfl⟩),?_⟩
      intro y hy
      exact (((e ..).mp hy).resolve_left (fun k => hi k.1)).2
  · intro i x hx
    rcases (e ..).mp hx with ⟨hi,p⟩ | ⟨_,rfl⟩
    · exact l.act.closed hi l.kv p
    · exact l.v0
  · intro x
    constructor
    · rintro ⟨i,hi⟩
      rcases (e ..).mp hi with ⟨k,p⟩ | ⟨_,rfl⟩
      · exact ⟨l.act.closed k l.kv p,i,k,p⟩
      · exact ⟨l.v0,_,l.k0,l.zero⟩
    · rintro ⟨_,i,k,p⟩
      exact ⟨i,(e ..).mpr (.inl ⟨k,p⟩)⟩

theorem conditional : Expected.conditional := by
  apply prove
  intro W r
  rw [sImp]
  intro h
  have l := laws W r h
  simp only [sImp,rangeLaw,isRange,sAll,sIff]
  intro g y
  have line (x : W.Num) := (y x).trans (g x)
  simp [holds,sMem,multiple,witness,sAnd,sEx,sOp] at line
  have hz := (line _).mpr ⟨l.v0,_,l.k0,l.zero⟩
  have hv := (line _).mpr ⟨l.kv,_,l.k1,l.unit _ l.kv⟩
  have sub : S W r subspace := by
    simp [subspace,closedUnder,bothIn,within,holds,sAll,sImp,sAnd,sMem,sOp]
    refine ⟨fun x hx => ((line x).mp hx).1,hz,?_,?_⟩
    · intro x hx y' hy z p
      obtain ⟨vx,a,ha,ax⟩ := (line x).mp hx
      obtain ⟨vy,b,hb,by'⟩ := (line y').mp hy
      obtain ⟨d,hd,t,ht,q⟩ := l.sum ha hb ax by'
      have e := l.add.unique vx vy q p
      subst t
      exact (line z).mpr ⟨l.add.closed vx vy p,d,l.plus.closed ha hb hd,ht⟩
    · intro a ha x hx z p
      obtain ⟨vx,b,hb,bx⟩ := (line x).mp hx
      obtain ⟨d,hd,u,hu,t,ht,q⟩ := l.scale _ ha _ hb _ l.kv
      have e := l.act.unique hb l.kv hu bx
      subst u
      have e := l.act.unique ha vx q p
      subst t
      exact (line z).mpr ⟨l.act.closed ha vx p,d,l.prod.closed ha hb hd,ht⟩
  simp [properties,nonzeroProper,independentPair,within,witness,holds,sameCode,
    sAnd,sImp,sAll,sEx,sNeg,sMem,sOp,sEq,sub]
  refine ⟨hv,?_⟩
  intro _ hw ind
  have out : ¬ M W 6 (r 4) := by
    intro hy
    obtain ⟨_,a,ha,hav⟩ := (line _).mp hy
    obtain ⟨b,hb,hab⟩ := (l.kid _ ha).2
    obtain ⟨x,hx,_,_⟩ := l.act _ hb _ l.kv
    obtain ⟨d,hd,z,hz',q⟩ := l.sum hb ha hx hav
    have e := l.plus.unique hb ha hd (l.swap _ ha _ hb _ hab)
    subst d
    have e := l.act.unique l.k0 l.kv hz' l.zero
    subst z
    exact l.diff (ind _ hb _ l.k1 _ _ hx (l.unit _ hw) q).2.symm
  exact ⟨out,⟨_,hv,l.nz⟩,⟨_,hw,out⟩⟩

end
end PC2D1.FND05.RMLineEnumeration
