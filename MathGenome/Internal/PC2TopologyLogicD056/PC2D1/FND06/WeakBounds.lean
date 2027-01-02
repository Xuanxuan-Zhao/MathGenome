import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.WeakBounds
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakOpen
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.WeakBounds
open JointFoundations.FND02 FirstOrder.Language WeakRanks WeakOpen
open JointFoundations.FND02.Core (graphValue graphOn setIncl kuratowski)
open GameRules (Player)
open private satAnd satAll satEx satBall satBex satExact satK satMem satEval satGraph
  satImp satNeg satOr satIff satEq from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakRanks

set_option linter.unusedSectionVars false
variable {α M : Type} [Nonempty M] {E : M → M → Prop}
local notation "Sat" => Core.satisfies
local notation "Weak" => fun R => SetTheory.models R WeakTheory.base
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "u1" x:max => some x
local notation "u2" x:max => some (some x)
local notation "u3" x:max => some (some (some x))
variable {d r a b c t w h l g x y z : M}

theorem smallerLevel (H : Weak E) (p : Level E d r) (ad : setIncl E a d) :
    ∃ b, Level E a b ∧ setIncl E b r := by
  obtain ⟨b,hb⟩ := subsetWeak H (Core.mem v0 (u1 (0 : Fin 1)) ⊔
    Core.subset v0 (u1 0)) ![a] r (fun x => E x a ∨ setIncl E x a)
    (by intro x; rw [satOr,satMem,satSub]; rfl)
  refine ⟨b,fun x => ?_,fun x hx => ((hb x).mp hx).1⟩
  rw [hb]
  exact and_iff_right_of_imp (fun hx => hx.elim (fun h => p.up x (ad x h))
    (fun h => p.pow (subTrans h ad)))

theorem supplyBelow (H : Weak E) (B : Block E d r) (ad : setIncl E a d) (n : ℕ) :
    Supply E n a := by
  obtain ⟨p,eq,_,levels⟩ := B n
  subst d
  suffices ∀ k i, i+k ≤ n → ∀ x, setIncl E x (p i) → Supply E k x from
    this n 0 (by omega) a ad
  intro k
  induction k with
  | zero => exact fun _ _ _ _ => trivial
  | succ k ih =>
    intro i h x hx
    obtain ⟨y,hy,ys⟩ := smallerLevel H (show Level E (p i) (p (i+1)) from
      levels i (by omega)) hx
    exact ⟨y,hy,ih (i+1) (by omega) y ys⟩

theorem relBound (p : Level E a b) (q : Level E b c)
    (h : Rel E x y z) (xa : setIncl E x a) (ya : setIncl E y a) : setIncl E z c := by
  intro i hi
  obtain ⟨j,hj,k,hk,pair⟩ := h i hi
  exact p.pair q (xa j hj) (ya k hk) pair

theorem smallSubset (B : Block E d r) (ad : setIncl E a d) : E a r := by
  obtain ⟨p,eq,pr,hp⟩ := B 1
  subst d
  exact pr a ((hp 0 (by decide) a).mpr (.inr ad))

theorem smallRel (B : Block E d r) (ad : setIncl E a d) (bd : setIncl E b d)
    (f : Rel E a b g) : E g r := by
  obtain ⟨p,eq,pr,hp⟩ := B 3
  subst d
  exact pr g ((hp 2 (by decide) g).mpr (.inr
    (relBound (a := p 0) (b := p 1) (c := p 2) (hp 0 (by decide)) (hp 1 (by decide)) f ad bd)))

theorem hartogsBounds (B : Block E d r) (ad : setIncl E a d) (o : Hartogs E a h l) :
    E h r ∧ E l r ∧ ∀ P w u g z, Marking E P w a u h l g z → E g r ∧ E z r := by
  obtain ⟨p,eq,pr,hp⟩ := B 10
  subst d
  have L0 : Level E (p 0) (p 1) := hp 0 (by decide)
  have L1 : Level E (p 1) (p 2) := hp 1 (by decide)
  have L2 : Level E (p 2) (p 3) := hp 2 (by decide)
  have L3 : Level E (p 3) (p 4) := hp 3 (by decide)
  have L4 : Level E (p 4) (p 5) := hp 4 (by decide)
  have L5 : Level E (p 5) (p 6) := hp 5 (by decide)
  have L6 : Level E (p 6) (p 7) := hp 6 (by decide)
  have L7 : Level E (p 7) (p 8) := hp 7 (by decide)
  have L8 : Level E (p 8) (p 9) := hp 8 (by decide)
  have L9 : Level E (p 9) (p 10) := hp 9 (by decide)
  have up : setIncl E (p 1) (p 7) :=
    subTrans L1.up (subTrans L2.up (subTrans L3.up (subTrans L4.up (subTrans L5.up L6.up))))
  have hh : setIncl E h (p 7) := by
    intro c hc
    obtain ⟨b,s,_,_,cl⟩ := (o.2.2.1 c).mp hc
    apply L6.pow
    intro z hz
    obtain ⟨v,f,k,va,wo,_⟩ := (cl z).mp hz
    have vd := subTrans va ad
    exact L4.pair L5 (L3.up _ (L2.up _ (L1.up _ (L0.pow vd))))
      (L3.pow (relBound L1 L2 wo.1 (subTrans vd L0.up) (subTrans vd L0.up))) k
  refine ⟨pr h (L9.up _ (L8.up _ (L7.pow hh))),
    pr l (L9.pow (relBound L7 L8 o.1.1 hh hh)),?_⟩
  intro P w u g z m
  refine ⟨pr g (L9.pow ?_),smallSubset B (subTrans (fun x hx =>
    ((m.2.2.2 x).mp hx).1) ad)⟩
  intro i hi
  obtain ⟨j,hj,v,k⟩ := m.1.2 i hi
  obtain ⟨y,hy,sy⟩ := m.2.1 j hj
  have ev := (m.1.1.2 j hj).unique (show graphValue E g j v from ⟨i,hi,k⟩) hy
  subst v
  exact L7.pair L8 (hh j hj) (up y (L0.pow fun x hx => ad x ((sy x).mp hx).1)) k

theorem bounds : Expected.bounds := by
  intro M ne E H d r B a b ad bd
  refine ⟨fun x hx => smallSubset B (subTrans hx ad),fun _ f => smallRel B ad bd f,?_,?_⟩
  · obtain ⟨p,eq,pr,hp⟩ := B 4
    subst d
    have L : Level E (p 0) (p 1) := hp 0 (by decide)
    have N : Level E (p 1) (p 2) := hp 1 (by decide)
    have O : Level E (p 2) (p 3) := hp 2 (by decide)
    have Q : Level E (p 3) (p 4) := hp 3 (by decide)
    obtain ⟨s,hs⟩ := subsetWeak H (Core.subset v0 (u1 (0 : Fin 1))) ![a] (p 1)
      (fun x => setIncl E x a) (fun _ => satSub ..)
    have ss : setIncl E s (p 1) := fun x hx => ((hs x).mp hx).1
    exact ⟨s,pr _ (Q.up _ (O.up _ (N.pow ss))),fun x => (hs x).trans
      (and_iff_right_of_imp fun h => L.pow (subTrans h ad)),
      fun f hf => pr f (Q.pow (relBound N O hf ss ss))⟩
  · intro P w u
    have s := supplyBelow H B ad 12
    obtain ⟨h,l,o⟩ := hartogs M E H a s
    obtain ⟨g,z,m⟩ := marking H s o P w u
    obtain ⟨hr,lr,k⟩ := hartogsBounds B ad o
    exact ⟨h,l,g,z,o,m,hr,lr,k P w u g z m⟩


theorem rootWin {P : Player} {G : M → Prop} (empty : WeakRanks.Empty E x)
    (win : WinsFrom E P w a t x G) :
    ∃ s, setIncl E s t ∧ Strat E P w a t s ∧ ∀ p, Branch E w a s p → G p := by
  obtain ⟨s,_,sub,pr,play,_,goal⟩ := win
  refine ⟨s,sub,?_,goal⟩
  have all (y : M) (hy : E y s) := play y hy (fun z hz => (empty z hz).elim)
  simp only [Strat,WeakTheory.strategy,WeakTheory.quasi,satAnd,satSub,satBall,satImp,
    satNeg,satTurn,satChild,satMem,satEq,Option.elim,id]
  exact ⟨⟨⟨pr,sub⟩,fun y hy => (all y hy).2⟩,fun y hy turn z hz v hv h =>
    (all y hy).1 turn z hz h.1 v hv h.2⟩

theorem clopen : Expected.clopen := by
  intro M ne E H w a t u d r B td hw pr ut
  obtain ⟨_,⟨x,xt,empty⟩,_⟩ := (satPruned ..).mp pr
  obtain ⟨_,_,_,b,_,_,win⟩ := openGame M E H .I w a t u (supplyBelow H B td 12) hw pr ut
  by_cases xb : E x b
  · obtain ⟨s,st,strat,goal⟩ := rootWin empty ((win x xt).1 xb)
    exact ⟨.I,s,smallSubset B (subTrans st td),strat,goal⟩
  · obtain ⟨s,st,strat,goal⟩ := rootWin empty ((win x xt).2 xb).1
    exact ⟨.II,s,smallSubset B (subTrans st td),strat,goal⟩


section Rec
variable {n : ℕ}
variable {q : Form (Option (Option (Option (Fin n))))} {v : Fin n → M} {i j f : M}

def Occurs (E : M → M → Prop) (h l b : M) (q : Form (Option (Option (Option (Fin n))))) (v : Fin n → M) (i y : M) :=
  ∃ c g, Initial E h l b c g ∧ Valid E (Rule E q v) g ∧ graphValue E g i y

def ruleForm (q : Form (Option (Option (Option (Fin n))))) (v : Fin n → α) (i g y : α) : Form α :=
  Formula.relabel (fun z => z.elim y (fun a => a.elim g (fun j => j.elim i v))) q

theorem satRule (q : Form (Option (Option (Option (Fin n))))) (v : Fin n → α) (i g y : α) (s : α → M) :
    Sat E (ruleForm q v i g y) s ↔ Rule E q (s ∘ v) (s i) (s g) (s y) := by
  let _ := Core.interpret E
  simp only [ruleForm,Rule,Core.satisfies,Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext z
  rcases z with _|(_|(_|j)) <;> rfl

def initialForm (h l b c g : α) : Form α :=
  Core.functionGraph g c ⊓ Core.subset c h ⊓
  Core.ball g (Core.bex (u1 c) (Core.bex (u2 b) (Core.pair v1 v0 v2))) ⊓
  Core.ball c (Core.univ ((Core.eval (u2 l) v1 v0).imp (Core.mem v0 (u2 c))))

def occursForm (h l b : α) (q : Form (Option (Option (Option (Fin n))))) (v : Fin n → α) (i y : α) : Form α :=
  Core.exist (Core.exist (initialForm (u2 h) (u2 l) (u2 b) v1 v0 ⊓
    Core.univ (Core.univ ((Core.eval v2 v1 v0).imp
      (ruleForm q (fun k => some (u3 (v k))) v1 v2 v0))) ⊓ Core.eval v0 (u2 i) (u2 y)))

theorem satOccurs (h l b : α) (q : Form (Option (Option (Option (Fin n))))) (v : Fin n → α) (i y : α) (s : α → M) :
    Sat E (occursForm h l b q v i y) s ↔ Occurs E (s h) (s l) (s b) q (s ∘ v) (s i) (s y) := by
  simp only [occursForm,initialForm,satEx,satAnd,satGraph,satSub,satBall,satBex,satK,
    satAll,satImp,satEval,satMem,satRule,Option.elim,Occurs,Initial,Rel,Valid,and_assoc]
  rfl

theorem rangeMem (A : Initial E h l b c g) (gy : graphValue E g i y) : E y b := by
  obtain ⟨z,hz,k⟩ := gy
  obtain ⟨j,_,x,hx,k'⟩ := A.2.2.1 z hz
  obtain ⟨rfl,rfl⟩ := pairCoords k k'
  exact hx

structure RecHyp (E : M → M → Prop) (h l b : M) (q : Form (Option (Option (Option (Fin n))))) (v : Fin n → M) : Prop where
  weak : Weak E
  order : WO E h l
  same : ∀ i, E i h → ∀ c g, Initial E h l b c g → ∀ c' g', Initial E h l b c' g' →
    Past E l i g g' → ∀ y, Rule E q v i g y ↔ Rule E q v i g' y
  step : ∀ i, E i h → ∀ c g, Initial E h l b c g → Valid E (Rule E q v) g →
    (∀ j, E j c ↔ graphValue E l i j) → ∃! y, E y b ∧ Rule E q v i g y

variable (D : RecHyp E h l b q v)
include D

theorem cutRun (A : Initial E h l b c g) (V : Valid E (Rule E q v) g) (ic : E i c) :
    ∃ a f, Initial E h l b a f ∧ Valid E (Rule E q v) f ∧
      (∀ j, E j a ↔ graphValue E l i j) ∧ Past E l i g f := by
  obtain ⟨a,ha⟩ := subsetWeak D.weak (Core.eval (u1 (0 : Fin 2)) (u1 1) v0)
    ![l,i] c (graphValue E l i) (fun _ => satEval ..)
  have dom (j) : E j a ↔ graphValue E l i j :=
    (ha j).trans (and_iff_right_of_imp (A.2.2.2 i ic j))
  obtain ⟨f,hf,pick⟩ := graphWeak D.weak (Core.eval (u2 (0 : Fin 1)) v1 v0)
    ![g] a b (graphValue E g) (fun _ _ => satEval ..) (by
      intro j ja
      have u := A.1.1.2 j ((ha j).mp ja).1
      obtain ⟨x,hx⟩ := u.exists
      exact ⟨x,⟨rangeMem A hx,hx⟩,fun _ hy => u.unique hy.2 hx⟩)
  have past : Past E l i g f := by
    intro j ij y
    have ja := (dom j).mpr ij
    obtain ⟨x,_,fx,gx⟩ := pick j ja
    exact ⟨fun gy => (A.1.1.2 j ((ha j).mp ja).1).unique gx gy ▸ fx,
      fun fy => (hf.1.2 j ja).unique fx fy ▸ gx⟩
  have down (j) (ja : E j a) (k) (jk : graphValue E l j k) :=
    (dom k).mpr (D.order.2.2.2.1 i j k ((dom j).mp ja) jk)
  have af : Initial E h l b a f := by
    refine ⟨hf,fun j ja => A.2.1 j ((ha j).mp ja).1,?_,down⟩
    intro z hz
    obtain ⟨j,ja,y,k⟩ := hf.2 z hz
    exact ⟨j,ja,y,rangeMem A ((past j ((dom j).mp ja) y).mpr ⟨z,hz,k⟩),k⟩
  refine ⟨a,f,af,?_,dom,past⟩
  intro j y fy
  have ja := (hf.1.1 j).mpr ⟨y,fy⟩
  exact (D.same j (af.2.1 j ja) c g A a f af (fun k jk =>
    past k ((dom k).mp (down j ja k jk))) y).mp (V j y ((past j ((dom j).mp ja) y).mpr fy))


theorem uniqueValue (hi : Occurs E h l b q v i x) (hi' : Occurs E h l b q v i y) : x = y := by
  let Bad := fun j => ∃ x y, Occurs E h l b q v j x ∧ Occurs E h l b q v j y ∧ x ≠ y
  obtain ⟨s,hs⟩ := subsetWeak D.weak (Core.exist (Core.exist
    (occursForm (u3 (Sum.inl (0 : Fin 3))) (u3 (Sum.inl 1)) (u3 (Sum.inl 2)) q
      (fun k => u3 (Sum.inr k)) v2 v1 ⊓
     occursForm (u3 (Sum.inl 0)) (u3 (Sum.inl 1)) (u3 (Sum.inl 2)) q
      (fun k => u3 (Sum.inr k)) v2 v0 ⊓ (Core.eq v1 v0).not)))
    (Sum.elim ![h,l,b] v) h Bad (by
      intro j
      simp only [satEx,satAnd,satOccurs,satNeg,satEq,Option.elim,and_assoc]
      rfl)
  by_contra ne
  have ih : E i h := by
    obtain ⟨c,g,A,_,gx⟩ := hi
    exact A.2.1 i ((A.1.1.1 i).mpr ⟨x,gx⟩)
  obtain ⟨j,js,mn⟩ := D.order.2.2.2.2 s (fun k hk => ((hs k).mp hk).1)
    ⟨i,(hs i).mpr ⟨ih,x,y,hi,hi',ne⟩⟩
  obtain ⟨jh,u,z,⟨c,g,A,V,gu⟩,⟨a,f,B,W,fz⟩,nz⟩ := (hs j).mp js
  have jc := (A.1.1.1 j).mpr ⟨u,gu⟩
  have ja := (B.1.1.1 j).mpr ⟨z,fz⟩
  have same : Past E l j g f := by
    intro k jk y
    have kc := A.2.2.2 j jc k jk
    have ka := B.2.2.2 j ja k jk
    have eq (x y) (gx : graphValue E g k x) (fy : graphValue E f k y) : x = y :=
      by_contra fun xy => mn k ((hs k).mpr ⟨A.2.1 k kc,x,y,⟨c,g,A,V,gx⟩,⟨a,f,B,W,fy⟩,xy⟩) jk
    constructor
    · intro gy
      obtain ⟨x,fx⟩ := (B.1.1.1 k).mp ka
      exact (eq y x gy fx).symm ▸ fx
    · intro fy
      obtain ⟨x,gx⟩ := (A.1.1.1 k).mp kc
      exact eq x y gx fy ▸ gx
  obtain ⟨e,r,C,U,dom,past⟩ := cutRun D A V jc
  have tr := D.same j jh c g A e r C past
  exact nz ((D.step j jh e r C U dom).unique ⟨rangeMem A gu,(tr u).mp (V j u gu)⟩
    ⟨rangeMem B fz,(tr z).mp ((D.same j jh c g A a f B same z).mpr (W j z fz))⟩)

theorem maximalRun :
    ∃ c g, Initial E h l b c g ∧ Valid E (Rule E q v) g ∧
      ∀ i y, graphValue E g i y ↔ Occurs E h l b q v i y := by
  obtain ⟨c,hc⟩ := subsetWeak D.weak (Core.exist
    (occursForm (u2 (Sum.inl (0 : Fin 3))) (u2 (Sum.inl 1)) (u2 (Sum.inl 2)) q
      (fun k => u2 (Sum.inr k)) v1 v0)) (Sum.elim ![h,l,b] v) h
    (fun i => ∃ y, Occurs E h l b q v i y) (by
      intro i
      simp only [satEx,satOccurs,Option.elim]
      rfl)
  obtain ⟨g,hg,pick⟩ := graphWeak D.weak
    (occursForm (u2 (0 : Fin (n+3))) (u2 (Fin.succ 0)) (u2 (Fin.succ (Fin.succ 0))) q
      (fun k => u2 k.succ.succ.succ) v1 v0)
    (Fin.cons h (Fin.cons l (Fin.cons b v))) c b (Occurs E h l b q v)
    (by intro i y; rw [satOccurs]; simp only [Function.comp_def,Option.elim,Fin.cons_succ,Fin.cons_zero])
    (by
      intro i ic
      obtain ⟨_,y,a,f,A,V,fy⟩ := (hc i).mp ic
      exact ⟨y,⟨rangeMem A fy,a,f,A,V,fy⟩,fun z hz => uniqueValue D hz.2 ⟨a,f,A,V,fy⟩⟩)
  have spec (i y) : graphValue E g i y ↔ Occurs E h l b q v i y := by
    constructor
    · intro gy
      have ic := (hg.1.1 i).mpr ⟨y,gy⟩
      obtain ⟨x,_,gx,ox⟩ := pick i ic
      exact (hg.1.2 i ic).unique gx gy ▸ ox
    · rintro ⟨a,f,A,V,fy⟩
      have ih := A.2.1 i ((A.1.1.1 i).mpr ⟨y,fy⟩)
      obtain ⟨x,_,gx,ox⟩ := pick i ((hc i).mpr ⟨ih,y,a,f,A,V,fy⟩)
      exact uniqueValue D ox ⟨a,f,A,V,fy⟩ ▸ gx
  have C : Initial E h l b c g := by
    refine ⟨hg,fun i ic => ((hc i).mp ic).1,?_,?_⟩
    · intro z hz
      obtain ⟨i,ic,y,k⟩ := hg.2 z hz
      obtain ⟨a,f,A,_,fy⟩ := (spec i y).mp ⟨z,hz,k⟩
      exact ⟨i,ic,y,rangeMem A fy,k⟩
    · intro i ic j ij
      obtain ⟨_,y,a,f,A,V,fy⟩ := (hc i).mp ic
      have ja := A.2.2.2 i ((A.1.1.1 i).mpr ⟨y,fy⟩) j ij
      obtain ⟨x,fx⟩ := (A.1.1.1 j).mp ja
      exact (hc j).mpr ⟨A.2.1 j ja,x,a,f,A,V,fx⟩
  refine ⟨c,g,C,?_,spec⟩
  intro i y gy
  obtain ⟨a,f,A,V,fy⟩ := (spec i y).mp gy
  have ia := (A.1.1.1 i).mpr ⟨y,fy⟩
  refine (D.same i (A.2.1 i ia) a f A c g C ?_ y).mp (V i y fy)
  intro j ij x
  obtain ⟨z,fz⟩ := (A.1.1.1 j).mp (A.2.2.2 i ia j ij)
  exact ⟨fun fx => (spec j x).mpr ⟨a,f,A,V,fx⟩,fun gx =>
    uniqueValue D ⟨a,f,A,V,fz⟩ ((spec j x).mp gx) ▸ fz⟩


theorem extend (A : Initial E h l b c g) (V : Valid E (Rule E q v) g)
    (ih : E i h) (dom : ∀ j, E j c ↔ graphValue E l i j) :
    ∃ y, Occurs E h l b q v i y := by
  obtain ⟨y,⟨yb,ry⟩,_⟩ := D.step i ih c g A V dom
  obtain ⟨a,ha⟩ := subsetWeak D.weak (Core.mem v0 (u1 (0 : Fin 2)) ⊔ Core.eq v0 (u1 1))
    ![c,i] h (fun j => E j c ∨ j = i) (by intro j; rw [satOr,satMem,satEq]; rfl)
  have ic : ¬ E i c := mt (dom i).mp (D.order.2.1 i ih)
  obtain ⟨f,hf,pick⟩ := graphWeak D.weak
    (Core.eval (u2 (0 : Fin 3)) v1 v0 ⊔ (Core.eq v1 (u2 1) ⊓ Core.eq v0 (u2 2)))
    ![g,i,y] a b (fun j z => graphValue E g j z ∨ j = i ∧ z = y)
    (by intro j z; rw [satOr,satEval,satAnd,satEq,satEq]; rfl) (by
      intro j ja
      rcases ((ha j).mp ja).2 with jc|rfl
      · obtain ⟨z,gz⟩ := (A.1.1.1 j).mp jc
        refine ⟨z,⟨rangeMem A gz,.inl gz⟩,fun k hk => ?_⟩
        rcases hk.2 with gk|⟨rfl,_⟩
        · exact (A.1.1.2 j jc).unique gk gz
        · exact (ic jc).elim
      · refine ⟨y,⟨yb,.inr ⟨rfl,rfl⟩⟩,fun k hk => ?_⟩
        rcases hk.2 with gk|e
        · exact (ic ((A.1.1.1 _).mpr ⟨k,gk⟩)).elim
        · exact e.2)
  have ca : setIncl E c a := fun j jc => (ha j).mpr ⟨A.2.1 j jc,.inl jc⟩
  have casesF (j z) (fz : graphValue E f j z) :
      E z b ∧ (graphValue E g j z ∨ j = i ∧ z = y) := by
    have ja := (hf.1.1 j).mpr ⟨z,fz⟩
    obtain ⟨k,kb,fk,pk⟩ := pick j ja
    exact (hf.1.2 j ja).unique fk fz ▸ And.intro kb pk
  have down (j) (ja : E j a) (k) (jk : graphValue E l j k) : E k c := by
    rcases ((ha j).mp ja).2 with jc|rfl
    · exact A.2.2.2 j jc k jk
    · exact (dom k).mpr jk
  have F : Initial E h l b a f := by
    refine ⟨hf,fun j ja => ((ha j).mp ja).1,?_,fun j ja k jk => ca k (down j ja k jk)⟩
    intro z hz
    obtain ⟨j,ja,k,p⟩ := hf.2 z hz
    exact ⟨j,ja,k,(casesF j k ⟨z,hz,p⟩).1,p⟩
  have ia := (ha i).mpr ⟨ih,.inr rfl⟩
  obtain ⟨k,_,fk,pk⟩ := pick i ia
  have ky : k = y := pk.elim (fun gk => (ic ((A.1.1.1 _).mpr ⟨k,gk⟩)).elim) And.right
  refine ⟨y,a,f,F,?_,ky ▸ fk⟩
  intro j z fz
  have ja := (hf.1.1 j).mpr ⟨z,fz⟩
  apply (D.same j (F.2.1 j ja) c g A a f F ?_ z).mp
  · rcases (casesF j z fz).2 with gz|⟨rfl,rfl⟩
    · exact V j z gz
    · exact ry
  intro m jm x
  have mc := down j ja m jm
  have back (v) (fv : graphValue E f m v) : graphValue E g m v :=
    (casesF m v fv).2.resolve_right (fun e => ic (e.1 ▸ mc))
  obtain ⟨u,fu⟩ := (hf.1.1 m).mp (ca m mc)
  exact ⟨fun gx => (A.1.1.2 m mc).unique (back u fu) gx ▸ fu,back x⟩

end Rec

theorem recursion : Expected.recursion := by
  intro M ne E H h l b o n q v R same step
  have D : RecHyp E h l b q v := ⟨H,o,same,step⟩
  obtain ⟨c,g,A,V,spec⟩ := maximalRun D
  suffices c = h by subst c; exact ⟨g,A,V⟩
  apply extWeak H
  intro x
  refine ⟨A.2.1 x,fun xh => ?_⟩
  by_contra xc
  obtain ⟨a,ha⟩ := subsetWeak H (Core.mem v0 (u1 (0 : Fin 1))).not ![c] h
    (fun j => ¬ E j c) (fun _ => Iff.rfl)
  obtain ⟨i,ia,mn⟩ := o.2.2.2.2 a (fun j ja => ((ha j).mp ja).1) ⟨x,(ha x).mpr ⟨xh,xc⟩⟩
  obtain ⟨ih,ic⟩ := (ha i).mp ia
  have dom (j) : E j c ↔ graphValue E l i j := by
    constructor
    · intro jc
      rcases o.2.2.1 i ih j (A.2.1 j jc) with rfl|ij|ji
      · exact (ic jc).elim
      · exact ij
      · exact (ic (A.2.2.2 j jc i ji)).elim
    · intro ij
      by_contra jc
      exact mn j ((ha j).mpr ⟨(endpoints o ij).2,jc⟩) ij
  obtain ⟨y,oy⟩ := extend D A V ih dom
  exact ic ((A.1.1.1 i).mpr ⟨y,(spec i y).mpr oy⟩)


def Rest (E : M → M → Prop) (d l i g s : M) :=
  ∀ x, E x s ↔ E x d ∧ ¬ ∃ j, graphValue E l i j ∧ graphValue E g j x

def restForm (d l i g s : α) : Form α :=
  Core.exactSet (Core.mem v0 (u1 d) ⊓ (Core.exist
    (Core.eval (u2 l) (u2 i) v0 ⊓ Core.eval (u2 g) v0 v1)).not) s

theorem satRest (d l i g s : α) (v : α → M) :
    Sat E (restForm d l i g s) v ↔ Rest E (v d) (v l) (v i) (v g) (v s) := by
  simp only [restForm,satExact,satAnd,satMem,satNeg,satEx,satEval,Option.elim,Rest]

def pickForm (d l f i g y : α) : Form α :=
  Core.exist (restForm (u1 d) (u1 l) (u1 i) (u1 g) v0 ⊓
    (Core.eval (u1 f) v0 (u1 y) ⊔ (Core.empty v0 ⊓ Core.eq (u1 y) (u1 d))))

def Pick (E : M → M → Prop) (d l f i g y : M) :=
  ∃ s, Rest E d l i g s ∧ (graphValue E f s y ∨ WeakRanks.Empty E s ∧ y = d)

def pickRule : Form (Option (Option (Option (Fin 3)))) :=
  pickForm (u3 0) (u3 1) (u3 2) v2 v1 v0

theorem pickIff (d l f i g y : M) :
    Rule E pickRule ![d,l,f] i g y ↔ Pick E d l f i g y := by
  simp only [Rule,pickRule,pickForm,satEx,satAnd,satRest,satOr,satEval,Core.empty,
    satAll,satNeg,satMem,satEq,Option.elim,Pick,WeakRanks.Empty]
  rfl

theorem enumerate (H : Weak E) (o : Hartogs E d h l) (p : Level E d b) :
    ∃ g, graphOn E g h ∧ (∀ y, E y d → ∃ i, E i h ∧ graphValue E g i y) ∧
      ∀ y, E y d → ∀ i j, graphValue E g i y → graphValue E g j y → i = j := by
  obtain ⟨c,hc⟩ := subsetWeak H (Core.subset v0 (u1 (0 : Fin 1)) ⊓ Core.exist (Core.mem v0 v1))
    ![d] b (fun s => setIncl E s d ∧ ∃ x, E x s)
    (by intro s; rw [satAnd,satSub,satEx]; simp only [satMem,Option.elim]; rfl)
  obtain ⟨f,hf,sel⟩ := pickWeak H c (fun s sc => ((hc s).mp sc).2.2)
  have pick (s y) (fy : graphValue E f s y) : E y s := by
    have sc := (hf.1.1 s).mpr ⟨y,fy⟩
    obtain ⟨x,xs,fx⟩ := sel s sc
    exact (hf.1.2 s sc).unique fx fy ▸ xs
  have D : RecHyp E h l b pickRule ![d,l,f] := by
    refine ⟨H,o.1,?_,?_⟩
    · intro i _ a g _ a' g' _ past y
      rw [pickIff,pickIff]
      have eq : Rest E d l i g = Rest E d l i g' := by
        funext s
        unfold Rest
        have same (x) : (∃ j, graphValue E l i j ∧ graphValue E g j x) ↔
            ∃ j, graphValue E l i j ∧ graphValue E g' j x :=
          exists_congr fun j => and_congr_right fun ij => past j ij x
        simp only [same]
      unfold Pick
      rw [eq]
    · intro i _ a g _ _ _
      obtain ⟨s,hs⟩ := subsetWeak H (Core.exist (Core.eval (u2 (0 : Fin 3)) (u2 1) v0 ⊓
        Core.eval (u2 2) v0 v1)).not ![l,i,g] d
        (fun x => ¬ ∃ j, graphValue E l i j ∧ graphValue E g j x)
        (by intro x; simp only [satNeg,satEx,satAnd,satEval,Option.elim]; rfl)
      have sd : setIncl E s d := fun x xs => ((hs x).mp xs).1
      have iff (y) : Rule E pickRule ![d,l,f] i g y ↔
          graphValue E f s y ∨ WeakRanks.Empty E s ∧ y = d := by
        rw [pickIff]
        refine ⟨?_,fun hy => ⟨s,hs,hy⟩⟩
        rintro ⟨t,ht,hy⟩
        have eq : t = s := extWeak H fun x => (ht x).trans (hs x).symm
        exact eq ▸ hy
      by_cases live : ∃ x, E x s
      · have sc := (hc s).mpr ⟨p.pow sd,sd,live⟩
        obtain ⟨x,xs,fx⟩ := sel s sc
        refine ⟨x,⟨p.up x (sd x xs),(iff x).mpr (.inl fx)⟩,fun y hy => ?_⟩
        exact (hf.1.2 s sc).unique (((iff y).mp hy.2).resolve_right fun e => e.1 x xs) fx
      · refine ⟨d,⟨p.pow (subRefl d),(iff d).mpr (.inr ⟨fun x xs => live ⟨x,xs⟩,rfl⟩)⟩,
          fun y hy => ?_⟩
        exact (((iff y).mp hy.2).resolve_left fun fy => live ⟨y,pick s y fy⟩).2
  obtain ⟨g,A,V⟩ := recursion M E H h l b o.1 pickRule ![d,l,f] D.same D.step
  have fresh (i j y) (yd : E y d) (gi : graphValue E g i y) (gj : graphValue E g j y) :
      ¬ graphValue E l i j := by
    obtain ⟨s,hs,k⟩ := (pickIff ..).mp (V i y gi)
    rcases k with fy|⟨_,rfl⟩
    · exact fun ij => ((hs y).mp (pick s y fy)).2 ⟨j,ij,gj⟩
    · exact (noCycle H _ _ yd yd).elim
  have unique (y) (yd : E y d) (i j) (gi : graphValue E g i y) (gj : graphValue E g j y) :
      i = j :=
    ((o.1.2.2.1 i ((A.1.1.1 i).mpr ⟨y,gi⟩) j ((A.1.1.1 j).mpr ⟨y,gj⟩)).resolve_right
      (fun k => k.elim (fresh i j y yd gi gj) (fresh j i y yd gj gi)))
  refine ⟨g,A.1,?_,unique⟩
  intro x xd
  by_contra miss
  have inside (i y) (gy : graphValue E g i y) : E y d := by
    obtain ⟨s,hs,k⟩ := (pickIff ..).mp (V i y gy)
    rcases k with fy|⟨empty,_⟩
    · exact ((hs y).mp (pick s y fy)).1
    · exact (empty x ((hs x).mpr ⟨xd,fun ⟨j,ij,gx⟩ =>
        miss ⟨j,(endpoints o.1 ij).2,gx⟩⟩)).elim
  refine o.2.1 ⟨g,A.1,?_,fun i j y gi gj => unique y (inside i y gi) i j gi gj⟩
  intro i ih
  obtain ⟨y,gy⟩ := (A.1.1.1 i).mp ih
  exact ⟨y,inside i y gy,gy⟩


local notation "u4" x:max => some (some (some (some x)))
theorem wellOrder : Expected.wellOrder := by
  intro M ne E H d r B
  have s := supplyBelow H B (subRefl d) 12
  obtain ⟨h,l,o⟩ := hartogs M E H d s
  obtain ⟨hr,lr,_⟩ := hartogsBounds B (subRefl d) o
  obtain ⟨b,p,_⟩ := s
  obtain ⟨g,hg,onto,uniq⟩ := enumerate H o p
  obtain ⟨prod,hp⟩ := productWeak H d d
  obtain ⟨f,hf⟩ := subsetWeak H
    (Core.bex (u1 (0 : Fin 4)) (Core.bex (u2 0) (Core.pair v1 v0 v2 ⊓
      Core.bex (u3 1) (Core.bex (u4 1)
        (Core.eval (some (u4 2)) v1 v3 ⊓ Core.eval (some (u4 2)) v0 v2 ⊓
          Core.eval (some (u4 3)) v1 v0)))))
    ![d,h,g,l] prod (fun z => ∃ x, E x d ∧ ∃ y, E y d ∧ kuratowski E x y z ∧
      ∃ i, E i h ∧ ∃ j, E j h ∧ graphValue E g i x ∧ graphValue E g j y ∧ graphValue E l i j)
    (by intro z; simp only [satBex,satK,satAnd,satEval,Option.elim,and_assoc]; rfl)
  have rel : Rel E d d f := fun z hz => (hp z).mp ((hf z).mp hz).1
  have clean {x y} (xy : graphValue E f x y) : E x d ∧ E y d := by
    obtain ⟨z,hz,k⟩ := xy
    obtain ⟨u,hu,v,hv,k'⟩ := rel z hz
    obtain ⟨rfl,rfl⟩ := pairCoords k k'
    exact ⟨hu,hv⟩
  have corr {x y i j} (xd : E x d) (yd : E y d) (ix : graphValue E g i x)
      (jy : graphValue E g j y) : graphValue E f x y ↔ graphValue E l i j := by
    constructor
    · rintro ⟨z,hz,k⟩
      obtain ⟨_,u,_,v,_,k',a,_,b,_,au,bv,ab⟩ := (hf z).mp hz
      obtain ⟨rfl,rfl⟩ := pairCoords k k'
      exact uniq x xd a i au ix ▸ uniq y yd b j bv jy ▸ ab
    · intro ij
      obtain ⟨z,k,_⟩ := pairWeak H x y
      obtain ⟨ih,jh⟩ := endpoints o.1 ij
      exact ⟨z,(hf z).mpr ⟨(hp z).mpr ⟨x,xd,y,yd,k⟩,x,xd,y,yd,k,i,ih,j,jh,ix,jy,ij⟩,k⟩
  refine ⟨h,l,f,o,⟨rel,?_,?_,?_,?_⟩,hr,lr,smallRel B (subRefl d) (subRefl d) rel⟩
  · intro x xd xx
    obtain ⟨i,ih,ix⟩ := onto x xd
    exact o.1.2.1 i ih ((corr xd xd ix ix).mp xx)
  · intro x xd y yd
    obtain ⟨i,ih,ix⟩ := onto x xd
    obtain ⟨j,jh,jy⟩ := onto y yd
    rcases o.1.2.2.1 i ih j jh with rfl|ij|ji
    · exact .inl ((hg.1.2 i ih).unique ix jy)
    · exact .inr (.inl ((corr xd yd ix jy).mpr ij))
    · exact .inr (.inr ((corr yd xd jy ix).mpr ji))
  · intro x y z xy yz
    obtain ⟨xd,yd⟩ := clean xy
    have zd := (clean yz).2
    obtain ⟨i,_,ix⟩ := onto x xd
    obtain ⟨j,_,jy⟩ := onto y yd
    obtain ⟨k,_,kz⟩ := onto z zd
    exact (corr xd zd ix kz).mpr (o.1.2.2.2.1 i j k
      ((corr xd yd ix jy).mp xy) ((corr yd zd jy kz).mp yz))
  · rintro a ad ⟨z,za⟩
    obtain ⟨c,hc⟩ := subsetWeak H
      (Core.bex (u1 (0 : Fin 2)) (Core.eval (u2 1) v1 v0)) ![a,g] h
      (fun i => ∃ x, E x a ∧ graphValue E g i x)
      (by intro i; simp only [satBex,satEval,Option.elim]; rfl)
    obtain ⟨k,kh,kz⟩ := onto z (ad z za)
    obtain ⟨i,ic,mn⟩ := o.1.2.2.2.2 c (fun j jc => ((hc j).mp jc).1)
      ⟨k,(hc k).mpr ⟨kh,z,za,kz⟩⟩
    obtain ⟨_,x,xa,ix⟩ := (hc i).mp ic
    refine ⟨x,xa,fun y ya xy => ?_⟩
    obtain ⟨j,jh,jy⟩ := onto y (ad y ya)
    exact mn j ((hc j).mpr ⟨jh,y,ya,jy⟩) ((corr (ad x xa) (ad y ya) ix jy).mp xy)


section Transfers
variable {s p m u f : M} {P : Player}

theorem stratIff :
    Strat E P w a t s ↔
      Sat E (WeakTheory.pruned w a s) id ∧ setIncl E s t ∧
      (∀ x, E x s → ¬ Turn E P w x → ∀ y, E y t → Child E x y → E y s) ∧
      (∀ x, E x s → Turn E P w x → ∀ y, E y s → ∀ z, E z s →
        Child E x y ∧ Child E x z → y = z) := by
  simp only [Strat,WeakTheory.strategy,WeakTheory.quasi,satAnd,satSub,satBall,satImp,
    satNeg,satTurn,satChild,satMem,satEq,Option.elim,id,and_assoc]

theorem satStrat (P : Player) (w a t s : α) (v : α → M) :
    Sat E (WeakTheory.strategy P w a t s) v ↔ Strat E P (v w) (v a) (v t) (v s) := by
  simp only [Strat,WeakTheory.strategy,WeakTheory.quasi,WeakTheory.pruned,satAnd,satSub,
    satBall,satImp,satNeg,satTurn,satChild,satMem,satEq,Option.elim,id,satTree,satBex,
    Core.empty,satAll]

theorem powerSet (H : Weak E) (B : Block E d r) (ad : setIncl E a d) :
    ∃ p, E p r ∧ ∀ x, E x p ↔ setIncl E x a := by
  obtain ⟨p,hp,spec,_⟩ := (bounds M E H d r B a a ad ad).2.2.1
  exact ⟨p,hp,spec⟩

theorem transferBound (H : Weak E) (B : Block E d r) (td : setIncl E t d)
    (sd : setIncl E s d) (tr : Transfer E P w a t b s p m f) : E f r := by
  obtain ⟨k,_,spec,small⟩ := (bounds M E H d r B d d (subRefl d) (subRefl d)).2.2.1
  obtain ⟨⟨c,hf,dom⟩,lift,_⟩ := tr
  apply small
  intro z hz
  obtain ⟨x,xc,y,xy⟩ := hf.2 z hz
  have st := (stratIff.mp ((dom x).mp xc)).2.1
  have tt := (stratIff.mp (lift x y ⟨z,hz,xy⟩).1).2.1
  exact ⟨x,(spec x).mpr (subTrans st sd),y,(spec y).mpr (subTrans tt td),xy⟩

/-- Assemble an internal graph from a formula for node membership.
The locality check concerns every node, including unreachable positions. -/
theorem assembleTransfer (H : Weak E) (B : Block E d r) (td : setIncl E t d)
    (sd : setIncl E s d) {n : ℕ} (q : BinaryForm (Fin n)) (v : Fin n → M)
    (L : M → M → Prop)
    (definable : ∀ x z, Sat E q (fun i => i.elim z (fun j => j.elim x v)) ↔ L x z)
    (ok : ∀ x, Strat E P w b s x → ∀ y, (∀ z, E z y ↔ E z t ∧ L x z) →
      Strat E P w a t y ∧ Agree E m x y ∧
      ∀ v, Branch E w a y v → ∃ u, Branch E w b x u ∧ Projects E s p u v)
    (locality : ∀ k, E k w → ∀ x x', Strat E P w b s x → Strat E P w b s x' →
      Agree E k x x' → ∀ z, E z t → Depth E z k → (L x z ↔ L x' z)) :
    ∃ f, Transfer E P w a t b s p m f ∧ E f r := by
  obtain ⟨k,_,pow⟩ := powerSet H B (subRefl d)
  obtain ⟨c,hc⟩ := subsetWeak H
    (WeakTheory.strategy P (u1 (0 : Fin 3)) (u1 1) (u1 2) v0)
    ![w,b,s] k (Strat E P w b s) (fun _ => satStrat ..)
  have dom (x) : E x c ↔ Strat E P w b s x :=
    (hc x).trans (and_iff_right_of_imp fun h => (pow x).mpr (subTrans (stratIff.mp h).2.1 sd))
  let R := fun x y => ∀ z, E z y ↔ E z t ∧ L x z
  obtain ⟨f,hf,pick⟩ := graphWeak H
    (Core.exactSet (Core.mem v0 (u3 (0 : Fin (n+1))) ⊓
      Core.applyReplacement q v2 v0 (fun j => u3 j.succ)) v0)
    (Fin.cons t v) c k R (by
      intro x y
      simp only [satExact,satAnd,satMem,satApply,Option.elim,Fin.cons_zero,
        Function.comp_def,Fin.cons_succ,R]
      exact forall_congr' fun z => iff_congr Iff.rfl (and_congr Iff.rfl (definable x z)))
    (by
      intro x _
      obtain ⟨y,hy⟩ := subsetWeak H q (fun i => i.elim x v) t (L x) (definable x)
      exact ⟨y,⟨(pow y).mpr (fun z hz => td z ((hy z).mp hz).1),hy⟩,fun u hu =>
        extWeak H fun z => (hu.2 z).trans (hy z).symm⟩)
  have data (x y) (xy : graphValue E f x y) : Strat E P w b s x ∧ R x y := by
    have xc := (hf.1.1 x).mpr ⟨y,xy⟩
    obtain ⟨a,_,xa,ha⟩ := pick x xc
    exact ⟨(dom x).mp xc,(hf.1.2 x xc).unique xa xy ▸ ha⟩
  suffices tr : Transfer E P w a t b s p m f from ⟨f,tr,transferBound H B td sd tr⟩
  refine ⟨⟨c,hf,dom⟩,fun x y xy => ok x (data x y xy).1 y (data x y xy).2,?_⟩
  intro i iw x y x' y' xy xy' agree z depth
  obtain ⟨sx,ry⟩ := data x y xy
  obtain ⟨sx',ry'⟩ := data x' y' xy'
  rw [ry z,ry' z]
  exact and_congr_right fun zt => locality i iw x x' sx sx' agree z zt depth

end Transfers


theorem advance (H : Weak E) (B : Block E d r) : ∃ b, Level E d b ∧ Block E b r := by
  obtain ⟨p,e,_,hp⟩ := B 1
  subst d
  have L : Level E (p 0) (p 1) := hp 0 (by decide)
  refine ⟨p 1,L,fun n => ?_⟩
  obtain ⟨q,hq,qr,levels⟩ := B (n+1)
  refine ⟨fun i => q (i+1),?_,qr,fun i hi => levels (i+1) (by omega)⟩
  apply extWeak H
  intro x
  rw [levels 0 (by omega),hq,L x]

theorem baseIncl (B : Block E d r) : setIncl E d r := by
  obtain ⟨p,e,pr,_⟩ := B 0
  exact e ▸ pr

theorem stringsBound (H : Weak E) (B : Block E d r)
    (wd : setIncl E w d) (bd : setIncl E b d) :
    ∃ k, Block E k r ∧ setIncl E d k ∧
      ∀ n, setIncl E n w → ∀ x, Seq E b n x → E x k := by
  obtain ⟨a,L,A⟩ := advance H B
  obtain ⟨c,N,C⟩ := advance H A
  obtain ⟨k,O,K⟩ := advance H C
  exact ⟨k,K,subTrans L.up (subTrans N.up O.up),fun n nw x hx =>
    O.pow (relBound L N hx.1 (subTrans nw wd) bd)⟩

theorem coverBounds (H : Weak E) (B : Block E d r)
    (wd : setIncl E w d) (bd : setIncl E b d) (td : setIncl E t d)
    {s p m f u yes no : M} (hw : Omega E w) (C : Cover E w a t b s p m f g)
    (D : Decides E w a t u b s p yes no) :
    E b r ∧ E s r ∧ E p r ∧ E f r ∧ E g r ∧ E yes r ∧ E no r ∧
    setIncl E b r ∧ setIncl E s r ∧ ∀ x, Branch E w b s x → E x r := by
  obtain ⟨k,K,dk,seq⟩ := stringsBound H B wd bd
  obtain ⟨pr,_,hp,proj,fI,fII⟩ := C
  have sk : setIncl E s k := by
    intro x xs
    obtain ⟨n,nw,sx,_⟩ := (satPruned ..).mp pr |>.1 x xs
    exact seq n (natFacts H hw n nw).2 x sx
  have tk := subTrans td dk
  refine ⟨smallSubset B bd,smallSubset K sk,smallRel K sk tk ?_,transferBound H K tk sk fI,
    transferBound H K tk sk fII,smallSubset K (subTrans D.1 sk),
    smallSubset K (subTrans D.2.1 sk),subTrans bd (baseIncl B),subTrans sk (baseIncl K),?_⟩
  · intro z hz
    obtain ⟨x,xs,y,xy⟩ := hp.2 z hz
    exact ⟨x,xs,y,(proj x y ⟨z,hz,xy⟩).1,xy⟩
  · intro x hx
    exact baseIncl K x (seq w (subRefl w) x ((satPlay w b s x id).mp hx).1)


namespace Token
variable {i n k p s v u : M}

def At (E : M → M → Prop) (x i y : M) :=
  setIncl E y x ∧ ∃ k, Dom E y k ∧ Succ E i k

def atForm (x i y : α) : Form α :=
  Core.subset y x ⊓ Core.exist (Core.domain (u1 y) v0 ⊓ Core.successor (u1 i) v0)

theorem satAt (x i y : α) (v : α → M) :
    Sat E (atForm x i y) v ↔ At E (v x) (v i) (v y) := by
  simp only [atForm,satAnd,satSub,satEx,satDom,Core.successor,satAll,satIff,satOr,
    satMem,satEq,Option.elim,At,Succ]

def Code (E : M → M → Prop) (t x y : M) :=
  ∃ n, Dom E x n ∧ Seq E t n y ∧ ∀ i u, graphValue E y i u → At E x i u

def codeForm (t x y : α) : Form α :=
  Core.exist (Core.domain (u1 x) v0 ⊓ seqCheck (u1 t) v0 (u1 y) ⊓
    Core.univ (Core.univ ((Core.eval (u3 y) v1 v0).imp (atForm (u3 x) v1 v0))))

theorem satCode (t x y : α) (v : α → M) :
    Sat E (codeForm t x y) v ↔ Code E (v t) (v x) (v y) := by
  simp only [codeForm,satEx,satAnd,satDom,satSeq,satAll,satImp,satEval,satAt,Option.elim,
    Code,and_assoc]

theorem domEq (H : Weak E) (dx : Dom E x n) (dx' : Dom E x k) : n = k :=
  extWeak H fun j => (dx j).trans (dx' j).symm

theorem domRestr (_H : Weak E) (fx : Seq E a n x) (ik : setIncl E k n)
    (r : Restr E x k y) : Dom E y k := by
  intro j
  constructor
  · intro jk
    obtain ⟨u,_,z,zx,pair⟩ := (fx.2 j (ik j jk)).exists
    exact ⟨u,z,(r z).mpr ⟨zx,j,jk,u,pair⟩,pair⟩
  · rintro ⟨u,z,zy,pair⟩
    obtain ⟨_,i,hi,v,pair'⟩ := (r z).mp zy
    exact (pairCoords pair pair').1.symm ▸ hi

theorem restrict (H : Weak E) (fx : Seq E a n x) (fy : Seq E a k y)
    (yx : setIncl E y x) : Restr E x k y := by
  intro z
  constructor
  · intro zy
    obtain ⟨j,jk,v,_,pair⟩ := fy.1 z zy
    exact ⟨yx z zy,j,jk,v,pair⟩
  · rintro ⟨zx,j,jk,v,pair⟩
    obtain ⟨u,ua,q,qy,pair'⟩ := (fy.2 j jk).exists
    obtain ⟨jn,va⟩ := entryBound fx.1 (show graphValue E x j v from ⟨z,zx,pair⟩)
    have eq := (fx.2 j jn).unique ⟨va,z,zx,pair⟩ ⟨ua,q,yx q qy,pair'⟩
    subst u
    rwa [(pairWeak H j v).unique pair pair']

variable (A : Arena E w a t)
include A

theorem atUnique (fx : Seq E a n x) (yt : E y t) (zt : E z t)
    (ay : At E x i y) (az : At E x i z) : y = z := by
  obtain ⟨k,_,fy,_⟩ := A.tree y yt
  obtain ⟨m,_,fz,_⟩ := A.tree z zt
  obtain ⟨yx,b,dy,sy⟩ := ay
  obtain ⟨zx,c,dz,sz⟩ := az
  have eb := domEq A.model dy (seqDom fy)
  have ec := domEq A.model dz (seqDom fz)
  subst b; subst c
  have eq : k = m := extWeak A.model fun j => (sy j).trans (sz j).symm
  subst m
  exact subEq A.model (commonSub A.model fy fz fx yx zx (subRefl _))
    (commonSub A.model fz fy fx zx yx (subRefl _))

theorem nodeAt (xt : E x t) (dx : Dom E x n) (hi : E i n) :
    ∃ y, E y t ∧ At E x i y := by
  obtain ⟨m,mw,fx,rs⟩ := A.tree x xt
  have eq := domEq A.model dx (seqDom fx)
  subst m
  obtain ⟨on,nw⟩ := natFacts A.model A.nat n mw
  obtain ⟨k,kw,sk⟩ := A.nat.1.2 i (nw i hi)
  have kn : setIncl E k n := fun j hj =>
    ((sk j).mp hj).elim (on.1 i hi j) (fun e => e.symm ▸ hi)
  rcases ordCompare A.model (natFacts A.model A.nat k kw).1 on with rfl|lt|gt
  · exact ⟨x,xt,subRefl _,_,dx,sk⟩
  · obtain ⟨y,yt,ry⟩ := rs k lt
    exact ⟨y,yt,fun j hj => ((ry j).mp hj).1,k,domRestr A.model fx kn ry,sk⟩
  · exact (noCycle A.model _ _ (kn n gt) (kn n gt)).elim

theorem encode (fx : Seq E a n x) (avail : ∀ i, E i n → ∃ y, E y t ∧ At E x i y) :
    ∃ y, Code E t x y := by
  obtain ⟨y,hy,pick⟩ := graphWeak A.model (atForm (u2 (0 : Fin 1)) v1 v0) ![x] n t
    (At E x) (fun _ _ => satAt ..) (by
      intro i hi
      obtain ⟨z,zt,az⟩ := avail i hi
      exact ⟨z,⟨zt,az⟩,fun u hu => atUnique A fx hu.1 zt hu.2 az⟩)
  have data (i u) (yu : graphValue E y i u) : E u t ∧ At E x i u := by
    have hi := (hy.1.1 i).mpr ⟨u,yu⟩
    obtain ⟨v,vt,yv,av⟩ := pick i hi
    exact (hy.1.2 i hi).unique yv yu ▸ And.intro vt av
  refine ⟨y,n,seqDom fx,⟨?_,?_⟩,fun i u yu => (data i u yu).2⟩
  · intro z zy
    obtain ⟨i,hi,u,pair⟩ := hy.2 z zy
    exact ⟨i,hi,u,(data i u ⟨z,zy,pair⟩).1,pair⟩
  · intro i hi
    obtain ⟨u,ut,yu,_⟩ := pick i hi
    exact ⟨u,⟨ut,yu⟩,fun v hv => (hy.1.2 i hi).unique hv.2 yu⟩

theorem nodeCode (xt : E x t) : ∃ y, Code E t x y := by
  obtain ⟨_,_,fx,_⟩ := A.tree x xt
  exact encode A fx (fun _ => nodeAt A xt (seqDom fx))

theorem playCode (play : Play E w a t x) : ∃ y, Code E t x y := by
  apply encode A play.1
  intro i iw
  obtain ⟨k,kw,sk⟩ := A.nat.1.2 i iw
  obtain ⟨y,yt,ry⟩ := play.2 k kw
  exact ⟨y,yt,fun j hj => ((ry j).mp hj).1,k,
    domRestr A.model play.1 (natFacts A.model A.nat k kw).2 ry,sk⟩


theorem incl (fx : Seq E a n x) (fz : Seq E a k z) (cx : Code E t x y)
    (cz : Code E t z v) : setIncl E x z ↔ setIncl E y v := by
  obtain ⟨m,dx,fy,cy⟩ := cx
  obtain ⟨b,dz,fv,cv⟩ := cz
  have en := domEq A.model dx (seqDom fx)
  have ek := domEq A.model dz (seqDom fz)
  subst m; subst b
  constructor
  · intro xz q qy
    obtain ⟨i,hi,u,ut,qu⟩ := fy.1 q qy
    obtain ⟨s,st,r,rv,rs⟩ := (fv.2 i (domSub dx dz xz i hi)).exists
    obtain ⟨ux,rest⟩ := cy i u ⟨q,qy,qu⟩
    have eq := atUnique A fz ut st ⟨subTrans ux xz,rest⟩ (cv i s ⟨r,rv,rs⟩)
    subst s
    rwa [(pairWeak A.model i u).unique qu rs]
  · intro yv q qx
    obtain ⟨i,hi,u,ua,qu⟩ := fx.1 q qx
    obtain ⟨s,st,r,ry,rs⟩ := (fy.2 i hi).exists
    obtain ⟨sx,m,ds,sm⟩ := cy i s ⟨r,ry,rs⟩
    obtain ⟨j,_,fs,_⟩ := A.tree s st
    have eq := domEq A.model ds (seqDom fs)
    subst j
    exact (cv i s ⟨r,yv r ry,rs⟩).1 q ((restrict A.model fx fs sx q).mpr
      ⟨qx,i,(sm i).mpr (.inr rfl),u,qu⟩)

theorem nodeIncl (xt : E x t) (zt : E z t) (cx : Code E t x y)
    (cz : Code E t z v) : setIncl E x z ↔ setIncl E y v := by
  obtain ⟨_,_,fx,_⟩ := A.tree x xt
  obtain ⟨_,_,fz,_⟩ := A.tree z zt
  exact incl A fx fz cx cz

theorem unique (xt : E x t) (cx : Code E t x y) (cx' : Code E t x v) : y = v :=
  subEq A.model ((nodeIncl A xt xt cx cx').mp (subRefl _))
    ((nodeIncl A xt xt cx' cx).mp (subRefl _))

theorem injective (xt : E x t) (zt : E z t) (cx : Code E t x y) (cz : Code E t z y) :
    x = z :=
  subEq A.model ((nodeIncl A xt zt cx cz).mpr (subRefl _))
    ((nodeIncl A zt xt cz cx).mpr (subRefl _))

omit A in
theorem domIff (cx : Code E t x y) (n : M) : Dom E x n ↔ Dom E y n := by
  obtain ⟨k,dx,fy,_⟩ := cx
  have same (i) := (dx i).symm.trans (seqDom fy i)
  exact ⟨fun h i => (h i).trans (same i),fun h i => (h i).trans (same i).symm⟩

omit A in
theorem depthIff (cx : Code E t x y) (m : M) : Depth E x m ↔ Depth E y m := by
  simp only [Depth,satDom,id,domIff cx]

omit A in
theorem turnIff (cx : Code E t x y) (P : Player) (w : M) :
    Turn E P w x ↔ Turn E P w y := by
  cases P <;> simp only [Turn,WeakTheory.turn,satNeg,satEx,satAnd,satBex,satDom,
    WeakTheory.evenLevels,satSub,Core.empty,satAll,satMem,satBall,satImp,Core.successor,
    satIff,satOr,satEq,id,Option.elim,domIff cx]

theorem childIff (xt : E x t) (zt : E z t) (cx : Code E t x y)
    (cz : Code E t z v) : Child E x z ↔ Child E y v := by
  simp only [Child,satStep,id,Step,domIff cx,domIff cz,nodeIncl A xt zt cx cz]

def Image (E : M → M → Prop) (t u s : M) :=
  ∀ y, E y s ↔ ∃ x, E x u ∧ Code E t x y

theorem imageExists (ut : setIncl E u t) : ∃ s, Image E t u s := by
  obtain ⟨k,hk⟩ := stringsWeak A.model A.nat t
  obtain ⟨s,hs⟩ := subsetWeak A.model (Core.bex (u1 (0 : Fin 2)) (codeForm (u2 1) v0 v1))
    ![u,t] k (fun y => ∃ x, E x u ∧ Code E t x y)
    (by intro y; simp only [satBex,satCode,Option.elim]; rfl)
  refine ⟨s,fun y => (hs y).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨x,xu,n,dx,fy,_⟩
  obtain ⟨m,mw,fx,_⟩ := A.tree x (ut x xu)
  exact (hk y).mpr ⟨n,domEq A.model (seqDom fx) dx ▸ mw,fy⟩

theorem seqCode (fx : Seq E a n x) (cx : Code E t x y) : Seq E t n y := by
  obtain ⟨k,dx,fy,_⟩ := cx
  exact domEq A.model dx (seqDom fx) ▸ fy

theorem treeImage (I : Image E t t s) : Sat E (WeakTheory.pruned w t s) id := by
  apply (satPruned ..).mpr
  refine ⟨?_,?_,?_⟩
  · intro y ys
    obtain ⟨x,xt,cx⟩ := (I y).mp ys
    obtain ⟨n,nw,fx,rs⟩ := A.tree x xt
    have fy := seqCode A fx cx
    refine ⟨n,nw,fy,?_⟩
    intro i hi
    obtain ⟨z,zt,rz⟩ := rs i hi
    obtain ⟨v,cz⟩ := nodeCode A zt
    obtain ⟨m,_,fz,_⟩ := A.tree z zt
    have eq := domEq A.model (seqDom fz)
      (domRestr A.model fx ((natFacts A.model A.nat n nw).1.1 i hi) rz)
    subst m
    exact ⟨v,(I v).mpr ⟨z,zt,cz⟩,restrict A.model fy (seqCode A fz cz)
      ((nodeIncl A zt xt cz cx).mp (fun q hq => ((rz q).mp hq).1))⟩
  · obtain ⟨x,xt,empty⟩ := A.root
    obtain ⟨y,cx⟩ := nodeCode A xt
    refine ⟨y,(I y).mpr ⟨x,xt,cx⟩,?_⟩
    obtain ⟨_,dx,fy,_⟩ := cx
    intro z zy
    obtain ⟨i,hi,_⟩ := fy.1 z zy
    obtain ⟨_,q,qx,_⟩ := (dx i).mp hi
    exact empty q qx
  · intro y ys
    obtain ⟨x,xt,cx⟩ := (I y).mp ys
    obtain ⟨z,zt,xz⟩ := A.next x xt
    obtain ⟨v,cz⟩ := nodeCode A zt
    exact ⟨v,(I v).mpr ⟨z,zt,cz⟩,(childIff A xt zt cx cz).mp xz⟩


theorem projection (I : Image E t t s) :
    ∃ p, graphOn E p s ∧ ∀ y x, graphValue E p y x ↔ E x t ∧ Code E t x y := by
  obtain ⟨p,hp,pick⟩ := graphWeak A.model (codeForm (u2 (0 : Fin 1)) v0 v1) ![t] s t
    (fun y x => Code E t x y) (fun _ _ => satCode ..) (by
      intro y ys
      obtain ⟨x,xt,cx⟩ := (I y).mp ys
      exact ⟨x,⟨xt,cx⟩,fun z hz => injective A hz.1 xt hz.2 cx⟩)
  refine ⟨p,hp,fun y x => ⟨?_,?_⟩⟩
  · intro py
    have ys := (hp.1.1 y).mpr ⟨x,py⟩
    obtain ⟨z,zt,pz,cz⟩ := pick y ys
    exact (hp.1.2 y ys).unique pz py ▸ And.intro zt cz
  · rintro ⟨xt,cx⟩
    obtain ⟨z,zt,pz,cz⟩ := pick y ((I y).mpr ⟨x,xt,cx⟩)
    exact injective A zt xt cz cx ▸ pz

theorem emptyEq (xt : E x t) (cx : Code E t x y) (empty : WeakRanks.Empty E z) (dep : Depth E x z) :
    x = y := by
  obtain ⟨n,dx,nz⟩ := dep
  obtain ⟨k,dx',fy,_⟩ := cx
  have eq := domEq A.model dx' ((satDom x n id).mp dx)
  subst k
  apply extWeak A.model
  intro q
  constructor
  · intro qx
    obtain ⟨m,_,fx,_⟩ := A.tree x xt
    have em := domEq A.model (seqDom fx) dx'
    subst m
    obtain ⟨i,hi,_⟩ := fx.1 q qx
    exact (empty i (nz i hi)).elim
  · intro qy
    obtain ⟨i,hi,_⟩ := fy.1 q qy
    exact (empty i (nz i hi)).elim


theorem closed {c : M} (tr : Tree E w a c) (xc : E x c) (yt : E y t)
    (yx : setIncl E y x) : E y c := by
  obtain ⟨n,nw,fx,rs⟩ := tr x xc
  obtain ⟨m,mw,fy,_⟩ := A.tree y yt
  have mn := domSub (seqDom fy) (seqDom fx) yx
  rcases ordCompare A.model (natFacts A.model A.nat m mw).1
    (natFacts A.model A.nat n nw).1 with rfl|lt|gt
  · exact subEq A.model (commonSub A.model fx fy fx (subRefl _) yx (subRefl _)) yx ▸ xc
  · obtain ⟨u,uc,ru⟩ := rs m lt
    have eq := extWeak A.model fun j => (ru j).trans (restrict A.model fx fy yx j).symm
    exact eq ▸ uc
  · exact (noCycle A.model _ _ (mn n gt) (mn n gt)).elim

theorem agreesZero (ut : setIncl E u t) (I : Image E t u s) (empty : WeakRanks.Empty E z) :
    Agree E z s u := by
  intro y dep
  constructor
  · intro ys
    obtain ⟨x,xu,cx⟩ := (I y).mp ys
    exact emptyEq A (ut x xu) cx empty ((depthIff cx z).mpr dep) ▸ xu
  · intro yu
    obtain ⟨v,cv⟩ := nodeCode A (ut y yu)
    exact (I y).mpr ⟨y,yu,(emptyEq A (ut y yu) cv empty dep).symm ▸ cv⟩

variable {P : Player}
theorem strategy (I : Image E t t s) (st : Strat E P w t s v)
    (mem : ∀ x, E x u ↔ E x t ∧ ∃ y, E y v ∧ Code E t x y) :
    Strat E P w a t u ∧ Image E t u v := by
  obtain ⟨pr,vs,opp,own⟩ := stratIff.mp st
  obtain ⟨tv,⟨r,rv,_⟩,next⟩ := (satPruned ..).mp pr
  have ut : setIncl E u t := fun x xu => ((mem x).mp xu).1
  have J : Image E t u v := by
    intro y
    constructor
    · intro yv
      obtain ⟨x,xt,cx⟩ := (I y).mp (vs y yv)
      exact ⟨x,(mem x).mpr ⟨xt,y,yv,cx⟩,cx⟩
    · rintro ⟨x,xu,cx⟩
      obtain ⟨xt,z,zv,cz⟩ := (mem x).mp xu
      exact unique A xt cz cx ▸ zv
  obtain ⟨x,xu,_⟩ := (J r).mp rv
  obtain ⟨ts,rs,ns⟩ := (satPruned ..).mp (treeImage A I)
  have S : Arena E w t s := ⟨A.model,A.nat,ts,rs,ns⟩
  refine ⟨stratIff.mpr ⟨A.subArena ut xu ?_ ?_,ut,?_,?_⟩,J⟩
  · intro y yu z zt zy
    obtain ⟨yt,b,bv,cy⟩ := (mem y).mp yu
    obtain ⟨c,cz⟩ := nodeCode A zt
    exact (mem z).mpr ⟨zt,c,closed S tv bv ((I c).mpr ⟨z,zt,cz⟩)
      ((nodeIncl A zt yt cz cy).mp zy),cz⟩
  · intro y yu
    obtain ⟨yt,b,bv,cy⟩ := (mem y).mp yu
    obtain ⟨c,cv,bc⟩ := next b bv
    obtain ⟨z,zu,cz⟩ := (J c).mp cv
    exact ⟨z,zu,(childIff A yt (ut z zu) cy cz).mpr bc⟩
  · intro y yu turn z zt yz
    obtain ⟨yt,b,bv,cy⟩ := (mem y).mp yu
    obtain ⟨c,cz⟩ := nodeCode A zt
    exact (mem z).mpr ⟨zt,c,opp b bv (mt (turnIff cy P w).mpr turn) c
      ((I c).mpr ⟨z,zt,cz⟩) ((childIff A yt zt cy cz).mp yz),cz⟩
  · intro y yu turn z zu k ku edges
    obtain ⟨yt,b,bv,cy⟩ := (mem y).mp yu
    obtain ⟨zt,c,cv,cz⟩ := (mem z).mp zu
    obtain ⟨kt,e,ev,ck⟩ := (mem k).mp ku
    have eq := own b bv ((turnIff cy P w).mp turn) c cv e ev
      ⟨(childIff A yt zt cy cz).mp edges.1,(childIff A yt kt cy ck).mp edges.2⟩
    subst e
    exact injective A zt kt cz ck

theorem liftPlay (ut : setIncl E u t) (J : Image E t u v)
    (proj : ∀ y x, graphValue E p y x ↔ E x t ∧ Code E t x y)
    (I : Image E t t s) (br : Branch E w a u x) :
    ∃ y, Branch E w t v y ∧ Projects E s p y x := by
  obtain ⟨fx,rs⟩ := (satPlay w a u x id).mp br
  obtain ⟨y,cx⟩ := playCode A (x := x) ⟨fx,by
    intro i iw
    obtain ⟨z,zu,rz⟩ := rs i iw
    exact ⟨z,ut z zu,rz⟩⟩
  refine ⟨y,(satPlay w t v y id).mpr ⟨seqCode A fx cx,?_⟩,?_⟩
  · intro i iw
    obtain ⟨z,zu,rz⟩ := rs i iw
    obtain ⟨n,_,fz,_⟩ := A.tree z (ut z zu)
    have eq := domEq A.model (seqDom fz)
      (domRestr A.model fx (natFacts A.model A.nat i iw).2 rz)
    subst n
    obtain ⟨c,cz⟩ := nodeCode A (ut z zu)
    exact ⟨c,(J c).mpr ⟨z,zu,cz⟩,restrict A.model (seqCode A fx cx) (seqCode A fz cz)
      ((incl A fz fx cz cx).mp (fun q hq => ((rz q).mp hq).1))⟩
  · intro c cs cy
    obtain ⟨z,zt,cz⟩ := (I c).mp cs
    obtain ⟨_,_,fz,_⟩ := A.tree z zt
    exact ⟨z,(proj c z).mpr ⟨zt,cz⟩,(incl A fz fx cz cx).mpr cy⟩


theorem transfer (I : Image E t t s) (proj : ∀ y x, graphValue E p y x ↔ E x t ∧ Code E t x y)
    (B : Block E d r) (td : setIncl E t d) (sd : setIncl E s d)
    (empty : WeakRanks.Empty E z) (P : Player) :
    ∃ f, Transfer E P w a t t s p z f ∧ E f r := by
  refine assembleTransfer A.model B td sd
    (Core.bex v1 (codeForm (u3 (0 : Fin 1)) v1 v0)) ![t]
    (fun v x => ∃ y, E y v ∧ Code E t x y) ?_ ?_ ?_
  · intro v x
    simp only [satBex,satCode,Option.elim]
    rfl
  · intro v st u mem
    obtain ⟨su,J⟩ := strategy A I st mem
    have ut := (stratIff.mp su).2.1
    exact ⟨su,agreesZero A ut J empty,fun _ => liftPlay A ut J proj I⟩
  · intro k _ v v' _ _ agree x _ dep
    exact exists_congr fun y => and_congr_left fun cx => agree y ((depthIff cx k).mp dep)

theorem projectGeneral {b : M} (S : Arena E w b s)
    (total : ∀ v, E v s → ∃ x, E x t ∧ graphValue E p v x ∧ ∀ i, Dom E v i → Dom E x i)
    (mono : ∀ v x u z, graphValue E p v x → graphValue E p u z → setIncl E v u → setIncl E x z)
    (br : Branch E w b s y) : ∃ x, Branch E w a t x ∧ Projects E s p y x := by
  obtain ⟨fy,rs⟩ := (satPlay w b s y id).mp br
  obtain ⟨c,hc⟩ := subsetWeak A.model
    (Core.bex (u1 (0 : Fin 3)) (Core.eval (u2 1) v0 v1 ⊓ Core.subset v0 (u2 2)))
    ![s,p,y] t (fun x => ∃ v, E v s ∧ graphValue E p v x ∧ setIncl E v y)
    (by intro x; simp only [satBex,satAnd,satEval,satSub,Option.elim]; rfl)
  have ct : setIncl E c t := fun x hx => ((hc x).mp hx).1
  have full (i) (iw : E i w) : ∃ x, E x c ∧ Seq E a i x := by
    obtain ⟨v,vs,rv⟩ := rs i iw
    obtain ⟨x,xt,pv,dom⟩ := total v vs
    obtain ⟨n,_,fx,_⟩ := A.tree x xt
    have dx := dom i (domRestr A.model fy (natFacts A.model A.nat i iw).2 rv)
    exact ⟨x,(hc x).mpr ⟨xt,v,vs,pv,fun z hz => ((rv z).mp hz).1⟩,
      domEq A.model (seqDom fx) dx ▸ fx⟩
  have lin (x) (xc : E x c) (z) (zc : E z c) : setIncl E x z ∨ setIncl E z x := by
    obtain ⟨_,v,vs,pv,vy⟩ := (hc x).mp xc
    obtain ⟨_,u,us,pu,uy⟩ := (hc z).mp zc
    exact (S.compare vs us fy vy uy).imp (mono v x u z pv pu) (mono u z v x pu pv)
  obtain ⟨x,hx⟩ := (unionSemantics E).mp
    (A.model _ (by simp [WeakTheory.base,SetTheory.weakTheory])) c
  have sub (u) (uc : E u c) : setIncl E u x := fun q hq => (hx q).mpr ⟨u,uc,hq⟩
  have fx : Seq E a w x := by
    constructor
    · intro q qx
      obtain ⟨z,zc,qz⟩ := (hx q).mp qx
      obtain ⟨n,nw,fz,_⟩ := A.tree z (ct z zc)
      obtain ⟨i,hi,u,ua,pair⟩ := fz.1 q qz
      exact ⟨i,(natFacts A.model A.nat n nw).2 i hi,u,ua,pair⟩
    intro i iw
    obtain ⟨k,kw,sk⟩ := A.nat.1.2 i iw
    obtain ⟨z,zc,fz⟩ := full k kw
    have ik := (sk i).mpr (.inr rfl)
    obtain ⟨u,ua,q,qz,qu⟩ := (fz.2 i ik).exists
    refine ⟨u,⟨ua,q,sub z zc q qz,qu⟩,?_⟩
    rintro v ⟨va,b,bx,bv⟩
    obtain ⟨e,ec,be⟩ := (hx b).mp bx
    rcases lin e ec z zc with ez|ze
    · exact (fz.2 i ik).unique ⟨va,b,ez b be,bv⟩ ⟨ua,q,qz,qu⟩
    · obtain ⟨_,_,fe,_⟩ := A.tree e (ct e ec)
      exact (fe.2 i (domSub (seqDom fz) (seqDom fe) ze i ik)).unique
        ⟨va,b,be,bv⟩ ⟨ua,q,ze q qz,qu⟩
  refine ⟨x,(satPlay w a t x id).mpr ⟨fx,?_⟩,?_⟩
  · intro i iw
    obtain ⟨z,zc,fz⟩ := full i iw
    exact ⟨z,ct z zc,restrict A.model fx fz (sub z zc)⟩
  · intro v vs vy
    obtain ⟨z,zt,pv,_⟩ := total v vs
    exact ⟨z,pv,sub z ((hc z).mpr ⟨zt,v,vs,pv,vy⟩)⟩

theorem projectPlay (I : Image E t t s) (proj : ∀ y x, graphValue E p y x ↔ E x t ∧ Code E t x y)
    (br : Branch E w t s y) : ∃ x, Branch E w a t x ∧ Projects E s p y x := by
  obtain ⟨ts,rs,ns⟩ := (satPruned ..).mp (treeImage A I)
  refine projectGeneral A ⟨A.model,A.nat,ts,rs,ns⟩ ?_ ?_ br
  · intro v vs
    obtain ⟨x,xt,cx⟩ := (I v).mp vs
    exact ⟨x,xt,(proj v x).mpr ⟨xt,cx⟩,fun i => (domIff cx i).mpr⟩
  · intro v x u z pv pu vu
    obtain ⟨xt,cx⟩ := (proj v x).mp pv
    obtain ⟨zt,cz⟩ := (proj u z).mp pu
    exact (nodeIncl A xt zt cx cz).mpr vu

theorem hits (I : Image E t t s) (proj : ∀ y x, graphValue E p y x ↔ E x t ∧ Code E t x y)
    (ut : setIncl E u t) (J : Image E t u v) (br : Branch E w t s y)
    (bx : Branch E w a t x) (pr : Projects E s p y x) : Hits E v y ↔ Hits E u x := by
  rw [hitIff,hitIff]
  constructor
  · rintro ⟨q,qv,qy⟩
    obtain ⟨z,zu,cz⟩ := (J q).mp qv
    obtain ⟨e,pe,ex⟩ := pr q ((I q).mpr ⟨z,ut z zu,cz⟩) qy
    obtain ⟨et,ce⟩ := (proj q e).mp pe
    exact ⟨z,zu,injective A et (ut z zu) ce cz ▸ ex⟩
  · rintro ⟨z,zu,zx⟩
    obtain ⟨n,nw,fz,_⟩ := A.tree z (ut z zu)
    obtain ⟨fy,rs⟩ := (satPlay w t s y id).mp br
    obtain ⟨q,qs,rq⟩ := rs n nw
    have qy : setIncl E q y := fun j hj => ((rq j).mp hj).1
    obtain ⟨e,pe,ex⟩ := pr q qs qy
    obtain ⟨et,ce⟩ := (proj q e).mp pe
    obtain ⟨m,_,fe,_⟩ := A.tree e et
    have eq := domEq A.model (seqDom fe) ((domIff ce n).mpr
      (domRestr A.model fy (natFacts A.model A.nat n nw).2 rq))
    subst m
    have fx := ((satPlay w a t x id).mp bx).1
    have ez := subEq A.model (commonSub A.model fe fz fx ex zx (subRefl _))
      (commonSub A.model fz fe fx zx ex (subRefl _))
    exact ⟨q,(J q).mpr ⟨z,zu,ez ▸ ce⟩,qy⟩
end Token

theorem tokens : Expected.tokens := by
  intro M ne E H w a t u d r z B td wd hw pr ut empty
  obtain ⟨tr,root,next⟩ := (satPruned ..).mp pr
  have A : Arena E w a t := ⟨H,(satOmega w id).mp hw,tr,root,next⟩
  obtain ⟨s,I⟩ := Token.imageExists A (subRefl t)
  obtain ⟨v,J⟩ := Token.imageExists A ut
  obtain ⟨p,hp,proj⟩ := Token.projection A I
  obtain ⟨k,K,dk,seq⟩ := stringsBound H B wd td
  have tk := subTrans td dk
  have small : setIncl E s k := by
    intro y ys
    obtain ⟨x,xt,cx⟩ := (I y).mp ys
    obtain ⟨n,nw,fx,_⟩ := tr x xt
    exact seq n (natFacts H A.nat n nw).2 y (Token.seqCode A fx cx)
  have vs : setIncl E v s := by
    intro y yv
    obtain ⟨x,xu,cx⟩ := (J y).mp yv
    exact (I y).mpr ⟨x,ut x xu,cx⟩
  obtain ⟨f,fI,fr⟩ := Token.transfer A I proj K tk small empty .I
  obtain ⟨g,fII,gr⟩ := Token.transfer A I proj K tk small empty .II
  refine ⟨s,p,f,g,v,⟨Token.treeImage A I,Token.agreesZero A (subRefl t) I empty,hp,?_,fI,fII⟩,
    vs,smallSubset K small,smallRel K small tk ?_,fr,gr,smallSubset K (subTrans vs small),?_⟩
  · intro y x py
    obtain ⟨xt,cx⟩ := (proj y x).mp py
    refine ⟨xt,fun dep => (Token.emptyEq A xt cx empty
      ((Token.depthIff cx z).mpr dep)).symm,?_,?_⟩
    · intro n
      rw [satDom,satDom]
      exact (Token.domIff cx n).symm
    · intro q e pq qy
      obtain ⟨et,ce⟩ := (proj q e).mp pq
      exact (Token.nodeIncl A et xt ce cx).mpr qy
  · intro q qp
    obtain ⟨y,ys,x,k⟩ := hp.2 q qp
    exact ⟨y,ys,x,((proj y x).mp ⟨q,qp,k⟩).1,k⟩
  · intro y by'
    exact ⟨Token.projectPlay A I proj by',fun _ bx => Token.hits A I proj ut J by' bx⟩


namespace Announcement
variable {P : Player} {s q u v : M}

/-- Include the full history before the offer, imposing the retention
condition only at or below its root. P denotes the moves retained. -/
def Keeps (E : M → M → Prop) [Nonempty M] (P : Player) (w a t x s : M) :=
  E x s ∧ setIncl E s t ∧ Sat E (WeakTheory.pruned w a s) id ∧
    (∀ y, E y s → setIncl E y x ∨ setIncl E x y) ∧
    ∀ y, E y s → setIncl E x y → Turn E P w y →
      ∀ z, E z t → Child E y z → E z s

def Refuge (E : M → M → Prop) [Nonempty M] (P : Player) (w a t u x s : M) :=
  Keeps E P w a t x s ∧ (∀ y, E y s → setIncl E x y → ¬ Hits E u y) ∧
    ∀ y, E y s → setIncl E x y → ∀ z, E z t → Child E y z → ¬ E z s →
      WinsFrom E P w a t z (Hits E u)

theorem auxiliary (H : Weak E) (B : Block E d r) (td : setIncl E t d)
    (hw : Sat E (WeakTheory.omega w) id) (pr : Sat E (WeakTheory.pruned w a t) id)
    (ut : setIncl E u t) (xt : E x t) (P : Player) :
    WinsFrom E P w a t x (Hits E u) ∨ ∃ s, E s r ∧ Refuge E P w a t u x s := by
  obtain ⟨_,_,_,b,_,m,win⟩ := openGame M E H P w a t u (supplyBelow H B td 12) hw pr ut
  by_cases xb : E x b
  · exact .inl ((win x xt).1 xb)
  obtain ⟨s,hs,ps,_,stay⟩ := ((win x xt).2 xb).2
  have st : setIncl E s t := fun y ys => ((hs y).mp ys).1
  refine .inr ⟨s,smallSubset B (subTrans st td),
    ⟨(hs x).mpr ⟨xt,.inl (subRefl _)⟩,st,ps,fun y ys =>
      (((hs y).mp ys).2).imp_right And.left,fun y ys xy ty z zt yz =>
      (stay y ys xy z zt yz).2.1 ty⟩,?_,fun y ys xy z zt yz => (stay y ys xy z zt yz).2.2⟩
  intro y ys xy hit
  have yb := (m.2.2.2 y).mpr ⟨st y ys,.inl hit⟩
  rcases ((hs y).mp ys).2 with yx|⟨_,safe⟩
  · exact xb (subEq H yx xy ▸ yb)
  · exact safe y (st y ys) xy (subRefl _) yb

/-- A legal finite exit may use the full endpoint as its token. The
forced part is the initial segment ending there, with free play after it. -/
def Replay (E : M → M → Prop) (t v s : M) :=
  ∀ y, E y s ↔ E y t ∧ (setIncl E y v ∨ setIncl E v y)

theorem replay (A : Arena E w a t) (vt : E v t) :
    ∃ s, Replay E t v s ∧ Sat E (WeakTheory.pruned w a s) id ∧
      (∀ y, E y s → ¬ setIncl E v y → ∀ z, E z s → Child E y z → setIncl E z v) ∧
      ∀ p, Branch E w a s p → setIncl E v p := by
  obtain ⟨s,hs⟩ := subsetWeak A.model
    (Core.subset v0 (u1 (0 : Fin 1)) ⊔ Core.subset (u1 0) v0)
    ![v] t (fun y => setIncl E y v ∨ setIncl E v y)
    (by intro y; rw [satOr,satSub,satSub]; rfl)
  have st : setIncl E s t := fun y ys => ((hs y).mp ys).1
  have vs := (hs v).mpr ⟨vt,.inl (subRefl _)⟩
  have comp (y) (ys : E y s) := ((hs y).mp ys).2
  refine ⟨s,hs,A.subArena st vs ?_ ?_,?_,fun _ => A.passes st vs comp⟩
  · intro y ys z zt zy
    apply (hs z).mpr
    refine ⟨zt,?_⟩
    rcases comp y ys with yv|vy
    · exact .inl (subTrans zy yv)
    · exact A.comparable zt vt (st y ys) zy vy
  · intro y ys
    by_cases vy : setIncl E v y
    · obtain ⟨z,zt,yz⟩ := A.next y (st y ys)
      exact ⟨z,(hs z).mpr ⟨zt,.inr (subTrans vy (edge yz).1)⟩,yz⟩
    obtain ⟨z,zt,yz,zv⟩ := A.toward (st y ys) vt ((comp y ys).resolve_right vy)
      (fun e => vy (e ▸ subRefl _))
    exact ⟨z,(hs z).mpr ⟨zt,.inl zv⟩,yz⟩
  · intro y ys vy z zs yz
    rcases comp z zs with zv|vz
    · exact zv
    rcases A.before (st y ys) (st z zs) vt yz vz with h|e
    · exact (vy h).elim
    · exact e ▸ subRefl _

theorem refugeReply (H : Weak E) (B : Block E d r) (td : setIncl E t d)
    (hw : Sat E (WeakTheory.omega w) id)
    (offer : Keeps E .II w a t x s) (ys : E y s) (ut : setIncl E u t) (T : Arena E w a t) :
    WinsFrom E .I w a s y (Hits E u) ∨ ∃ q, E q r ∧ Refuge E .I w a s u y q := by
  obtain ⟨v,hv⟩ := subsetWeak H (Core.mem v0 (u1 (0 : Fin 1))) ![u] s
    (fun z => E z u) (fun _ => Iff.rfl)
  have vs : setIncl E v s := fun z zv => ((hv z).mp zv).1
  obtain ⟨tr,root,next⟩ := (satPruned ..).mp offer.2.2.1
  have up (p) (hit : Hits E v p) : Hits E u p := by
    obtain ⟨z,zv,zp⟩ := hitIff.mp hit
    exact hitIff.mpr ⟨z,((hv z).mp zv).2,zp⟩
  have win (z) (win : WinsFrom E .I w a s z (Hits E v)) :
      WinsFrom E .I w a s z (Hits E u) := by
    obtain ⟨c,hc,cs,pr,m,comp,goal⟩ := win
    exact ⟨c,hc,cs,pr,m,comp,fun p br => up p (goal p br)⟩
  rcases auxiliary H B (subTrans offer.2.1 td) hw offer.2.2.1 vs ys .I with
    attack|⟨q,qr,keep,safe,depart⟩
  · exact .inl (win y attack)
  refine .inr ⟨q,qr,keep,?_,fun z zq yz b bs zb bq => win b (depart z zq yz b bs zb bq)⟩
  intro z zq yz hit
  obtain ⟨e,eu,ez⟩ := hitIff.mp hit
  have base := Token.closed T tr (keep.2.1 z zq) (ut e eu) ez
  exact safe z zq yz (hitIff.mpr ⟨e,(hv e).mpr ⟨base,eu⟩,ez⟩)

def Reply (E : M → M → Prop) [Nonempty M] (w a s u y : M) :=
  (∃ v, E v s ∧ setIncl E y v ∧ Hits E u v) ∨
  ∃ q, Keeps E .I w a s y q ∧ ∀ z, E z q → setIncl E y z → ¬ Hits E u z

theorem legal (A : Arena E w a t) (offer : Keeps E .II w a t x s)
    (ys : E y s) (u : M) : Reply E w a s u y := by
  unfold Reply
  apply or_iff_not_imp_left.mpr
  intro no
  obtain ⟨tr,root,next⟩ := (satPruned ..).mp offer.2.2.1
  have S : Arena E w a s := ⟨A.model,A.nat,tr,root,next⟩
  obtain ⟨q,hq,pr,_⟩ := replay S ys
  refine ⟨q,⟨(hq y).mpr ⟨ys,.inl (subRefl _)⟩,fun z zq => ((hq z).mp zq).1,
    pr,fun z zq => ((hq z).mp zq).2,?_⟩,?_⟩
  · intro z _ yz _ b bs zb
    exact (hq b).mpr ⟨bs,.inr (subTrans yz (edge zb).1)⟩
  · exact fun z zq yz hit => no ⟨z,((hq z).mp zq).1,yz,hit⟩

/-- If the list consists of the endpoints announced by a II strategy,
its response on the safe offer cannot be a listed finite exit. -/
theorem excluded (safe : Refuge E .II w a t u x s) (ys : E y s) (xy : setIncl E x y)
    (v : M) (vs : E v s) (yv : setIncl E y v) : ¬ E v u :=
  fun vu => safe.2.1 v vs (subTrans xy yv) (hitIff.mpr ⟨v,vu,subRefl _⟩)

/-- A departure by I from II's announced subtree also exits the safe
offer. The listed-string game can now be won from that very child. -/
theorem restart (safe : Refuge E .II w a t u x s) (xy : setIncl E x y)
    (reply : Keeps E .I w a s y q) (zq : E z q) (yz : setIncl E y z)
    (turn : Turn E .I w z) (vt : E v t) (zv : Child E z v) (vq : ¬ E v q) :
    WinsFrom E .II w a t v (Hits E u) :=
  safe.2.2 z (reply.2.1 z zq) (subTrans xy yz) v vt zv
    (fun vs => vq (reply.2.2.2.2 z zq yz turn v vs zv))

end Announcement

/-- It suffices to compare decisions on the common reachable part.
Internal induction is needed even for a single internally finite level. -/
theorem domainIncl {P : Player} {m s v : M} (A : Arena E w a t)
    (S : Strat E P w a t s) (V : Strat E P w a t v)
    (moves : ∀ x, E x s → E x v → Turn E P w x →
      ∀ y, E y s → Child E x y → Depth E y m → E y v) :
    ∀ y, E y s → Depth E y m → E y v := by
  obtain ⟨ps,st,_⟩ := stratIff.mp S
  obtain ⟨pv,_,opp,_⟩ := stratIff.mp V
  have ts := ((satPruned ..).mp ps).1
  obtain ⟨_,⟨r,rv,er⟩,_⟩ := (satPruned ..).mp pv
  let Good := fun n => setIncl E n m → ∀ y, E y s → Dom E y n → E y v
  have all : ∀ n, E n w → Good n := by
    apply inductionWeak A.model A.nat
      ((Core.subset v0 (u1 (0 : Fin 3))).imp (Core.ball (u1 1)
        ((Core.domain v0 v1).imp (Core.mem v0 (u2 2))))) ![m,s,v] Good
    · intro n
      simp only [satImp,satSub,satBall,satDom,satMem,Option.elim,Good]
      rfl
    · intro z ez _ y ys dy
      obtain ⟨k,_,fy,_⟩ := ts y ys
      have eq := Token.domEq A.model (seqDom fy) dy
      subst k
      have yr : y = r := by
        apply extWeak A.model
        intro q
        constructor
        · intro qy
          obtain ⟨i,hi,_⟩ := fy.1 q qy
          exact (ez i hi).elim
        · intro qr
          exact (er q qr).elim
      exact yr.symm ▸ rv
    · intro n k _ sk ih km y ys dy
      obtain ⟨j,_,fy,rs⟩ := ts y ys
      have eq := Token.domEq A.model (seqDom fy) dy
      subst j
      have nk : setIncl E n k := fun i hi => (sk i).mpr (.inl hi)
      obtain ⟨x,xs,rx⟩ := rs n ((sk n).mpr (.inr rfl))
      have dx := Token.domRestr A.model fy nk rx
      have xv := ih (subTrans nk km) x xs dx
      have xy : Child E x y := (satStep x y id).mpr
        ⟨fun q qx => ((rx q).mp qx).1,n,dx,k,dy,sk⟩
      by_cases turn : Turn E P w x
      · exact moves x xs xv turn y ys xy ⟨k,(satDom y k id).mpr dy,km⟩
      · exact opp x xv turn y (st y ys) xy
  rintro y ys ⟨n,dy,nm⟩
  obtain ⟨k,kw,fy,_⟩ := ts y ys
  have eq := Token.domEq A.model (seqDom fy) ((satDom y n id).mp dy)
  subst k
  exact all n kw nm y ys (seqDom fy)

theorem agreeOfMoves {P : Player} {m s v : M} (A : Arena E w a t)
    (S : Strat E P w a t s) (V : Strat E P w a t v)
    (same : ∀ x, E x s → E x v → Turn E P w x →
      ∀ y, Child E x y → Depth E y m → (E y s ↔ E y v)) :
    Agree E m s v := by
  intro y dep
  exact ⟨fun ys => domainIncl A S V (fun x xs xv turn z zs xz dz =>
    (same x xs xv turn z xz dz).mp zs) y ys dep,
    fun yv => domainIncl A V S (fun x xv xs turn z zv xz dz =>
    (same x xs xv turn z xz dz).mpr zv) y yv dep⟩


namespace Decorate
open Announcement
local notation "u5" x:max => some (u4 x)
local notation "u6" x:max => some (u5 x)
local notation "u7" x:max => some (u6 x)
local notation "v4" => some v3
local notation "v5" => some v4
local notation "v6" => some v5
variable {m n k i j p q u v f s o : M}

def Letter (E : M → M → Prop) (m n p q i x y : M) :=
  (i = m ∧ kuratowski E x p y) ∨ (i = n ∧ kuratowski E x q y) ∨
    (i ≠ m ∧ i ≠ n ∧ y = x)

def letterForm (m n p q i x y : α) : Form α :=
  (Core.eq i m ⊓ Core.pair x p y) ⊔ (Core.eq i n ⊓ Core.pair x q y) ⊔
    ((Core.eq i m).not ⊓ (Core.eq i n).not ⊓ Core.eq y x)

theorem satLetter (m n p q i x y : α) (v : α → M) :
    Sat E (letterForm m n p q i x y) v ↔
      Letter E (v m) (v n) (v p) (v q) (v i) (v x) (v y) := by
  simp only [letterForm,satOr,satAnd,satK,satEq,satNeg,Letter,ne_eq,and_assoc,or_assoc]

def Patch (E : M → M → Prop) (b m n p q x y : M) :=
  ∃ j, Dom E x j ∧ Seq E b j y ∧ ∀ i z, graphValue E x i z →
    ∃ v, graphValue E y i v ∧ Letter E m n p q i z v

def patchForm (b m n p q x y : α) : Form α :=
  Core.exist (Core.domain (u1 x) v0 ⊓ seqCheck (u1 b) v0 (u1 y) ⊓
    Core.univ (Core.univ ((Core.eval (u3 x) v1 v0).imp
      (Core.exist (Core.eval (u4 y) v2 v0 ⊓
        letterForm (u4 m) (u4 n) (u4 p) (u4 q) v2 v1 v0)))))

theorem satPatch (b m n p q x y : α) (v : α → M) :
    Sat E (patchForm b m n p q x y) v ↔
      Patch E (v b) (v m) (v n) (v p) (v q) (v x) (v y) := by
  simp only [patchForm,satEx,satAnd,satDom,satSeq,satAll,satImp,satEval,satLetter,
    Option.elim,Patch,and_assoc]

theorem seqUnique {j : M} (fx : Seq E a j x) (h : graphValue E x i y)
    (g : graphValue E x i z) : y = z :=
  (fx.2 i (entryBound fx.1 h).1).unique ⟨(entryBound fx.1 h).2,h⟩ ⟨(entryBound fx.1 g).2,g⟩

theorem gvSub (xy : setIncl E x y) (h : graphValue E x i u) : graphValue E y i u := by
  obtain ⟨z,hz,k⟩ := h
  exact ⟨z,xy z hz,k⟩

theorem fromValues (H : Weak E) (fx : Seq E a j x)
    (h : ∀ i u, graphValue E x i u → graphValue E y i u) : setIncl E x y := by
  intro z hz
  obtain ⟨i,_,u,_,k⟩ := fx.1 z hz
  obtain ⟨v,vy,k'⟩ := h i u ⟨z,hz,k⟩
  rwa [(pairWeak H i u).unique k k']

theorem letterInj {p' q' : M} (mn : m ≠ n) (a : Letter E m n p q i x y)
    (b : Letter E m n p' q' i z y) : x = z ∧ (i = m → p = p') ∧ (i = n → q = q') := by
  by_cases im : i = m
  · subst i
    simp [Letter,mn] at a b ⊢
    exact pairCoords a b
  by_cases jn : i = n
  · subst i
    simp [Letter,im] at a b ⊢
    exact pairCoords a b
  · simp [Letter,im,jn] at a b ⊢
    exact a.symm.trans b

theorem patchMono {p' q' x' y' : M} (H : Weak E) (mn : m ≠ n)
    (fx : Seq E a j x) (cx : Patch E b m n p q x y)
    (cz : Patch E b m n p' q' x' y') (sub : setIncl E x x')
    (pm : E m j → p = p') (qn : E n j → q = q') : setIncl E y y' := by
  obtain ⟨l,dx,fy,enc⟩ := cx
  have eq := Token.domEq H dx (seqDom fx)
  subst l
  obtain ⟨_,_,_,enc'⟩ := cz
  apply fromValues H fy
  intro i v hv
  have ij := (entryBound fy.1 hv).1
  obtain ⟨u,_,hu⟩ := (fx.2 i ij).exists
  obtain ⟨r,hr,lr⟩ := enc i u hu
  have eq := seqUnique fy hr hv
  subst r
  obtain ⟨s,hs,ls⟩ := enc' i u (gvSub sub hu)
  suffices v = s by rwa [this]
  rcases lr with ⟨rfl,k⟩|⟨rfl,k⟩|⟨im,jn,e⟩
  · rw [pm ij] at k
    rcases ls with ⟨_,k'⟩|⟨bad,_⟩|⟨bad,_⟩
    · exact (pairWeak H ..).unique k k'
    · exact (mn bad).elim
    · exact (bad rfl).elim
  · rw [qn ij] at k
    rcases ls with ⟨bad,_⟩|⟨_,k'⟩|⟨_,bad,_⟩
    · exact (mn bad.symm).elim
    · exact (pairWeak H ..).unique k k'
    · exact (bad rfl).elim
  · rcases ls with ⟨bad,_⟩|⟨bad,_⟩|⟨_,_,e'⟩
    · exact (im bad).elim
    · exact (jn bad).elim
    · exact e.trans e'.symm

theorem patchReflect {p' q' x' y' : M} (H : Weak E) (mn : m ≠ n)
    (fx : Seq E a j x) (fz : Seq E a k x') (cx : Patch E b m n p q x y)
    (cz : Patch E b m n p' q' x' y') (sub : setIncl E y y') :
    setIncl E x x' ∧ (E m j → p = p') ∧ (E n j → q = q') := by
  obtain ⟨l,dx,fy,enc⟩ := cx
  obtain ⟨r,dz,fv,enc'⟩ := cz
  have el := Token.domEq H dx (seqDom fx)
  have er := Token.domEq H dz (seqDom fz)
  subst l; subst r
  have jk := domSub (seqDom fy) (seqDom fv) sub
  have data (i) (ij : E i j) :
      (∀ u, graphValue E x i u → graphValue E x' i u) ∧
      (i = m → p = p') ∧ (i = n → q = q') := by
    obtain ⟨u,_,hu⟩ := (fx.2 i ij).exists
    obtain ⟨v,_,hv⟩ := (fz.2 i (jk i ij)).exists
    obtain ⟨s,hs,ls⟩ := enc i u hu
    obtain ⟨t,ht,lt⟩ := enc' i v hv
    have st := seqUnique fv (gvSub sub hs) ht
    subst t
    obtain ⟨uv,pq⟩ := letterInj mn ls lt
    subst v
    exact ⟨fun z hz => seqUnique fx hu hz ▸ hv,pq⟩
  exact ⟨fromValues H fx (fun i u hu => (data i (entryBound fx.1 hu).1).1 u hu),
    fun hm => (data m hm).2.1 rfl,fun hn => (data n hn).2.2 rfl⟩


structure Setup (E : M → M → Prop) [Nonempty M] (w a t b m n k : M) : Prop where
  tree : Arena E w a t
  mw : E m w
  nw : E n w
  kw : E k w
  first : Succ E m n
  second : Succ E n k
  old : setIncl E a b
  pair : ∀ x, E x a → ∀ s, setIncl E s t → ∀ z, kuratowski E x s z → E z b

theorem alphabet (A : Arena E w a t) (B : Block E d r) (ad : setIncl E a d)
    (td : setIncl E t d) (mw : E m w) :
    ∃ b n k, Block E b r ∧ setIncl E d b ∧ Setup E w a t b m n k := by
  obtain ⟨n,nw,mn⟩ := A.nat.1.2 m mw
  obtain ⟨k,kw,nk⟩ := A.nat.1.2 n nw
  obtain ⟨e,L,C⟩ := advance A.model B
  obtain ⟨f,N,D⟩ := advance A.model C
  obtain ⟨b,O,F⟩ := advance A.model D
  have db := subTrans L.up (subTrans N.up O.up)
  exact ⟨b,n,k,F,db,A,mw,nw,kw,mn,nk,subTrans ad db,fun x xa s st z h =>
    N.pair O (L.up x (ad x xa)) (L.pow (subTrans st td)) h⟩

theorem patchDom (h : Patch E b m n p q x y) (i : M) : Dom E x i ↔ Dom E y i := by
  obtain ⟨_,dx,fy,_⟩ := h
  have same (j) := (dx j).symm.trans (seqDom fy j)
  exact ⟨fun d j => (d j).trans (same j),fun d j => (d j).trans (same j).symm⟩

theorem patchDepth (h : Patch E b m n p q x y) (i : M) : Depth E x i ↔ Depth E y i := by
  simp only [Depth,satDom,id,patchDom h]

theorem patchSeq (H : Weak E) (fx : Seq E a i x) (h : Patch E b m n p q x y) :
    Seq E b i y := by
  obtain ⟨_,dx,fy,_⟩ := h
  exact Token.domEq H dx (seqDom fx) ▸ fy

variable (D : Setup E w a t b m n k)
include D

theorem diff : m ≠ n := by
  have h := (D.first m).mpr (.inr rfl)
  intro e
  subst n
  exact noCycle D.tree.model _ _ h h

theorem letterExists (pt : setIncl E p t) (qt : setIncl E q t) (i : M) (xa : E x a) :
    ∃! y, E y b ∧ Letter E m n p q i x y := by
  have mn := diff D
  by_cases im : i = m
  · subst i
    obtain ⟨y,h,uniq⟩ := pairWeak D.tree.model x p
    simp [Letter,mn]
    exact ⟨y,⟨D.pair x xa p pt y h,h⟩,fun z hz => uniq z hz.2⟩
  by_cases jn : i = n
  · subst i
    obtain ⟨y,h,uniq⟩ := pairWeak D.tree.model x q
    simp [Letter,im]
    exact ⟨y,⟨D.pair x xa q qt y h,h⟩,fun z hz => uniq z hz.2⟩
  · simp only [Letter,im,jn,false_and,false_or,ne_eq,not_false_eq_true,true_and]
    exact ⟨x,⟨D.old x xa,rfl⟩,fun _ h => h.2⟩

theorem make (pt : setIncl E p t) (qt : setIncl E q t) (fx : Seq E a j x) :
    ∃ y, Patch E b m n p q x y := by
  obtain ⟨y,hy,pick⟩ := graphWeak D.tree.model
    (Core.exist (Core.eval (u3 (0 : Fin 5)) v2 v0 ⊓
      letterForm (u3 1) (u3 2) (u3 3) (u3 4) v2 v0 v1))
    ![x,m,n,p,q] j b (fun i v => ∃ z, graphValue E x i z ∧ Letter E m n p q i z v)
    (by intro i v; simp only [satEx,satAnd,satEval,satLetter,Option.elim]; rfl) (by
      intro i ij
      obtain ⟨u,ua,xu⟩ := (fx.2 i ij).exists
      obtain ⟨v,⟨vb,lv⟩,uniq⟩ := letterExists D pt qt i ua
      refine ⟨v,⟨vb,u,xu,lv⟩,?_⟩
      rintro z ⟨zb,h,xh,lh⟩
      exact uniq z ⟨zb,seqUnique fx xh xu ▸ lh⟩)
  refine ⟨y,j,seqDom fx,⟨?_,?_⟩,?_⟩
  · intro z zy
    obtain ⟨i,ij,u,pair⟩ := hy.2 z zy
    obtain ⟨v,vb,yv,_⟩ := pick i ij
    have vu := (hy.1.2 i ij).unique yv ⟨z,zy,pair⟩
    exact ⟨i,ij,u,vu ▸ vb,pair⟩
  · intro i ij
    obtain ⟨v,vb,yv,_⟩ := pick i ij
    exact ⟨v,⟨vb,yv⟩,fun z hz => (hy.1.2 i ij).unique hz.2 yv⟩
  · intro i z xz
    obtain ⟨v,_,yv,u,xu,lu⟩ := pick i (entryBound fx.1 xz).1
    exact ⟨v,yv,seqUnique fx xu xz ▸ lu⟩

theorem shallow (fx : Seq E a j x) (jm : setIncl E j m) (p q : M) :
    Patch E b m n p q x x := by
  refine ⟨j,seqDom fx,⟨?_,?_⟩,?_⟩
  · intro z zx
    obtain ⟨i,ij,u,ua,k⟩ := fx.1 z zx
    exact ⟨i,ij,u,D.old u ua,k⟩
  · intro i ij
    obtain ⟨u,ua,xu⟩ := (fx.2 i ij).exists
    exact ⟨u,⟨D.old u ua,xu⟩,fun v hv => seqUnique fx hv.2 xu⟩
  · intro i u xu
    have im := jm i (entryBound fx.1 xu).1
    refine ⟨u,xu,.inr (.inr ⟨?_,?_,rfl⟩)⟩
    · rintro rfl
      exact noCycle D.tree.model _ _ im im
    · rintro rfl
      exact noCycle D.tree.model _ _ im ((D.first m).mpr (.inr rfl))

theorem shallowEq (fx : Seq E a j x) (jm : setIncl E j m) (h : Patch E b m n p q x y) :
    x = y := by
  have s := shallow D fx jm p q
  exact subEq D.tree.model
    (patchMono D.tree.model (diff D) fx s h (subRefl _) (fun _ => rfl) (fun _ => rfl))
    (patchMono D.tree.model (diff D) fx h s (subRefl _) (fun _ => rfl) (fun _ => rfl))


omit D in
theorem satPr (w a t : α) (s : α → M) :
    Sat E (WeakTheory.pruned w a t) s ↔ Sat E (WeakTheory.pruned (s w) (s a) (s t)) id := by
  simp only [WeakTheory.pruned,satAnd,satTree,satBex,satBall,Core.empty,satAll,satNeg,
    satMem,satChild,Option.elim,id]

def keepsForm (P : Player) (w a t x s : α) : Form α :=
  Core.mem x s ⊓ Core.subset s t ⊓ WeakTheory.pruned w a s ⊓
  Core.ball s (Core.subset v0 (u1 x) ⊔ Core.subset (u1 x) v0) ⊓
  Core.ball s ((Core.subset (u1 x) v0).imp ((WeakTheory.turn P (u1 w) v0).imp
    (Core.ball (u1 t) ((WeakTheory.step v1 v0).imp (Core.mem v0 (u2 s))))))

omit D in
theorem satKeeps (P : Player) (w a t x s : α) (v : α → M) :
    Sat E (keepsForm P w a t x s) v ↔ Keeps E P (v w) (v a) (v t) (v x) (v s) := by
  simp only [keepsForm,satMem,satSub,WeakTheory.pruned,satTree,satBex,Core.empty,satAll,satNeg,id,satAnd,satBall,satOr,satImp,satTurn,satChild,
    Option.elim,Keeps,and_assoc]

def Exit (E : M → M → Prop) (t u y p q : M) :=
  ∃ v, E v p ∧ setIncl E y v ∧ Hits E u v ∧ Replay E t v q

def Stay (E : M → M → Prop) (w a u y p q : M) :=
  Keeps E .I w a p y q ∧ ∀ z, E z q → setIncl E y z → ¬ Hits E u z

def Plan (E : M → M → Prop) (w a t u n k p q : M) :=
  ∃ x y, Dom E x n ∧ Dom E y k ∧ setIncl E x y ∧ Keeps E .II w a t x p ∧
    E y p ∧ (Exit E t u y p q ∨ Stay E w a u y p q)

def exitForm (t u y p q : α) : Form α :=
  Core.bex p (Core.subset (u1 y) v0 ⊓ WeakTheory.hit (u1 u) v0 ⊓
    Core.exactSet (Core.mem v0 (u2 t) ⊓ (Core.subset v0 v1 ⊔ Core.subset v1 v0)) (u1 q))

def stayForm (w a u y p q : α) : Form α :=
  keepsForm .I w a p y q ⊓ Core.ball q ((Core.subset (u1 y) v0).imp
    (WeakTheory.hit (u1 u) v0).not)

def planForm (w a t u n k p q : α) : Form α :=
  Core.exist (Core.exist (Core.domain v1 (u2 n) ⊓ Core.domain v0 (u2 k) ⊓ Core.subset v1 v0 ⊓
    keepsForm .II (u2 w) (u2 a) (u2 t) v1 (u2 p) ⊓ Core.mem v0 (u2 p) ⊓
    (exitForm (u2 t) (u2 u) v0 (u2 p) (u2 q) ⊔
      stayForm (u2 w) (u2 a) (u2 u) v0 (u2 p) (u2 q))))

omit D in
theorem satPlan (w a t u n k p q : α) (v : α → M) :
    Sat E (planForm w a t u n k p q) v ↔
      Plan E (v w) (v a) (v t) (v u) (v n) (v k) (v p) (v q) := by
  simp only [planForm,exitForm,stayForm,satEx,satDom,satAnd,satSub,satKeeps,satMem,satOr,
    satBex,satHits,satExact,satBall,satImp,satNeg,Option.elim,Plan,Exit,Replay,Stay,and_assoc]

def Node (E : M → M → Prop) (w a t u b m n k x y : M) :=
  E x t ∧ ((Depth E x m ∧ x = y) ∨
    ∃ p q, Plan E w a t u n k p q ∧ E x q ∧ Patch E b m n p q x y)

def nodeForm (w a t u b m n k x y : α) : Form α :=
  Core.mem x t ⊓ ((Core.exist (Core.domain (u1 x) v0 ⊓ Core.subset v0 (u1 m)) ⊓ Core.eq x y) ⊔
    Core.exist (Core.exist (planForm (u2 w) (u2 a) (u2 t) (u2 u) (u2 n) (u2 k) v1 v0 ⊓
      Core.mem (u2 x) v0 ⊓ patchForm (u2 b) (u2 m) (u2 n) v1 v0 (u2 x) (u2 y))))

omit D in
theorem satNode (w a t u b m n k x y : α) (v : α → M) :
    Sat E (nodeForm w a t u b m n k x y) v ↔
      Node E (v w) (v a) (v t) (v u) (v b) (v m) (v n) (v k) (v x) (v y) := by
  simp only [nodeForm,satMem,satAnd,satOr,satEx,satDom,satSub,satEq,satPlan,satPatch,
    Option.elim,Node,Depth,id,and_assoc]

theorem planData (h : Plan E w a t u n k p q) :
    setIncl E p t ∧ setIncl E q t ∧ Arena E w a q := by
  obtain ⟨x,y,_,_,_,ofr,_,reply⟩ := h
  have pt := ofr.2.1
  suffices data : setIncl E q t ∧ Sat E (WeakTheory.pruned w a q) id by
    obtain ⟨tr,root,next⟩ := (satPruned ..).mp data.2
    exact ⟨pt,data.1,D.tree.model,D.tree.nat,tr,root,next⟩
  rcases reply with ⟨v,vp,_,_,rep⟩|⟨keep,_⟩
  · obtain ⟨s,hs,pr,_⟩ := replay D.tree (pt v vp)
    have eq : s = q := extWeak D.tree.model fun z => (hs z).trans (rep z).symm
    exact ⟨fun z zq => ((rep z).mp zq).1,eq ▸ pr⟩
  · exact ⟨subTrans keep.2.1 pt,keep.2.2.1⟩

theorem complete (dx : Dom E x n) (dy : Dom E y k) (xy : setIncl E x y)
    (ofr : Keeps E .II w a t x p) (yp : E y p) (u : M) :
    ∃ q, Plan E w a t u n k p q ∧ E y q := by
  rcases legal D.tree ofr yp u with ⟨v,vp,yv,hit⟩|⟨q,keep,safe⟩
  · obtain ⟨q,rep,_⟩ := replay D.tree (ofr.2.1 v vp)
    exact ⟨q,⟨x,y,dx,dy,xy,ofr,yp,.inl ⟨v,vp,yv,hit,rep⟩⟩,
      (rep y).mpr ⟨ofr.2.1 y yp,.inl yv⟩⟩
  · exact ⟨q,⟨x,y,dx,dy,xy,ofr,yp,.inr ⟨keep,safe⟩⟩,keep.1⟩

omit D in
theorem childDom (H : Weak E) (dx : Dom E x i) (xy : Child E x y) (ij : Succ E i j) :
    Dom E y j := by
  obtain ⟨_,k,dk,l,dl,kl⟩ := edge xy
  have e := Token.domEq H dk dx
  subst k
  have e' : l = j := extWeak H fun z => (kl z).trans (ij z).symm
  exact e' ▸ dl

theorem offerComplete (dx : Dom E x n) (ofr : Keeps E .II w a t x p) (u : M) :
    ∃ q, Plan E w a t u n k p q ∧ E x q := by
  obtain ⟨y,yp,xy⟩ := ((satPruned ..).mp ofr.2.2.1).2.2 x ofr.1
  obtain ⟨q,h,yq⟩ := complete D dx (childDom D.tree.model dx xy D.second) (edge xy).1 ofr yp u
  exact ⟨q,h,Token.closed D.tree (planData D h).2.2.tree yq (ofr.2.1 x ofr.1) (edge xy).1⟩


theorem patchOf (h : Node E w a t u b m n k x y) : ∃ p q, Patch E b m n p q x y := by
  obtain ⟨xt,h⟩ := h
  rcases h with ⟨⟨i,dx,im⟩,rfl⟩|⟨p,q,_,_,c⟩
  · obtain ⟨j,_,fx,_⟩ := D.tree.tree x xt
    have e := Token.domEq D.tree.model (seqDom fx) ((satDom x i id).mp dx)
    subst j
    exact ⟨t,t,shallow D fx im t t⟩
  · exact ⟨p,q,c⟩

theorem underlying (h : Node E w a t u b m n k x y)
    (h' : Node E w a t u b m n k z v) (yv : setIncl E y v) : setIncl E x z := by
  obtain ⟨_,_,cx⟩ := patchOf D h
  obtain ⟨_,_,cz⟩ := patchOf D h'
  obtain ⟨_,_,fx,_⟩ := D.tree.tree _ h.1
  obtain ⟨_,_,fz,_⟩ := D.tree.tree _ h'.1
  exact (patchReflect D.tree.model (diff D) fx fz cx cz yv).1

def Image (E : M → M → Prop) (w a t u b m n k s : M) :=
  ∀ y, E y s ↔ ∃ x, Node E w a t u b m n k x y

theorem imageExists (u : M) : ∃ s, Image E w a t u b m n k s := by
  obtain ⟨r,hr⟩ := stringsWeak D.tree.model D.tree.nat b
  obtain ⟨s,hs⟩ := subsetWeak D.tree.model (Core.exist
    (nodeForm (u2 (0 : Fin 8)) (u2 1) (u2 2) (u2 3) (u2 4) (u2 5) (u2 6) (u2 7) v0 v1))
    ![w,a,t,u,b,m,n,k] r (fun y => ∃ x, Node E w a t u b m n k x y)
    (by intro y; simp only [satEx,satNode,Option.elim]; rfl)
  refine ⟨s,fun y => (hs y).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨x,h⟩
  obtain ⟨j,jw,fx,_⟩ := D.tree.tree x h.1
  obtain ⟨_,_,c⟩ := patchOf D h
  exact (hr y).mpr ⟨j,jw,patchSeq D.tree.model fx c⟩

theorem identity (h : Node E w a t u b m n k x y) (dep : Depth E y m) : x = y := by
  obtain ⟨_,_,c⟩ := patchOf D h
  obtain ⟨i,dx,im⟩ := (patchDepth c m).mpr dep
  obtain ⟨j,_,fx,_⟩ := D.tree.tree x h.1
  have e := Token.domEq D.tree.model (seqDom fx) ((satDom x i id).mp dx)
  subst j
  exact shallowEq D fx im c

theorem early (I : Image E w a t u b m n k s) : Agree E m s t := by
  intro y dep
  refine ⟨?_,fun yt => (I y).mpr ⟨y,yt,.inl ⟨dep,rfl⟩⟩⟩
  intro ys
  obtain ⟨x,h⟩ := (I y).mp ys
  exact identity D h dep ▸ h.1

theorem legalPatch (I : Image E w a t u b m n k s) (plan : Plan E w a t u n k p q)
    (xq : E x q) : ∃ y, E y s ∧ Patch E b m n p q x y := by
  obtain ⟨pt,qt,Q⟩ := planData D plan
  obtain ⟨_,_,fx,_⟩ := Q.tree x xq
  obtain ⟨y,cy⟩ := make D pt qt fx
  exact ⟨y,(I y).mpr ⟨x,qt x xq,.inr ⟨p,q,plan,xq,cy⟩⟩,cy⟩

theorem firstOffer (xt : E x t) (dx : Dom E x n) (u : M) :
    ∃ p q, Plan E w a t u n k p q ∧ E x q := by
  obtain ⟨p,rep,pr,_⟩ := replay D.tree xt
  have keep : Keeps E .II w a t x p := by
    refine ⟨(rep x).mpr ⟨xt,.inl (subRefl _)⟩,fun z hz => ((rep z).mp hz).1,pr,
      fun z hz => ((rep z).mp hz).2,?_⟩
    intro y _ xy _ z zt yz
    exact (rep z).mpr ⟨zt,.inr (subTrans xy (edge yz).1)⟩
  exact ⟨p,offerComplete D dx keep u⟩

theorem tree (I : Image E w a t u b m n k s) : Tree E w b s := by
  intro y ys
  obtain ⟨x,h⟩ := (I y).mp ys
  obtain ⟨j,jw,fx,rs⟩ := D.tree.tree x h.1
  obtain ⟨_,_,cx⟩ := patchOf D h
  have fy := patchSeq D.tree.model fx cx
  refine ⟨j,jw,fy,?_⟩
  intro i ij
  obtain ⟨z,zt,rz⟩ := rs i ij
  have ix := (natFacts D.tree.model D.tree.nat j jw).1.1 i ij
  have dz := Token.domRestr D.tree.model fx ix rz
  have zx : setIncl E z x := fun l hl => ((rz l).mp hl).1
  obtain ⟨l,_,fz,_⟩ := D.tree.tree z zt
  have el := Token.domEq D.tree.model (seqDom fz) dz
  subst l
  rcases h.2 with ⟨⟨l,dx,lm⟩,rfl⟩|⟨p,q,plan,xq,patch⟩
  · have e : l = j := Token.domEq D.tree.model ((satDom _ _ id).mp dx) (seqDom fx)
    subst l
    exact ⟨z,(early D I z ⟨i,(satDom z i id).mpr dz,subTrans ix lm⟩).mpr zt,rz⟩
  · obtain ⟨v,vs,cz⟩ := legalPatch D I plan
      (Token.closed D.tree (planData D plan).2.2.tree xq zt zx)
    exact ⟨v,vs,Token.restrict D.tree.model fy (patchSeq D.tree.model fz cz)
      (patchMono D.tree.model (diff D) fz cz patch zx (fun _ => rfl) (fun _ => rfl))⟩

theorem next (I : Image E w a t u b m n k s) (ys : E y s) :
    ∃ v, E v s ∧ Child E y v := by
  obtain ⟨x,h⟩ := (I y).mp ys
  obtain ⟨j,jw,fx,_⟩ := D.tree.tree x h.1
  have push (p q) (cp : Patch E b m n p q x y) (plan : Plan E w a t u n k p q)
      (z) (zq : E z q) (xz : Child E x z) : ∃ v, E v s ∧ Child E y v := by
    obtain ⟨v,vs,cv⟩ := legalPatch D I plan zq
    obtain ⟨sub,i,dx,l,dz,il⟩ := edge xz
    exact ⟨v,vs,(satStep y v id).mpr
      ⟨patchMono D.tree.model (diff D) fx cp cv sub (fun _ => rfl) (fun _ => rfl),
        i,(patchDom cp i).mp dx,l,(patchDom cv l).mp dz,il⟩⟩
  rcases h with ⟨xt,⟨⟨l,dx,lm⟩,eq⟩|⟨p,q,plan,xq,cx⟩⟩
  · subst y
    have e : l = j := Token.domEq D.tree.model ((satDom _ _ id).mp dx) (seqDom fx)
    subst l
    obtain ⟨z,zt,xz⟩ := D.tree.next x xt
    by_cases jm : j = m
    · subst j
      obtain ⟨p,q,plan,zq⟩ := firstOffer D zt (childDom D.tree.model (seqDom fx) xz D.first) u
      exact push p q (shallow D fx lm p q) plan z zq xz
    have lt : E j m := by
      rcases ordCompare D.tree.model (natFacts D.tree.model D.tree.nat j jw).1
        (natFacts D.tree.model D.tree.nat m D.mw).1 with e|lt|gt
      · exact (jm e).elim
      · exact lt
      · exact (noCycle D.tree.model _ _ (lm m gt) (lm m gt)).elim
    obtain ⟨_,i,di,l,dl,il⟩ := edge xz
    have ei := Token.domEq D.tree.model di (seqDom fx)
    subst i
    have dep : Depth E z m := ⟨l,(satDom z l id).mpr dl,fun a ha =>
      ((il a).mp ha).elim (lm a) (fun e => e.symm ▸ lt)⟩
    exact ⟨z,(early D I z dep).mpr zt,xz⟩
  · obtain ⟨z,zq,xz⟩ := (planData D plan).2.2.next x xq
    exact push p q cx plan z zq xz

theorem arena (I : Image E w a t u b m n k s) : Arena E w b s := by
  obtain ⟨x,xt,empty⟩ := D.tree.root
  obtain ⟨j,_,fx,_⟩ := D.tree.tree x xt
  have dep : Depth E x m := by
    refine ⟨j,(satDom _ _ id).mpr (seqDom fx),?_⟩
    intro i ij
    obtain ⟨_,_,z,zx,_⟩ := (fx.2 i ij).exists
    exact (empty z zx).elim
  exact ⟨D.tree.model,D.tree.nat,tree D I,⟨x,(early D I x dep).mpr xt,empty⟩,fun _ => next D I⟩


def Projection (E : M → M → Prop) (w a t u b m n k f : M) :=
  ∀ y x, graphValue E f y x ↔ Node E w a t u b m n k x y

theorem projection (I : Image E w a t u b m n k s) :
    ∃ f, graphOn E f s ∧ Projection E w a t u b m n k f := by
  have uniq {x z y} (h : Node E w a t u b m n k x y) (h' : Node E w a t u b m n k z y) :
      x = z := subEq D.tree.model (underlying D h h' (subRefl _)) (underlying D h' h (subRefl _))
  obtain ⟨f,hf,pick⟩ := graphWeak D.tree.model
    (nodeForm (u2 (0 : Fin 8)) (u2 1) (u2 2) (u2 3) (u2 4) (u2 5) (u2 6) (u2 7) v0 v1)
    ![w,a,t,u,b,m,n,k] s t (fun y x => Node E w a t u b m n k x y)
    (fun _ _ => satNode ..) (by
      intro y ys
      obtain ⟨x,h⟩ := (I y).mp ys
      exact ⟨x,⟨h.1,h⟩,fun z hz => uniq hz.2 h⟩)
  refine ⟨f,hf,fun y x => ⟨?_,?_⟩⟩
  · intro fy
    have ys := (hf.1.1 y).mpr ⟨x,fy⟩
    obtain ⟨z,_,fz,hz⟩ := pick y ys
    exact (hf.1.2 y ys).unique fz fy ▸ hz
  · intro h
    obtain ⟨z,_,fz,hz⟩ := pick y ((I y).mpr ⟨x,h⟩)
    exact uniq hz h ▸ fz

theorem project (I : Image E w a t u b m n k s) (F : Projection E w a t u b m n k f)
    (br : Branch E w b s y) : ∃ x, Branch E w a t x ∧ Projects E s f y x := by
  refine Token.projectGeneral D.tree (arena D I) ?_ ?_ br
  · intro v vs
    obtain ⟨x,h⟩ := (I v).mp vs
    obtain ⟨_,_,c⟩ := patchOf D h
    exact ⟨x,h.1,(F v x).mpr h,fun i => (patchDom c i).mpr⟩
  · intro v x u z pv pu vu
    exact underlying D ((F v x).mp pv) ((F u z).mp pu) vu


/-- Once the reply coordinate is present, the rest of the projected
play remains in the uniquely determined reply tree. -/
theorem fixedReply (I : Image E w a t u b m n k s) (F : Projection E w a t u b m n k f)
    (br : Branch E w b s y) (bx : Branch E w a t x) (pr : Projects E s f y x)
    (plan : Plan E w a t u n k p q) (zq : E z q) (cz : Patch E b m n p q z v)
    (vy : setIncl E v y) (dz : Dom E z k) : Branch E w a q x := by
  obtain ⟨_,qt,Q⟩ := planData D plan
  obtain ⟨fy,rs⟩ := (satPlay w b s y id).mp br
  obtain ⟨fx,_⟩ := (satPlay w a t x id).mp bx
  have vs := (I v).mpr ⟨z,qt z zq,.inr ⟨p,q,plan,zq,cz⟩⟩
  have nk := (D.second n).mpr (.inr rfl)
  have mk := (D.second m).mpr (.inl ((D.first m).mpr (.inr rfl)))
  obtain ⟨l,_,fz,_⟩ := Q.tree z zq
  have el := Token.domEq D.tree.model (seqDom fz) dz
  subst l
  apply (satPlay w a q x id).mpr
  refine ⟨fx,?_⟩
  intro i iw
  obtain ⟨e,es,re⟩ := rs i iw
  have ey : setIncl E e y := fun j hj => ((re j).mp hj).1
  obtain ⟨h,eh,hx⟩ := pr e es ey
  have he := (F e h).mp eh
  obtain ⟨j,_,fh,_⟩ := D.tree.tree h he.1
  obtain ⟨_,_,ch⟩ := patchOf D he
  have di := (patchDom ch i).mpr
    (Token.domRestr D.tree.model fy (natFacts D.tree.model D.tree.nat i iw).2 re)
  have ej := Token.domEq D.tree.model (seqDom fh) di
  subst j
  refine ⟨h,?_,Token.restrict D.tree.model fx fh hx⟩
  rcases (arena D I).compare es vs fy ey vy with ev|ve
  · have hz := (patchReflect D.tree.model (diff D) fh fz ch cz ev).1
    exact Token.closed D.tree Q.tree zq he.1 hz
  · rcases he.2 with ⟨dep,_⟩|⟨p',q',_,hq',ch'⟩
    · obtain ⟨j,dj,jm⟩ := dep
      have eij : j = i := Token.domEq D.tree.model ((satDom h j id).mp dj) di
      subst j
      have mm := jm m (domSub ((patchDom cz k).mp dz) ((patchDom ch i).mp di) ve m mk)
      exact (noCycle D.tree.model _ _ mm mm).elim
    · have eq := (patchReflect D.tree.model (diff D) fz fh cz ch' ve).2.2 nk
      exact eq.symm ▸ hq'

def Positive (E : M → M → Prop) (u q : M) := ∃ z, E z q ∧ Hits E u z

omit D in
theorem hitsMono (xy : setIncl E x y) (hx : Hits E u x) : Hits E u y := by
  obtain ⟨z,zu,zx⟩ := hitIff.mp hx
  exact hitIff.mpr ⟨z,zu,subTrans zx xy⟩

theorem sign (ut : setIncl E u t) (plan : Plan E w a t u n k p q)
    (br : Branch E w a q x) : Positive E u q ↔ Hits E u x := by
  obtain ⟨_,qt,Q⟩ := planData D plan
  obtain ⟨_,y,_,_,_,ofr,_,reply⟩ := plan
  constructor
  · rintro ⟨z,zq,hit⟩
    rcases reply with ⟨v,vp,_,hv,rep⟩|⟨keep,safe⟩
    · have vq := (rep v).mpr ⟨ofr.2.1 v vp,.inl (subRefl _)⟩
      exact hitsMono (Q.passes (subRefl _) vq (fun j h => ((rep j).mp h).2) br) hv
    · rcases keep.2.2.2.1 z zq with zy|yz
      · exact (safe y keep.1 (subRefl _) (hitsMono zy hit)).elim
      · exact (safe z zq yz hit).elim
  · intro hit
    obtain ⟨z,zu,zx⟩ := hitIff.mp hit
    obtain ⟨i,iw,fz,_⟩ := D.tree.tree z (ut z zu)
    obtain ⟨fx,rs⟩ := (satPlay w a q x id).mp br
    obtain ⟨v,vq,rv⟩ := rs i iw
    have eq := extWeak D.tree.model fun j =>
      (rv j).trans (Token.restrict D.tree.model fx fz zx j).symm
    exact ⟨z,eq ▸ vq,hitIff.mpr ⟨z,zu,subRefl _⟩⟩

def Observed (E : M → M → Prop) (w a t u b m n k v q : M) :=
  ∃ z p, Plan E w a t u n k p q ∧ E z q ∧ Dom E z k ∧ Patch E b m n p q z v

def observedForm (w a t u b m n k v q : α) : Form α :=
  Core.exist (Core.exist (planForm (u2 w) (u2 a) (u2 t) (u2 u) (u2 n) (u2 k) v0 (u2 q) ⊓
    Core.mem v1 (u2 q) ⊓ Core.domain v1 (u2 k) ⊓ patchForm (u2 b) (u2 m) (u2 n) v0 (u2 q) v1 (u2 v)))

omit D in
theorem satObserved (w a t u b m n k v q : α) (s : α → M) :
    Sat E (observedForm w a t u b m n k v q) s ↔
      Observed E (s w) (s a) (s t) (s u) (s b) (s m) (s n) (s k) (s v) (s q) := by
  simp only [observedForm,satEx,satAnd,satPlan,satMem,satDom,satPatch,Option.elim,
    Observed,and_assoc]

theorem observe (I : Image E w a t u b m n k s) (br : Branch E w b s y) :
    ∃ v q, E v s ∧ setIncl E v y ∧ Observed E w a t u b m n k v q := by
  obtain ⟨fy,rs⟩ := (satPlay w b s y id).mp br
  obtain ⟨v,vs,rv⟩ := rs k D.kw
  obtain ⟨z,h⟩ := (I v).mp vs
  obtain ⟨_,_,cz⟩ := patchOf D h
  have dz := (patchDom cz k).mpr
    (Token.domRestr D.tree.model fy (natFacts D.tree.model D.tree.nat k D.kw).2 rv)
  rcases h.2 with ⟨⟨j,dj,jm⟩,_⟩|⟨p,q,plan,zq,c⟩
  · have e : j = k := Token.domEq D.tree.model ((satDom z j id).mp dj) dz
    subst j
    have mm := jm m ((D.second m).mpr (.inl ((D.first m).mpr (.inr rfl))))
    exact (noCycle D.tree.model _ _ mm mm).elim
  · exact ⟨v,q,vs,fun i hi => ((rv i).mp hi).1,z,p,plan,zq,dz,c⟩

def Test (E : M → M → Prop) (w a t u b m n k s v : M) (yes : Bool) :=
  ∀ x, E x v ↔ E x s ∧ ∃ q, Observed E w a t u b m n k x q ∧
    (if yes then Positive E u q else ¬ Positive E u q)

theorem testExists (s u : M) (yes : Bool) : ∃ v, Test E w a t u b m n k s v yes := by
  let pos : Form (Option (Option (Fin 8))) := Core.bex v0 (WeakTheory.hit (u3 3) v0)
  exact subsetWeak D.tree.model (Core.exist
    (observedForm (u2 (0 : Fin 8)) (u2 1) (u2 2) (u2 3) (u2 4) (u2 5) (u2 6) (u2 7) v1 v0 ⊓
      (if yes then pos else pos.not))) ![w,a,t,u,b,m,n,k] s
    (fun x => ∃ q, Observed E w a t u b m n k x q ∧
      (if yes then Positive E u q else ¬ Positive E u q))
    (by intro x; cases yes <;>
      simp only [Bool.false_eq_true,↓reduceIte,pos,satEx,satAnd,satObserved,satBex,satHits,
        satNeg,Option.elim,Positive] <;> rfl)

theorem decides (ut : setIncl E u t) (I : Image E w a t u b m n k s)
    (F : Projection E w a t u b m n k f) :
    ∃ yes no, Decides E w a t u b s f yes no := by
  obtain ⟨yes,hy⟩ := testExists D s u true
  obtain ⟨no,hn⟩ := testExists D s u false
  refine ⟨yes,no,fun z hz => ((hy z).mp hz).1,fun z hz => ((hn z).mp hz).1,
    fun y br => ⟨project D I F br,?_⟩⟩
  intro x bx pr
  have good {v q} (vy : setIncl E v y) (obs : Observed E w a t u b m n k v q) :
      Positive E u q ↔ Hits E u x := by
    obtain ⟨z,p,plan,zq,dz,cz⟩ := obs
    exact sign D ut plan (fixedReply D I F br bx pr plan zq cz vy dz)
  obtain ⟨v,q,vs,vy,obs⟩ := observe D I br
  rw [hitIff (u := yes),hitIff (u := no)]
  refine ⟨⟨?_,fun hx => ⟨v,(hy v).mpr ⟨vs,q,obs,(good vy obs).mpr hx⟩,vy⟩⟩,
    ⟨?_,fun hx => ⟨v,(hn v).mpr ⟨vs,q,obs,mt (good vy obs).mp hx⟩,vy⟩⟩⟩
  · rintro ⟨z,hz,zy⟩
    obtain ⟨_,r,o,hr⟩ := (hy z).mp hz
    exact (good zy o).mp hr
  · rintro ⟨z,hz,zy⟩
    obtain ⟨_,r,o,hr⟩ := (hn z).mp hz
    exact mt (good zy o).mpr hr


variable {X Y : M} {P : Player}
def Match (E : M → M → Prop) (b m n p q X x : M) :=
  E x q ∧ ∃ y, E y X ∧ Patch E b m n p q x y

def matchForm (b m n p q X x : α) : Form α :=
  Core.mem x q ⊓ Core.bex X (patchForm (u1 b) (u1 m) (u1 n) (u1 p) (u1 q) (u1 x) v0)

omit D in
theorem satMatch (b m n p q X x : α) (v : α → M) :
    Sat E (matchForm b m n p q X x) v ↔
      Match E (v b) (v m) (v n) (v p) (v q) (v X) (v x) := by
  simp only [matchForm,satAnd,satMem,satBex,satPatch,Option.elim,Match]

omit D in
theorem matchLocal (ag : Agree E j X Y) (dep : Depth E x j) :
    Match E b m n p q X x ↔ Match E b m n p q Y x :=
  and_congr_right fun _ => exists_congr fun y =>
    and_congr_left fun h => ag y ((patchDepth h j).mp dep)

omit D in
theorem patchTurn (h : Patch E b m n p q x y) (P : Player) (w : M) :
    Turn E P w x ↔ Turn E P w y := by
  cases P <;> simp only [Turn,WeakTheory.turn,satNeg,satEx,satAnd,satBex,satDom,
    WeakTheory.evenLevels,satSub,Core.empty,satAll,satMem,satBall,satImp,Core.successor,
    satIff,satOr,satEq,id,Option.elim,patchDom h]

theorem patchChild (xt : E x t) (cx : Patch E b m n p q x y) (cz : Patch E b m n p q z v)
    (xz : Child E x z) : Child E y v := by
  obtain ⟨_,_,fx,_⟩ := D.tree.tree x xt
  obtain ⟨sub,i,dx,j,dz,ij⟩ := edge xz
  exact (satStep y v id).mpr
    ⟨patchMono D.tree.model (diff D) fx cx cz sub (fun _ => rfl) (fun _ => rfl),
      i,(patchDom cx i).mp dx,j,(patchDom cz j).mp dz,ij⟩

theorem descend (I : Image E w a t u b m n k s) (st : Strat E P w b s X)
    (plan : Plan E w a t u n k p q) (mx : Match E b m n p q X x)
    (zt : E z t) (zx : setIncl E z x) : Match E b m n p q X z := by
  obtain ⟨xq,y,yX,cx⟩ := mx
  have zq := Token.closed D.tree (planData D plan).2.2.tree xq zt zx
  obtain ⟨v,vs,cz⟩ := legalPatch D I plan zq
  obtain ⟨_,_,fz,_⟩ := D.tree.tree z zt
  have vy := patchMono D.tree.model (diff D) fz cz cx zx (fun _ => rfl) (fun _ => rfl)
  exact ⟨zq,v,Token.closed (arena D I) ((satPruned ..).mp (stratIff.mp st).1).1 yX vs vy,cz⟩

theorem deepPatch (node : Node E w a t u b m n k z v)
    (xt : E x t) (cx : Patch E b m n p q x y)
    (dx : Dom E x j) (nj : E n j) (yv : setIncl E y v) :
    E z q ∧ Patch E b m n p q z v := by
  obtain ⟨l,_,fx,_⟩ := D.tree.tree x xt
  have el := Token.domEq D.tree.model (seqDom fx) dx
  subst l
  obtain ⟨i,_,fz,_⟩ := D.tree.tree z node.1
  have jw := (D.tree.tree x xt)
  have mj : E m j := by
    obtain ⟨l,lw,gx,_⟩ := jw
    have e := Token.domEq D.tree.model (seqDom gx) dx
    subst l
    exact (natFacts D.tree.model D.tree.nat j lw).1.1 n nj m ((D.first m).mpr (.inr rfl))
  rcases node.2 with ⟨⟨l,dl,lm⟩,rfl⟩|⟨p',q',_,zq,cz⟩
  · have mm := lm m (domSub ((patchDom cx j).mp dx) ((satDom _ _ id).mp dl) yv m mj)
    exact (noCycle D.tree.model _ _ mm mm).elim
  · obtain ⟨_,ep,eq⟩ := patchReflect D.tree.model (diff D) fx fz cx cz yv
    rw [ep mj,eq nj]
    exact ⟨zq,cz⟩

theorem continueMatch (I : Image E w a t u b m n k s) (st : Strat E P w b s X)
    (plan : Plan E w a t u n k p q) (mx : Match E b m n p q X x)
    (dx : Dom E x j) (nj : E n j) :
    ∃ z, Match E b m n p q X z ∧ Child E x z := by
  obtain ⟨xq,y,yX,cx⟩ := mx
  have xt := (planData D plan).2.1 x xq
  obtain ⟨pr,Xs,_⟩ := stratIff.mp st
  obtain ⟨v,vX,yv⟩ := ((satPruned ..).mp pr).2.2 y yX
  obtain ⟨z,node⟩ := (I v).mp (Xs v vX)
  obtain ⟨sub,l,dy,i,dv,li⟩ := edge yv
  obtain ⟨zq,cz⟩ := deepPatch D node xt cx dx nj sub
  obtain ⟨_,_,fx,_⟩ := D.tree.tree x xt
  obtain ⟨_,_,fz,_⟩ := D.tree.tree z node.1
  exact ⟨z,⟨zq,v,vX,cz⟩,(satStep x z id).mpr
    ⟨(patchReflect D.tree.model (diff D) fx fz cx cz sub).1,
      l,(patchDom cx l).mpr dy,i,(patchDom cz i).mpr dv,li⟩⟩

theorem matchOpponent (I : Image E w a t u b m n k s) (st : Strat E P w b s X)
    (plan : Plan E w a t u n k p q) (mx : Match E b m n p q X x)
    (turn : ¬ Turn E P w x) (zq : E z q) (xz : Child E x z) : Match E b m n p q X z := by
  obtain ⟨xq,y,yX,cx⟩ := mx
  obtain ⟨v,vs,cz⟩ := legalPatch D I plan zq
  exact ⟨zq,v,(stratIff.mp st).2.2.1 y yX (mt (patchTurn cx P w).mpr turn) v vs
    (patchChild D ((planData D plan).2.1 x xq) cx cz xz),cz⟩

theorem matchUnique (st : Strat E P w b s X)
    (plan : Plan E w a t u n k p q) (mx : Match E b m n p q X x)
    (turn : Turn E P w x) (mz : Match E b m n p q X z) (xz : Child E x z)
    (mv : Match E b m n p q X v) (xv : Child E x v) : z = v := by
  obtain ⟨xq,y,yX,cx⟩ := mx
  obtain ⟨zq,h,hX,cz⟩ := mz
  obtain ⟨vq,l,lX,cv⟩ := mv
  have qt := (planData D plan).2.1
  have e := (stratIff.mp st).2.2.2 y yX ((patchTurn cx P w).mp turn) h hX l lX
    ⟨patchChild D (qt x xq) cx cz xz,patchChild D (qt x xq) cx cv xv⟩
  subst l
  have nz : Node E w a t u b m n k z h := ⟨qt z zq,.inr ⟨p,q,plan,zq,cz⟩⟩
  have nv : Node E w a t u b m n k v h := ⟨qt v vq,.inr ⟨p,q,plan,vq,cv⟩⟩
  exact subEq D.tree.model (underlying D nz nv (subRefl _)) (underlying D nv nz (subRefl _))


theorem liftMatch (I : Image E w a t u b m n k s) (F : Projection E w a t u b m n k f)
    (plan : Plan E w a t u n k p q) (br : Branch E w a t x)
    (all : ∀ z, E z t → setIncl E z x → Match E b m n p q X z) :
    ∃ y, Branch E w b X y ∧ Projects E s f y x := by
  obtain ⟨pt,qt,_⟩ := planData D plan
  obtain ⟨fx,rs⟩ := (satPlay w a t x id).mp br
  obtain ⟨y,cy⟩ := make D pt qt fx
  refine ⟨y,(satPlay w b X y id).mpr ⟨patchSeq D.tree.model fx cy,?_⟩,?_⟩
  · intro i iw
    obtain ⟨z,zt,rz⟩ := rs i iw
    have zx : setIncl E z x := fun j hj => ((rz j).mp hj).1
    obtain ⟨_,v,vX,cz⟩ := all z zt zx
    obtain ⟨l,_,fz,_⟩ := D.tree.tree z zt
    have e := Token.domEq D.tree.model (seqDom fz)
      (Token.domRestr D.tree.model fx (natFacts D.tree.model D.tree.nat i iw).2 rz)
    subst l
    exact ⟨v,vX,Token.restrict D.tree.model (patchSeq D.tree.model fx cy)
      (patchSeq D.tree.model fz cz)
      (patchMono D.tree.model (diff D) fz cz cy zx (fun _ => rfl) (fun _ => rfl))⟩
  · intro v vs vy
    obtain ⟨z,h⟩ := (I v).mp vs
    obtain ⟨_,_,fz,_⟩ := D.tree.tree z h.1
    obtain ⟨_,_,cz⟩ := patchOf D h
    exact ⟨z,(F v z).mpr h,(patchReflect D.tree.model (diff D) fz fx cz cy vy).1⟩

omit D in
theorem firstFailure (A : Arena E w a t) (xt : E x t) (xs : E x s) (zt : E z t)
    (xz : setIncl E x z) (zs : ¬ E z s) :
    ∃ y v, E y s ∧ E y t ∧ setIncl E x y ∧ E v t ∧ Child E y v ∧ setIncl E v z ∧ ¬ E v s := by
  let Bad := fun i => ∃ v, E v t ∧ Dom E v i ∧ setIncl E x v ∧ setIncl E v z ∧ ¬ E v s
  obtain ⟨c,hc⟩ := subsetWeak A.model (Core.bex (u1 (0 : Fin 4))
    (Core.domain v0 v1 ⊓ Core.subset (u2 1) v0 ⊓ Core.subset v0 (u2 2) ⊓
      (Core.mem v0 (u2 3)).not)) ![t,x,z,s] w Bad
    (by intro i; simp only [satBex,satAnd,satDom,satSub,satNeg,satMem,Option.elim,Bad,and_assoc]; rfl)
  obtain ⟨j,jw,fz,_⟩ := A.tree z zt
  obtain ⟨i,ic,least⟩ := minimalWeak A.model c
    ⟨j,(hc j).mpr ⟨jw,z,zt,seqDom fz,xz,subRefl _,zs⟩⟩
  obtain ⟨iw,v,vt,dv,xv,vz,vs⟩ := (hc i).mp ic
  have ne : v ≠ x := fun e => vs (e.symm ▸ xs)
  obtain ⟨l,lw,fv,rs⟩ := A.tree v vt
  have e := Token.domEq A.model (seqDom fv) dv
  subst l
  have pred : ∃ n, E n w ∧ Succ E n i := by
    have split := inductionWeak A.model A.nat
      (Core.empty v0 ⊔ Core.bex (u1 (0 : Fin 1)) (Core.successor v0 v1)) ![w]
      (fun i => WeakRanks.Empty E i ∨ ∃ n, E n w ∧ Succ E n i)
      (by intro i; simp only [satOr,Core.empty,satAll,satNeg,satMem,satBex,Core.successor,
        satIff,satEq,Option.elim,WeakRanks.Empty,Succ]; rfl)
      (fun _ h => .inl h) (fun n _ nw sk _ => .inr ⟨n,nw,sk⟩) i iw
    refine split.resolve_left fun empty => ne (subEq A.model ?_ xv)
    intro q qv
    obtain ⟨u,ui,_⟩ := fv.1 q qv
    exact (empty u ui).elim
  obtain ⟨n,nw,ni⟩ := pred
  have lt := (ni n).mpr (.inr rfl)
  obtain ⟨y,yt,ry⟩ := rs n lt
  have yv : setIncl E y v := fun j hj => ((ry j).mp hj).1
  have dy := Token.domRestr A.model fv ((natFacts A.model A.nat i iw).1.1 n lt) ry
  have step : Child E y v := (satStep _ _ id).mpr ⟨yv,n,dy,i,dv,ni⟩
  have xy := (A.before yt vt xt step xv).resolve_right (Ne.symm ne)
  refine ⟨y,v,?_,yt,xy,vt,step,vz,vs⟩
  by_contra ys
  exact least n ((hc n).mpr ⟨nw,y,yt,dy,xy,subTrans yv vz,ys⟩) lt

omit D in
theorem lineChild (A : Arena E w a t) (xt : E x t) (yt : E y t) (zt : E z t)
    (vt : E v t) (xy : Child E x y) (xz : Child E x z)
    (yv : setIncl E y v) (zv : setIncl E z v) : y = z := by
  rcases A.comparable yt zt vt yv zv with yz|zy
  · exact (A.before xt zt yt xz yz).resolve_left (strictEdge A.model xy)
  · exact ((A.before xt yt zt xy zy).resolve_left (strictEdge A.model xz)).symm

theorem slice (p q X : M) : ∃ c, ∀ z, E z c ↔ Match E b m n p q X z := by
  obtain ⟨c,hc⟩ := subsetWeak D.tree.model
    (Core.bex (u1 (0 : Fin 6)) (patchForm (u2 1) (u2 2) (u2 3) (u2 4) (u2 5) v1 v0))
    ![X,b,m,n,p,q] q (fun z => ∃ y, E y X ∧ Patch E b m n p q z y)
    (by intro z; simp only [satBex,satPatch,Option.elim]; rfl)
  exact ⟨c,hc⟩

theorem forced (I : Image E w a t u b m n k s) (st : Strat E P w b s X)
    (plan : Plan E w a t u n k p q) (rep : Replay E t v q)
    (mx : Match E b m n p q X x) (dx : Dom E x k) (xv : setIncl E x v) (vt : E v t) :
    Match E b m n p q X v := by
  obtain ⟨c,hc⟩ := slice D p q X
  have qt := (planData D plan).2.1
  by_contra bad
  obtain ⟨y,z,yc,yt,xy,zt,yz,zv,zc⟩ := firstFailure D.tree (qt x mx.1)
    ((hc x).mpr mx) vt xv (mt (hc v).mp bad)
  obtain ⟨j,_,fy,_⟩ := D.tree.tree y yt
  have nj := domSub dx (seqDom fy) xy n ((D.second n).mpr (.inr rfl))
  obtain ⟨l,ml,yl⟩ := continueMatch D I st plan ((hc y).mp yc) (seqDom fy) nj
  have lt := qt l ml.1
  have lv : setIncl E l v := by
    rcases ((rep l).mp ml.1).2 with lv|vl
    · exact lv
    · rcases D.tree.before yt lt vt yl vl with vy|e
      · exact (strictEdge D.tree.model yz (subTrans zv vy)).elim
      · exact e ▸ subRefl _
  have eq := lineChild D.tree yt lt zt vt yl yz lv zv
  exact zc ((hc z).mpr (eq ▸ ml))


end Decorate

namespace Simulation
open Decorate
variable {X Y s p u v f L i j R F : M} {P : Player}
local notation "u5" x:max => some (u4 x)
local notation "u6" x:max => some (u5 x)
local notation "u7" x:max => some (u6 x)
local notation "v4" => some v3
local notation "v5" => some v4
local notation "v6" => some v5

/-- A table is an internal binary relation between input strategies and
base positions. Only the part at or below the indicated start is used. -/
def Local (E : M → M → Prop) (w c t R : M) :=
  ∀ j, E j w → ∀ X, E X c → ∀ Y, E Y c → Agree E j X Y →
    ∀ z, E z t → Depth E z j → (graphValue E R X z ↔ graphValue E R Y z)

def Moves (E : M → M → Prop) (P : Player) (w t R X z : M) :=
  (∃ v, E v t ∧ Child E z v ∧ graphValue E R X v) ∧
  (¬ Turn E P w z → ∀ v, E v t → Child E z v → graphValue E R X v) ∧
  (Turn E P w z → ∀ v, E v t → Child E z v → graphValue E R X v →
    ∀ y, E y t → Child E z y → graphValue E R X y → v = y)

def Trace (E : M → M → Prop) (t R X x y : M) :=
  ∀ z, E z t → setIncl E x z → setIncl E z y → graphValue E R X z

def Lifts (E : M → M → Prop) (w b s f X y : M) :=
  ∃ v, Branch E w b X v ∧ Projects E s f v y

def Solves (E : M → M → Prop) (P : Player) (w a t b s f c x R : M) :=
  Local E w c t R ∧ ∀ X, E X c → graphValue E R X x ∧
    (∀ z, E z t → setIncl E x z → graphValue E R X z → Moves E P w t R X z) ∧
    ∀ y, Branch E w a t y → setIncl E x y → Trace E t R X x y → Lifts E w b s f X y

def depthForm (x j : α) := Core.exist (Core.domain (u1 x) v0 ⊓ Core.subset v0 (u1 j))
def agreeForm (j X Y : α) := Core.univ ((depthForm v0 (u1 j)).imp
  ((Core.mem v0 (u1 X)).iff (Core.mem v0 (u1 Y))))
def localForm (w c t R : α) :=
  Core.ball w (Core.ball (u1 c) (Core.ball (u2 c) ((agreeForm v2 v1 v0).imp
    (Core.ball (u3 t) ((depthForm v0 v3).imp
      ((Core.eval (u4 R) v2 v0).iff (Core.eval (u4 R) v1 v0)))))))
def movesForm (P : Player) (w t R X z : α) :=
  Core.bex t (WeakTheory.step (u1 z) v0 ⊓ Core.eval (u1 R) (u1 X) v0) ⊓
  ((WeakTheory.turn P w z).not.imp (Core.ball t ((WeakTheory.step (u1 z) v0).imp
    (Core.eval (u1 R) (u1 X) v0)))) ⊓
  ((WeakTheory.turn P w z).imp (Core.ball t ((WeakTheory.step (u1 z) v0).imp
    ((Core.eval (u1 R) (u1 X) v0).imp (Core.ball (u1 t) ((WeakTheory.step (u2 z) v0).imp
      ((Core.eval (u2 R) (u2 X) v0).imp (Core.eq v1 v0))))))))
def traceForm (t R X x y : α) :=
  Core.ball t ((Core.subset (u1 x) v0).imp ((Core.subset v0 (u1 y)).imp
    (Core.eval (u1 R) (u1 X) v0)))
def liftsForm (w b s f X y : α) :=
  Core.exist (WeakTheory.play (u1 w) (u1 b) (u1 X) v0 ⊓
    Core.ball (u1 s) ((Core.subset v0 v1).imp (Core.exist
      (Core.eval (u3 f) v1 v0 ⊓ Core.subset v0 (u3 y)))))
def solveForm (P : Player) (w a t b s f c x R : α) :=
  localForm w c t R ⊓ Core.ball c (Core.eval (u1 R) v0 (u1 x) ⊓
    Core.ball (u1 t) ((Core.subset (u2 x) v0).imp ((Core.eval (u2 R) v1 v0).imp
      (movesForm P (u2 w) (u2 t) (u2 R) v1 v0))) ⊓
    Core.univ ((WeakTheory.play (u2 w) (u2 a) (u2 t) v0).imp ((Core.subset (u2 x) v0).imp
      ((traceForm (u2 t) (u2 R) v1 (u2 x) v0).imp
        (liftsForm (u2 w) (u2 b) (u2 s) (u2 f) v1 v0)))))

theorem satDepth (x j : α) (v : α → M) :
    Sat E (depthForm x j) v ↔ Depth E (v x) (v j) := by
  simp only [depthForm,Depth,satEx,satDom,satAnd,satSub,Option.elim,id]

theorem satAgree (j X Y : α) (v : α → M) :
    Sat E (agreeForm j X Y) v ↔ Agree E (v j) (v X) (v Y) := by
  simp only [agreeForm,satAll,satImp,satDepth,satIff,satMem,Option.elim,Agree]

theorem satMoves (P : Player) (w t R X z : α) (v : α → M) :
    Sat E (movesForm P w t R X z) v ↔ Moves E P (v w) (v t) (v R) (v X) (v z) := by
  simp only [movesForm,satBex,satAnd,satChild,satEval,satNeg,satImp,satTurn,satBall,satEq,
    Option.elim,Moves,and_assoc]

theorem satSolve (P : Player) (w a t b s f c x R : α) (v : α → M) :
    Sat E (solveForm P w a t b s f c x R) v ↔
      Solves E P (v w) (v a) (v t) (v b) (v s) (v f) (v c) (v x) (v R) := by
  simp only [solveForm,localForm,traceForm,liftsForm,satAnd,satBall,satAgree,satImp,satDepth,
    satIff,satEval,satSub,satMoves,satAll,satPlay,satEx,Option.elim,Solves,Local,Trace,
    Lifts,Branch,Projects,id,and_assoc]

theorem table (H : Weak E) {n : ℕ} (q : BinaryForm (Fin n)) (v : Fin n → M)
    (c t : M) (pred : M → M → Prop)
    (spec : ∀ X z, Sat E q (fun i => i.elim z (fun j => j.elim X v)) ↔ pred X z) :
    ∃ R, Rel E c t R ∧ ∀ X, E X c → ∀ z, E z t → (graphValue E R X z ↔ pred X z) := by
  obtain ⟨a,ha⟩ := productWeak H c t
  obtain ⟨R,hR⟩ := subsetWeak H (Core.exist (Core.exist
    (Core.pair v1 v0 v2 ⊓ Core.applyReplacement q v1 v0 (fun i => u3 i)))) v a
    (fun r => ∃ X z, kuratowski E X z r ∧ pred X z) (by
      intro r
      simp only [satEx,satAnd,satK,satApply,Function.comp_def,Option.elim]
      exact exists_congr fun X => exists_congr fun z => and_congr Iff.rfl (spec X z))
  refine ⟨R,fun r hr => (ha r).mp ((hR r).mp hr).1,fun X Xc z zt => ⟨?_,?_⟩⟩
  · rintro ⟨r,hr,pair⟩
    obtain ⟨_,Y,y,pair',h⟩ := (hR r).mp hr
    obtain ⟨rfl,rfl⟩ := pairCoords pair pair'
    exact h
  · intro h
    obtain ⟨r,pair,_⟩ := pairWeak H X z
    exact ⟨r,(hR r).mpr ⟨(ha r).mpr ⟨X,Xc,z,zt,pair⟩,X,z,pair,h⟩,pair⟩

theorem transportMoves (A : Arena E w a t) (zt : E z t)
    (mv : Moves E P w t R X z)
    (same : ∀ v, E v t → Child E z v → (graphValue E R X v ↔ graphValue E F X v)) :
    Moves E P w t F X z := by
  obtain ⟨⟨l,lt,zl,hl⟩,opp,own⟩ := mv
  exact ⟨⟨l,lt,zl,(same l lt zl).mp hl⟩,fun h v vt zv => (same v vt zv).mp (opp h v vt zv),
    fun h v vt zv hv y yt zy hy =>
      own h v vt zv ((same v vt zv).mpr hv) y yt zy ((same y yt zy).mpr hy)⟩


def Solvable (E : M → M → Prop) (P : Player) (w a t b s f c x : M) :=
  ∃ R, Rel E c t R ∧ Solves E P w a t b s f c x R

def Pool (E : M → M → Prop) (c t d : M) :=
  ∀ R, Rel E c t R → E R d

theorem pool (H : Weak E) (B : Block E d r) (cd : setIncl E c d) (td : setIncl E t d) :
    ∃ e, Pool E c t e := by
  obtain ⟨i,L,A⟩ := advance H B
  obtain ⟨j,N,C⟩ := advance H A
  obtain ⟨e,O,_⟩ := advance H C
  exact ⟨e,fun _ rel => O.pow (relBound L N rel cd td)⟩

def Before (E : M → M → Prop) (L z : M) := ∃ y, E y L ∧ setIncl E y z ∧ y ≠ z

def Frontier (E : M → M → Prop) (t x L : M) :=
  (∀ y, E y L → E y t ∧ setIncl E x y) ∧
  ∀ y, E y L → ∀ z, E z L → setIncl E y z → y = z

def Until (E : M → M → Prop) (P : Player) (w a t b s f c x L R : M) :=
  Local E w c t R ∧ ∀ X, E X c → graphValue E R X x ∧
    (∀ z, E z t → setIncl E x z → graphValue E R X z → ¬ Hits E L z → Moves E P w t R X z) ∧
    ∀ y, Branch E w a t y → setIncl E x y → Trace E t R X x y → ¬ Hits E L y →
      Lifts E w b s f X y

theorem pasteWith (A : Arena E w a t) (xt : E x t) (pool : Pool E c t d)
    (front : Frontier E t x L) (early : Until E P w a t b s f c x L R)
    (later : ∀ y, E y L → Solvable E P w a t b s f c y) :
    ∃ F, Rel E c t F ∧ Solves E P w a t b s f c x F ∧
      ∀ X, E X c → ∀ z, E z t → ¬ Before E L z →
        (graphValue E F X z ↔ graphValue E R X z) := by
  obtain ⟨g,hg,pick⟩ := selectRows A.model
    (solveForm P (u2 (0 : Fin 7)) (u2 1) (u2 2) (u2 3) (u2 4) (u2 5) (u2 6) v1 v0)
    ![w,a,t,b,s,f,c] L d (Solves E P w a t b s f c) (fun _ _ => satSolve ..) (by
      intro y yl
      obtain ⟨h,rel,sol⟩ := later y yl
      exact ⟨h,pool h rel,sol⟩)
  let New := fun X z => (¬ Before E L z ∧ graphValue E R X z) ∨
    ∃ y, E y L ∧ setIncl E y z ∧ y ≠ z ∧ ∃ h, graphValue E g y h ∧ graphValue E h X z
  obtain ⟨F,rel,mem⟩ := table A.model
    (((Core.bex (u2 (0 : Fin 3)) (Core.subset v0 v1 ⊓ (Core.eq v0 v1).not)).not ⊓
      Core.eval (u2 1) v1 v0) ⊔ Core.bex (u2 0)
        (Core.subset v0 v1 ⊓ (Core.eq v0 v1).not ⊓ Core.exist
          (Core.eval (u4 2) v1 v0 ⊓ Core.eval v0 v3 v2)))
    ![L,R,g] c t New (by
      intro X z
      simp only [satOr,satAnd,satNeg,satBex,satSub,satEq,satEval,satEx,Option.elim,
        New,Before,ne_eq,and_assoc]
      rfl)
  have old {X z} (Xc : E X c) (zt : E z t) (nz : ¬ Before E L z) :
      graphValue E F X z ↔ graphValue E R X z := by
    rw [mem X Xc z zt]
    exact ⟨fun h => h.elim And.right (fun ⟨y,yl,yz,ne,_⟩ => (nz ⟨y,yl,yz,ne⟩).elim),
      fun hz => .inl ⟨nz,hz⟩⟩
  have new {X y z h} (Xc : E X c) (yl : E y L) (zt : E z t)
      (yz : setIncl E y z) (ne : y ≠ z) (gy : graphValue E g y h) :
      graphValue E F X z ↔ graphValue E h X z := by
    rw [mem X Xc z zt]
    refine ⟨?_,fun hz => .inr ⟨y,yl,yz,ne,h,gy,hz⟩⟩
    rintro (⟨bad,_⟩|⟨v,vl,vz,_,k,gv,hz⟩)
    · exact (bad ⟨y,yl,yz,ne⟩).elim
    have eq : v = y := (A.comparable (front.1 v vl).1 (front.1 y yl).1 zt vz yz).elim
      (front.2 v vl y yl) (fun e => (front.2 y yl v vl e).symm)
    subst v
    exact (hg.1.2 y yl).unique gv gy ▸ hz
  have root : ¬ Before E L x := fun ⟨y,yl,yx,ne⟩ =>
    ne (subEq A.model yx (front.1 y yl).2)
  refine ⟨F,rel,⟨?_,fun X Xc => ⟨(old Xc xt root).mpr (early.2 X Xc).1,?_,?_⟩⟩,fun _ h _ => old h⟩
  · intro j jw X Xc Y Yc ag z zt dep
    by_cases pre : Before E L z
    · obtain ⟨y,yl,yz,ne⟩ := pre
      obtain ⟨h,_,gy,sol⟩ := pick y yl
      rw [new Xc yl zt yz ne gy,new Yc yl zt yz ne gy]
      exact sol.1 j jw X Xc Y Yc ag z zt dep
    · rw [old Xc zt pre,old Yc zt pre]
      exact early.1 j jw X Xc Y Yc ag z zt dep
  · intro z zt xz hz
    by_cases hit : Hits E L z
    · obtain ⟨y,yl,yz⟩ := hitIff.mp hit
      obtain ⟨h,_,gy,sol⟩ := pick y yl
      have here : graphValue E h X z := by
        by_cases e : y = z
        · exact e ▸ (sol.2 X Xc).1
        · exact (new Xc yl zt yz e gy).mp hz
      apply transportMoves A zt ((sol.2 X Xc).2.1 z zt yz here)
      intro v vt zv
      exact (new Xc yl vt (subTrans yz (edge zv).1)
        (fun e => strictEdge A.model zv (e ▸ yz)) gy).symm
    · have nz : ¬ Before E L z := fun ⟨y,yl,yz,_⟩ => hit (hitIff.mpr ⟨y,yl,yz⟩)
      apply transportMoves A zt ((early.2 X Xc).2.1 z zt xz ((old Xc zt nz).mp hz) hit)
      intro v vt zv
      apply Iff.symm
      apply old Xc vt
      rintro ⟨y,yl,yv,ne⟩
      exact hit (hitIff.mpr ⟨y,yl,(A.before zt vt (front.1 y yl).1 zv yv).resolve_right ne⟩)
  · intro y br xy trace
    by_cases hit : Hits E L y
    · obtain ⟨z,zl,zy⟩ := hitIff.mp hit
      obtain ⟨h,_,gz,sol⟩ := pick z zl
      apply (sol.2 X Xc).2.2 y br zy
      intro v vt zv vy
      by_cases e : z = v
      · exact e ▸ (sol.2 X Xc).1
      · exact (new Xc zl vt zv e gz).mp (trace v vt (subTrans (front.1 z zl).2 zv) vy)
    · refine (early.2 X Xc).2.2 y br xy ?_ hit
      intro v vt xv vy
      exact (old Xc vt (fun ⟨z,zl,zv,_⟩ =>
        hit (hitIff.mpr ⟨z,zl,subTrans zv vy⟩))).mp (trace v vt xv vy)


theorem paste (A : Arena E w a t) (xt : E x t) (pool : Pool E c t d)
    (front : Frontier E t x L) (early : Until E P w a t b s f c x L R)
    (later : ∀ y, E y L → Solvable E P w a t b s f c y) :
    Solvable E P w a t b s f c x := by
  obtain ⟨F,rel,sol,_⟩ := pasteWith A xt pool front early later
  exact ⟨F,rel,sol⟩

theorem cut (A : Arena E w a t) (ut : setIncl E u t) (xu : ∀ z, E z u → setIncl E x z) :
    ∃ L, Frontier E t x L ∧ setIncl E L u ∧ ∀ y, Hits E u y → Hits E L y := by
  obtain ⟨L,hL⟩ := subsetWeak A.model
    (Core.ball (u1 (0 : Fin 1)) ((Core.subset v0 v1).imp (Core.eq v0 v1))) ![u] u
    (fun z => ∀ v, E v u → setIncl E v z → v = z)
    (by intro z; simp only [satBall,satImp,satSub,satEq,Option.elim]; rfl)
  have lu : setIncl E L u := fun z hz => ((hL z).mp hz).1
  refine ⟨L,⟨fun z hz => ⟨ut z (lu z hz),xu z (lu z hz)⟩,
    fun v hv z hz => ((hL z).mp hz).2 v (lu v hv)⟩,lu,?_⟩
  intro y hy
  obtain ⟨z,zu,zy⟩ := hitIff.mp hy
  obtain ⟨j,jw,fz,_⟩ := A.tree z (ut z zu)
  obtain ⟨d,hd⟩ := subsetWeak A.model
    (Core.bex (u1 (0 : Fin 2)) (Core.subset v0 (u2 1) ⊓ Core.domain v0 v1)) ![u,z] w
    (fun i => ∃ v, E v u ∧ setIncl E v z ∧ Dom E v i)
    (by intro i; simp only [satBex,satAnd,satSub,satDom,Option.elim]; rfl)
  obtain ⟨i,id',mn⟩ := minimalWeak A.model d
    ⟨j,(hd j).mpr ⟨jw,z,zu,subRefl _,seqDom fz⟩⟩
  obtain ⟨iw,v,vu,vz,dv⟩ := (hd i).mp id'
  refine hitIff.mpr ⟨v,(hL v).mpr ⟨vu,?_⟩,subTrans vz zy⟩
  intro b bu bv
  obtain ⟨k,kw,fb,_⟩ := A.tree b (ut b bu)
  obtain ⟨l,_,fv,_⟩ := A.tree v (ut v vu)
  have el := Token.domEq A.model (seqDom fv) dv
  subst l
  apply subEq A.model bv
  apply commonSub A.model fv fb fv (subRefl _) bv
  have ok := (natFacts A.model A.nat k kw).1
  rcases ordCompare A.model ok (natFacts A.model A.nat i iw).1 with e|lt|gt
  · exact e ▸ subRefl _
  · exact (mn k ((hd k).mpr ⟨kw,b,bu,subTrans bv vz,seqDom fb⟩) lt).elim
  · exact ok.1 i gt

/-- Play a fixed attack until an endpoint permitting a solution is reached. -/
theorem attack (A : Arena E w a t) (xt : E x t) (pool : Pool E c t d)
    (rt : setIncl E r t) (retains : ∀ z, E z r → setIncl E x z → ¬ Turn E P w z →
      ∀ v, E v t → Child E z v → E v r)
    (win : WinsFrom E P w a r x (Hits E u))
    (ut : setIncl E u t) (xu : ∀ z, E z u → setIncl E x z)
    (endpoints : ∀ z, E z u → Solvable E P w a t b s f c z) :
    Solvable E P w a t b s f c x := by
  obtain ⟨W,xW,Wr,pr,play,comp,goal⟩ := win
  obtain ⟨L,front,lu,reached⟩ := cut A ut xu
  obtain ⟨R,_,mem⟩ := table A.model (Core.mem v0 (u2 (0 : Fin 1))) ![W] c t
    (fun _ z => E z W) (fun _ _ => Iff.rfl)
  refine paste (R := R) A xt pool front ?_ (fun z zl => endpoints z (lu z zl))
  refine ⟨?_,fun X Xc => ⟨(mem X Xc x xt).mpr xW,?_,?_⟩⟩
  · intro j _ X Xc Y Yc _ z zt _
    exact (mem X Xc z zt).trans (mem Y Yc z zt).symm
  · intro z zt xz hz _
    have zW := (mem X Xc z zt).mp hz
    obtain ⟨v,vW,zv⟩ := ((satPruned ..).mp pr).2.2 z zW
    have vt := rt v (Wr v vW)
    exact ⟨⟨v,vt,zv,(mem X Xc v vt).mpr vW⟩,
      fun turn y yt zy => (mem X Xc y yt).mpr ((play z zW xz).2 turn y
        (retains z (Wr z zW) xz turn y yt zy) zy),
      fun turn v vt zv hv y yt zy hy => (play z zW xz).1 turn
        v ((mem X Xc v vt).mp hv) zv y ((mem X Xc y yt).mp hy) zy⟩
  · intro y br xy trace avoid
    apply False.elim
    apply avoid
    apply reached
    apply goal
    obtain ⟨fy,rs⟩ := (satPlay w a t y id).mp br
    refine (satPlay w a W y id).mpr ⟨fy,?_⟩
    intro i iw
    obtain ⟨v,vt,rv⟩ := rs i iw
    have vy : setIncl E v y := fun j hj => ((rv j).mp hj).1
    refine ⟨v,?_,rv⟩
    rcases A.compare vt xt fy vy xy with vx|xv
    · exact Token.closed A ((satPruned ..).mp pr).1 xW vt vx
    · exact (mem X Xc v vt).mp (trace v vt xv vy)


theorem parent (A : Arena E w a t) (xt : E x t) (yt : E y t) (zt : E z t)
    (xz : Child E x z) (yz : Child E y z) : x = y := by
  have ex := (A.before xt zt yt xz (edge yz).1).resolve_right
    (fun e => strictEdge A.model yz (e ▸ subRefl _))
  have ey := (A.before yt zt xt yz (edge xz).1).resolve_right
    (fun e => strictEdge A.model xz (e ▸ subRefl _))
  exact subEq A.model ey ex

variable {m n k q : M}
variable (D : Setup E w a t b m n k)
include D

/-- Simulate a fixed announcement. Any opponent child outside the
announced tree is a stopping point, requiring a fresh solution. -/
theorem simulate (I : Image E w a t u b m n k s) (F : Projection E w a t u b m n k f)
    (pool : Pool E c t d) (strats : ∀ X, E X c → Strat E P w b s X)
    (plan : Plan E w a t u n k p q) (xq : E x q) (dx : Dom E x i) (ni : E n i)
    (start : ∀ X, E X c → Match E b m n p q X x)
    (restart : ∀ y, E y q → setIncl E x y → ¬ Turn E P w y →
      ∀ z, E z t → Child E y z → ¬ E z q → Solvable E P w a t b s f c z) :
    Solvable E P w a t b s f c x := by
  have A := D.tree
  have qt := (planData D plan).2.1
  have xt := qt x xq
  obtain ⟨U,hU⟩ := subsetWeak A.model
    ((Core.mem v0 (u1 (0 : Fin 3))).not ⊓ Core.bex (u1 0)
      (Core.subset (u2 1) v0 ⊓ (WeakTheory.turn P (u2 2) v0).not ⊓ WeakTheory.step v0 v1))
    ![q,x,w] t (fun z => ¬ E z q ∧ ∃ y, E y q ∧ setIncl E x y ∧ ¬ Turn E P w y ∧ Child E y z)
    (by intro z; simp only [satAnd,satNeg,satMem,satBex,satSub,satTurn,satChild,Option.elim,and_assoc]; rfl)
  have Ut : setIncl E U t := fun z hz => ((hU z).mp hz).1
  have xU (z) (hz : E z U) : setIncl E x z := by
    obtain ⟨_,_,y,_,xy,_,yz⟩ := (hU z).mp hz
    exact subTrans xy (edge yz).1
  obtain ⟨L,front,lu,hits⟩ := cut A Ut xU
  obtain ⟨R,_,mem⟩ := table A.model
    (matchForm (u2 (0 : Fin 6)) (u2 1) (u2 2) (u2 3) (u2 4) v1 v0 ⊔ Core.mem v0 (u2 5))
    ![b,m,n,p,q,U] c t (fun X z => Match E b m n p q X z ∨ E z U)
    (by intro X z; rw [satOr,satMatch,satMem]; rfl)
  refine paste (R := R) A xt pool front ⟨?_,fun X Xc =>
    ⟨(mem X Xc x xt).mpr (.inl (start X Xc)),?_,?_⟩⟩ ?_
  · intro j _ X Xc Y Yc ag z zt dep
    rw [mem X Xc z zt,mem Y Yc z zt,matchLocal (p := p) (q := q) (b := b) (m := m) (n := n) ag dep]
  · intro z zt xz hz avoid
    have st := strats X Xc
    have mz := ((mem X Xc z zt).mp hz).resolve_right fun zU =>
      avoid (hits z (hitIff.mpr ⟨z,zU,subRefl _⟩))
    obtain ⟨j,_,fz,_⟩ := A.tree z zt
    obtain ⟨v,mv,zv⟩ := continueMatch D I st plan mz (seqDom fz)
      (domSub dx (seqDom fz) xz n ni)
    have vt := qt v mv.1
    refine ⟨⟨v,vt,zv,(mem X Xc v vt).mpr (.inl mv)⟩,?_,?_⟩
    · intro turn y yt zy
      apply (mem X Xc y yt).mpr
      by_cases yq : E y q
      · exact .inl (matchOpponent D I st plan mz turn yq zy)
      · exact .inr ((hU y).mpr ⟨yt,yq,z,mz.1,xz,turn,zy⟩)
    · intro turn
      have inside (l) (lt : E l t) (zl : Child E z l) (hl : graphValue E R X l) :
          Match E b m n p q X l := by
        apply ((mem X Xc l lt).mp hl).resolve_right
        intro lU
        obtain ⟨_,_,e,eq,_,nt,el⟩ := (hU l).mp lU
        exact nt (parent A zt (qt e eq) lt zl el ▸ turn)
      exact fun r rt zr hr y yt zy hy =>
        matchUnique D st plan mz turn (inside r rt zr hr) zr (inside y yt zy hy) zy
  · intro y br xy trace avoid
    apply liftMatch D I F plan br
    intro z zt zy
    rcases A.compare zt xt ((satPlay w a t y id).mp br).1 zy xy with zx|xz
    · exact descend D I (strats X Xc) plan (start X Xc) zt zx
    · exact ((mem X Xc z zt).mp (trace z zt xz zy)).resolve_right fun zU =>
        avoid (hits y (hitIff.mpr ⟨z,zU,zy⟩))
  · intro z zl
    obtain ⟨zt,zq,y,yq,xy,turn,yz⟩ := (hU z).mp (lu z zl)
    exact restart y yq xy turn z zt yz zq

theorem exitSolution (I : Image E w a t u b m n k s) (F : Projection E w a t u b m n k f)
    (pool : Pool E c t d) (strats : ∀ X, E X c → Strat E P w b s X)
    (plan : Plan E w a t u n k p q) (dx : Dom E x k)
    (start : ∀ X, E X c → Match E b m n p q X x)
    (vt : E v t) (xv : setIncl E x v) (rep : Announcement.Replay E t v q) :
    Solvable E P w a t b s f c v := by
  obtain ⟨j,_,fv,_⟩ := D.tree.tree v vt
  have nj := domSub dx (seqDom fv) xv n ((D.second n).mpr (.inr rfl))
  refine simulate D I F pool strats plan ((rep v).mpr ⟨vt,.inl (subRefl _)⟩) (seqDom fv) nj
    (fun X Xc => forced D I (strats X Xc) plan rep (start X Xc) dx xv vt) ?_
  intro y _ vy _ z zt yz zq
  exact (zq ((rep z).mpr ⟨zt,.inr (subTrans vy (edge yz).1)⟩)).elim


open Announcement

omit D in
theorem attackAfter (A : Arena E w a t) (pool : Pool E c t d)
    (rt : setIncl E r t) (xr : E x r)
    (retains : ∀ z, E z r → setIncl E x z → ¬ Turn E P w z →
      ∀ v, E v t → Child E z v → E v r)
    (win : WinsFrom E P w a r x (Hits E u)) (ut : setIncl E u t)
    (past : Hits E u x → E x L)
    (future : ∀ v, E v r → setIncl E x v → E v u → E v L)
    (targets : ∀ v, E v r → setIncl E x v → E v L → Solvable E P w a t b s f c v) :
    Solvable E P w a t b s f c x := by
  obtain ⟨U,hU⟩ := subsetWeak A.model
    (Core.subset (u1 (0 : Fin 2)) v0 ⊓ Core.mem v0 (u1 1)) ![x,L] r
    (fun z => setIncl E x z ∧ E z L) (by intro z; rw [satAnd,satSub,satMem]; rfl)
  refine attack A (rt x xr) pool rt retains (u := U) ?_
    (fun z hz => rt z ((hU z).mp hz).1) (fun z hz => ((hU z).mp hz).2.1) ?_
  · obtain ⟨W,xW,Wr,pr,play,comp,goal⟩ := win
    refine ⟨W,xW,Wr,pr,play,comp,?_⟩
    intro y br
    have xy := A.passes (subTrans Wr rt) xW comp br
    obtain ⟨z,zu,zy⟩ := hitIff.mp (goal y br)
    obtain ⟨fy,rs⟩ := (satPlay w a W y id).mp br
    rcases A.compare (ut z zu) (rt x xr) fy zy xy with zx|xz
    · exact hitIff.mpr ⟨x,(hU x).mpr ⟨xr,subRefl _,past (hitIff.mpr ⟨z,zu,zx⟩)⟩,xy⟩
    obtain ⟨i,iw,fz,_⟩ := A.tree z (ut z zu)
    obtain ⟨v,vW,rv⟩ := rs i iw
    have eq := extWeak A.model fun j => (rv j).trans (Token.restrict A.model fy fz zy j).symm
    have zr := Wr z (eq ▸ vW)
    exact hitIff.mpr ⟨z,(hU z).mpr ⟨zr,xz,future z zr xz zu⟩,zy⟩
  · intro v hv
    obtain ⟨vr,xv,vl⟩ := (hU v).mp hv
    exact targets v vr xv vl

omit D in
theorem secondTurn (A : Arena E w a t) {e : M} (ev : Sat E (WeakTheory.evenLevels w e) id)
    (me : E m e) (mn : Succ E m n) (nw : E n w) (dx : Dom E x n) : Turn E .II w x := by
  let Even := fun s => setIncl E s w ∧ (∃ z, E z s ∧ WeakRanks.Empty E z) ∧
    ∀ i, E i w → ∀ j, E j w → Succ E i j → (E j s ↔ ¬ E i s)
  have even (s : M) : Sat E (WeakTheory.evenLevels w s) id ↔ Even s := by
    simp only [WeakTheory.evenLevels,satAnd,satSub,satBex,Core.empty,satAll,satNeg,
      satMem,satBall,satImp,Core.successor,satIff,satOr,satEq,Option.elim,id,Even,
      WeakRanks.Empty,Succ,and_assoc]
  have he := (even e).mp ev
  have first : Turn E .I w x → ∃ s, Even s ∧ E n s := by
    intro h
    simp only [Turn,WeakTheory.turn,satEx,satAnd,satBex,satDom,WeakTheory.evenLevels,
      satSub,Core.empty,satAll,satNeg,satMem,satBall,satImp,Core.successor,satIff,
      satOr,satEq,Option.elim,id] at h
    obtain ⟨s,hs,j,js,dj⟩ := h
    have eq := Token.domEq A.model dj dx
    exact ⟨s,⟨hs.1.1,hs.1.2,hs.2⟩,eq ▸ js⟩
  change ¬ Turn E .I w x
  intro tx
  obtain ⟨s,hs,ns⟩ := first tx
  have same := inductionWeak A.model A.nat
    ((Core.mem v0 (u1 (0 : Fin 2))).iff (Core.mem v0 (u1 1))) ![e,s]
    (fun j => E j e ↔ E j s) (by intro j; rw [satIff,satMem,satMem]; rfl)
  have base (z) (hz : WeakRanks.Empty E z) : E z e ↔ E z s := by
    have mem (v) (hv : Even v) : E z v := by
      obtain ⟨y,yv,hy⟩ := hv.2.1
      have eq : y = z := extWeak A.model fun i => iff_of_false (hy i) (hz i)
      exact eq ▸ yv
    exact iff_of_true (mem e he) (mem s hs)
  have step (i j) (iw : E i w) (ij : Succ E i j) (h : E i e ↔ E i s) : E j e ↔ E j s := by
    obtain ⟨l,lw,il⟩ := A.nat.1.2 i iw
    have eq : l = j := extWeak A.model fun r => (il r).trans (ij r).symm
    have jw : E j w := eq ▸ lw
    rw [he.2.2 i iw j jw ij,hs.2.2 i iw j jw ij,h]
  exact ((he.2.2 m (he.1 m me) n nw mn).mp ((same base step n nw).mpr ns)) me


omit D in
theorem seqAt (A : Arena E w a t) (xt : E x t) (dx : Dom E x i) : Seq E a i x := by
  obtain ⟨j,_,fx,_⟩ := A.tree x xt
  exact Token.domEq A.model (seqDom fx) dx ▸ fx

omit D in
theorem lengthEq (A : Arena E w a t) (xt : E x t) (yt : E y t) (zt : E z t)
    (dx : Dom E x i) (dy : Dom E y i) (xz : setIncl E x z) (yz : setIncl E y z) : x = y := by
  obtain ⟨_,_,fz,_⟩ := A.tree z zt
  have fx := seqAt A xt dx
  have fy := seqAt A yt dy
  exact subEq A.model (commonSub A.model fx fy fz xz yz (subRefl _))
    (commonSub A.model fy fx fz yz xz (subRefl _))

theorem aligned (plan : Plan E w a t u n k p q) (zq : E z q) (dz : Dom E z i)
    (ik : setIncl E i k) :
    ∃ x y, Dom E x n ∧ Dom E y k ∧ setIncl E x y ∧ Keeps E .II w a t x p ∧
      E y p ∧ (Exit E t u y p q ∨ Stay E w a u y p q) ∧ setIncl E z y := by
  have qt := (planData D plan).2.1
  obtain ⟨x,y,dx,dy,xy,ofr,yp,reply⟩ := plan
  refine ⟨x,y,dx,dy,xy,ofr,yp,reply,?_⟩
  have A := D.tree
  have pt := ofr.2.1
  have fy := seqAt A (pt y yp) dy
  have fz := seqAt A (qt z zq) dz
  rcases reply with ⟨v,vp,yv,_,rep⟩|⟨keep,_⟩
  · obtain ⟨_,_,fv,_⟩ := A.tree v (pt v vp)
    rcases ((rep z).mp zq).2 with zv|vz
    · exact commonSub A.model fz fy fv zv yv ik
    · exact commonSub A.model fz fy fz (subRefl _) (subTrans yv vz) ik
  · rcases keep.2.2.2.1 z zq with zy|yz
    · exact zy
    · exact commonSub A.model fz fy fz (subRefl _) yz ik

theorem offerAt (I : Image E w a t u b m n k s) (vs : E v s) (dv : Dom E v n) :
    ∃ x p q, E x t ∧ Dom E x n ∧ Keeps E .II w a t x p ∧ Patch E b m n p q x v := by
  obtain ⟨x,xt,h⟩ := (I v).mp vs
  rcases h with ⟨⟨i,di,im⟩,rfl⟩|⟨p,q,plan,xq,cx⟩
  · have e : i = n := Token.domEq D.tree.model ((satDom _ _ id).mp di) dv
    subst i
    have mm := im m ((D.first m).mpr (.inr rfl))
    exact (noCycle D.tree.model _ _ mm mm).elim
  · have dx := (patchDom cx n).mpr dv
    obtain ⟨a',y,da,_,ay,ofr,yp,_,xy⟩ := aligned D plan xq dx (fun j hj => (D.second j).mpr (.inl hj))
    have eq := lengthEq D.tree (ofr.2.1 _ ofr.1) xt (ofr.2.1 _ yp) da dx ay xy
    subst a'
    exact ⟨x,p,q,xt,dx,ofr,cx⟩

theorem response (I : Image E w a t u b m n k s) (st : Strat E .II w b s X)
    (xt : E x t) (dx : Dom E x n) (vX : E v X) (cx : Patch E b m n p q x v) :
    ∃ y r, Dom E y k ∧ setIncl E x y ∧ E y p ∧
      (Exit E t u y p r ∨ Stay E w a u y p r) ∧ Match E b m n p r X y := by
  obtain ⟨pr,Xs,_⟩ := stratIff.mp st
  obtain ⟨l,lX,vl⟩ := ((satPruned ..).mp pr).2.2 v vX
  have dl := childDom D.tree.model ((patchDom cx n).mp dx) vl D.second
  obtain ⟨y,yt,h⟩ := (I l).mp (Xs l lX)
  rcases h with ⟨⟨i,di,im⟩,rfl⟩|⟨p',r,plan,yr,cy⟩
  · have e : i = k := Token.domEq D.tree.model ((satDom _ _ id).mp di) dl
    subst i
    have mm := im m ((D.second m).mpr (.inl ((D.first m).mpr (.inr rfl))))
    exact (noCycle D.tree.model _ _ mm mm).elim
  · have dy := (patchDom cy k).mpr dl
    obtain ⟨xy,hp,_⟩ := patchReflect D.tree.model (diff D) (seqAt D.tree xt dx)
      (seqAt D.tree yt dy) cx cy (edge vl).1
    have eq := hp ((D.first m).mpr (.inr rfl))
    subst p'
    obtain ⟨_,z,_,dz,_,ofr,zp,reply,yz⟩ := aligned D plan yr dy (subRefl _)
    have e := lengthEq D.tree yt (ofr.2.1 z zp) (ofr.2.1 z zp) dy dz yz (subRefl _)
    subst z
    exact ⟨y,r,dy,xy,zp,reply,yr,l,lX,cy⟩

theorem playerI (I : Image E w a t u b m n k s) (F : Projection E w a t u b m n k f)
    (pool : Pool E c t d) (B : Block E d r) (td : setIncl E t d) (ut : setIncl E u t)
    (strats : ∀ X, E X c → Strat E .I w b s X)
    (odd : ∀ v, Dom E v n → Turn E .II w v)
    (dx : Dom E x n) (ofr : Keeps E .II w a t x p)
    (chosen : ∀ X, E X c → ∃ v q, E v X ∧ Patch E b m n p q x v)
    (yt : E y t) (xy : Child E x y) :
    Solvable E .I w a t b s f c y := by
  have A := D.tree
  have xt := ofr.2.1 x ofr.1
  have fx := seqAt A xt dx
  have yp := ofr.2.2.2.2 x ofr.1 (subRefl _) (odd x dx) y yt xy
  have dy := childDom A.model dx xy D.second
  have start (q) (plan : Plan E w a t u n k p q) (yq : E y q) (X) (Xc : E X c) :
      Match E b m n p q X y := by
    obtain ⟨v,q',vX,cv⟩ := chosen X Xc
    obtain ⟨l,ls,cl⟩ := legalPatch D I plan yq
    have vl : Child E v l := by
      refine (satStep v l id).mpr ⟨patchMono A.model (diff D) fx cv cl (edge xy).1
        (fun _ => rfl) (fun nn => (noCycle A.model _ _ nn nn).elim),
        n,(patchDom cv n).mp dx,k,(patchDom cl k).mp dy,D.second⟩
    exact ⟨yq,l,(stratIff.mp (strats X Xc)).2.2.1 v vX
      (odd v ((patchDom cv n).mp dx)) l ls vl,cl⟩
  have force (z) (zp : E z p) (yz : setIncl E y z) (win : WinsFrom E .I w a p z (Hits E u)) :
      Solvable E .I w a t b s f c z := by
    obtain ⟨L,hL⟩ := subsetWeak A.model (WeakTheory.hit (u1 (0 : Fin 1)) v0)
      ![u] p (Hits E u) (fun _ => satHits ..)
    have xz := subTrans (edge xy).1 yz
    refine attackAfter A pool ofr.2.1 zp
      (fun v vp zv turn => ofr.2.2.2.2 v vp (subTrans xz zv) turn) win ut
      (L := L) (fun h => (hL z).mpr ⟨zp,h⟩)
      (fun v vp _ vu => (hL v).mpr ⟨vp,hitIff.mpr ⟨v,vu,subRefl _⟩⟩) ?_
    intro v vp zv vl
    have vt := ofr.2.1 v vp
    have yv := subTrans yz zv
    obtain ⟨q,rep,_⟩ := replay A vt
    have plan : Plan E w a t u n k p q :=
      ⟨x,y,dx,dy,(edge xy).1,ofr,yp,.inl ⟨v,vp,yv,((hL v).mp vl).2,rep⟩⟩
    exact exitSolution D I F pool strats plan dy (start q plan ((rep y).mpr ⟨yt,.inl yv⟩))
      vt yv rep
  rcases refugeReply A.model B td ((satOmega w id).mpr A.nat) ofr yp ut A with
    win|⟨q,_,keep,safe,depart⟩
  · exact force y yp (subRefl _) win
  have plan : Plan E w a t u n k p q := ⟨x,y,dx,dy,(edge xy).1,ofr,yp,.inr ⟨keep,safe⟩⟩
  refine simulate D I F pool strats plan keep.1 dy ((D.second n).mpr (.inr rfl))
    (start q plan keep.1) ?_
  intro z zq yz turn v vt zv vq
  have vp := ofr.2.2.2.2 z (keep.2.1 z zq) (subTrans (edge xy).1 yz) turn v vt zv
  exact force v vp (subTrans yz (edge zv).1) (depart z zq yz v vp zv vq)


omit D in
theorem chooseChild (A : Arena E w a t) (pool : Pool E c t d)
    (xt : E x t) (turn : Turn E P w x) (yt : E y t) (xy : Child E x y)
    (sol : Solvable E P w a t b s f c y) : Solvable E P w a t b s f c x := by
  obtain ⟨L,hL⟩ := subsetWeak A.model (Core.eq v0 (u1 (0 : Fin 1))) ![y] t
    (fun z => z = y) (fun _ => Iff.rfl)
  have ly {z} (zl : E z L) := ((hL z).mp zl).2
  have yl := (hL y).mpr ⟨yt,rfl⟩
  obtain ⟨R,_,mem⟩ := table A.model
    (Core.eq v0 (u2 (0 : Fin 2)) ⊔ Core.eq v0 (u2 1)) ![x,y] c t
    (fun _ z => z = x ∨ z = y) (by intro X z; rw [satOr,satEq,satEq]; rfl)
  have front : Frontier E t x L :=
    ⟨fun z zl => ⟨((hL z).mp zl).1,(ly zl).symm ▸ (edge xy).1⟩,
      fun a ha b hb _ => (ly ha).trans (ly hb).symm⟩
  have only (X) (Xc : E X c) (z) (zt : E z t) (xz : Child E x z) (hz : graphValue E R X z) :
      z = y := ((mem X Xc z zt).mp hz).resolve_left fun e =>
        strictEdge A.model xz (e ▸ subRefl _)
  refine paste (R := R) A xt pool front ⟨?_,fun X Xc =>
    ⟨(mem X Xc x xt).mpr (.inl rfl),?_,?_⟩⟩ (fun z zl => (ly zl).symm ▸ sol)
  · intro _ _ X Xc Y Yc _ z zt _
    exact (mem X Xc z zt).trans (mem Y Yc z zt).symm
  · intro z zt _ hz avoid
    rcases (mem X Xc z zt).mp hz with e|e
    · subst z
      exact ⟨⟨y,yt,xy,(mem X Xc y yt).mpr (.inr rfl)⟩,fun h => (h turn).elim,
        fun _ a at' xa ha b bt xb hb =>
          (only X Xc a at' xa ha).trans (only X Xc b bt xb hb).symm⟩
    · exact (avoid (hitIff.mpr ⟨y,yl,e ▸ subRefl _⟩)).elim
  · intro v br xv trace avoid
    obtain ⟨z,zt,xz,zv⟩ := A.along (subRefl _) xt xv br
    have eq := only X Xc z zt xz (trace z zt (edge xz).1 zv)
    exact (avoid (hitIff.mpr ⟨y,yl,eq ▸ zv⟩)).elim

def Listed (E : M → M → Prop) (w a t u b m n k X x v : M) :=
  ∃ p q y, Keeps E .II w a t x p ∧ E y p ∧ setIncl E x y ∧ Dom E y k ∧
    E v p ∧ setIncl E y v ∧ Hits E u v ∧ Replay E t v q ∧ Match E b m n p q X y

def listedForm (w a t u b m n k X x v : α) :=
  Core.exist (Core.exist (Core.exist (
    keepsForm .II (u3 w) (u3 a) (u3 t) (u3 x) v2 ⊓ Core.mem v0 v2 ⊓
    Core.subset (u3 x) v0 ⊓ Core.domain v0 (u3 k) ⊓ Core.mem (u3 v) v2 ⊓
    Core.subset v0 (u3 v) ⊓ WeakTheory.hit (u3 u) (u3 v) ⊓
    Core.exactSet (Core.mem v0 (u4 t) ⊓ (Core.subset v0 (u4 v) ⊔ Core.subset (u4 v) v0)) v1 ⊓
    matchForm (u3 b) (u3 m) (u3 n) v2 v1 (u3 X) v0)))

omit D in
theorem satListed (w a t u b m n k X x v : α) (s : α → M) :
    Sat E (listedForm w a t u b m n k X x v) s ↔
      Listed E (s w) (s a) (s t) (s u) (s b) (s m) (s n) (s k) (s X) (s x) (s v) := by
  simp only [listedForm,satEx,satAnd,satKeeps,satMem,satSub,satDom,satHits,satExact,satOr,
    satMatch,Option.elim,Listed,Replay,and_assoc]

theorem playerII (I : Image E w a t u b m n k s) (F : Projection E w a t u b m n k f)
    (pool : Pool E c t d) (B : Block E d r) (td : setIncl E t d)
    (strats : ∀ Y, E Y c → Strat E .II w b s Y)
    (Xc : E X c) (same : ∀ Y, E Y c → Agree E k X Y)
    (turn : Turn E .II w x) (xt : E x t) (dx : Dom E x n)
    (chosen : ∀ p, Keeps E .II w a t x p → ∃ v q, E v X ∧ Patch E b m n p q x v) :
    Solvable E .II w a t b s f c x := by
  have A := D.tree
  obtain ⟨L,hL⟩ := subsetWeak A.model
    (listedForm (u1 (0 : Fin 10)) (u1 1) (u1 2) (u1 3) (u1 4) (u1 5) (u1 6) (u1 7)
      (u1 8) (u1 9) v0) ![w,a,t,u,b,m,n,k,X,x] t
    (Listed E w a t u b m n k X x) (fun _ => satListed ..)
  have lt : setIncl E L t := fun v vl => ((hL v).mp vl).1
  have finish (v) (vl : E v L) : Solvable E .II w a t b s f c v := by
    obtain ⟨vt,p,q,y,ofr,yp,xy,dy,vp,yv,hit,rep,my⟩ := (hL v).mp vl
    have plan : Plan E w a t u n k p q :=
      ⟨x,y,dx,dy,xy,ofr,yp,.inl ⟨v,vp,yv,hit,rep⟩⟩
    exact exitSolution D I F pool strats plan dy (fun Y Yc =>
      (matchLocal (same Y Yc) ⟨k,(satDom y k id).mpr dy,subRefl _⟩).mp my) vt yv rep
  have pr := (satPruned ..).mpr ⟨A.tree,A.root,A.next⟩
  rcases auxiliary A.model B td ((satOmega w id).mpr A.nat) pr lt xt .II with
    win|⟨p,_,safe⟩
  · apply attack A xt pool (subRefl t) (fun _ _ _ _ _ vt _ => vt) win lt _ finish
    intro v vl
    obtain ⟨_,_,_,_,_,_,xy,_,_,yv,_⟩ := (hL v).mp vl
    exact subTrans xy yv
  obtain ⟨v,q,vX,cx⟩ := chosen p safe.1
  obtain ⟨y,h,dy,xy,yp,reply,my⟩ := response D I (strats X Xc) xt dx vX cx
  have plan : Plan E w a t u n k p h := ⟨x,y,dx,dy,xy,safe.1,yp,reply⟩
  rcases reply with ⟨z,zp,yz,hit,rep⟩|⟨keep,_⟩
  · have zl := (hL z).mpr ⟨safe.1.2.1 z zp,p,h,y,safe.1,yp,xy,dy,zp,yz,hit,rep,my⟩
    exact (excluded safe yp xy z zp yz zl).elim
  refine chooseChild A pool xt turn (safe.1.2.1 y yp)
    ((satStep x y id).mpr ⟨xy,n,dx,k,dy,D.second⟩) ?_
  refine simulate D I F pool strats plan keep.1 dy ((D.second n).mpr (.inr rfl))
    (fun Y Yc => (matchLocal (same Y Yc) ⟨k,(satDom y k id).mpr dy,subRefl _⟩).mp my) ?_
  intro z zh yz notII l lT zl lh
  have first : Turn E .I w z := Classical.byContradiction notII
  have win := restart safe xy keep zh yz first lT zl lh
  refine attackAfter A pool (subRefl t) lT (fun _ _ _ _ _ vt _ => vt) win lt
    (L := L) ?_ (fun _ _ _ h => h) (fun v _ _ => finish v)
  intro hit
  obtain ⟨e,el,ev⟩ := hitIff.mp hit
  rcases A.before (safe.1.2.1 z (keep.2.1 z zh)) lT (lt e el) zl ev with ez|eq
  · exact (safe.2.1 z (keep.2.1 z zh) (subTrans xy yz) (hitIff.mpr ⟨e,el,ez⟩)).elim
  · exact eq ▸ el


omit D in
theorem allChildren (A : Arena E w a t) (pool : Pool E c t d)
    (xt : E x t) (turn : ¬ Turn E P w x)
    (sol : ∀ y, E y t → Child E x y → Solvable E P w a t b s f c y) :
    Solvable E P w a t b s f c x := by
  obtain ⟨L,hL⟩ := subsetWeak A.model (WeakTheory.step (u1 (0 : Fin 1)) v0)
    ![x] t (Child E x) (fun _ => satChild ..)
  have front : Frontier E t x L := by
    refine ⟨fun y yl => ⟨((hL y).mp yl).1,(edge ((hL y).mp yl).2).1⟩,?_⟩
    intro y yl z zl yz
    obtain ⟨yt,xy⟩ := (hL y).mp yl
    obtain ⟨zt,xz⟩ := (hL z).mp zl
    exact lineChild A xt yt zt zt xy xz yz (subRefl _)
  obtain ⟨R,_,mem⟩ := table A.model (Core.eq v0 (u2 (0 : Fin 2)) ⊔ Core.mem v0 (u2 1))
    ![x,L] c t (fun _ y => y = x ∨ E y L) (by intro X y; rw [satOr,satEq,satMem]; rfl)
  refine paste (R := R) A xt pool front ⟨?_,fun X Xc =>
    ⟨(mem X Xc x xt).mpr (.inl rfl),?_,?_⟩⟩
    (fun y yl => sol y ((hL y).mp yl).1 ((hL y).mp yl).2)
  · intro _ _ X Xc Y Yc _ z zt _
    exact (mem X Xc z zt).trans (mem Y Yc z zt).symm
  · intro z zt _ hz avoid
    rcases (mem X Xc z zt).mp hz with eq|zl
    · subst z
      have each (y) (yt : E y t) (xy : Child E x y) :=
        (mem X Xc y yt).mpr (.inr ((hL y).mpr ⟨yt,xy⟩))
      obtain ⟨y,yt,xy⟩ := A.next x xt
      exact ⟨⟨y,yt,xy,each y yt xy⟩,fun _ => each,fun h => (turn h).elim⟩
    · exact (avoid (hitIff.mpr ⟨z,zl,subRefl _⟩)).elim
  · intro v br xv _ avoid
    obtain ⟨z,zt,xz,zv⟩ := A.along (subRefl _) xt xv br
    exact (avoid (hitIff.mpr ⟨z,(hL z).mpr ⟨zt,xz⟩,zv⟩)).elim

omit D in
theorem predecessor (A : Arena E w a t) (xt : E x t) (dx : Dom E x n)
    (mn : Succ E m n) : ∃ z, E z t ∧ Dom E z m ∧ Child E z x := by
  obtain ⟨j,jw,fx,rs⟩ := A.tree x xt
  have eq := Token.domEq A.model (seqDom fx) dx
  subst j
  obtain ⟨z,zt,rz⟩ := rs m ((mn m).mpr (.inr rfl))
  have dz := Token.domRestr A.model fx (fun i hi => (mn i).mpr (.inl hi)) rz
  exact ⟨z,zt,dz,(satStep z x id).mpr ⟨fun i hi => ((rz i).mp hi).1,m,dz,n,dx,mn⟩⟩

omit D in
theorem primal (ev : Sat E (WeakTheory.evenLevels w l) id) (me : E m l)
    (dx : Dom E x m) : Turn E .I w x := by
  simp only [Turn,WeakTheory.turn,satEx,satAnd,satBex,satDom,WeakTheory.evenLevels,
    satSub,Core.empty,satAll,satNeg,satMem,satBall,satImp,Core.successor,satIff,
    satOr,satEq,Option.elim,id] at ev ⊢
  exact ⟨l,ev,m,me,dx⟩

def Seen (E : M → M → Prop) (f X x : M) :=
  ∃ v, E v X ∧ graphValue E f v x

theorem seenLocal (F : Projection E w a t u b m n k f)
    (ag : Agree E i X Y) (dep : Depth E x i) : Seen E f X x ↔ Seen E f Y x := by
  apply exists_congr
  intro v
  apply and_congr_left
  intro h
  obtain ⟨_,_,patch⟩ := patchOf D ((F v x).mp h)
  exact ag v ((patchDepth patch i).mp dep)

theorem seenEarly (I : Image E w a t u b m n k s) (F : Projection E w a t u b m n k f)
    (st : Strat E P w b s X) (dep : Depth E x m) : Seen E f X x ↔ E x X := by
  constructor
  · rintro ⟨v,vX,h⟩
    have node := (F v x).mp h
    obtain ⟨_,_,patch⟩ := patchOf D node
    exact (identity D node ((patchDepth patch m).mp dep)).symm ▸ vX
  · intro xX
    have xt := (early D I x dep).mp ((stratIff.mp st).2.1 x xX)
    exact ⟨x,xX,(F x x).mpr ⟨xt,.inl ⟨dep,rfl⟩⟩⟩

theorem anchor (I : Image E w a t u b m n k s) (F : Projection E w a t u b m n k f)
    (pool : Pool E c t d) (B : Block E d r) (td : setIncl E t d) (ut : setIncl E u t)
    (ev : Sat E (WeakTheory.evenLevels w l) id) (me : E m l)
    (strats : ∀ Y, E Y c → Strat E P w b s Y)
    (Xc : E X c) (same : ∀ Y, E Y c → Agree E k X Y)
    (dx : Dom E x n) (seen : Seen E f X x) : Solvable E P w a t b s f c x := by
  obtain ⟨v,vX,pv⟩ := seen
  have node := (F v x).mp pv
  have xt := node.1
  obtain ⟨_,_,cv⟩ := patchOf D node
  have dv := (patchDom cv n).mp dx
  have odd : ∀ z, Dom E z n → Turn E .II w z :=
    fun _ hz => secondTurn D.tree ev me D.first D.nw hz
  cases P with
  | I =>
    obtain ⟨y,p,q,yt,dy,ofr,cy⟩ := offerAt D I ((stratIff.mp (strats X Xc)).2.1 v vX) dv
    have eq := subEq D.tree.model
      (patchReflect D.tree.model (diff D) (seqAt D.tree yt dy) (seqAt D.tree xt dx)
        cy cv (subRefl _)).1
      (patchReflect D.tree.model (diff D) (seqAt D.tree xt dx) (seqAt D.tree yt dy)
        cv cy (subRefl _)).1
    subst y
    exact allChildren D.tree pool xt (odd x dx)
      (fun _ => playerI D I F pool B td ut strats odd dx ofr (fun Y Yc =>
        ⟨v,q,(same Y Yc v ⟨n,(satDom v n id).mpr dv,fun j hj =>
          (D.second j).mpr (.inl hj)⟩).mp vX,cy⟩))
  | II =>
    apply playerII D I F pool B td strats Xc same (odd x dx) xt dx
    intro p ofr
    obtain ⟨q,plan,xq⟩ := offerComplete D dx ofr u
    obtain ⟨y,ys,cy⟩ := legalPatch D I plan xq
    obtain ⟨z,zt,dz,zx⟩ := predecessor D.tree xt dx D.first
    have cz := shallow D (seqAt D.tree zt dz) (subRefl _) p q
    have zv := patchMono D.tree.model (diff D) (seqAt D.tree zt dz) cz cv (edge zx).1
      (fun mm => (noCycle D.tree.model _ _ mm mm).elim)
      (fun nm => (noCycle D.tree.model _ _ nm ((D.first m).mpr (.inr rfl))).elim)
    have zs := (early D I z ⟨m,(satDom z m id).mpr dz,subRefl _⟩).mpr zt
    have zX := Token.closed (arena D I) ((satPruned ..).mp (stratIff.mp (strats X Xc)).1).1
      vX zs zv
    have nt : ¬ Turn E .II w z := fun h => h (primal ev me dz)
    exact ⟨y,q,(stratIff.mp (strats X Xc)).2.2.1 z zX nt y ys (patchChild D zt cz cy zx),cy⟩


omit D in
theorem depthSub (A : Arena E w a t) (xt : E x t) (xy : setIncl E x y) (dy : Depth E y j) :
    Depth E x j := by
  obtain ⟨i,_,fx,_⟩ := A.tree x xt
  obtain ⟨l,dl,lj⟩ := dy
  exact ⟨i,(satDom _ _ id).mpr (seqDom fx),
    subTrans (domSub (seqDom fx) ((satDom _ _ id).mp dl) xy) lj⟩

omit D in
theorem depthLe (A : Arena E w a t) (xt : E x t) (dx : Dom E x i) (dep : Depth E x j) :
    setIncl E i j := by
  obtain ⟨l,dl,lj⟩ := dep
  have eq : l = i := Token.domEq A.model ((satDom _ _ id).mp dl) dx
  exact eq ▸ lj

omit D in
theorem splitDepth (A : Arena E w a t) (xt : E x t) (mw : E m w) (mn : Succ E m n)
    (dep : Depth E x n) : Depth E x m ∨ Dom E x n := by
  obtain ⟨i,iw,fx,_⟩ := A.tree x xt
  have inn := depthLe A xt (seqDom fx) dep
  have oi := (natFacts A.model A.nat i iw).1
  rcases ordCompare A.model oi (natFacts A.model A.nat m mw).1 with e|lt|gt
  · subst i
    exact .inl ⟨m,(satDom x m id).mpr (seqDom fx),subRefl _⟩
  · exact .inl ⟨i,(satDom x i id).mpr (seqDom fx),(natFacts A.model A.nat m mw).1.1 i lt⟩
  · have ni : setIncl E n i := fun j hj =>
      ((mn j).mp hj).elim (oi.1 m gt j) (fun e => e.symm ▸ gt)
    exact .inr (subEq A.model inn ni ▸ seqDom fx)

omit D in
theorem childDepth (mw : E m w) (dep : Depth E x m) (mn : Succ E m n) (xy : Child E x y)
    (A : Arena E w a t) (xt : E x t) : Depth E y n := by
  obtain ⟨_,i,dx,j,dy,ij⟩ := edge xy
  have im := depthLe A xt dx dep
  obtain ⟨l,lw,fx,_⟩ := A.tree x xt
  have e := Token.domEq A.model (seqDom fx) dx
  subst l
  refine ⟨j,(satDom y j id).mpr dy,?_⟩
  intro k kj
  rcases (ij k).mp kj with ki|eq
  · exact (mn k).mpr (.inl (im k ki))
  · subst k
    rcases ordCompare A.model (natFacts A.model A.nat i lw).1
      (natFacts A.model A.nat m mw).1 with e|lt|gt
    · exact (mn i).mpr (.inr e)
    · exact (mn i).mpr (.inl lt)
    · exact (noCycle A.model _ _ (im m gt) (im m gt)).elim

theorem earlyChild (xt : E x t) (dep : Depth E x m) (xy : Child E x y)
    (node : Node E w a t u b m n k y v) : Child E x v := by
  obtain ⟨p,q,cy⟩ := patchOf D node
  obtain ⟨i,_,fx,_⟩ := D.tree.tree x xt
  have cx := shallow D fx (depthLe D.tree xt (seqDom fx) dep) p q
  exact patchChild D xt cx cy xy

theorem seenMoves (I : Image E w a t u b m n k s) (F : Projection E w a t u b m n k f)
    (st : Strat E P w b s X) (xt : E x t) (dep : Depth E x m) (sx : Seen E f X x)
    (mem : ∀ y, E y t → Child E x y → (graphValue E R X y ↔ Seen E f X y)) :
    Moves E P w t R X x := by
  have xX := (seenEarly D I F st dep).mp sx
  have nodeX : Node E w a t u b m n k x x := ⟨xt,.inl ⟨dep,rfl⟩⟩
  obtain ⟨pr,Xs,opp,own⟩ := stratIff.mp st
  refine ⟨?_,?_,?_⟩
  · obtain ⟨v,vX,xv⟩ := ((satPruned ..).mp pr).2.2 x xX
    obtain ⟨z,h⟩ := (I v).mp (Xs v vX)
    obtain ⟨_,_,cz⟩ := patchOf D h
    obtain ⟨sub,i,dx,j,dv,ij⟩ := edge xv
    have xz : Child E x z := (satStep x z id).mpr
      ⟨underlying D nodeX h sub,i,dx,j,(patchDom cz j).mpr dv,ij⟩
    exact ⟨z,h.1,xz,(mem z h.1 xz).mpr ⟨v,vX,(F v z).mpr h⟩⟩
  · intro turn y yt xy
    have dy := childDepth D.mw dep D.first xy D.tree xt
    have ex : ∃ v, Node E w a t u b m n k y v := by
      rcases splitDepth D.tree yt D.mw D.first dy with d|d
      · exact ⟨y,yt,.inl ⟨d,rfl⟩⟩
      obtain ⟨p,q,plan,yq⟩ := firstOffer D yt d u
      obtain ⟨v,_,cy⟩ := legalPatch D I plan yq
      exact ⟨v,yt,.inr ⟨p,q,plan,yq,cy⟩⟩
    obtain ⟨v,h⟩ := ex
    exact (mem y yt xy).mpr ⟨v,opp x xX turn v ((I v).mpr ⟨y,h⟩)
      (earlyChild D xt dep xy h),(F v y).mpr h⟩
  · intro turn y yt xy hy z zt xz hz
    obtain ⟨v,vX,pv⟩ := (mem y yt xy).mp hy
    obtain ⟨l,lX,pl⟩ := (mem z zt xz).mp hz
    have h := (F v y).mp pv
    have g := (F l z).mp pl
    have e := own x xX turn v vX l lX ⟨earlyChild D xt dep xy h,earlyChild D xt dep xz g⟩
    subst l
    exact subEq D.tree.model (underlying D h g (subRefl _)) (underlying D g h (subRefl _))

def Normal (E : M → M → Prop) (n f t c R : M) :=
  ∀ X, E X c → ∀ z, E z t → Depth E z n → (graphValue E R X z ↔ Seen E f X z)

theorem uniform (I : Image E w a t u b m n k s) (F : Projection E w a t u b m n k f)
    (pool : Pool E c t d) (B : Block E d r) (td : setIncl E t d) (ut : setIncl E u t)
    (ev : Sat E (WeakTheory.evenLevels w l) id) (me : E m l)
    (strats : ∀ Y, E Y c → Strat E P w b s Y)
    (Xc : E X c) (same : ∀ Y, E Y c → Agree E k X Y)
    (xt : E x t) (empty : WeakRanks.Empty E x) :
    ∃ R, Rel E c t R ∧ Solves E P w a t b s f c x R ∧ Normal E n f t c R := by
  have A := D.tree
  have st := strats X Xc
  have bot (z) : setIncl E x z := fun j hj => (empty j hj).elim
  have dep : Depth E x m := by
    obtain ⟨i,_,fx,_⟩ := A.tree x xt
    refine ⟨i,(satDom x i id).mpr (seqDom fx),?_⟩
    intro j ji
    obtain ⟨_,_,z,zx,_⟩ := (fx.2 j ji).exists
    exact (empty z zx).elim
  have dxn : Depth E x n := by
    obtain ⟨i,di,im⟩ := dep
    exact ⟨i,di,fun j hj => (D.first j).mpr (.inl (im j hj))⟩
  have xX : E x X := by
    obtain ⟨z,zX,ez⟩ := ((satPruned ..).mp (stratIff.mp st).1).2.1
    have eq : z = x := extWeak A.model fun j => iff_of_false (ez j) (empty j)
    exact eq ▸ zX
  obtain ⟨L,hL⟩ := subsetWeak A.model (Core.domain v0 (u1 (0 : Fin 3)) ⊓
    Core.bex (u1 1) (Core.eval (u2 2) v0 v1)) ![n,X,f] t
    (fun z => Dom E z n ∧ Seen E f X z)
    (by intro z; simp only [satAnd,satDom,satBex,satEval,Option.elim,Seen]; rfl)
  have front : Frontier E t x L := by
    refine ⟨fun y yl => ⟨((hL y).mp yl).1,bot _⟩,?_⟩
    intro y yl z zl yz
    obtain ⟨yt,dy,_⟩ := (hL y).mp yl
    obtain ⟨zt,dz,_⟩ := (hL z).mp zl
    exact lengthEq A yt zt zt dy dz yz (subRefl _)
  obtain ⟨R,_,mem⟩ := table A.model
    (depthForm v0 (u2 (0 : Fin 3)) ⊓ Core.bex (u2 1) (Core.eval (u3 2) v0 v1))
    ![n,X,f] c t (fun _ z => Depth E z n ∧ Seen E f X z)
    (by intro Y z; simp only [satAnd,satDepth,satBex,satEval,Option.elim,Seen]; rfl)
  have pre : Until E P w a t b s f c x L R := by
    refine ⟨?_,fun Y Yc => ⟨(mem Y Yc x xt).mpr ⟨dxn,(seenEarly D I F st dep).mpr xX⟩,?_,?_⟩⟩
    · intro _ _ Y Yc Z Zc _ z zt _
      exact (mem Y Yc z zt).trans (mem Z Zc z zt).symm
    · intro z zt _ hz avoid
      obtain ⟨dn,sz⟩ := (mem Y Yc z zt).mp hz
      have dm := (splitDepth A zt D.mw D.first dn).resolve_right fun dz =>
        avoid (hitIff.mpr ⟨z,(hL z).mpr ⟨zt,dz,sz⟩,subRefl _⟩)
      have mv : Moves E P w t R X z := seenMoves D I F st zt dm sz (fun y yt zy =>
        (mem X Xc y yt).trans (and_iff_right (childDepth D.mw dm D.first zy A zt)))
      obtain ⟨⟨v,vt,zv,hv⟩,opp,own⟩ := mv
      have eq (v) (vt : E v t) := (mem Y Yc v vt).trans (mem X Xc v vt).symm
      exact ⟨⟨v,vt,zv,(eq v vt).mpr hv⟩,fun h v vt zv => (eq v vt).mpr (opp h v vt zv),
        fun h v vt zv hv e et ze he => own h v vt zv ((eq v vt).mp hv) e et ze ((eq e et).mp he)⟩
    · intro y br _ trace avoid
      obtain ⟨fy,rs⟩ := (satPlay w a t y id).mp br
      obtain ⟨z,zt,rz⟩ := rs n D.nw
      have dz := Token.domRestr A.model fy (natFacts A.model A.nat n D.nw).2 rz
      have zy : setIncl E z y := fun j hj => ((rz j).mp hj).1
      have sz := ((mem Y Yc z zt).mp (trace z zt (bot _) zy)).2
      exact (avoid (hitIff.mpr ⟨z,(hL z).mpr ⟨zt,dz,sz⟩,zy⟩)).elim
  obtain ⟨G,rel,sol,old⟩ := pasteWith A xt pool front pre (fun y yl =>
    anchor D I F pool B td ut ev me strats Xc same ((hL y).mp yl).2.1 ((hL y).mp yl).2.2)
  refine ⟨G,rel,sol,?_⟩
  intro Y Yc z zt dn
  have nz : ¬ Before E L z := by
    rintro ⟨v,vl,vz,ne⟩
    obtain ⟨vt,dv,_⟩ := (hL v).mp vl
    obtain ⟨i,_,fz,_⟩ := A.tree z zt
    exact ne (subEq A.model vz
      (commonSub A.model fz (seqAt A vt dv) fz (subRefl _) vz (depthLe A zt (seqDom fz) dn)))
  have dk : Depth E z k := by
    obtain ⟨i,di,inn⟩ := dn
    exact ⟨i,di,fun j hj => (D.second j).mpr (.inl (inn j hj))⟩
  rw [old Y Yc z zt nz,mem Y Yc z zt,and_iff_right dn]
  exact seenLocal D F (same Y Yc) dk


def ClassOf (E : M → M → Prop) (P : Player) (w b s k X c : M) :=
  ∀ Y, E Y c ↔ Strat E P w b s Y ∧ Agree E k X Y

def classForm (P : Player) (w b s k X c : α) :=
  Core.exactSet (WeakTheory.strategy P (u1 w) (u1 b) (u1 s) v0 ⊓
    agreeForm (u1 k) (u1 X) v0) c

omit D in
theorem satClassOf (P : Player) (w b s k X c : α) (v : α → M) :
    Sat E (classForm P w b s k X c) v ↔ ClassOf E P (v w) (v b) (v s) (v k) (v X) (v c) := by
  simp only [classForm,satExact,satAnd,satStrat,satAgree,Option.elim,ClassOf]

def normalForm (n f t c R : α) :=
  Core.ball c (Core.ball (u1 t) ((depthForm v0 (u2 n)).imp
    ((Core.eval (u2 R) v1 v0).iff (Core.bex v1 (Core.eval (u3 f) v0 v1)))))

omit D in
theorem satNormal (n f t c R : α) (v : α → M) :
    Sat E (normalForm n f t c R) v ↔ Normal E (v n) (v f) (v t) (v c) (v R) := by
  simp only [normalForm,satBall,satImp,satDepth,satIff,satEval,satBex,Option.elim,Normal,Seen]

omit D in
theorem sameClass (H : Weak E) {c' : M} (h : ClassOf E P w b s k X c)
    (h' : ClassOf E P w b s k Y c') (agree : Agree E k X Y) : c = c' := by
  apply extWeak H
  intro Z
  rw [h Z,h' Z]
  exact and_congr_right fun _ =>
    ⟨fun a z dep => (agree z dep).symm.trans (a z dep),
      fun a z dep => (agree z dep).trans (a z dep)⟩

def Library (E : M → M → Prop) (P : Player) (w a t b s f n k x g : M) :=
  (∀ X, Strat E P w b s X → ∃ c R, ClassOf E P w b s k X c ∧ graphValue E g c R) ∧
  (∀ c R, graphValue E g c R → Solves E P w a t b s f c x R ∧ Normal E n f t c R) ∧
  ∀ c R F, graphValue E g c R → graphValue E g c F → R = F

theorem library (I : Image E w a t u b m n k s) (F : Projection E w a t u b m n k f)
    (B : Block E d r) (td : setIncl E t d) (sd : setIncl E s d) (ut : setIncl E u t)
    (ev : Sat E (WeakTheory.evenLevels w l) id) (me : E m l)
    (xt : E x t) (empty : WeakRanks.Empty E x) (P : Player) :
    ∃ g, Library E P w a t b s f n k x g := by
  have H := D.tree.model
  obtain ⟨a1,L1,B1⟩ := advance H B
  obtain ⟨a2,L2,B2⟩ := advance H B1
  obtain ⟨a3,L3,B3⟩ := advance H B2
  obtain ⟨a4,L4,B4⟩ := advance H B3
  have st (Y) (h : Strat E P w b s Y) : E Y a1 :=
    L1.pow (subTrans (stratIff.mp h).2.1 sd)
  have cl (X) : ∃ c, E c a2 ∧ ClassOf E P w b s k X c := by
    obtain ⟨c,hc⟩ := subsetWeak H (WeakTheory.strategy P (u1 (0 : Fin 5)) (u1 1) (u1 2) v0 ⊓
      agreeForm (u1 3) (u1 4) v0) ![w,b,s,k,X] a1
      (fun Y => Strat E P w b s Y ∧ Agree E k X Y)
      (by intro Y; rw [satAnd,satStrat,satAgree]; rfl)
    exact ⟨c,L2.pow (fun Y h => ((hc Y).mp h).1),fun Y =>
      (hc Y).trans (and_iff_right_of_imp fun h => st Y h.1)⟩
  obtain ⟨C,hC⟩ := subsetWeak H (Core.exist
    (WeakTheory.strategy P (u2 (0 : Fin 4)) (u2 1) (u2 2) v0 ⊓
      classForm P (u2 0) (u2 1) (u2 2) (u2 3) v0 v1)) ![w,b,s,k] a2
    (fun c => ∃ X, Strat E P w b s X ∧ ClassOf E P w b s k X c)
    (by intro c; simp only [satEx,satAnd,satStrat,satClassOf,Option.elim]; rfl)
  have ta := subTrans td L1.up
  obtain ⟨g,hg,pick⟩ := selectRows H
    (solveForm P (u2 (0 : Fin 8)) (u2 1) (u2 2) (u2 3) (u2 4) (u2 5) v1 (u2 6) v0 ⊓
      normalForm (u2 7) (u2 5) (u2 2) v1 v0)
    ![w,a,t,b,s,f,x,n] C a4
    (fun c R => Solves E P w a t b s f c x R ∧ Normal E n f t c R)
    (by intro c R; rw [satAnd,satSolve,satNormal]; rfl) (by
      intro c hc
      obtain ⟨_,X,hX,cls⟩ := (hC c).mp hc
      have strats (Y) (Yc : E Y c) := ((cls Y).mp Yc).1
      have ca : setIncl E c a1 := fun Y Yc => st Y (strats Y Yc)
      have big : Pool E c t a4 := fun R rel => L4.pow (relBound L2 L3 rel ca ta)
      obtain ⟨R,rel,sol,norm⟩ := uniform D I F big B4
        (subTrans ta (subTrans L2.up (subTrans L3.up L4.up))) ut ev me strats
        ((cls X).mpr ⟨hX,fun _ _ => Iff.rfl⟩) (fun Y Yc => ((cls Y).mp Yc).2) xt empty
      exact ⟨R,big R rel,sol,norm⟩)
  refine ⟨g,?_,?_,fun c R F hR hF => (hg.1.2 c ((hg.1.1 c).mpr ⟨R,hR⟩)).unique hR hF⟩
  · intro X hX
    obtain ⟨c,hc,cls⟩ := cl X
    obtain ⟨R,_,gR,_⟩ := pick c ((hC c).mpr ⟨hc,X,hX,cls⟩)
    exact ⟨c,R,cls,gR⟩
  · intro c R gR
    have hc := (hg.1.1 c).mpr ⟨R,gR⟩
    obtain ⟨T,_,gT,hT⟩ := pick c hc
    exact (hg.1.2 c hc).unique gT gR ▸ hT


def Output (E : M → M → Prop) (P : Player) (w b s k t x g X z : M) :=
  ∃ c R, ClassOf E P w b s k X c ∧ graphValue E g c R ∧ Trace E t R X x z

omit D in
theorem row (H : Weak E) (lib : Library E P w a t b s f n k x g)
    (cls : ClassOf E P w b s k X c) (gR : graphValue E g c R) (z : M) :
    Output E P w b s k t x g X z ↔ Trace E t R X x z := by
  refine ⟨?_,fun h => ⟨c,R,cls,gR,h⟩⟩
  rintro ⟨e,U,ce,gU,hu⟩
  have eq := sameClass H ce cls (fun _ _ => Iff.rfl)
  subst e
  exact lib.2.2 c U R gU gR ▸ hu

omit D in
theorem lower {i j : M} (dep : Depth E z i) (ij : setIncl E i j) : Depth E z j := by
  obtain ⟨l,dl,li⟩ := dep
  exact ⟨l,dl,subTrans li ij⟩

theorem outputLocal (F : Projection E w a t u b m n k f)
    (lib : Library E P w a t b s f n k x g) (jw : E j w)
    (st : Strat E P w b s X) (st' : Strat E P w b s Y) (ag : Agree E j X Y)
    (z : M) (zt : E z t) (dep : Depth E z j) :
    Output E P w b s k t x g X z ↔ Output E P w b s k t x g Y z := by
  obtain ⟨c,R,cls,gR⟩ := lib.1 X st
  obtain ⟨e,U,ce,gU⟩ := lib.1 Y st'
  have Xc := (cls X).mpr ⟨st,fun _ _ => Iff.rfl⟩
  have Ye := (ce Y).mpr ⟨st',fun _ _ => Iff.rfl⟩
  obtain ⟨sol,norm⟩ := lib.2.1 c R gR
  have norm' := (lib.2.1 e U gU).2
  have A := D.tree
  rw [row A.model lib cls gR,row A.model lib ce gU]
  have split : setIncl E k j ∨ setIncl E j n := by
    have oj := (natFacts A.model A.nat j jw).1
    have on := (natFacts A.model A.nat n D.nw).1
    rcases ordCompare A.model oj on with eq|lt|gt
    · exact .inr (eq ▸ subRefl _)
    · exact .inr (on.1 j lt)
    · exact .inl fun i hi => ((D.second i).mp hi).elim (oj.1 n gt i) (fun e => e.symm ▸ gt)
  have same (v) (vt : E v t) (vz : setIncl E v z) :
      graphValue E R X v ↔ graphValue E U Y v := by
    have dv := depthSub A vt vz dep
    rcases split with kj|jn
    · have eq := sameClass A.model cls ce (fun l dl => ag l (lower dl kj))
      subst e
      have e' := lib.2.2 c R U gR gU
      subst U
      exact sol.1 j jw X Xc Y Ye ag v vt dv
    · rw [norm X Xc v vt (lower dv jn),norm' Y Ye v vt (lower dv jn)]
      exact seenLocal D F ag dv
  exact ⟨fun h v vt xv vz => (same v vt vz).mp (h v vt xv vz),
    fun h v vt xv vz => (same v vt vz).mpr (h v vt xv vz)⟩

theorem produce (I : Image E w a t u b m n k s) (F : Projection E w a t u b m n k f)
    (lib : Library E P w a t b s f n k x g) (xt : E x t) (empty : WeakRanks.Empty E x)
    (st : Strat E P w b s X) (mem : ∀ z, E z Y ↔ E z t ∧ Output E P w b s k t x g X z) :
    Strat E P w a t Y ∧ Agree E m X Y ∧ ∀ y, Branch E w a Y y → Lifts E w b s f X y := by
  have A := D.tree
  obtain ⟨c,R,cls,gR⟩ := lib.1 X st
  obtain ⟨sol,norm⟩ := lib.2.1 c R gR
  have Xc := (cls X).mpr ⟨st,fun _ _ => Iff.rfl⟩
  obtain ⟨root,moves,lift⟩ := sol.2 X Xc
  have bot (z) : setIncl E x z := fun j hj => (empty j hj).elim
  have hY (z) : E z Y ↔ E z t ∧ Trace E t R X x z :=
    (mem z).trans (and_congr_right fun _ => row A.model lib cls gR z)
  have Yt : setIncl E Y t := fun z hz => ((hY z).mp hz).1
  have allowed (z) (hz : E z Y) : graphValue E R X z :=
    ((hY z).mp hz).2 z (Yt z hz) (bot _) (subRefl _)
  have xY := (hY x).mpr ⟨xt,fun v _ xv vx => subEq A.model xv vx ▸ root⟩
  have closed (z) (hz : E z Y) (v) (vt : E v t) (vz : setIncl E v z) : E v Y :=
    (hY v).mpr ⟨vt,fun r rt xr rv => ((hY z).mp hz).2 r rt xr (subTrans rv vz)⟩
  have push (z) (hz : E z Y) (v) (vt : E v t) (zv : Child E z v)
      (hv : graphValue E R X v) : E v Y := by
    refine (hY v).mpr ⟨vt,?_⟩
    intro l lt xl lv
    rcases A.before (Yt z hz) vt lt zv lv with lz|eq
    · exact ((hY z).mp hz).2 l lt xl lz
    · exact eq.symm ▸ hv
  have mv (z) (hz : E z Y) := moves z (Yt z hz) (bot _) (allowed z hz)
  refine ⟨stratIff.mpr ⟨A.subArena Yt xY closed ?_,Yt,?_,?_⟩,?_,?_⟩
  · intro z hz
    obtain ⟨v,vt,zv,hv⟩ := (mv z hz).1
    exact ⟨v,push z hz v vt zv hv,zv⟩
  · intro z hz turn v vt zv
    exact push z hz v vt zv ((mv z hz).2.1 turn v vt zv)
  · intro z hz turn v hv l hl h
    exact (mv z hz).2.2 turn v (Yt v hv) h.1 (allowed v hv) l (Yt l hl) h.2 (allowed l hl)
  · have eq (z) (zt : E z t) (dz : Depth E z m) : graphValue E R X z ↔ E z X :=
      (norm X Xc z zt (lower dz (fun i hi => (D.first i).mpr (.inl hi)))).trans (seenEarly D I F st dz)
    intro z dz
    constructor
    · intro hz
      have zs := (stratIff.mp st).2.1 z hz
      refine (hY z).mpr ⟨(early D I z dz).mp zs,?_⟩
      intro v vt _ vz
      have dv := depthSub A vt vz dz
      exact (eq v vt dv).mpr (Token.closed (arena D I)
        ((satPruned ..).mp (stratIff.mp st).1).1 hz ((early D I v dv).mpr vt) vz)
    · intro hz
      exact (eq z (Yt z hz) dz).mp (allowed z hz)
  · intro y br
    obtain ⟨fy,rs⟩ := (satPlay w a Y y id).mp br
    have byT : Branch E w a t y := (satPlay w a t y id).mpr ⟨fy,fun i iw => by
      obtain ⟨z,zy,rz⟩ := rs i iw
      exact ⟨z,Yt z zy,rz⟩⟩
    apply lift y byT (bot _)
    intro z zt _ zy
    obtain ⟨i,iw,fz,_⟩ := A.tree z zt
    obtain ⟨v,hv,rv⟩ := rs i iw
    have eq := extWeak A.model fun j => (rv j).trans (Token.restrict A.model fy fz zy j).symm
    exact allowed z (eq ▸ hv)

theorem transfer (I : Image E w a t u b m n k s) (F : Projection E w a t u b m n k f)
    (B : Block E d r) (td : setIncl E t d) (sd : setIncl E s d) (ut : setIncl E u t)
    (ev : Sat E (WeakTheory.evenLevels w l) id) (me : E m l) (P : Player) :
    ∃ h, Transfer E P w a t b s f m h ∧ E h r := by
  obtain ⟨x,xt,empty⟩ := D.tree.root
  obtain ⟨g,lib⟩ := library D I F B td sd ut ev me xt empty P
  refine assembleTransfer D.tree.model B td sd
    (Core.exist (Core.exist
      (classForm P (u4 (0 : Fin 7)) (u4 1) (u4 2) (u4 3) v3 v1 ⊓
        Core.eval (u4 6) v1 v0 ⊓ traceForm (u4 4) v0 v3 (u4 5) v2)))
    ![w,b,s,k,t,x,g] (Output E P w b s k t x g) ?_
    (fun _ st _ mem => produce D I F lib xt empty st mem)
    (fun _ jw _ _ st st' => outputLocal D F lib jw st st')
  intro X z
  simp only [satEx,satAnd,satClassOf,satEval,traceForm,satBall,satImp,satSub,Option.elim,
    Output,Trace,and_assoc]
  rfl


end Simulation

open Decorate in
theorem successor : Expected.successor := by
  intro M ne E H w a t u d r m e B ad wd td hw pr ut ev me
  obtain ⟨tr,root,next⟩ := (satPruned ..).mp pr
  have A : Arena E w a t := ⟨H,(satOmega w id).mp hw,tr,root,next⟩
  have mw : E m w := by
    have h := ev
    simp only [WeakTheory.evenLevels,satAnd,satSub,id] at h
    exact h.1.1 m me
  obtain ⟨b,n,k,C,db,D⟩ := alphabet A B ad td mw
  obtain ⟨s,I⟩ := imageExists D u
  obtain ⟨p,hp,F⟩ := projection D I
  obtain ⟨yes,no,dec⟩ := decides D ut I F
  have S := arena D I
  have wb := subTrans wd db
  have tb := subTrans td db
  obtain ⟨j,J,bj,seq⟩ := stringsBound H C wb (subRefl b)
  have sj : setIncl E s j := by
    intro y ys
    obtain ⟨i,iw,fy,_⟩ := S.tree y ys
    exact seq i (natFacts H A.nat i iw).2 y fy
  obtain ⟨f,fI,_⟩ := Simulation.transfer D I F J (subTrans tb bj) sj ut ev me .I
  obtain ⟨g,fII,_⟩ := Simulation.transfer D I F J (subTrans tb bj) sj ut ev me .II
  have cover : Cover E w a t b s p m f g := by
    refine ⟨(satPruned ..).mpr ⟨S.tree,S.root,S.next⟩,early D I,hp,?_,fI,fII⟩
    intro y x py
    have h := (F y x).mp py
    obtain ⟨_,_,patch⟩ := patchOf D h
    refine ⟨h.1,fun dep => (identity D h dep).symm,?_,fun v z pv vy =>
      underlying D ((F v z).mp pv) h vy⟩
    intro i
    rw [satDom,satDom]
    exact (patchDom patch i).symm
  exact ⟨b,s,p,f,g,yes,no,cover,dec,coverBounds H C wb (subRefl b) tb A.nat cover dec⟩

end PC2D1.FND06.WeakBounds
