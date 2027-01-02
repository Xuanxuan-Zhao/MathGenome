import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09e4
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09d2
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09d3
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09c1
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ProjectiveGames
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ResponseTree
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09e4
universe u
namespace PC2D1.FND06.D01_09
open JointFoundations.FND02 hiding univ exist functionGraph sizeBelow measureCardinality uncountableInitialOrdinal measurableCardinal
open JointFoundations.FND02.Core Omega Recursion
open InternalTrees InternalPlays.Meaning Recode ProjectiveGames
open TypeRecords PreExtender D01_09c2
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private selfCard higher from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private realOmegaSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize
open private satAnd satMem satNot separate from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalTrees

variable {M : Type u} [Nonempty M] {E : M → M → Prop} {W : World M}
  {w R X Y D Z A B t k l δ χ x y z : M}

set_option maxHeartbeats 1000000

open private satOr from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalTrees
open private restrOn voidEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

structure Slice (E : M → M → Prop) (w : M) (S T : Space M) : Prop where
  sub : incl E S.carrier T.carrier
  same : S.near = T.near
  localize : ∀ n, E n w → ∃ m, E m w ∧ incl E n m ∧
    ∀ x y, E x T.carrier → E y T.carrier → T.near x y m →
      T.near x y n ∧ (E x S.carrier ↔ E y S.carrier)

variable {S T : Space M}

theorem productSlice {P Q : M} (H : modelsZF E) (s : Slice E w S T)
    (p : Product E S.carrier R P) (q : Product E T.carrier R Q) :
    Slice E w (extend E S P) (extend E T Q) := by
  refine ⟨?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,y,hy,e⟩ := (p _).mp hz
    exact (q _).mpr ⟨x,s.sub _ hx,y,hy,e⟩
  · simp only [extend,s.same]
  intro n hn
  obtain ⟨m,hm,le,f⟩ := s.localize n hn
  refine ⟨m,hm,le,?_⟩
  intro z v hz hv ag
  obtain ⟨x,hx,y,hy,e⟩ := (q _).mp hz
  obtain ⟨a,ha,b,hb,g⟩ := (q _).mp hv
  obtain ⟨u,r⟩ := (nearPair H e g).mp ag
  obtain ⟨un,c⟩ := f _ _ hx ha u
  exact ⟨(nearPair H e g).mpr ⟨un,fun i hi => r i (le i hi)⟩,
    fun h => (p _).mpr ⟨a,c.mp (components H p h e).1,b,hb,g⟩,
    fun h => (p _).mpr ⟨x,c.mpr (components H p h g).1,y,hy,e⟩⟩

/-- On a clopen slice we may choose either constant truth value outside.
Complemented projection reverses that choice at every step. -/
theorem extendPi {S T : Space M} {A : M} (C : Context E w R) {n : ℕ} (s : Slice E w S T)
    (h : pi E w R n S A) (U : Prop) :
    ∃ B, pi E w R n T B ∧ ∀ x, E x T.carrier →
      (E x B ↔ E x A ∨ (¬ E x S.carrier ∧ U)) := by
  classical
  obtain ⟨B,b⟩ : ∃ B, ∀ x, E x B ↔ E x T.carrier ∧
      (E x A ∨ (¬ E x S.carrier ∧ U)) := by
    by_cases u : U
    · simp only [u,and_true]
      exact separate C.zf T.carrier _ (Core.mem none (some 0) ⊔
        (Core.mem none (some 1)).not) ![A,S.carrier] (by
          intro x
          simp only [satOr,satNot,satMem]
          rfl)
    · simp only [u,and_false,or_false]
      exact ⟨A,fun x => (and_iff_right_of_imp (fun a => s.sub x (subset h x a))).symm⟩
  refine ⟨B,?_,fun x hx => (b x).trans (and_iff_right hx)⟩
  have sub : incl E B T.carrier := fun x hx => ((b _).mp hx).1
  cases n with
  | zero =>
    rw [pi] at h ⊢
    refine ⟨sub,?_⟩
    intro x hx close
    apply (b _).mpr
    refine ⟨hx,?_⟩
    by_cases xs : E x S.carrier
    · left
      apply h.2 x xs
      intro n hn
      obtain ⟨m,hm,_,f⟩ := s.localize n hn
      obtain ⟨y,hy,r⟩ := close m hm
      obtain ⟨yt,g⟩ := (b _).mp hy
      obtain ⟨a,e⟩ := f _ _ hx yt r
      exact ⟨y,g.resolve_right (fun j => j.1 (e.mp xs)),s.same.symm ▸ a⟩
    obtain ⟨z,hz,_⟩ := C.2.1.1.1
    obtain ⟨m,hm,_,f⟩ := s.localize z hz
    obtain ⟨y,hy,r⟩ := close m hm
    obtain ⟨yt,g⟩ := (b _).mp hy
    exact .inr ⟨xs,(g.resolve_left (fun j => xs ((f _ _ hx yt r).2.mpr (h.1 _ j)))).2⟩
  | succ n =>
    rw [pi] at h ⊢
    obtain ⟨a,P,F,p,hf,e⟩ := h
    obtain ⟨Q,q,_⟩ := existsProduct E C.zf T.carrier R
    obtain ⟨G,hg,g⟩ := extendPi C (productSlice C.zf s p q) hf (¬ U)
    refine ⟨sub,Q,G,q,hg,?_⟩
    intro x hx
    rw [b,and_iff_right hx]
    by_cases xs : E x S.carrier
    · simp only [xs,not_true_eq_false,false_and,or_false,e _ xs]
      apply not_congr
      constructor
      · rintro ⟨y,z,hz,k⟩
        exact ⟨y,z,(g _ ((productSlice C.zf s p q).sub _ (subset hf _ hz))).mpr (.inl hz),k⟩
      rintro ⟨y,z,hz,k⟩
      have zq := subset hg _ hz
      have zp := (p z).mpr ⟨x,xs,y,(components C.zf q zq k).2,k⟩
      exact ⟨y,z,((g _ zq).mp hz).resolve_right (fun j => j.1 zp),k⟩
    simp only [mt (a x) xs,xs,false_or,not_false_eq_true,true_and]
    constructor
    · rintro u ⟨y,z,hz,k⟩
      exact ((g _ (subset hg _ hz)).mp hz).elim
        (fun j => xs (components C.zf p (subset hf _ j) k).1) (fun j => j.2 u)
    intro no
    by_contra nu
    obtain ⟨i,hi,_⟩ := C.2.1.1.1
    obtain ⟨y,hy,_⟩ := constantRun C hi
    obtain ⟨z,k,_⟩ := pairExists E C.zf x y
    exact no ⟨y,z,(g _ ((q z).mpr ⟨x,hx,y,hy,k⟩)).mpr
      (.inr ⟨fun j => xs (components C.zf p j k).1,nu⟩),k⟩
termination_by n

theorem dualLevel (C : Context E w R) {n : ℕ} (full : fullTree E w w t)
    (det : ∀ B, pi E w R (n+1) (streams E R) B → determined E w w t B)
    (h : sigma E w R (n+1) (streams E R) A) : determined E w w t A := by
  obtain ⟨d,hd,h0⟩ := C.2.1.1.1
  have K : Opening.Context E w w d := ⟨C.zf,C.2.1,hd⟩
  obtain ⟨c,B,D,dc,_,G,body,pb,swap⟩ := ProjectiveGames.dummy E w R C n t A d full hd h
  have firstDigit (y) (hy : seqOn E w w y) : E y D ↔ graphValue E y d d := by
    rw [body]
    constructor
    · intro b
      obtain ⟨_,_,⟨z,hz,k⟩,_⟩ := Opening.decodeBranch K dc b
      rwa [voidEq C.zf hz h0] at k
    intro v
    obtain ⟨x,hx,l⟩ := Opening.pull K hy ⟨d,h0,v⟩
    exact (Opening.branchIff K dc hx hy l).mp (Fault.fullBranch C.zf C.2.1 full hx)
  have s : Slice E w (streams E D) (streams E R) := by
    refine ⟨fun y hy => (C.2.2 y).mpr ((body y).mp hy).1,rfl,?_⟩
    intro i hi
    obtain ⟨j,hj,sj⟩ := C.2.1.1.2 i hi
    refine ⟨j,hj,fun b hb => (sj b).mpr (.inl hb),?_⟩
    intro x y hx hy ag
    exact ⟨fun b hb => ag b ((sj b).mpr (.inl hb)),
      (firstDigit x ((C.2.2 _).mp hx)).trans
        ((ag d (Opening.zeroIndex K (.inl ⟨hi,sj⟩) h0) d).trans
          (firstDigit y ((C.2.2 _).mp hy)).symm)⟩
  obtain ⟨F,pf,f⟩ := extendPi C s pb False
  have eq : F = B := by
    apply extSet C.zf
    intro x
    constructor
    · intro hx
      exact ((f _ (subset pf _ hx)).mp hx).resolve_right And.right
    intro hx
    exact (f _ (s.sub _ (subset pb _ hx))).mpr (.inl hx)
  subst F
  obtain ⟨p,v,V⟩ := det B pf
  obtain ⟨e,_,ae,_,_,se,_⟩ := playersIn C.zf C.2.1
  have pay (y i) (gy : seqOn E w w y) (fi : firstFault E w c y i) :
      E y B ↔ errorWin E w c e y := by
    have root (j) (fj : firstFault E w c y j) : E j e := by
      obtain ⟨_,r,_,jw,_,_,rr,rc,_⟩ := fj
      rcases (dc r).mp rc with zr|⟨_,_,_,_,_,_,_,⟨z,hz,a⟩,_⟩
      · obtain ⟨b,hb,be⟩ := se
        have gj := restrOn C.zf gy.1 ((omegaOrder E C.zf w C.2.1).1 j jw) rr
        rwa [voidEq C.zf ((graphVoid gj).mp zr) hb]
      · have vd : graphValue E y d d := by
          rw [voidEq C.zf hz h0] at a
          obtain ⟨q,hq,u⟩ := a
          exact ⟨q,((rr q).mp hq).1,u⟩
        exact (legalNoFault C.zf ((body y).mp ((firstDigit y gy).mpr vd)) fi).elim
    exact ⟨fun hb => (legalNoFault C.zf (G.2.2 _ hb) fi).elim,
      fun ⟨j,fj,off⟩ => (off (root j fj)).elim⟩
  have safe := Fault.noError C.zf C.2.1
    (fun _ T _ _ hu gu => RunExtension.runThrough C.zf C.2.1 T hu gu)
    G.2.1 (playersIn C.zf C.2.1) ae se pay V
  obtain ⟨u,U,_⟩ := Fault.restrictWin C.zf C.2.1 G.2.1 full V safe
  exact swap.mpr ⟨p,u,U⟩

open D01_09c5

theorem omegaLt (C : Context E w R) (h : uncountableInitialOrdinal E k) : E w k := by
  obtain ⟨_,o,ho,hk⟩ := h
  have a : leastInductive E o := (realOmegaSet () (fun _ => o)).mp ho
  have e : w = o := extSet C.zf (fun i => ⟨C.2.1.2 o a.1 i,a.2 w C.2.1.1 i⟩)
  rwa [e]

theorem initial (h : uncountableInitialOrdinal E k) : isInitial E k :=
  (sizeRealize E (fun _ => k) () ()).2.2.1.mp h.1

theorem unc (C : Context E w R) (i : isInitial E k) (h : E w k) :
    uncountableInitialOrdinal E k :=
  ⟨(sizeRealize E (fun _ => k) () ()).2.2.1.mpr i,w,
    (realOmegaSet () (fun _ => w)).mpr C.2.1,h⟩

theorem gap (C : Context E w R) (h : uncountableInitialOrdinal E k) (a : E x k) :
    ∃ y, E y k ∧ E x y :=
  higher (initial h).1 (infiniteInitialLimit E C.zf k w (initial h) C.2.1
    ((initial h).1.1 _ (omegaLt C h))) a

theorem smallAlphabet (C : Context E w R) (i : ∃ f, embedding E w X f) :
    sizeBelow E X w ∨ measureCardinality E X w := by
  have ac : Core.satisfies E Core.choiceAx default := C.1 _ (Set.mem_insert _ _)
  obtain ⟨m,⟨a,_⟩,_⟩ := cardinalExists E C.zf ac X
  obtain ⟨f,g,u⟩ := i
  have inj : injectsInto E X w := ⟨f,g.1,g.2,fun x y z r s => u x y z ⟨r,s⟩⟩
  have b : measureCardinality E X m :=
    (sizeRealize E (fun j : Bool => if j then m else X) false true).2.1.mpr a
  rcases (cardinalComparison E C.zf X w m w a
    (selfCard C.zf (omegaInitial C.zf ac C.2.1))).1.mp inj with lt|rfl
  · exact .inl ⟨m,lt,b⟩
  exact .inr b

def Low (W : World M) (X : M) := ∀ k, uncountableInitialOrdinal W.r k → inV W X k

theorem productLow (C : Context W.r w R) (lo : Low W X) (p : Product W.r X w Y) :
    Low W Y := by
  intro k h
  have o := (initial h).1
  obtain ⟨i,ik,low⟩ := D01_09e1.peel (lo k h)
  have wk := omegaLt C h
  obtain ⟨b,bk,ib,wb⟩ : ∃ b, W.r b k ∧ W.r i b ∧ W.r w b := by
    rcases o.2.2.2.1 i ik w wk with eq|lt|gt
    · exact (gap C h wk).imp fun _ j => ⟨j.1,eq.symm ▸ j.2,j.2⟩
    · obtain ⟨b,bk,wb⟩ := gap C h wk
      exact ⟨b,bk,(ordMember o bk).1 _ wb _ lt,wb⟩
    obtain ⟨b,bk,ib⟩ := gap C h ik
    exact ⟨b,bk,ib,(ordMember o bk).1 _ ib _ gt⟩
  obtain ⟨c,ck,bc⟩ := gap C h bk
  obtain ⟨d,dk,cd⟩ := gap C h ck
  apply D01_09e1.buildV C.zf (asOrd.mpr o) dk
  intro z hz
  obtain ⟨x,hx,y,hy,s,hs,t,ht,hz'⟩ := (p z).mp hz
  have ob := asOrd.mpr (ordMember o bk)
  have vx := inVMono C.zf ob ib (low x hx)
  have vy := ordinalInV C.zf ob ((ordMember o bk).1 _ wb _ hy)
  apply D01_09e1.buildV C.zf (asOrd.mpr (ordMember o dk)) cd
  intro a ha
  apply D01_09e1.buildV C.zf (asOrd.mpr (ordMember o ck)) bc
  intro u hu
  rcases (hz' a).mp ha with rfl|rfl
  · rcases (hs u).mp hu with rfl|rfl <;> exact vx
  rcases (ht u).mp hu with rfl|rfl
  · exact vx
  exact vy

theorem weaken {γ T μ : M} (sys : Homogeneity.filterSystem E w X γ T k μ)
    (hl : uncountableInitialOrdinal E l) (lk : E l k ∨ l = k) :
    Homogeneity.filterSystem E w X γ T l μ := by
  rcases lk with lt|rfl
  · obtain ⟨⟨z,o,a,c,g,t,u⟩,⟨d,f⟩,b⟩ := sys
    refine ⟨⟨z,o,a,c,g,t,hl⟩,⟨d,?_⟩,b⟩
    intro n hn s hs U hu
    obtain ⟨⟨P,p,v,m⟩,r⟩ := f n hn s hs U hu
    refine ⟨⟨P,p,v,?_⟩,r⟩
    rintro A sub ⟨i,il,h⟩
    exact m A sub ⟨i,(initial u).1.1 _ lt _ il,h⟩
  exact sys

theorem woodinUnc (h : Woodin.IsWoodin E δ) :
    uncountableInitialOrdinal E δ := by
  obtain ⟨o,ho,lt⟩ := h.2.1
  exact ⟨(sizeRealize E (fun _ => δ) () ()).2.2.1.mpr h.1,
    o,(realOmegaSet () (fun _ => o)).mpr ho,lt⟩

theorem successorLe (H : modelsZF E) {a : M} (s : isSuccessorCardinal E a l)
    (i : isInitial E k) (lt : E a k) : E l k ∨ l = k := by
  rcases (ordinalComparison E H l k s.2.1.1 i.1).1 with r|r|r
  · exact .inl r
  · exact .inr r
  exact (s.2.2.2 _ r ⟨i,lt⟩).elim

theorem successorGap (C : Context E w R) {a : M} (s : isSuccessorCardinal E a l)
    (h : Woodin.IsWoodin E δ) (lt : E a δ) : E l δ := by
  obtain ⟨m,am,md,u⟩ := (D01_09c1.woodinSize E C.1 δ h).2 a lt
  rcases successorLe C.zf s (initial u.1) am with r|rfl
  · exact h.1.1.1 _ md _ r
  exact md

open LiftData

theorem zipSync {P : Data M} {q : M} (H : modelsZF W.r)
    (hx : finiteSeq W.r P.X P.ω x) (hy : finiteSeq W.r P.ω P.ω y)
    (hq : finiteSeq W.r P.Y P.ω q) :
    Zip W.r x y q ↔ sync W P P.ω x y q := by
  constructor
  · intro z
    refine ⟨hx,hy,hq,?_⟩
    intro i hi
    obtain ⟨a,ha,_⟩ := hx.1.1.2 i hi
    obtain ⟨b,hb,_⟩ := hy.1.1.2 i hi
    obtain ⟨c,hc,e⟩ := z i a b ha hb
    rw [(pairExists W.r H a b).unique e (W.pairs a b)] at hc
    exact ⟨a,b,ha,hb,hc⟩
  intro s i a b ha hb
  obtain ⟨u,v,hu,hv,e⟩ := s.2.2.2 i ((hx.1.1.1 i).mpr ⟨a,ha⟩)
  rw [single hx.1 hu ha,single hy.1 hv hb] at e
  exact ⟨_,e,W.pairs a b⟩

theorem presentLayer (P : Data M) (C : Context W.r P.ω R)
    (dx : Power W.r P.ω P.X D) (p : Product W.r P.X P.ω P.Y)
    (zy : Power W.r P.ω P.Y Z)
    (pr : ∀ z, Homogeneity.projects W.r P.ω P.Y P.γ P.S z ↔ W.r z B)
    (sub : incl W.r A D)
    (layer : ∀ x, W.r x D → (W.r x A ↔
      ∀ y, W.r y R → ∀ z, W.r z Z → Zip W.r x y z → ¬ W.r z B)) :
    ∃ F, presents W P F ∧ ∀ x, inB W P F x ↔ W.r x A := by
  obtain ⟨Q,pq,_⟩ := existsProduct W.r C.zf D R
  obtain ⟨f,s⟩ := makeSync C dx p zy (P := Q) pq
  obtain ⟨F,sf,e⟩ := ProjectiveGames.pullSet C.zf Q f B s.1.1
  have test (x y) : W.r (W.pair x y) F ↔ projected W P x y := by
    constructor
    · intro h
      have hq := sf _ h
      obtain ⟨hx,hy⟩ := components C.zf pq hq (W.pairs x y)
      obtain ⟨z,g,_⟩ := s.1.1.1.2 _ hq
      have hz := s.1.2 _ _ g
      exact ⟨z,(zipSync (P := P) C.zf ((dx _).mp hx) ((C.2.2 _).mp hy)
        ((zy _).mp hz)).mp ((s.2.2.2 _ _ _ _ hx hy (W.pairs x y) hz).mp g),
        (pr _).mpr ((e _ _ hq g).mp h)⟩
    rintro ⟨z,k,hz⟩
    have hx := (dx _).mpr k.1
    have hy := (C.2.2 _).mpr k.2.1
    have g := (s.2.2.2 _ _ _ _ hx hy (W.pairs x y) ((zy _).mpr k.2.2.1)).mpr
      ((zipSync C.zf k.1 k.2.1 k.2.2.1).mpr k)
    exact (e _ _ ((pq _).mpr ⟨x,hx,y,hy,W.pairs x y⟩) g).mpr ((pr z).mp hz)
  refine ⟨F,?_,?_⟩
  · intro z
    constructor
    · intro h
      obtain ⟨x,_,y,_,k⟩ := (pq _).mp (sf _ h)
      obtain rfl := (pairExists W.r C.zf x y).unique k (W.pairs x y)
      exact ⟨x,y,rfl,(test x y).mp h⟩
    rintro ⟨x,y,rfl,k⟩
    exact (test x y).mpr k
  intro x
  constructor
  · rintro ⟨hx,no⟩
    have xd := (dx _).mpr hx
    apply (layer _ xd).mpr
    apply (zipProjection C.zf pq s sf e xd).mp
    rintro ⟨y,h⟩
    have yf := (ProjectiveGames.entry C.zf (W.pairs x y)).mp h
    exact no y ((C.2.2 _).mp (components C.zf pq (sf _ yf) (W.pairs x y)).2) yf
  intro h
  have xd := sub _ h
  refine ⟨(dx _).mp xd,fun y _ r => ?_⟩
  exact (zipProjection C.zf pq s sf e xd).mpr ((layer _ xd).mp h)
    ⟨y,_,r,W.pairs x y⟩

theorem towerPresentation
    (proj : D01_09e4.Expected.internalProjection.{u})
    (hom : D01_09e4.Expected.internalHomogeneous.{u})
    (C : Context W.r w R) (meas : measurableCardinal W.r k)
    {n : ℕ} (ds : Fin n → M) (chain : Chain W.r ds)
    (upper : ∀ i, W.r (ds i) k)
    {a : M} (ak : W.r a k) (lower : ∀ i, W.r a (ds i))
    (sc : isSuccessorCardinal W.r a χ) (uc : uncountableInitialOrdinal W.r χ)
    (lo : Low W X) (ne : ∃ x, W.r x X) (cnt : ∃ f, embedding W.r w X f)
    (dx : Power W.r w X D) (h : Tower W.r w R n X D A) :
    ∃ γ T, Homogeneity.homogeneous W.r w X γ T χ ∧
      ∀ x, Homogeneity.projects W.r w X γ T x ↔ W.r x A := by
  induction n generalizing a χ X D A with
  | zero =>
    rw [Tower] at h
    obtain ⟨sub,F,cl,eq⟩ := h
    obtain ⟨T,⟨μ,sys⟩,pr⟩ := StartingTree.startingTree W.r C.1 w C.2.1 k meas
      X ne (smallAlphabet C cnt) D dx F cl
    refine ⟨k,T,⟨μ,weaken sys uc (successorLe C.zf sc (initial meas.1) ak)⟩,?_⟩
    intro x
    exact ⟨fun p => (eq _ ((dx _).mpr p.1)).mpr ((pr _ ((dx _).mpr p.1)).mp p),
      fun r => (pr _ (sub _ r)).mpr ((eq _ (sub _ r)).mp r)⟩
  | succ n ih =>
    rw [Tower] at h
    obtain ⟨sub,Y,Z,B,p,zy,hb,layer⟩ := h
    have wood := chain.1 0
    have ud := woodinUnc wood
    have cd := successorGap C sc wood (lower 0)
    obtain ⟨dp,sdp,_⟩ := hartogsSuccessor W.r C.zf _ wood.1
    have udp := unc C sdp.2.1 (sdp.2.1.1.1 _ sdp.2.2.1 _ (omegaLt C ud))
    have ny : ∃ y, W.r y Y := by
      obtain ⟨x,hx⟩ := ne
      obtain ⟨i,hi,_⟩ := C.2.1.1.1
      exact ⟨_,(p _).mpr ⟨x,hx,i,hi,W.pairs x i⟩⟩
    obtain ⟨γ,S,⟨μ,sys⟩,pr⟩ := ih (fun i => ds i.succ)
      ⟨fun i => chain.1 _,fun i j lt => chain.2 _ _ (Fin.succ_lt_succ_iff.mpr lt)⟩
      (fun i => upper _) (upper 0) (fun i => chain.2 _ _ (Fin.succ_pos i))
      sdp udp (productLow C lo p) ny (ProjectiveGames.countable W.r w R C X Y p cnt) zy hb
    obtain ⟨l,cl,ld,ml⟩ := (D01_09c1.woodinSize W.r C.1 _ wood).2 χ cd
    obtain ⟨θ,td,lt⟩ := gap C ud ld
    let P : Data M := ⟨w,ds 0,X,Y,γ,dp,S,μ,χ,θ⟩
    obtain ⟨F,pres,eq⟩ := presentLayer P C dx p zy pr sub layer
    have ot := ordMember wood.1.1 td
    have small := smallAlphabet C cnt
    have hP : assumptions W P F := by
      refine ⟨wood,lo _ ud,ne,small,?_,sdp.2.2.1,
        fun c dc cp ic => sdp.2.2.2 c cp ⟨ic,dc⟩,sys,pres,
        uc,cd,asOrd.mpr ot,td,ot.1 _ lt _ cl,?_,l,lt,lo l ml.1,?_⟩
      · intro z
        rw [show P.Y = Y from rfl,p]
        constructor
        · rintro ⟨x,hx,y,hy,e⟩
          exact ⟨x,y,hx,hy,(pairExists W.r C.zf x y).unique e (W.pairs x y)⟩
        rintro ⟨x,y,hx,hy,rfl⟩
        exact ⟨x,hx,y,hy,W.pairs x y⟩
      · have wt := ot.1 _ lt _ (omegaLt C ml.1)
        rcases small with ⟨i,iw,sz⟩|sz
        · exact ⟨i,ot.1 _ wt _ iw,sz⟩
        exact ⟨w,wt,sz⟩
      intro i il
      obtain ⟨j,jl,ij⟩ := gap C ml.1 il
      exact ⟨j,ij,jl⟩
    obtain ⟨H,T,L,L₁,U,Γ,defH,list,ind,con⟩ := ResponseTree.existsTree W P F hP
    obtain ⟨V,hV,_⟩ := id con
    obtain ⟨⟨e,bij⟩,rename⟩ := hom W P F H T L L₁ U Γ hP defH list ind con V hV
    obtain ⟨Q,_,corr,_,hq,_⟩ := rename e bij
    have project := proj W P F H T L L₁ U Γ hP defH list ind con V hV
    exact ⟨ds 0,Q,hq,fun x => (corr x).trans ((project x).trans (eq x))⟩

theorem finitePD_conditional :
    D01_09e4.Expected.internalProjection.{u} →
    D01_09e4.Expected.internalHomogeneous.{u} → Expected.finitePD.{u} := by
  intro proj hom M _ E w R C n _ ds chain k meas upper t A full h
  obtain ⟨W,rfl⟩ := D01_09c3.worldOf C.zf
  have det (B) (pb : pi W.r w R (n+1) (streams W.r R) B) : determined W.r w w t B := by
    have iw := omegaInitial C.zf (C.1 _ (Set.mem_insert _ _)) C.2.1
    obtain ⟨χ,sc,_⟩ := hartogsSuccessor W.r C.zf w iw
    have low : Low W w := fun _ u => ordinalInV C.zf (asOrd.mpr (initial u).1) (omegaLt C u)
    obtain ⟨z,hz,_⟩ := C.2.1.1.1
    obtain ⟨γ,T,ht,e⟩ := towerPresentation proj hom C meas ds chain upper
      (omegaLt C meas.1) (fun i => omegaLt C (woodinUnc (chain.1 i)))
      sc (unc C sc.2.1 sc.2.2.1) low ⟨z,hz⟩ (integerEmbedding C) C.2.2
      ((layers W.r w R C n w R B C.2.2).mp pb)
    obtain ⟨u,F,fu,f,_,d⟩ := ProjectionGame.determined W.r w w γ T χ ht
    have eq : u = t := extSet C.zf (fun x => (fu x).trans (full x).symm)
    have eq' : F = B := extSet C.zf (fun x => (f x).trans (e x))
    rwa [eq,eq'] at d
  exact h.elim (det A) (dualLevel C full det)

theorem infinitePD_conditional :
    D01_09e4.Expected.internalProjection.{u} →
    D01_09e4.Expected.internalHomogeneous.{u} → Expected.infinitePD.{u} := by
  intro proj hom M _ E w R C many l
  have pos (n : ℕ) : Level E w R (n+1+1) := by
    obtain ⟨ds,chain⟩ := many (n+2)
    let j := Fin.last (n+1)
    let i := (Fin.last n).castSucc
    have ij : i < j := Fin.castSucc_lt_last _
    obtain ⟨k,ik,_,mk⟩ := (D01_09c1.woodinSize E C.1 _ (chain.1 j)).2 _ (chain.2 i j ij)
    refine finitePD_conditional proj hom E w R C (n+1) (by omega)
      (fun a => ds a.castSucc) ⟨fun _ => chain.1 _,fun a b lt =>
        chain.2 _ _ (Fin.castSucc_lt_castSucc_iff.mpr lt)⟩ k mk ?_
    intro a
    rcases (Fin.le_last a).eq_or_lt with rfl|lt
    · exact ik
    exact (initial mk.1).1.1 _ ik _ (chain.2 _ _ (Fin.castSucc_lt_castSucc_iff.mpr lt))
  cases l with
  | succ n => exact pos n
  | zero =>
    intro t A full h
    exact pos 0 t A full (.inl (lowest E w R C w R A C.2.2 h.symm).2)

end PC2D1.FND06.D01_09

universe v8_closure_6c5a6fe7cb670c0c_u0
theorem _root_.«PC2D1».«FND06».«D01_09».«finitePD» : _root_.«PC2D1».«FND06».«D01_09».«Expected».«finitePD».{v8_closure_6c5a6fe7cb670c0c_u0} :=
  @_root_.«PC2D1».«FND06».«D01_09».«finitePD_conditional».{v8_closure_6c5a6fe7cb670c0c_u0} (@_root_.«PC2D1».«FND06».«D01_09e4».«internalProjection».{v8_closure_6c5a6fe7cb670c0c_u0}) (@_root_.«PC2D1».«FND06».«D01_09e4».«internalHomogeneous».{v8_closure_6c5a6fe7cb670c0c_u0})
theorem _root_.«PC2D1».«FND06».«D01_09».«infinitePD» : _root_.«PC2D1».«FND06».«D01_09».«Expected».«infinitePD».{v8_closure_6c5a6fe7cb670c0c_u0} :=
  @_root_.«PC2D1».«FND06».«D01_09».«infinitePD_conditional».{v8_closure_6c5a6fe7cb670c0c_u0} (@_root_.«PC2D1».«FND06».«D01_09e4».«internalProjection».{v8_closure_6c5a6fe7cb670c0c_u0}) (@_root_.«PC2D1».«FND06».«D01_09e4».«internalHomogeneous».{v8_closure_6c5a6fe7cb670c0c_u0})
