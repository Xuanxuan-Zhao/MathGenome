import Mathlib.Order.OrderIsoNat
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.TwoBranches
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.AbsoluteTree
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Recursion
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b4
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalOddRound

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalBranch
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalJoin
open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.TwoBranches
open TypeRecords LiftData ResponseTree D01_09e1 Homogeneity InternalIteration
  InternalPrefixes InternalJoin
universe u

private theorem forgetChoice {M : Type u} [Nonempty M] {E : M → M → Prop}
    (h : SetTheory.models E Core.ZFC) : modelsZF E :=
  fun σ hσ => h σ (Set.mem_insert_of_mem _ hσ)

theorem rankOfNoChain {M : Type u} [Nonempty M] {E : M → M → Prop}
    (h : SetTheory.models E Core.ZFC) (nodes rel : M)
    (hn : ¬ ∃ f, AbsoluteTree.Branch E nodes rel f) :
    ∃ ρ, AbsoluteTree.Ranking E nodes rel ρ := by
  have wf := (AbsoluteTree.criterion E h nodes rel).mpr hn
  obtain ⟨ρ,gr,hr⟩ := PC2D1.FND06.Recursion.treeRank E (forgetChoice h) nodes rel wf
  exact ⟨ρ,gr,fun x hx y hy => ⟨(hr x hx y hy).1,(hr x hx y hy).2.2⟩⟩

theorem evenOfDichotomy (join : InternalJoin.Expected.join.{u})
    (branch : InternalBranch.Expected.cofinal.{u})
    (readLine : Expected.internalDichotomy.{u}) : Expected.internalEven.{u} := by
  intro M _ W P A H T L L₁ R Γ ha hd ht hl hr F N j fam D hD x hx
  obtain ⟨t,B,hJ⟩ := join W P A H T L L₁ R Γ ha hd ht hl hr F N j fam x hx.1
  have params := ha.2.2.2.2.2.2.2.1.1
  obtain ⟨C,hC,good⟩ := branch W.r params.1 P.ω params.2.1 t hJ.nice
  rcases readLine W P A H T L L₁ R Γ ha hd ht hl hr F N j fam D hD x hx.1 t B hJ C hC good
      with ⟨rfl,_,proj⟩ | ⟨_,_,_,_,_,notB⟩
  · exact ⟨hJ.limit.mp good,proj⟩
  · exact (notB hx).elim

section Standard
variable {W : World ZFSet.{u}} {o : ZFSet.{u}}
private theorem ambientExt (hw : W.r = D01_09b1.V.{u}.r) {a b}
    (h : ∀ z, W.r z a ↔ W.r z b) : a = b := by
  rw [hw] at h
  exact ZFSet.ext h

theorem standardOmega (hw : W.r = D01_09b1.V.{u}.r) (ho : Omega.leastInductive W.r o) :
    ∀ x, W.r x o ↔ ∃ n, x = W.num n := by
  have range (z) : W.r z (ZFSet.range W.num) ↔ ∃ n, z = W.num n := by
    rw [hw]
    exact ZFSet.mem_range.trans (exists_congr fun _ => eq_comm)
  have ind : Omega.inductiveSet W.r (ZFSet.range W.num) := by
    refine ⟨⟨_,(range _).mpr ⟨0,rfl⟩,W.zero⟩,?_⟩
    intro x hx
    obtain ⟨n,rfl⟩ := (range x).mp hx
    exact ⟨_,(range _).mpr ⟨n+1,rfl⟩,W.succ n⟩
  intro x
  refine ⟨fun h => (range x).mp (ho.2 _ ind x h),?_⟩
  rintro ⟨n,rfl⟩
  induction n with
  | zero =>
    obtain ⟨z,hz,empty⟩ := ho.1.1
    have e : z = W.num 0 := ambientExt hw fun y => iff_of_false (empty y) (W.zero y)
    exact e ▸ hz
  | succ n ih =>
    obtain ⟨z,hz,step⟩ := ho.1.2 _ ih
    have e : z = W.num (n+1) := ambientExt hw fun y => (step y).trans (W.succ n y).symm
    exact e ▸ hz

theorem numInjective (hw : W.r = D01_09b1.V.{u}.r) : Function.Injective W.num := by
  have lt (i j : ℕ) (h : i < j) : W.r (W.num i) (W.num j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      apply (W.succ j _).mpr
      by_cases e : i = j
      · exact .inr (congrArg _ e)
      · exact .inl (ih (by omega))
  have ne (i j : ℕ) (h : i < j) : W.num i ≠ W.num j := by
    intro e
    have bad := lt i j h
    rw [e,hw] at bad
    exact ZFSet.mem_irrefl _ bad
  intro i j e
  exact le_antisymm (le_of_not_gt fun h => ne _ _ h e.symm) (le_of_not_gt fun h => ne _ _ h e)

theorem standardGraphs (hw : W.r = D01_09b1.V.{u}.r) (hz : modelsZF W.r)
    (ho : Omega.leastInductive W.r o) (f : ℕ → ZFSet.{u}) :
    ∃ g, graphOn W.r g o ∧ ∀ i, graphValue W.r g (W.num i) (f i) := by
  let g := ZFSet.range fun i => W.pair (W.num i) (f i)
  have mem (z) : W.r z g ↔ ∃ i, W.pair (W.num i) (f i) = z := by
    rw [hw]
    exact ZFSet.mem_range
  have v (i) : graphValue W.r g (W.num i) (f i) :=
    ⟨_,(mem _).mpr ⟨i,rfl⟩,W.pairs _ _⟩
  have decode {x y} (h : graphValue W.r g x y) : ∃ i, W.num i = x ∧ f i = y := by
    obtain ⟨z,hz',hp⟩ := h
    obtain ⟨i,hi⟩ := (mem z).mp hz'
    exact ⟨i,(pairEquality W.r hz _ _ _ _ _ _ (W.pairs _ _) hp).mp hi⟩
  have num := standardOmega hw ho
  refine ⟨g,⟨⟨?_,?_⟩,?_⟩,v⟩
  · intro x
    rw [num]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,v i⟩
    · rintro ⟨y,hy⟩
      obtain ⟨i,hi,_⟩ := decode hy
      exact ⟨i,hi.symm⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (num x).mp hx
    refine ⟨_,v i,?_⟩
    intro y hy
    obtain ⟨j,hj,rfl⟩ := decode hy
    exact congrArg f (numInjective hw hj)
  · intro z hz'
    obtain ⟨i,rfl⟩ := (mem z).mp hz'
    exact ⟨_,(num _).mpr ⟨i,rfl⟩,_,W.pairs _ _⟩
end Standard

section Comparison
open BranchLimit
variable (K : Chain.{u})

/-- Moving either representative along an equality of tags leaves the
membership test invariant. Only forward preservation is needed. -/
private theorem replaceTags (a b c d : K.Tag) (ac : K.same a c) (bd : K.same b d)
    (ab : K.later K.E a b) : K.later K.E c d := by
  obtain ⟨i,ai,ci,e⟩ := ac
  obtain ⟨j,bj,dj,f⟩ := bd
  obtain ⟨l,al,bl,r⟩ := ab
  let m := i + j + l
  have im : i ≤ m := by unfold m; omega
  have jm : j ≤ m := by unfold m; omega
  have lm : l ≤ m := by unfold m; omega
  have h : K.E m (K.j lm (K.j al a.2)) (K.j lm (K.j bl b.2)) :=
    (K.elem lm (Core.mem (0 : Fin 2) 1) ![K.j al a.2,K.j bl b.2]).mp r
  have s := congrArg (K.j im) e
  have t := congrArg (K.j jm) f
  simp only [K.comp] at h s t
  exact ⟨m,ci.trans im,dj.trans jm,s ▸ t ▸ h⟩

private theorem laterOfEdge (a b : K.Tag) (e : K.edge (K.tag a) (K.tag b)) :
    K.later K.E a b := by
  have symm : ∀ {x y}, K.same x y → K.same y x := by
    rintro x y ⟨n,h,k,w⟩
    exact ⟨n,k,h,w.symm⟩
  have refl (x) : K.same x x := ⟨_,le_rfl,le_rfl,rfl⟩
  let R : K.Limit → K.Limit → Prop := Quot.lift₂ (K.later K.E)
    (fun x y z h => propext ⟨replaceTags K x y x z (refl x) h,
      replaceTags K x z x y (refl x) (symm h)⟩)
    (fun x y z h => propext ⟨replaceTags K x z y z h (refl z),
      replaceTags K y z x z (symm h) (refl z)⟩)
  obtain ⟨c,d,h,k,w⟩ := e
  change R (K.tag a) (K.tag b)
  rw [← h,← k]
  exact w

end Comparison

section Standard
open BranchLimit
variable {W : World ZFSet.{u}} {o t B : ZFSet.{u}}

/-- Charts into the transitive coordinates of a coded branch. The map
clause is a pointwise comparison at finite stages. -/
structure Charts (W : World ZFSet.{u}) (o t B : ZFSet.{u}) (K : Chain.{u+1}) where
  time : ℕ → ZFSet.{u}
  times : ∀ z, W.r z B ↔ ∃ n, z = time n
  coord : ∀ n, K.M n ≃ {x // InternalIteration.Domain W.r o t (time n) x}
  rel : ∀ n x y, K.E n x y ↔ W.r (coord n x).val (coord n y).val
  maps : ∀ i j x y, Map W.r o t (time i) (time j) (coord i x).val y ↔
    ∃ h : i ≤ j, y = (coord j (K.j h x)).val

theorem compareLimit (hw : W.r = D01_09b1.V.{u}.r) (hz : modelsZF W.r)
    (ho : Omega.leastInductive W.r o) (K : Chain.{u+1}) (c : Charts W o t B K) :
    WellFounded K.edge ↔ ¬ Bad W.r o t B := by
  let time (a : K.Tag) := c.time a.1
  let val (a : K.Tag) := (c.coord a.1 a.2).val
  constructor
  · rintro wf ⟨g,hg,tot,step⟩
    have reps (n : ℕ) : ∃ a : K.Tag, Tag W.r g (W.num n) (time a) (val a) := by
      obtain ⟨i,x,v,hi,hx⟩ := tot _ ((standardOmega hw ho _).mpr ⟨n,rfl⟩)
      obtain ⟨j,rfl⟩ := (c.times i).mp hi
      obtain ⟨a,e⟩ := (c.coord j).surjective ⟨x,hx⟩
      exact ⟨⟨j,a⟩,by change Tag W.r g _ _ (c.coord j a).val; rw [e]; exact v⟩
    choose a ha using reps
    apply (wellFounded_iff_isEmpty_descending_chain.mp wf).false
    refine ⟨fun i => K.tag (a i),fun i => ?_⟩
    obtain ⟨l,x,y,hl,hx,hy,r⟩ := step _ _ _ _ _ _ (W.succ i) (ha i) (ha (i+1))
    obtain ⟨j,rfl⟩ := (c.times l).mp hl
    obtain ⟨p,rfl⟩ := (c.maps _ j (a i).2 x).mp hx
    obtain ⟨q,rfl⟩ := (c.maps _ j (a (i+1)).2 y).mp hy
    exact ⟨a (i+1),a i,rfl,rfl,j,q,p,(c.rel j _ _).mpr r⟩
  · intro good
    by_contra bad
    rw [wellFounded_iff_isEmpty_descending_chain,not_isEmpty_iff] at bad
    obtain ⟨⟨f,hf⟩⟩ := bad
    choose a ha using fun n => Quot.exists_rep (f n)
    obtain ⟨g,hg,v⟩ := standardGraphs hw hz ho (fun n => W.pair (time (a n)) (val (a n)))
    apply good
    refine ⟨g,hg,?_,?_⟩
    · intro n hn
      obtain ⟨i,rfl⟩ := (standardOmega hw ho n).mp hn
      exact ⟨_,_,⟨_,v i,W.pairs _ _⟩,(c.times _).mpr ⟨_,rfl⟩,(c.coord _ (a i).2).property⟩
    · have decode (n i x) (ht : Tag W.r g (W.num n) i x) :
          i = time (a n) ∧ x = val (a n) := by
        obtain ⟨z,hz',hp⟩ := ht
        exact (pairEquality W.r hz _ _ _ _ _ _ hp (W.pairs _ _)).mp
          ((hg.1.2 _ ((standardOmega hw ho _).mpr ⟨n,rfl⟩)).unique hz' (v n))
      intro n m i j x y next tx ty
      obtain ⟨z,hz',_⟩ := id tx
      obtain ⟨k,rfl⟩ := (standardOmega hw ho n).mp ((hg.1.1 n).mpr ⟨z,hz'⟩)
      have e : m = W.num (k+1) := ambientExt hw fun u => (next u).trans (W.succ k u).symm
      subst m
      obtain ⟨rfl,rfl⟩ := decode k i x tx
      obtain ⟨rfl,rfl⟩ := decode (k+1) j y ty
      have edge : K.edge (K.tag (a (k+1))) (K.tag (a k)) := by
        change K.edge (Quot.mk K.same _) (Quot.mk K.same _)
        rw [ha,ha]
        exact hf k
      obtain ⟨l,p,q,r⟩ := laterOfEdge K _ _ edge
      exact ⟨_,_,_,(c.times _).mpr ⟨l,rfl⟩,(c.maps _ l (a k).2 _).mpr ⟨q,rfl⟩,
        (c.maps _ l (a (k+1)).2 _).mpr ⟨p,rfl⟩,(c.rel _ _ _).mp r⟩
end Standard

section Sections
open FirstOrder FirstOrder.Language
open private extSet unionSet memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private indBy restrOn restrOfSub valSub realEval realRestr from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o X γ T x A R : M}

/-- Witness coordinates of the section at x. -/
def SectionCode (E : M → M → Prop) (o γ T x A R : M) :=
  (∀ w, E w A ↔ ∃ n s, E n o ∧ Omega.finiteSeq E γ n w ∧ cut E x n s ∧ node E T n s w) ∧
  ∀ w v, graphValue E R w v ↔ E w A ∧ E v A ∧
    ∃ n m, graphOn E v n ∧ graphOn E w m ∧ E n m ∧ setIncl E v w

private theorem domainEq (H : modelsZF E) {g a b} (ha : graphOn E g a)
    (hb : graphOn E g b) : a = b :=
  extSet H fun z => (ha.1.1 z).trans (hb.1.1 z).symm

private theorem extendInduction (H : modelsZF E) (ho : Omega.leastInductive E o)
    {f} (hf : graphOn E f o)
    (step : ∀ n, E n o → ∃ m, E m o ∧ Omega.nextSet E n m ∧
      ∃ v w a b, graphValue E f n v ∧ graphValue E f m w ∧
      graphOn E v a ∧ graphOn E w b ∧ E a b ∧ E b o ∧ setIncl E v w) :
    ∀ n, E n o → ∀ w, graphValue E f n w →
      ∀ i, E i n → (∃ y, graphValue E w i y) ∧
      ∀ v, graphValue E f i v → setIncl E v w := by
  let P (n : M) := ∀ w, graphValue E f n w →
      ∀ i, E i n → (∃ y, graphValue E w i y) ∧
      ∀ v, graphValue E f i v → setIncl E v w
  let p : Form (Option (Fin 1)) :=
    Core.univ ((Core.eval (some (some 0)) (some none) none).imp
      (Core.ball (some none) (Core.domainEntry (some none) none ⊓
        Core.univ ((Core.eval (some (some (some (some 0)))) (some none) none).imp
          (Core.ball none (Core.mem none (some (some (some none)))))))))
  have sem (n) : Core.satisfies E p (fun i => i.elim n (fun _ => f)) ↔ P n := by
    let _ := Core.interpret E
    simp only [Core.satisfies,p,P,Core.ball,Core.domainEntry,univClause,existClause,
      Formula.realize_inf,Formula.realize_imp,realEval,memReal,Option.elim,setIncl]
  refine indBy H ho P p (fun _ => f) sem (fun _ hz _ _ i hi => (hz i hi).elim) ?_
  intro n m hn hnm ih w hw
  obtain ⟨l,hl,s,v,u,a,b,hv,hu,ga,gb,ab,bo,sub⟩ := step n hn
  have e : l = m := extSet H fun z => (s z).trans (hnm z).symm
  subst l
  have e := (hf.1.2 m hl).unique hu hw
  subst u
  intro i hi
  rcases (hnm i).mp hi with hi | rfl
  · obtain ⟨⟨y,hy⟩,inc⟩ := ih v hv i hi
    exact ⟨⟨_,valSub sub hy⟩,fun t ht z hz => sub z (inc t ht z hz)⟩
  · have ao := (omegaOrder E H o ho).1 b bo a ab
    have ib : E i b := by
      rcases ((omegaOrder E H o ho).2 i hn).2.2.2.1 a ao with h | h | h
      · exact (((omegaOrder E H o ho).2 a ao).2.1 ((ga.1.1 a).mpr (ih v hv a h).1)).elim
      · exact h ▸ ab
      · exact ((omegaOrder E H o ho).2 b bo).1 a ab i h
    refine ⟨(gb.1.1 i).mp ib,?_⟩
    intro t ht
    rw [(hf.1.2 i hn).unique ht hv]
    exact sub


omit [Nonempty M] in
private theorem smallerCut {f w m}
    (hw : isRestriction E f m w) {i y}
    (hi : E i m) (v : graphValue E f i y) : graphValue E w i y := by
  obtain ⟨z,hz,p⟩ := v
  exact ⟨z,(hw z).mpr ⟨hz,i,hi,y,p⟩,p⟩

private theorem sectionDown (H : modelsZF E) (ho : Omega.leastInductive E o)
    (tr : tree E o X γ T) {m n s w} (hm : E m o) (hn : E n m)
    (hs : cut E x m s) (hw : graphOn E w m) (nd : node E T m s w) :
    ∃ a b, cut E x n a ∧ cut E w n b ∧ node E T n a b := by
  obtain ⟨p,hp,gp,v⟩ := nd
  obtain ⟨a,ha,_⟩ := existsRestriction E H s n
  obtain ⟨b,hb,_⟩ := existsRestriction E H w n
  obtain ⟨q,hq,_⟩ := existsRestriction E H p n
  have sub := ((omegaOrder E H o ho).2 m hm).1 n hn
  have gq := restrOn H gp sub hq
  refine ⟨a,b,⟨restrOn H hs.1 sub ha,fun z hz => hs.2 z ((ha z).mp hz).1⟩,
    ⟨restrOn H hw sub hb,fun z hz => ((hb z).mp hz).1⟩,
    q,tr.2 p hp m gp n hn q ⟨gq,fun z hz => ((hq z).mp hz).1⟩,gq,?_⟩
  intro i hi
  obtain ⟨u,y,z,vu,vy,vz,e⟩ := v i (sub i hi)
  exact ⟨u,y,z,smallerCut ha hi vu,smallerCut hb hi vy,smallerCut hq hi vz,e⟩

theorem projectsOfChain (H : modelsZF E) (ho : Omega.leastInductive E o)
    (tr : tree E o X γ T) (hx : Omega.finiteSeq E X o x)
    (code : SectionCode E o γ T x A R) {f} (chain : AbsoluteTree.Branch E A R f) :
    projects E o X γ T x := by
  obtain ⟨d,hd,hf,step⟩ := chain
  have eq : d = o := extSet H fun z => ⟨hd.2 o ho.1 z,ho.2 d hd.1 z⟩
  subst d
  have data (i) (hi : E i o) (w) (vw : graphValue E f i w) : E w A := by
    obtain ⟨_,_,_,v,hv,_,_,vv,_⟩ := step i hi
    exact (hf.1.2 i hi).unique vv vw ▸ hv
  have inc := extendInduction H ho hf (by
    intro i hi
    obtain ⟨j,hj,s,v,_,w,aw,vv,vw,e⟩ := step i hi
    obtain ⟨_,_,a,b,ga,gb,ab,sub⟩ := (code.2 w v).mp e
    obtain ⟨n,_,hn,gw,_⟩ := (code.1 w).mp aw
    exact ⟨j,hj,s,v,w,a,b,vv,vw,ga,gb,ab,domainEq H gw.1 gb ▸ hn,sub⟩)
  obtain ⟨D,hd,_⟩ := existsRange E H f
  obtain ⟨z,hz⟩ := unionSet H D
  have sub {i w} (vw : graphValue E f i w) : setIncl E w z :=
    fun p hp => (hz p).mpr ⟨w,(hd w).mpr ⟨i,vw⟩,hp⟩
  have source {i y} (v : graphValue E z i y) :
      ∃ j w, E j o ∧ graphValue E f j w ∧ graphValue E w i y := by
    obtain ⟨p,hp,k⟩ := v
    obtain ⟨w,hw,pw⟩ := (hz p).mp hp
    obtain ⟨j,vw⟩ := (hd w).mp hw
    exact ⟨j,w,(hf.1.1 j).mpr ⟨_,vw⟩,vw,p,pw,k⟩
  have total (i) (hi : E i o) : ∃! y, graphValue E z i y := by
    obtain ⟨m,hm,s⟩ := ho.1.2 i hi
    obtain ⟨w,vw⟩ := (hf.1.1 m).mp hm
    obtain ⟨y,vy⟩ := (inc m hm w vw i ((s i).mpr (.inr rfl))).1
    refine ⟨y,valSub (sub vw) vy,?_⟩
    intro u vu
    obtain ⟨j,b,hj,vb,ub⟩ := source vu
    have uniq {l a r t} (hl : E l o) (va : graphValue E f l a)
        (vr : graphValue E a i r) (vt : graphValue E a i t) : r = t := by
      obtain ⟨_,_,_,ga,_⟩ := (code.1 a).mp (data l hl a va)
      exact (ga.1.1.2 i ((ga.1.1.1 i).mpr ⟨_,vr⟩)).unique vr vt
    rcases ((omegaOrder E H o ho).2 j hj).2.2.2.1 m hm with mj | mj | jm
    · exact uniq hj vb ub (valSub ((inc j hj b vb m mj).2 w vw) vy)
    · subst m
      rw [(hf.1.2 j hj).unique vw vb] at vy
      exact uniq hj vb ub vy
    · exact uniq hm vw (valSub ((inc m hm w vw j jm).2 b vb) ub) vy
  refine ⟨hx,z,⟨⟨⟨?_,total⟩,?_⟩,?_⟩,?_⟩
  · intro i
    refine ⟨fun hi => (total i hi).exists,?_⟩
    rintro ⟨y,vy⟩
    obtain ⟨j,w,hj,vw,v⟩ := source vy
    obtain ⟨n,_,hn,gw,_⟩ := (code.1 w).mp (data j hj w vw)
    exact (omegaOrder E H o ho).1 n hn i ((gw.1.1.1 i).mpr ⟨_,v⟩)
  · intro p hp
    obtain ⟨w,hw,pw⟩ := (hz p).mp hp
    obtain ⟨j,vw⟩ := (hd w).mp hw
    obtain ⟨n,_,hn,gw,_⟩ := (code.1 w).mp (data j ((hf.1.1 j).mpr ⟨_,vw⟩) w vw)
    obtain ⟨i,hi,k⟩ := gw.1.2 p pw
    exact ⟨i,(omegaOrder E H o ho).1 n hn i hi,k⟩
  · intro i y vy
    obtain ⟨j,w,hj,vw,v⟩ := source vy
    obtain ⟨_,_,_,gw,_⟩ := (code.1 w).mp (data j hj w vw)
    exact gw.2 i y v
  · intro i hi
    obtain ⟨m,hm,s⟩ := ho.1.2 i hi
    obtain ⟨w,vw⟩ := (hf.1.1 m).mp hm
    obtain ⟨n,a,hn,gw,ca,nd⟩ := (code.1 w).mp (data m hm w vw)
    have lt := (gw.1.1.1 i).mpr (inc m hm w vw i ((s i).mpr (.inr rfl))).1
    obtain ⟨a',b,ca',cb,h⟩ := sectionDown H ho tr hn lt ca gw.1 nd
    exact ⟨a',b,ca',⟨cb.1,fun p hp => sub vw p (cb.2 p hp)⟩,h⟩

theorem chainIffProjects (H : modelsZF E) (ho : Omega.leastInductive E o)
    (tr : tree E o X γ T) (hx : Omega.finiteSeq E X o x)
    (code : SectionCode E o γ T x A R) :
    (∃ f, AbsoluteTree.Branch E A R f) ↔ projects E o X γ T x := by
  refine ⟨fun ⟨_,b⟩ => projectsOfChain H ho tr hx code b,?_⟩
  rintro ⟨_,z,gz,br⟩
  let p : Form (Option (Option (Fin 1))) := Core.restriction (some (some 0)) (some none) none
  have sem (i w) : instanceRel E p (fun _ => z) i w ↔ isRestriction E z i w :=
    realRestr (fun a : Option (Option (Fin 1)) => a.elim w (fun b => b.elim i (fun _ => z)))
      (E := E) (x := some (some 0)) (y := some none) (z := none)
  obtain ⟨f,⟨hf,v⟩,_⟩ := exactGraph E H p (fun _ => z) o (by
    intro i _
    simp only [sem]
    exact existsRestriction E H z i)
  simp only [sem] at v
  have nodes (i) (hi : E i o) : ∃ w, graphValue E f i w ∧ E w A ∧ graphOn E w i := by
    obtain ⟨s,w,hs,hw,nd⟩ := br i hi
    exact ⟨w,(v i w).mpr ⟨hi,restrOfSub H gz.1 hw.1 hw.2⟩,
      (code.1 w).mpr ⟨i,s,hi,⟨hw.1,fun j y h => gz.2 j y (valSub hw.2 h)⟩,hs,nd⟩,hw.1⟩
  refine ⟨f,o,ho,hf,?_⟩
  intro i hi
  obtain ⟨j,hj,s⟩ := ho.1.2 i hi
  obtain ⟨a,va,ha,ga⟩ := nodes i hi
  obtain ⟨b,vb,hb,gb⟩ := nodes j hj
  refine ⟨j,hj,s,a,ha,b,hb,va,vb,(code.2 b a).mpr ⟨hb,ha,i,j,ga,gb,(s i).mpr (.inr rfl),?_⟩⟩
  intro r hr
  obtain ⟨rz,k,hk,u,hp⟩ := ((v i a).mp va).2 r |>.mp hr
  exact (((v j b).mp vb).2 r).mpr ⟨rz,k,(s k).mpr (.inl hk),u,hp⟩

open private realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private relationOf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02

variable {α : Type}

private theorem pairReal (a b c : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret E) α (Core.pair a b c) s ↔ kuratowski E (s a) (s b) (s c) :=
  (graphFormulas E s a b c).1

private def nodeForm (t n s w : α) : Form α :=
  Core.bex t (Core.functionGraph none (some n) ⊓ Core.ball (some n)
    (Core.exist (Core.exist (Core.exist (
      Core.eval (some (some (some (some (some s))))) (some (some (some none))) (some (some none)) ⊓
      (Core.eval (some (some (some (some (some w))))) (some (some (some none))) (some none) ⊓
      (Core.eval (some (some (some (some none)))) (some (some (some none))) none ⊓
      Core.pair (some (some none)) (some none) none)))))))

private theorem nodeReal (t n a b : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret E) α (nodeForm t n a b) s ↔
      node E (s t) (s n) (s a) (s b) := by
  let _ := Core.interpret E
  simp only [nodeForm,node,Core.bex,Core.ball,univClause,existClause,Formula.realize_inf,
    Formula.realize_imp,realGraph,realEval,pairReal,memReal,Option.elim]

private def seqForm (a n w : α) : Form α :=
  Core.functionGraph w n ⊓ Core.univ (Core.univ
    ((Core.eval (some (some w)) (some none) none).imp (Core.mem none (some (some a)))))

private theorem seqReal (a n w : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret E) α (seqForm a n w) s ↔
      Omega.finiteSeq E (s a) (s n) (s w) := by
  let _ := Core.interpret E
  simp only [seqForm,Omega.finiteSeq,univClause,Formula.realize_inf,
    Formula.realize_imp,realGraph,realEval,memReal,Option.elim]

private def witnessForm (o γ T x w : α) : Form α :=
  Core.exist (Core.exist (Core.mem (some none) (some (some o)) ⊓
    (seqForm (some (some γ)) (some none) (some (some w)) ⊓
    ((Core.functionGraph none (some none) ⊓ Core.subset none (some (some x))) ⊓
    nodeForm (some (some T)) (some none) none (some (some w))))))

private def longerForm (w v : α) : Form α :=
  Core.exist (Core.exist (Core.functionGraph (some (some v)) (some none) ⊓
    (Core.functionGraph (some (some w)) none ⊓
    (Core.mem (some none) none ⊓ Core.subset (some (some v)) (some (some w))))))

theorem sectionExists (H : modelsZF E) (ho : Omega.leastInductive E o) (γ T x : M) :
    ∃ A R, SectionCode E o γ T x A R := by
  let _ := Core.interpret E
  obtain ⟨D,hD,_⟩ := (finiteSequences E H o ho γ).1
  let p : Form (Option (Fin 4)) := witnessForm (some 0) (some 1) (some 2) (some 3) none
  obtain ⟨A,hA,_⟩ := exactSubset E H p ![o,γ,T,x] D
  let q : Form (Option (Option (Fin 0))) := longerForm (some none) none
  obtain ⟨R,_,hR⟩ := relationOf H A A
    (fun w v => ∃ n m, graphOn E v n ∧ graphOn E w m ∧ E n m ∧ setIncl E v w)
    q Fin.elim0 (by
      intro w v
      simp only [instanceRel,Core.satisfies,q,longerForm,Core.subset,Core.ball,univClause,
        existClause,Formula.realize_inf,Formula.realize_imp,realGraph,memReal,Option.elim,setIncl])
  refine ⟨A,R,?_,hR⟩
  intro w
  rw [hA]
  simp only [Core.satisfies,p,witnessForm,Core.subset,Core.ball,univClause,existClause,
    Formula.realize_inf,Formula.realize_imp,realGraph,seqReal,nodeReal,memReal,Option.elim,
    cut,setIncl]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨n,_,hn,gw,_⟩ := h
  exact (hD w).mpr ⟨n,hn,gw⟩


def Witness (E : M → M → Prop) (o γ T x w : M) :=
  ∃ n s, E n o ∧ Omega.finiteSeq E γ n w ∧ cut E x n s ∧ node E T n s w

def Longer (E : M → M → Prop) (w v : M) :=
  ∃ n m, graphOn E v n ∧ graphOn E w m ∧ E n m ∧ setIncl E v w

private theorem witnessReal (a b c d e : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret E) α (witnessForm a b c d e) s ↔
      Witness E (s a) (s b) (s c) (s d) (s e) := by
  let _ := Core.interpret E
  simp only [Witness,witnessForm,Core.subset,Core.ball,univClause,existClause,
    Formula.realize_inf,Formula.realize_imp,realGraph,seqReal,nodeReal,memReal,Option.elim,cut,setIncl]

private theorem longerReal (a b : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret E) α (longerForm a b) s ↔ Longer E (s a) (s b) := by
  let _ := Core.interpret E
  simp only [Longer,longerForm,Core.subset,Core.ball,univClause,existClause,
    Formula.realize_inf,Formula.realize_imp,realGraph,memReal,Option.elim,setIncl]

def Decreases (E : M → M → Prop) (o γ T x A ρ : M) :=
  graphOn E ρ A ∧ (∀ w, E w A ↔ Witness E o γ T x w) ∧
    ∀ w v y z, graphValue E ρ w y → graphValue E ρ v z → Longer E w v → E y z

private def decreaseForm : TupleForm 6 :=
  Core.functionGraph 5 4 ⊓
    (Core.univ ((Core.mem none (some 4)).iff
      (witnessForm (some 0) (some 1) (some 2) (some 3) none)) ⊓
    Core.univ (Core.univ (Core.univ (Core.univ
      ((Core.eval (some (some (some (some 5)))) (some (some (some none))) (some none)).imp
        ((Core.eval (some (some (some (some 5)))) (some (some none)) none).imp
          ((longerForm (some (some (some none))) (some (some none))).imp
            (Core.mem (some none) none))))))))

private theorem decreaseReal (s : Fin 6 → M) : Core.satisfies E decreaseForm s ↔
    Decreases E (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) := by
  let _ := Core.interpret E
  simp only [Core.satisfies,decreaseForm,Decreases,univClause,Formula.realize_inf,
    Formula.realize_iff,Formula.realize_imp,realGraph,witnessReal,realEval,longerReal,
    memReal,Option.elim]

theorem Decreases.image {ρ : M} (h : Decreases E o γ T x A ρ)
    {N : Type*} [Nonempty N] {F : N → N → Prop} {j : M → N}
    (elem : SetTheory.elementary E F j) :
    Decreases F (j o) (j γ) (j T) (j x) (j A) (j ρ) :=
  (decreaseReal _).mp ((elem decreaseForm ![o,γ,T,x,A,ρ]).mp ((decreaseReal _).mpr h))

theorem sectionRank (hz : SetTheory.models E Core.ZFC) (ho : Omega.leastInductive E o)
    (tr : tree E o X γ T) (hx : Omega.finiteSeq E X o x)
    (fail : ¬ projects E o X γ T x) :
    ∃ A ρ, Decreases E o γ T x A ρ ∧
      ∀ w y, graphValue E ρ w y → isOrdSet E y := by
  have H := forgetChoice hz
  obtain ⟨A,R,code⟩ := sectionExists H ho γ T x
  obtain ⟨ρ,gr,rk⟩ := rankOfNoChain hz A R (mt (chainIffProjects H ho tr hx code).mp fail)
  have dom {w y} (v : graphValue E ρ w y) := (gr.1.1 w).mpr ⟨y,v⟩
  refine ⟨A,ρ,⟨gr,code.1,?_⟩,fun w y v => (rk w (dom v) y v).1⟩
  intro w v y z a b l
  exact (rk v (dom b) z b).2 w (dom a) ((code.2 w v).mpr ⟨dom a,dom b,l⟩) y a


/-- A sequence of witnesses in transitive stage coordinates. The three
tables code the times, nodes, and images of a given set respectively. -/
structure Track (E : M → M → Prop) (o γ T x t B : M) where
  time : M → M
  stage : M → Set M
  down : ∀ n, E n o → Absolute.Down E (stage n)
  ne : ∀ n, Nonempty (stage n)
  j : ∀ n, M → stage n
  w : ∀ n, stage n
  codes : ∀ r, ∃ I U V, graphOn E I o ∧ graphOn E U o ∧ graphOn E V o ∧
    ∀ n, E n o → graphValue E I n (time n) ∧ graphValue E U n (w n).val ∧
      graphValue E V n (j n r).val
  onBranch : ∀ n, E n o → E (time n) B
  domain : ∀ n, E n o → ∀ a, a ∈ stage n ↔ InternalIteration.Domain E o t (time n) a
  elem : ∀ n, E n o → @SetTheory.elementary M (stage n) _ (ne n) E
    (Absolute.sub E (stage n)) (j n)
  witness : ∀ n, E n o → Witness (Absolute.sub E (stage n))
    (j n o) (j n γ) (j n T) (j n x) (w n)
  idMap : ∀ n, E n o → ∀ a : stage n, Map E o t (time n) (time n) a.val a.val
  step : ∀ n m, E n o → E m o → Next E n m →
    ∃ k : stage n → stage m,
      @SetTheory.elementary _ _ (ne n) (ne m) (Absolute.sub E (stage n))
        (Absolute.sub E (stage m)) k ∧
      (∀ a, k (j n a) = j m a) ∧
      (∀ a, Map E o t (time n) (time m) a.val (k a).val) ∧
      Longer (Absolute.sub E (stage m)) (w m) (k (w n))

private theorem moveValue {N : Type u} [Nonempty N] {F : N → N → Prop}
    {j : M → N} (elem : SetTheory.elementary E F j)
    {f i y} (v : graphValue E f i y) : graphValue F (j f) (j i) (j y) :=
  (graphFormulas F (j ∘ ![f,i,y]) 0 1 2).2.1.mp
    ((elem (Core.eval 0 1 2) ![f,i,y]).mp ((graphFormulas E ![f,i,y] 0 1 2).2.1.mpr v))

private def tagForm : Form (Option (Option (Fin 3))) :=
  Core.exist (Core.exist (Core.exist (Core.exist (
    Core.eval (some (some (some (some (some (some 0)))))) (some (some (some (some (some none)))))
      (some (some (some none))) ⊓
    (Core.eval (some (some (some (some (some (some 1)))))) (some (some (some (some (some none)))))
      (some (some none)) ⊓
    (Core.eval (some (some (some (some (some (some 2)))))) (some (some (some (some (some none)))))
      (some none) ⊓
    (Core.eval (some none) (some (some none)) none ⊓
      Core.pair (some (some (some none))) none (some (some (some (some none)))))))))))

private theorem collectTags (H : modelsZF E) (I U V : M)
    (hi : graphOn E I o) (hu : graphOn E U o) (hv : graphOn E V o)
    (i w r a : M → M)
    (data : ∀ n, E n o → graphValue E I n (i n) ∧ graphValue E U n (w n) ∧
      graphValue E V n (r n) ∧ ∀ y, graphValue E (r n) (w n) y ↔ y = a n) :
    ∃ g, graphOn E g o ∧ ∀ n, E n o → ∀ b y, Tag E g n b y ↔ b = i n ∧ y = a n := by
  let _ := Core.interpret E
  have sem (n) (hn : E n o) (p) : instanceRel E tagForm ![I,U,V] n p ↔
      kuratowski E (i n) (a n) p := by
    obtain ⟨vi,vu,vr,h⟩ := data n hn
    simp only [instanceRel,Core.satisfies,tagForm,existClause,Formula.realize_inf,
      realEval,pairReal,Option.elim]
    constructor
    · rintro ⟨b,z,s,y,vb,vz,vs,vy,hp⟩
      have eb := (hi.1.2 n hn).unique vb vi
      have ez := (hu.1.2 n hn).unique vz vu
      have es := (hv.1.2 n hn).unique vs vr
      subst b z s
      rwa [← (h y).mp vy]
    · exact fun hp => ⟨_,_,_,_,vi,vu,vr,(h _).mpr rfl,hp⟩
  obtain ⟨g,⟨hg,v⟩,_⟩ := exactGraph E H tagForm ![I,U,V] o (by
    intro n hn
    simp only [sem n hn]
    exact pairExists E H _ _)
  refine ⟨g,hg,?_⟩
  intro n hn b y
  obtain ⟨p,hp⟩ := (hg.1.1 n).mp hn
  have k := (sem n hn p).mp ((v n p).mp hp).2
  constructor
  · rintro ⟨q,hq,kq⟩
    exact (pairEquality E H _ _ _ _ _ _ kq k).mp ((hg.1.2 n hn).unique hq hp)
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,hp,k⟩

theorem Track.projects {t B} (hz : SetTheory.models E Core.ZFC)
    (ho : Omega.leastInductive E o) (tr : tree E o X γ T) (hx : Omega.finiteSeq E X o x)
    (track : Track E o γ T x t B) (good : ¬ Bad E o t B) :
    Homogeneity.projects E o X γ T x := by
  by_contra fail
  obtain ⟨D,ρ,dec,_⟩ := sectionRank hz ho tr hx fail
  let (n : M) : Nonempty (track.stage n) := track.ne n
  have moved (n) (hn : E n o) := dec.image (track.elem n hn)
  have vals (n) (hn : E n o) : ∃ y : track.stage n, graphValue
      (Absolute.sub E (track.stage n)) (track.j n ρ) (track.w n) y :=
    ((moved n hn).1.1.1 _).mp (((moved n hn).2.1 _).mpr (track.witness n hn))
  classical
  let a (n) : track.stage n := if h : E n o then (vals n h).choose else track.w n
  have va (n) (hn : E n o) : graphValue (Absolute.sub E (track.stage n))
      (track.j n ρ) (track.w n) (a n) := by
    simp only [a,dite_eq_left hn]
    exact (vals n hn).choose_spec
  obtain ⟨I,U,V,hi,hu,hv,tab⟩ := track.codes ρ
  obtain ⟨g,hg,tags⟩ := collectTags (forgetChoice hz) I U V hi hu hv track.time
    (fun n => (track.w n).val) (fun n => (track.j n ρ).val) (fun n => (a n).val) (by
      intro n hn
      obtain ⟨vi,vu,vr⟩ := tab n hn
      have d := track.down n hn
      have graph := (Absolute.graphIff d _ _).mp (moved n hn).1
      have v := (Absolute.valueIff d _ _ _).mp (va n hn)
      refine ⟨vi,vu,vr,fun y => ⟨fun h => ?_,?_⟩⟩
      · exact (graph.1.2 _ ((graph.1.1 _).mpr ⟨_,v⟩)).unique h v
      · rintro rfl
        exact v)
  apply good
  refine ⟨g,hg,?_,?_⟩
  · intro n hn
    exact ⟨_,_,(tags n hn _ _).mpr ⟨rfl,rfl⟩,track.onBranch n hn,
      (track.domain n hn _).mp (a n).property⟩
  · intro n m i j b c s tb tc
    have dom {l u v} (q : Tag E g l u v) : E l o := by
      obtain ⟨p,hp,_⟩ := q
      exact (hg.1.1 l).mpr ⟨p,hp⟩
    have hn := dom tb
    have hm := dom tc
    obtain ⟨rfl,rfl⟩ := (tags n hn i b).mp tb
    obtain ⟨rfl,rfl⟩ := (tags m hm j c).mp tc
    obtain ⟨k,elem,comm,map,ext⟩ := track.step n m hn hm s
    have v := moveValue elem (va n hn)
    rw [comm] at v
    exact ⟨_,_,_,track.onBranch m hm,map (a n),track.idMap m hm (a m),
      (moved m hm).2.2 _ _ _ _ (va m hm) v ext⟩
end Sections

section Lines
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
variable {M : Type u} [Nonempty M] {W : World M} {P : Data M}
  {A T L L₁ R Γ F x t B D : M} {N : M → Set M} {j : M → M → M → M}
  {H : {C // Hierarchy W C}}

theorem synchronized (ha : assumptions W P A)
    (hx : Omega.finiteSeq W.r P.X P.ω x) {y} (hy : Omega.finiteSeq W.r P.ω P.ω y) :
    ∃ q, sync W P P.ω x y q := by
  have hz := forgetChoice ha.2.2.2.2.2.2.2.1.1.1
  let p : Form (Option (Option (Fin 2))) :=
    Core.exist (Core.exist (
      Core.eval (some (some (some (some 0)))) (some (some (some none))) (some none) ⊓
      (Core.eval (some (some (some (some 1)))) (some (some (some none))) none ⊓
      Core.pair (some none) none (some (some none)))))
  have sem (i z) : instanceRel W.r p ![x,y] i z ↔
      ∃ a b, graphValue W.r x i a ∧ graphValue W.r y i b ∧ kuratowski W.r a b z := by
    let _ := Core.interpret W.r
    simp only [instanceRel,Core.satisfies,p,existClause,FirstOrder.Language.Formula.realize_inf,
      realEval,pairReal,Option.elim]
    rfl
  obtain ⟨q,⟨gq,v⟩,_⟩ := exactGraph W.r hz p ![x,y] P.ω (by
    intro i hi
    obtain ⟨a,va,ua⟩ := hx.1.1.2 i hi
    obtain ⟨b,vb,ub⟩ := hy.1.1.2 i hi
    refine ⟨_,(sem i _).mpr ⟨a,b,va,vb,W.pairs _ _⟩,?_⟩
    intro z h
    obtain ⟨a',b',va',vb',k⟩ := (sem i z).mp h
    rw [ua a' va',ub b' vb'] at k
    exact (pairExists W.r hz a b).unique k (W.pairs a b))
  refine ⟨q,hx,hy,⟨gq,?_⟩,?_⟩
  · intro i z vz
    obtain ⟨a,b,va,vb,hp⟩ := (sem i z).mp ((v i z).mp vz).2
    exact (ha.2.2.2.2.1 z).mpr ⟨a,b,hx.2 i a va,hy.2 i b vb,
      (pairExists W.r hz a b).unique hp (W.pairs a b)⟩
  · intro i hi
    obtain ⟨a,va⟩ := (hx.1.1.1 i).mp hi
    obtain ⟨b,vb⟩ := (hy.1.1.1 i).mp hi
    exact ⟨a,b,va,vb,(v i _).mpr ⟨hi,(sem i _).mpr ⟨a,b,va,vb,W.pairs a b⟩⟩⟩

theorem outcomeOfTracks (ha : assumptions W P A)
    (hr : construction W P H T L L₁ R Γ) (hD : ∀ z, W.r z D ↔ inV W z P.δ)
    (hx : Omega.finiteSeq W.r P.X P.ω x) (hJ : Joined W P T F x t B N j)
    (even : Nonempty (Track W.r P.ω D R x t B))
    (odd : ∀ C f y, Cofinal W.r P.ω t C → Odd W P T C f y →
      ∀ q, sync W P P.ω x y q → Nonempty (Track W.r P.ω P.γ P.S q t C))
    (C : M) (hc : Cofinal W.r P.ω t C) (good : ¬ Bad W.r P.ω t C) :
    Outcome W P A T D R x B C := by
  have params := ha.2.2.2.2.2.2.2.1.1
  rcases hJ.branches C hc with rfl | ⟨f,y,line⟩
  · obtain ⟨V,hV,tr,_⟩ := hr
    have e : V = D := extSet (forgetChoice params.1) fun z => (hV z).trans (hD z).symm
    subst V
    obtain ⟨path⟩ := even
    exact .inl ⟨rfl,hJ.even,path.projects params.1 params.2.1 tr hx good⟩
  · obtain ⟨q,hq⟩ := synchronized ha hx line.real
    obtain ⟨path⟩ := odd C f y hc line q hq
    have proj : projected W P x y :=
      ⟨q,hq,path.projects params.1 params.2.1 params.2.2.2.2.2.1 hq.2.2.1 good⟩
    have mem := (ha.2.2.2.2.2.2.2.2.1 _).mpr ⟨x,y,rfl,proj⟩
    exact .inr ⟨f,y,line,proj,mem,fun h => h.2 y line.real mem⟩

end Lines

section JoinedStages
open InternalEvaluation InternalStages
open private valSub from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
variable {M : Type u} [Nonempty M] {W : World M} {P : Data M}
  {T L R Γ F x t B : M} {N : M → Set M} {j : M → M → M → M}
  (hz : modelsZF W.r)
  (fam : Family W P T L R Γ F N j) (hJ : Joined W P T F x t B N j)

include hz fam hJ

theorem finiteCover {i} (hi : W.r i P.ω) :
    ∃ c a, W.r i a ∧ W.r a P.ω ∧ InternalStages.Result W.r P.ω c a ∧
      Stable W.r P.ω c t a ∧ Node W.r P.ω c i ∧ Same W.r c t i := by
  obtain ⟨n,s,c,a,q,G,hx,e,lt⟩ := hJ.covers i hi
  obtain ⟨cutT,st⟩ := hJ.prefixes n s c a q G hx e
  have ha := (fam.valid s n c a q G e).2.2.2.1.1
  have ord := omegaOrder W.r hz P.ω hJ.nice.1
  have sub := (ord.2 a ha).1 i lt
  refine ⟨c,a,lt,ha,fam.stages s n c a q G e,st,⟨hi,?_⟩,?_⟩
  · rcases (ord.2 i hi).2.2.1 with z | ⟨b,_,suc⟩
    · exact .inl z
    obtain ⟨y,vy⟩ := (cutT.1.1.1 b).mp (sub b ((suc b).mpr (.inr rfl)))
    exact .inr ⟨b,y,suc,vy⟩
  · intro b hb y
    refine ⟨valSub cutT.2,?_⟩
    intro v
    obtain ⟨z,vz⟩ := (cutT.1.1.1 b).mp (sub b hb)
    rwa [(hJ.nice.2.1.1.2 b (ord.1 i hi b hb)).unique v (valSub cutT.2 vz)]

theorem joinedEvaluation {i} (hi : W.r i P.ω) : Evaluated W.r P.ω t i := by
  obtain ⟨c,a,_,_,res,_,node,same⟩ := finiteCover hz fam hJ hi
  exact (res.stable i node t same).2

theorem joinedElementary {b i} (h : Ancestor W.r P.ω t b i) :
    InternalStages.Elementary W.r P.ω t b i := by
  obtain ⟨c,a,lt,ha,res,st,_,_⟩ := finiteCover hz fam hJ h.2.1.1
  have bi := h.2.2.1
  have ba : Le W.r b a := by
    rcases bi with k | rfl
    · exact .inl (((omegaOrder W.r hz P.ω hJ.nice.1).2 a ha).1 i lt b k)
    exact .inl lt
  have atI := st.1 i (.inl lt)
  have sameB : InternalIteration.Domain W.r P.ω c b = InternalIteration.Domain W.r P.ω t b :=
    funext fun z => propext ((st.1 b ba).1 z)
  have sameI : InternalIteration.Domain W.r P.ω c i = InternalIteration.Domain W.r P.ω t i :=
    funext fun z => propext (atI.1 z)
  have sameMap : Map W.r P.ω c b i = Map W.r P.ω t b i :=
    funext fun y => funext fun z => propext ((atI.2.2 b bi).2 y z)
  have el := res.elementary b i ((atI.2.2 b bi).1.mpr h)
  let property (S U : Set M) (g : M → M → Prop) :=
    ∃ (s : S.Nonempty) (u : U.Nonempty) (f : S → U),
      (∀ x y, g x.val y.val ↔ f x = y) ∧
        SetTheory.elementary (stage W.r S s).r (stage W.r U u).r f
  have transfer (S U S' U' : Set M) (g g' : M → M → Prop)
      (es : S = S') (eu : U = U') (eg : g = g') : property S U g → property S' U' g' := by
    subst S' U' g'
    exact id
  exact transfer _ _ _ _ _ _ sameB sameI sameMap el

end JoinedStages

section Coding
open FirstOrder FirstOrder.Language
open private two eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
variable {M : Type u} [Nonempty M] {W : World M} {P : Data M}
  {T L R Γ F x t B : M} {N : M → Set M} {j : M → M → M → M}
  {o : M} {a b : M → M}

omit [Nonempty M] in
def Coded (W : World M) (o : M) (a : M → M) :=
  ∃ g, graphOn W.r g o ∧ ∀ n, W.r n o → graphValue W.r g n (a n)

theorem Coded.const (hz : modelsZF W.r) (o c : M) : Coded W o (fun _ => c) := by
  let p : Form (Option (Option (Fin 1))) := Core.eq none (some (some 0))
  have sem (n y) : instanceRel W.r p (fun _ => c) n y ↔ y = c := Iff.rfl
  obtain ⟨g,⟨hg,v⟩,_⟩ := exactGraph W.r hz p (fun _ => c) o (by
    intro n _
    exact ⟨c,(sem n c).mpr rfl,fun y h => (sem n y).mp h⟩)
  exact ⟨g,hg,fun n hn => (v n _).mpr ⟨hn,(sem n c).mpr rfl⟩⟩

theorem Coded.pair (hz : modelsZF W.r) (ha : Coded W o a) (hb : Coded W o b) :
    Coded W o (fun n => W.pair (a n) (b n)) := by
  obtain ⟨A,hA,vA⟩ := ha
  obtain ⟨D,hD,vD⟩ := hb
  let p : Form (Option (Option (Fin 2))) :=
    Core.exist (Core.exist (
      Core.eval (some (some (some (some 0)))) (some (some (some none))) (some none) ⊓
      (Core.eval (some (some (some (some 1)))) (some (some (some none))) none ⊓
      Core.pair (some none) none (some (some none)))))
  have sem (n) (hn : W.r n o) (z) : instanceRel W.r p ![A,D] n z ↔
      kuratowski W.r (a n) (b n) z := by
    let _ := Core.interpret W.r
    simp only [instanceRel,Core.satisfies,p,existClause,Formula.realize_inf,
      realEval,pairReal,Option.elim]
    constructor
    · rintro ⟨u,v,hu,hv,hp⟩
      rwa [← (hA.1.2 n hn).unique hu (vA n hn),← (hD.1.2 n hn).unique hv (vD n hn)]
    · exact fun h => ⟨_,_,vA n hn,vD n hn,h⟩
  obtain ⟨g,⟨hg,v⟩,_⟩ := exactGraph W.r hz p ![A,D] o (by
    intro n hn
    simp only [sem n hn]
    exact pairExists W.r hz _ _)
  exact ⟨g,hg,fun n hn => (v n _).mpr ⟨hn,(sem n hn _).mpr (W.pairs _ _)⟩⟩

theorem Coded.lookup (hz : modelsZF W.r) (ha : Coded W o a)
    {G d} (hg : graphOn W.r G d)
    (v : ∀ n, W.r n o → graphValue W.r G (a n) (b n)) : Coded W o b := by
  obtain ⟨A,hA,vA⟩ := ha
  let p : Form (Option (Option (Fin 2))) :=
    Core.exist (Core.eval (some (some (some 0))) (some (some none)) none ⊓
      Core.eval (some (some (some 1))) none (some none))
  have sem (n) (hn : W.r n o) (y) : instanceRel W.r p ![A,G] n y ↔
      graphValue W.r G (a n) y := by
    let _ := Core.interpret W.r
    simp only [instanceRel,Core.satisfies,p,existClause,Formula.realize_inf,realEval,Option.elim]
    constructor
    · rintro ⟨z,hz',hy⟩
      rw [← (hA.1.2 n hn).unique hz' (vA n hn)]
      exact hy
    · exact fun h => ⟨_,vA n hn,h⟩
  obtain ⟨g,⟨gr,get⟩,_⟩ := exactGraph W.r hz p ![A,G] o (by
    intro n hn
    simp only [sem n hn]
    exact hg.1.2 _ ((hg.1.1 _).mpr ⟨_,v n hn⟩))
  exact ⟨g,gr,fun n hn => (get n _).mpr ⟨hn,(sem n hn _).mpr (v n hn)⟩⟩

/-- Collect the images of any fixed set, e.g. the rank function, by
one lookup in the simultaneous prefix table at each internal time. -/
theorem joinedImages (hz : modelsZF W.r)
    (fam : Family W P T L R Γ F N j) (hJ : Joined W P T F x t B N j)
    {s time : M → M} (hs : Coded W P.ω s) (ht : Coded W P.ω time)
    (cover : ∀ i, W.r i P.ω → ∃ n c d q G, cut W.r x n (s i) ∧
      Entry W F (s i) n c d q G ∧ Le W.r (time i) d)
    (z r : M) (images : ∀ i, W.r i P.ω → Map W.r P.ω t z (time i) r (b i)) :
    Coded W P.ω b := by
  obtain ⟨u,hu⟩ := two hz r r
  obtain ⟨d,g,hg,tbl⟩ := fam.tables u
  apply Coded.lookup hz (Coded.pair hz hs (Coded.pair hz (Coded.const hz P.ω z)
    (Coded.pair hz ht (Coded.const hz P.ω r)))) hg
  intro i hi
  obtain ⟨n,c,l,q,G,hx,e,le⟩ := cover i hi
  have stable := (hJ.prefixes n (s i) c l q G hx e).2
  have m := images i hi
  exact (tbl _ _).mpr ⟨_,_,_,_,_,_,z,time i,r,e,le,(hu r).mpr (.inl rfl),rfl,
    (((stable.1 _ le).2.2 z m.1.2.2.1).2 r _).mpr m⟩
end Coding

section Transfer
open Absolute
open private restrOfSub from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {S : Set M} [Nonempty S]

theorem witnessDown (H : modelsZF E) (d : Down E S) (hs : modelsZF (sub E S))
    {o γ T x w : S} (gx : graphOn E x.val o.val)
    (h : Witness E o.val γ.val T.val x.val w.val) :
    Witness (sub E S) o γ T x w := by
  obtain ⟨n,s,hn,gw,cs,p,hp,gp,coord⟩ := h
  let N : S := ⟨n,d _ _ hn o.property⟩
  obtain ⟨r,hr,_⟩ := existsRestriction _ hs x N
  have eq : s = r.val := (existsRestriction E H _ _).unique
    (restrOfSub H gx cs.1 cs.2) (restrictionUp d hr)
  subst s
  let P : S := ⟨p,d _ _ hp T.property⟩
  refine ⟨N,r,hn,(finiteIff d γ N w).mpr gw,
    ⟨(graphIff d r N).mpr cs.1,fun z hz => cs.2 z.val hz⟩,
    P,hp,(graphIff d P N).mpr gp,?_⟩
  intro i hi
  obtain ⟨a,b,c,va,vb,vc,k⟩ := coord i.val hi
  let A : S := ⟨a,(valueMem d (f := r) va).2⟩
  let B : S := ⟨b,(valueMem d (f := w) vb).2⟩
  let C : S := ⟨c,(valueMem d (f := P) vc).2⟩
  exact ⟨A,B,C,(valueIff d r i A).mpr va,(valueIff d w i B).mpr vb,
    (valueIff d P i C).mpr vc,pairDown d k⟩

private theorem domainIn (H : modelsZF E) (d : Down E S) (hs : modelsZF (sub E S))
    (v : S) {n} (g : graphOn E v.val n) : n ∈ S := by
  obtain ⟨a,ha,_⟩ := existsDomain _ hs v
  have eq : n = a.val := by
    apply (existsDomain E H v.val).unique g.1.1
    intro i
    constructor
    · intro hi
      let I : S := ⟨i,d _ _ hi a.property⟩
      obtain ⟨y,vy⟩ := (ha I).mp hi
      exact ⟨_,(valueIff d v I y).mp vy⟩
    · rintro ⟨y,vy⟩
      obtain ⟨si,sy⟩ := valueMem d (f := v) vy
      exact (ha ⟨i,si⟩).mpr ⟨⟨y,sy⟩,(valueIff d _ _ _).mpr vy⟩
  exact eq.symm ▸ a.property

theorem longerDown (H : modelsZF E) (d : Down E S) (hs : modelsZF (sub E S))
    {w v : S} (h : Longer E w.val v.val) : Longer (sub E S) w v := by
  obtain ⟨n,m,gv,gw,lt,inc⟩ := h
  let K : S := ⟨m,domainIn H d hs w gw⟩
  let I : S := ⟨n,d _ _ lt K.property⟩
  exact ⟨I,K,(graphIff d v I).mpr gv,(graphIff d w K).mpr gw,lt,fun a ha => inc a.val ha⟩

open FirstOrder FirstOrder.Language in
theorem fullElementary (full : ∀ x, x ∈ S) :
    SetTheory.elementary E (sub E S) (fun x => ⟨x,full x⟩) := by
  let _ := Core.interpret E
  let _ := Core.interpret (sub E S)
  let e : M ≃ S := ⟨fun x => ⟨x,full x⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  let i : M ≃[L] S := ⟨e,(by intro n g; cases g),(by intro n g x; rfl)⟩
  intro n p v
  exact (i.toElementaryEmbedding.map_formula p v).symm
end Transfer

section LineAssembly
open Absolute InternalEvaluation
open private closeZero from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
variable {M : Type u} [Nonempty M] {W : World M} {P : Data M}
  {T L R Γ F x t B : M} {N : M → Set M} {j : M → M → M → M}
  (hz : modelsZF W.r) (fam : Family W P T L R Γ F N j)
  (hJ : Joined W P T F x t B N j)

abbrev At (W : World M) (P : Data M) (t i : M) : Set M :=
  InternalIteration.Domain W.r P.ω t i

include hz fam hJ in
theorem joinedModel {i} (hi : W.r i P.ω) : SetTheory.transitiveModel W.r (At W P t i) Core.ZFC := by
  obtain ⟨c,a,lt,_,res,st,node,_⟩ := finiteCover hz fam hJ hi
  have eq : At W P c i = At W P t i := Set.ext ((st.1 i (.inl lt)).1)
  rw [← eq]
  exact res.models i node

include hz fam hJ in
theorem joinedRoot : ∀ a, a ∈ At W P t (W.num 0) := by
  have h0 := closeZero hz hJ.nice.1.1 W.zero
  obtain ⟨c,a,lt,_,res,st,_,_⟩ := finiteCover hz fam hJ h0
  exact fun z => ((st.1 _ (.inl lt)).1 z).mp (res.root _ W.zero z)

include hz fam hJ in
theorem fromRoot {i} (h : Ancestor W.r P.ω t (W.num 0) i) [Nonempty (At W P t i)] :
    ∃ f : M → At W P t i, SetTheory.elementary W.r (sub W.r (At W P t i)) f ∧
      ∀ a, Map W.r P.ω t (W.num 0) i a (f a).val := by
  obtain ⟨s,w,f,rep,el⟩ := joinedElementary hz fam hJ h
  let _ : Nonempty (At W P t (W.num 0)) := ⟨⟨_,s.choose_spec⟩⟩
  let e : M → At W P t (W.num 0) := fun a => ⟨a,joinedRoot hz fam hJ a⟩
  refine ⟨f ∘ e,?_,fun a => (rep (e a) _).mpr rfl⟩
  intro n p v
  exact (fullElementary (E := W.r) (joinedRoot hz fam hJ) p v).trans (el p (e ∘ v))

/-- Data to verify in ambient coordinates for either line. All conditions
on indices are restricted to the internal natural numbers. -/
structure Line (W : World M) (P : Data M) (F x t C γ Y z : M) where
  time : M → M
  word : M → M
  witness : M → M
  times : Coded W P.ω time
  words : Coded W P.ω word
  witnesses : Coded W P.ω witness
  cover : ∀ i, W.r i P.ω → ∃ n c d q G, cut W.r x n (word i) ∧
    Entry W F (word i) n c d q G ∧ Le W.r (time i) d
  branch : ∀ i, W.r i P.ω → W.r (time i) C
  root : ∀ i, W.r i P.ω → Ancestor W.r P.ω t (W.num 0) (time i)
  member : ∀ i, W.r i P.ω → witness i ∈ At W P t (time i)
  sectionAt : ∀ i, W.r i P.ω → ∀ o g U y,
    Map W.r P.ω t (W.num 0) (time i) P.ω o →
    Map W.r P.ω t (W.num 0) (time i) γ g →
    Map W.r P.ω t (W.num 0) (time i) Y U →
    Map W.r P.ω t (W.num 0) (time i) z y →
    Witness W.r o g U y (witness i)
  extendsAt : ∀ i k, W.r i P.ω → W.r k P.ω → Next W.r i k →
    ∃ a, Map W.r P.ω t (time i) (time k) (witness i) a ∧ Longer W.r (witness k) a

open private realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

theorem moveGraph {E : M → M → Prop} {U : Type u} [Nonempty U] {r : U → U → Prop}
    {e : M → U} (he : SetTheory.elementary E r e) {f n} (hf : graphOn E f n) :
    graphOn r (e f) (e n) :=
  (graphFormulas r (e ∘ ![f,n]) 0 1 0).2.2.1.mp
    ((he (Core.functionGraph 0 1) ![f,n]).mp ((graphFormulas E ![f,n] 0 1 0).2.2.1.mpr hf))

omit [Nonempty M] in
theorem Coded.congr {o} {a b : M → M} (h : Coded W o a)
    (e : ∀ i, W.r i o → a i = b i) : Coded W o b := by
  obtain ⟨g,hg,v⟩ := h
  exact ⟨g,hg,fun i hi => e i hi ▸ v i hi⟩

include hz fam hJ in
theorem assemble {C γ Y z} (gz : graphOn W.r z P.ω) (D : Line W P F x t C γ Y z) :
    Nonempty (Track W.r P.ω γ Y z t C) := by
  classical
  let ix (n : M) := if W.r n P.ω then n else W.num 0
  have nat (n) : W.r (ix n) P.ω := by
    unfold ix
    split
    · assumption
    · exact closeZero hz hJ.nice.1.1 W.zero
  have fix (n) (hn : W.r n P.ω) : ix n = n := ite_eq_left hn
  let time := D.time ∘ ix
  let S (n) := At W P t (time n)
  have root (n) : Ancestor W.r P.ω t (W.num 0) (time n) := D.root _ (nat n)
  have ht (n) := (root n).2.1.1
  let w (n) : S n := ⟨D.witness (ix n),D.member _ (nat n)⟩
  let ne (n) : Nonempty (S n) := ⟨w n⟩
  have model (n) : SetTheory.transitiveModel W.r (S n) Core.ZFC :=
    joinedModel hz fam hJ (ht n)
  have down (n) : Down W.r (S n) := (model n).2.1
  have zf (n) : modelsZF (sub W.r (S n)) := forgetChoice (model n).2.2
  have eval (n) := joinedEvaluation hz fam hJ (ht n)
  choose e he rep using fun n => fromRoot hz fam hJ (root n)
  refine ⟨⟨time,S,fun n _ => down n,ne,e,w,?_,fun n _ => D.branch _ (nat n),
    fun _ _ _ => Iff.rfl,fun n _ => he n,?_,?_,?_⟩⟩
  · intro r
    have tc : Coded W P.ω time := D.times.congr fun n hn => congrArg D.time (fix n hn).symm
    have wc : Coded W P.ω (fun n => (w n).val) :=
      D.witnesses.congr fun n hn => congrArg D.witness (fix n hn).symm
    have cover (i) (hi : W.r i P.ω) := D.cover i hi
    have rc : Coded W P.ω (fun n => (e n r).val) :=
      joinedImages hz fam hJ D.words tc (by
        intro i hi
        unfold time
        rw [Function.comp_apply,fix i hi]
        exact cover i hi) (W.num 0) r (fun n _ => rep n r)
    obtain ⟨I,gi,vi⟩ := tc
    obtain ⟨U,gu,vu⟩ := wc
    obtain ⟨V,gv,vv⟩ := rc
    exact ⟨I,U,V,gi,gu,gv,fun n hn => ⟨vi n hn,vu n hn,vv n hn⟩⟩
  · intro n _
    exact witnessDown hz (down n) (zf n)
      ((graphIff (down n) _ _).mp (moveGraph (he n) gz))
      (D.sectionAt _ (nat n) _ _ _ _ (rep n _) (rep n _) (rep n _) (rep n _))
  · intro n _ a
    exact ((eval n).identity _ (.inr rfl) _ _).mpr ⟨a.property,rfl⟩
  · intro n m hn hm step
    have s : Next W.r (ix n) (ix m) := by rwa [fix n hn,fix m hm]
    obtain ⟨a,ma,ext⟩ := D.extendsAt _ _ (nat n) (nat m) s
    have anc : Ancestor W.r P.ω t (time n) (time m) := ma.1
    obtain ⟨_,_,k,hk,ek⟩ := joinedElementary hz fam hJ anc
    have maps (b : S n) : Map W.r P.ω t (time n) (time m) b.val (k b).val :=
      (hk b _).mpr rfl
    refine ⟨k,ek,?_,maps,?_⟩
    · intro b
      apply Subtype.ext
      apply ((eval m).total _ _ (.inr rfl) (root m) b (joinedRoot hz fam hJ b)).unique _ (rep m b)
      exact ((eval m).compose _ _ _ (.inr rfl) (root n) anc _ _).mpr
        ⟨_,rep n b,maps (e n b)⟩
    · apply longerDown hz (down m) (zf m)
      have eq := ((eval m).total _ _ (.inr rfl) anc _ (w n).property).unique (maps (w n)) ma
      rw [eq]
      exact ext
end LineAssembly

section FixedInputs
open Absolute D01_09c2 InternalOddRound InternalOddImages
variable {M : Type u} [Nonempty M] {W : World M} {P : Data M}
  {T L R Γ F x t B A : M} {N : M → Set M} {j : M → M → M → M}
  (ha : assumptions W P A) (fam : Family W P T L R Γ F N j)
  (hJ : Joined W P T F x t B N j)

omit [Nonempty M] in
theorem stableMap {c a i k z y : M} (st : InternalEvaluation.Stable W.r P.ω c t a)
    (le : Le W.r k a) (h : Map W.r P.ω c i k z y) : Map W.r P.ω t i k z y :=
  (((st.1 _ le).2.2 i h.1.2.2.1).2 z y).mp h

include ha fam hJ in
theorem lowMap {i z} (hi : W.r i P.ω) (hz : inV W z P.θ) :
    ImageAt W P t i z z := by
  obtain ⟨n,s,c,a,q,G,hx,e,lt⟩ := hJ.covers i hi
  obtain ⟨_,_,_,fin,bd,_⟩ := fam.valid _ _ _ _ _ _ e
  obtain ⟨r,hr,lr⟩ := InternalOddImages.rankInside (zf ha) hz
  have ni := InternalFixation.nodeOfLe (zf ha) fin (.inl lt)
  exact stableMap (hJ.prefixes _ _ _ _ _ _ hx e).2 (.inl lt)
    ((boundedFixation ha fin bd).root _ W.zero i ni z r hr (.inl lr))

include ha fam hJ in
theorem inputFixed {i y z} (hi : W.r i P.ω)
    (hz : Omega.finiteSeq W.r P.X P.ω x)
    (h : z = x ∨ sync W P P.ω x y z) :
    ImageAt W P t i P.ω P.ω ∧ ImageAt W P t i z z := by
  have F₀ := zf ha
  have b : bounds W P := ha.2.2.2.2.2.2.2.2.2
  obtain ⟨l,lt,v,_⟩ := b.2.2.2.2.2.2
  have ot := b.2.2.1
  have ow := omegaSmall ha
  have mo := lowMap ha fam hJ hi (ordinalInV F₀ ot ow)
  have model := joinedModel F₀ fam hJ hi
  let S := At W P t i
  have d : Down W.r S := model.2.1
  let _ : Nonempty S := ⟨⟨_,model.1.choose_spec⟩⟩
  obtain ⟨e,el,rep⟩ := fromRoot F₀ fam hJ mo.1
  have fix {a} (m : ImageAt W P t i a a) : (e a).val = a :=
    ((joinedEvaluation F₀ fam hJ hi).total _ _ (.inr rfl) mo.1 a
      (joinedRoot F₀ fam hJ a)).unique (rep a) m
  have en (a) (na : W.r a P.ω) : (e a).val = a :=
    fix (lowMap ha fam hJ hi (ordinalInV F₀ ot ((ord ot).1 _ ow _ na)))
  have ex (a) (ax : W.r a P.X) : (e a).val = a :=
    fix (lowMap ha fam hJ hi (D01_09e1.down F₀ (inVMono F₀ ot lt v) ax))
  have gz : graphOn W.r z P.ω := h.elim (fun eq => eq.symm ▸ hz.1) (fun r => r.2.2.1.1)
  have ge : graphOn W.r (e z).val P.ω := fix mo ▸ (graphIff d _ _).mp (moveGraph el gz)
  have same (k) (nk : W.r k P.ω) (a) (va : graphValue W.r z k a) : (e a).val = a := by
    rcases h with rfl | sy
    · exact ex a (hz.2 _ _ va)
    obtain ⟨u,w,vu,vw,vp⟩ := sy.2.2.2 k nk
    obtain rfl := vals gz va vp
    have kp : kuratowski (sub W.r S) (e u) (e w) (e (W.pair u w)) :=
      (graphFormulas (sub W.r S) (e ∘ ![u,w,W.pair u w]) 0 1 2).1.mp
        ((el (Core.pair 0 1 2) ![u,w,W.pair u w]).mp
          ((graphFormulas W.r ![u,w,W.pair u w] 0 1 2).1.mpr (W.pairs u w)))
    have p := pairUp d kp
    rw [ex u (hz.2 _ _ vu),en w (sy.2.1.2 _ _ vw)] at p
    exact (pairExists W.r F₀ _ _).unique p (W.pairs _ _)
  have incl : setIncl W.r z (e z).val := by
    apply graphSub F₀ gz
    intro k nk a va
    have r := (valueIff d _ _ _).mp (moveValue el va)
    rwa [en k nk,same k nk a va] at r
  have eq : (e z).val = z := cutEq F₀ ge ⟨ge,fun _ => id⟩ ⟨gz,incl⟩
  have rz := rep z
  rw [eq] at rz
  exact ⟨mo,rz⟩
end FixedInputs

section Doubling
open Reflection D01_09c2 InternalOddRound
variable {M : Type u} [Nonempty M] {W : World M} {o n m a b : M}

theorem doubleAgree (F : modelsZF W.r) (ho : Omega.leastInductive W.r o)
    (hn : W.r n o) (hm : W.r m o) (h : Twice W n a) (g : Twice W m b) (le : Le W.r n m) :
    (n = m → a = b) ∧ (Next W.r n m → ∃ c, Next W.r a c ∧ Next W.r c b) := by
  obtain ⟨d,f,nd,gf,fz,fa,uf⟩ := h
  obtain ⟨e,k,me,gk,kz,kb,uk⟩ := g
  let ok (i : M) := Le W.r i n → ∀ x y, graphValue W.r f i x → graphValue W.r k i y → x = y
  have dok : D W.r (fun s : Unit → M => ok (s ())) := by
    unfold ok Le
    have constEq {α : Type} (i : α) : D W.r (fun s => s i = n) :=
      ⟨Fin 2,inferInstance,Core.eq 0 1,![.inl i,.inr n],fun _ => Iff.rfl⟩
    repeat' first | refine dgraph _ _ _ | refine dparam _ _ | refine constEq _ | refine deq _ _ _
                  | apply D.imp | apply D.all | apply dor
  have agree := Factor.Tree.inductionOn F ho ok dok (by
    intro z ez _ x y vx vy
    have eq : z = W.num 0 := setExt F fun i => iff_of_false (ez i) (W.zero i)
    subst z
    exact (vals gf vx fz).trans (vals gk kz vy)) (by
    intro i j _ ij ih jn x y vx vy
    have sub (p q) (hq : W.r q o) (pq : Le W.r p q) : setIncl W.r p q :=
      pq.elim (fun h => (omegaOrder W.r F o ho).2 q hq |>.1 p h) (fun eq => eq ▸ fun _ => id)
    have inn := sub j n hn jn i ((ij i).mpr (.inr rfl))
    have im : W.r i m := by
      rcases le with nm|rfl
      · exact ((omegaOrder W.r F o ho).2 m hm).1 n nm i inn
      exact inn
    obtain ⟨j',r,s,t,ij',vr,rs,st,vt⟩ := uf i inn
    obtain ⟨j'',r',s',t',ij'',vr',rs',st',vt'⟩ := uk i im
    obtain rfl := succEq F ij ij'
    obtain rfl := succEq F ij ij''
    obtain rfl := ih (.inl inn) _ _ vr vr'
    obtain rfl := succEq F rs rs'
    obtain rfl := succEq F st st'
    exact (vals gf vx vt).trans (vals gk vt' vy))
  have eq := agree n hn (.inr rfl) a
  constructor
  · rintro rfl
    exact eq b fa kb
  intro nm
  obtain ⟨j,x,y,z,nj,vx,xy,yz,vz⟩ := uk n ((nm n).mpr (.inr rfl))
  obtain rfl := succEq F nm nj
  obtain rfl := eq _ fa vx
  obtain rfl := vals gk kb vz
  exact ⟨y,xy,yz⟩
end Doubling

section Functions
open Reflection D01_09c2 InternalOddRound
open private restrOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
variable {M : Type u} [Nonempty M] {W : World M} {o : M} {a b c : M → M}

theorem Coded.build (H : modelsZF W.r) {R : M → M → Prop}
    (dr : Def₂ W.r R) (v : ∀ i, W.r i o → R i (a i))
    (uniq : ∀ i, W.r i o → ∀ y, R i y → y = a i) : Coded W o a := by
  obtain ⟨_,p,s,e⟩ := D.binary (R := R) (dr true false)
  obtain ⟨f,⟨gf,vf⟩,_⟩ := exactGraph W.r H p s o (by
    intro i hi
    exact ⟨a i,(e _ _).mpr (v i hi),fun y h => uniq i hi y ((e _ _).mp h)⟩)
  exact ⟨f,gf,fun i hi => (vf i _).mpr ⟨hi,(e _ _).mpr (v i hi)⟩⟩

theorem Coded.bind (H : modelsZF W.r) (h : Coded W o a) {R : M → M → Prop}
    (dr : Def₂ W.r R) (v : ∀ i, W.r i o → R (a i) (b i))
    (uniq : ∀ i, W.r i o → ∀ y, R (a i) y → y = b i) : Coded W o b := by
  obtain ⟨g,hg,vg⟩ := h
  apply Coded.build H (R := fun i y => ∃ x, graphValue W.r g i x ∧ R x y)
  · intro α i y
    apply D.ex
    exact (dgraph g (some i) none).and (dr none (some y))
  · exact fun i hi => ⟨_,vg i hi,v i hi⟩
  · rintro i hi y ⟨x,vx,r⟩
    rw [vals hg vx (vg i hi)] at r
    exact uniq i hi y r

theorem Coded.unpair (H : modelsZF W.r)
    (h : Coded W o (fun i => W.pair (a i) (b i))) : Coded W o a ∧ Coded W o b := by
  constructor
  · apply Coded.bind H h (R := fun p x => ∃ y, p = W.pair x y)
    · intro α p x
      apply D.ex
      exact dpair H (some x) none (some p)
    · exact fun i _ => ⟨_,rfl⟩
    · rintro i _ x ⟨y,e⟩
      exact (pairEq.mp e).1.symm
  · apply Coded.bind H h (R := fun p y => ∃ x, p = W.pair x y)
    · intro α p y
      apply D.ex
      exact dpair H none (some y) (some p)
    · exact fun i _ => ⟨_,rfl⟩
    · rintro i _ y ⟨x,e⟩
      exact (pairEq.mp e).2.symm

theorem Coded.evalAt (H : modelsZF W.r) (h : Coded W o a) (g : Coded W o b)
    (gr : ∀ i, W.r i o → ∃ d, graphOn W.r (a i) d)
    (v : ∀ i, W.r i o → graphValue W.r (a i) (b i) (c i)) : Coded W o c := by
  apply Coded.bind H (Coded.pair H h g)
    (R := fun p y => ∃ f x, p = W.pair f x ∧ graphValue W.r f x y)
  · intro α p y
    apply D.ex
    apply D.ex
    exact (dpair H (some none) none (some (some p))).and
      (graphD W.r (some none) none (some (some y)))
  · exact fun i hi => ⟨_,_,rfl,v i hi⟩
  · rintro i hi y ⟨f,x,e,w⟩
    obtain ⟨rfl,rfl⟩ := pairEq.mp e
    exact vals (gr i hi).choose_spec w (v i hi)

theorem Coded.cuts (H : modelsZF W.r) {x : M} (gx : graphOn W.r x o)
    (h : Coded W o a) (v : ∀ i, W.r i o → cut W.r x (a i) (b i)) : Coded W o b := by
  apply Coded.bind H h (R := cut W.r x)
  · intro α n s
    exact (dCut (0 : Fin 3) 1 2 (W := W)).sub ![.inr x,.inl n,.inl s]
  · exact v
  · exact fun i hi _ y => cutEq H gx y (v i hi)

theorem Coded.next (H : modelsZF W.r) (h : Coded W o a)
    (v : ∀ i, W.r i o → Next W.r (a i) (b i)) : Coded W o b :=
  Coded.bind H h (R := Next W.r) (fun i j => dSucc i j) v
    (fun i hi _ y => succEq H y (v i hi))

theorem Coded.double (H : modelsZF W.r) (ho : Omega.leastInductive W.r o) (h : Coded W o a)
    (nat : ∀ i, W.r i o → W.r (a i) o)
    (v : ∀ i, W.r i o → Twice W (a i) (b i)) : Coded W o b :=
  Coded.bind H h (R := Twice W) (fun i j => InternalOddDefinability.dTwice i j) v
    (fun i hi _ y => (doubleAgree H ho (nat i hi) (nat i hi) y (v i hi) (.inr rfl)).1 rfl)

theorem prefixAt {P : Data M} {T L R Γ F x n : M}
    {N : M → Set M} {j : M → M → M → M}
    (H : modelsZF W.r) (ho : Omega.leastInductive W.r P.ω)
    (fam : Family W P T L R Γ F N j) (hx : Omega.finiteSeq W.r P.X P.ω x)
    (hn : W.r n P.ω) :
    ∃ s c a q G, cut W.r x n s ∧ Entry W F s n c a q G := by
  obtain ⟨s,r,_⟩ := existsRestriction W.r H x n
  have gs := restrOn H hx.1 ((omegaOrder W.r H _ ho).1 n hn) r
  have sub : setIncl W.r s x := fun z hz => ((r z).mp hz).1
  obtain ⟨c,a,q,G,e⟩ := fam.total s n hn ⟨gs,fun _ _ v => hx.2 _ _ (gvSub sub v)⟩
  exact ⟨s,c,a,q,G,⟨gs,sub⟩,e⟩

theorem entryCodes {P : Data M} {T L R Γ F x : M}
    {N : M → Set M} {j : M → M → M → M} {s n q G : M → M}
    (H : modelsZF W.r) (fam : Family W P T L R Γ F N j)
    (hx : Omega.finiteSeq W.r P.X P.ω x) (hn : Coded W P.ω n)
    (data : ∀ i, W.r i P.ω → cut W.r x (n i) (s i) ∧
      Entry W F (s i) (n i) (c i) (a i) (q i) (G i)) :
    Coded W P.ω s ∧ Coded W P.ω a ∧ Coded W P.ω q ∧ Coded W P.ω G := by
  have hs := Coded.cuts H hx.1 hn (b := s) fun i hi => (data i hi).1
  have keyCode := Coded.lookup H hs fam.graph.choose_spec.1
    (b := fun i => key W (n i) (s i) (c i) (a i) (q i) (G i)) fun i hi => (data i hi).2
  unfold key at keyCode
  have tailCode := (Coded.unpair H (Coded.unpair H (Coded.unpair H keyCode).2).2).2
  exact ⟨hs,(Coded.unpair H tailCode).1,Coded.unpair H (Coded.unpair H tailCode).2⟩
end Functions

section OddPath
open D01_09c2 InternalOddRound
variable {M : Type u} [Nonempty M] {W : World M} {P : Data M}
  {T L R Γ F x t B A C f y z : M} {N : M → Set M} {j : M → M → M → M}
  (ha : assumptions W P A) (ls : listing W P T) (fam : Family W P T L R Γ F N j)
  (hJ : Joined W P T F x t B N j) (line : Odd W P T C f y)
  (sz : sync W P P.ω x y z)

structure OddRow (W : World M) (P : Data M) (T F x z f i n m s c d q G a o g : M) : Prop where
  index : graphValue W.r f i n
  next : Next W.r n m
  word : cut W.r x m s
  entry : Entry W F s m c d q G
  twice : Twice W n a
  time : Next W.r a o
  bound : W.r o d
  value : graphValue W.r G n g
  sectionAt : ∃ v u, graphValue W.r T n u ∧ Section W P c o i v u g ∧
    Branch W P T c G n a o i u g ∧
    ∀ p, sync W P i v u p → cut W.r z i p

include ha ls fam line sz in
theorem getOddRow (i) (hi : W.r i P.ω) :
    ∃ n m s c d q G a o g, OddRow W P T F x z f i n m s c d q G a o g := by
  have H := zf ha
  have ho := D01_09e1.omega ha
  obtain ⟨n,vn⟩ := (line.indices.1.1.1 i).mp hi
  obtain ⟨m,hm,nm⟩ := ho.1.2 n (line.indices.2 _ _ vn)
  obtain ⟨s,c,d,q,G,cx,e⟩ := prefixAt H ho fam sz.1 hm
  have pr := fam.valid _ _ _ _ _ _ e
  obtain ⟨a,o,_,k,v,u,g,_,_,_,_,_,_,_,_,_,tw,ao,_,pos,vg,_,_,_,_,_,sec,br,_,
    ⟨b,ac,_⟩,_⟩ := pr.2.2.2.2.2.2.2.2 n ((nm n).mpr (.inr rfl))
  obtain ⟨u',vu',gu',cu⟩ := line.lengths i n vn
  obtain ⟨vu,gu,_,_,cv⟩ := pos
  obtain rfl := vals ls.1 vu vu'
  obtain rfl := domainEq H gu'.1 gu.1
  obtain ⟨p,_,_,vp,_⟩ := ac
  have od := (pr.2.2.2.1.2.2.1.1.1 o).mpr ⟨p,vp⟩
  refine ⟨n,m,s,c,d,q,G,a,o,g,vn,nm,cx,e,tw,ao,od,vg,v,u,vu,sec,br,?_⟩
  intro p sp
  exact ⟨sp.2.2.1.1,syncSub H sp sz (fun _ h => cx.2 _ (cv.2 _ h)) cu.2
    ((omegaOrder W.r H _ ho).1 _ hi)⟩

theorem nestedWords {s r i k : M} (H : modelsZF W.r)
    (hx : graphOn W.r x P.ω) (ho : Omega.leastInductive W.r P.ω)
    (hk : W.r k P.ω) (a : cut W.r x i s) (b : cut W.r x k r) (ik : Le W.r i k) :
    setIncl W.r s r := by
  apply graphSub H a.1
  intro j ji y vy
  have jk := ik.elim (fun l => ((omegaOrder W.r H _ ho).2 _ hk).1 i l j ji)
    (fun e => e ▸ ji)
  obtain ⟨v,vv⟩ := (b.1.1.1 j).mp jk
  rwa [vals hx (gvSub a.2 vy) (gvSub b.2 vv)]

include ha ls fam hJ line sz in
theorem oddStep {i n m s c d q G a o g k N' m' s' c' d' q' G' a' o' g' : M}
    (u : OddRow W P T F x z f i n m s c d q G a o g)
    (v : OddRow W P T F x z f k N' m' s' c' d' q' G' a' o' g')
    (ik : Next W.r i k) :
    ∃ w, Map W.r P.ω t o o' g w ∧ Longer W.r g' w := by
  have H := zf ha
  have ho := D01_09e1.omega ha
  have lt := line.increasing i k n N' ((ik i).mpr (.inr rfl)) u.index v.index
  have nn := line.indices.2 _ _ u.index
  have nk := line.indices.2 _ _ v.index
  have pr := fam.valid _ _ _ _ _ _ v.entry
  have mm := InternalFixation.nextBound H ho pr.1 ((v.next n).mpr (.inl lt)) u.next
  have sub := nestedWords H sz.1.1 ho pr.1 u.word v.word mm
  have gG := (fam.agree _ _ _ _ _ _ _ _ _ _ _ _ u.entry v.entry sub).2.2.2.2.1.2
  obtain ⟨_,r,vr,sec,br,_⟩ := v.sectionAt
  obtain ⟨j,h,b,p,w,⟨_,hk,⟨r',vr',cc⟩,l,tw,lb⟩,_,vp,map,cutw⟩ :=
    br.2 (fun eq => W.zero n (eq ▸ lt))
  obtain rfl := uniquePred H ik hk
  obtain ⟨r₁,r₂,v₁,v₂,cu⟩ := line.previous i k n N' ik u.index v.index
  obtain rfl := vals ls.1 vr v₁
  obtain ⟨_,_,ru,⟨_,_,_,_,_,_,_,su,_⟩,_,_⟩ := u.sectionAt
  obtain ⟨_,_,_,_,_,_,sr,_⟩ := sec.2
  obtain rfl := cutEq H sr.2.1.1 cc cu
  obtain rfl := (ls.2.2.1 r' ⟨i,(line.indices.1.1.1 i).mpr ⟨_,u.index⟩,
    by rw [← vals ls.1 ru v₂]; exact su.2.1⟩).unique v₂ vr'
  obtain rfl := (doubleAgree H ho nn nn u.twice tw (.inr rfl)).1 rfl
  obtain rfl := succEq H u.time lb
  obtain rfl := vals pr.2.2.2.2.2.2.1 (gvSub gG u.value) vp
  obtain ⟨_,_,_,_,_,gg,_,_⟩ := sec.2
  exact ⟨w,stableMap (hJ.prefixes _ _ _ _ _ _ v.word v.entry).2 (.inl v.bound) map,
    i,k,cutw.1,gg.1,(ik i).mpr (.inr rfl),cutw.2⟩

include ha fam hJ in
theorem rootUnique {i r u v} (a : ImageAt W P t i r u) (b : ImageAt W P t i r v) :
    u = v :=
  ((joinedEvaluation (zf ha) fam hJ a.1.2.1.1).total _ _ (.inr rfl) a.1 r
    (joinedRoot (zf ha) fam hJ r)).unique a b

include ha ls fam hJ line sz in
theorem oddTrack : Nonempty (Track W.r P.ω P.γ P.S z t C) := by
  classical
  have H := zf ha
  have ho := D01_09e1.omega ha
  choose! n m s c d q G a o g row using getOddRow ha ls fam line sz
  have nat (i) (hi : W.r i P.ω) := line.indices.2 _ _ (row i hi).index
  have cn : Coded W P.ω n := ⟨f,line.indices.1,fun i hi => (row i hi).index⟩
  have cm := Coded.next H cn (b := m) fun i hi => (row i hi).next
  have ca := Coded.double H ho cn nat (b := a) fun i hi => (row i hi).twice
  have co := Coded.next H ca (b := o) fun i hi => (row i hi).time
  obtain ⟨cs,_,_,cg⟩ := entryCodes H fam sz.1 cm (s := s) (c := c) (a := d) (q := q)
    (G := G) fun i hi => ⟨(row i hi).word,(row i hi).entry⟩
  have cv := Coded.evalAt H cg cn (c := g)
    (fun i hi => ⟨_,(fam.valid _ _ _ _ _ _ (row i hi).entry).2.2.2.2.2.2.1⟩)
    (fun i hi => (row i hi).value)
  have st (i) (hi : W.r i P.ω) :=
    (hJ.prefixes _ _ _ _ _ _ (row i hi).word (row i hi).entry).2
  have fixed (i) (hi : W.r i P.ω) :=
    inputFixed ha fam hJ (y := y) (z := z) ((omegaOrder W.r H _ ho).1 _
      (fam.valid _ _ _ _ _ _ (row i hi).entry).2.2.2.1.1 _ (row i hi).bound) sz.1 (.inr sz)
  apply assemble H fam hJ sz.2.2.1.1
  refine ⟨o,s,g,co,cs,cv,?_,?_,fun i hi => (fixed i hi).1.1,?_,?_,?_⟩
  · exact fun i hi => ⟨_,_,_,_,_,(row i hi).word,(row i hi).entry,.inl (row i hi).bound⟩
  · exact fun i hi => (line.range _).mpr (.inr ⟨i,_,_,(row i hi).index,
      (row i hi).twice,(row i hi).time⟩)
  · intro i hi
    obtain ⟨_,_,_,sec,_⟩ := (row i hi).sectionAt
    exact (((st i hi).1 _ (.inl (row i hi).bound)).1 _).mp sec.1
  · intro i hi w r U u mw mr mU mu
    obtain ⟨_,_,_,⟨_,S,D,p,ms,md,gg,sp,nd⟩,_,cp⟩ := (row i hi).sectionAt
    have le : Le W.r (o i) (d i) := .inl (row i hi).bound
    rw [rootUnique ha fam hJ mw (fixed i hi).1,rootUnique ha fam hJ mu (fixed i hi).2,
      rootUnique ha fam hJ mr (stableMap (st i hi) le md),
      rootUnique ha fam hJ mU (stableMap (st i hi) le ms)]
    exact ⟨i,p,hi,gg,cp _ sp,nd⟩
  · exact fun i k hi hk ik => oddStep ha ls fam hJ line sz (row i hi) (row k hk) ik
end OddPath

section EvenData
open Reflection D01_09c2 InternalOddRound
variable {M : Type u} [Nonempty M] {W : World M} {P : Data M}
  {T L R Γ F x t B A n s c a q G w : M} {N : M → Set M} {j : M → M → M → M}

def Seconds (W : World M) (q n w : M) : Prop :=
  graphOn W.r w n ∧ ∀ i, W.r i n → ∃ x y, graphValue W.r q i (W.pair x y) ∧
    graphValue W.r w i y

theorem secondsExist (H : modelsZF W.r) (pr : Prefix W P T L R Γ n s c a q G) :
    ∃ w, Seconds W q n w := by
  let r (i y) := ∃ x z, z = W.pair x y ∧ graphValue W.r q i z
  have dr : Def₂ W.r r := by
    intro α i y
    unfold r
    apply D.ex
    apply D.ex
    exact (dpair H (some none) (some (some y)) none).and (dgraph q (some (some i)) none)
  have total (i) (hi : W.r i n) : ∃! y, r i y := by
    obtain ⟨_,_,_,_,_,_,_,x,y,_,_,_,_,_,_,_,_,_,_,_,_,_,v,_⟩ := pr.2.2.2.2.2.2.2.2 i hi
    refine ⟨y,⟨x,_,rfl,v⟩,?_⟩
    rintro y' ⟨x',_,rfl,v'⟩
    exact (pairEq.mp (vals pr.2.2.2.2.2.1 v' v)).2
  obtain ⟨_,p,b,e⟩ := D.binary (R := r) (dr true false)
  obtain ⟨w,⟨gw,vw⟩,_⟩ := exactGraph W.r H p b n (by
    intro i hi
    simp only [e]
    exact total i hi)
  refine ⟨w,gw,?_⟩
  intro i hi
  obtain ⟨y,vy⟩ := (gw.1.1 _).mp hi
  obtain ⟨x,_,rfl,v⟩ := (e i y).mp ((vw i y).mp vy).2
  exact ⟨x,y,v,vy⟩

theorem secondsUnique {v} (H : modelsZF W.r) (gq : graphOn W.r q n)
    (h : Seconds W q n w) (k : Seconds W q n v) : w = v := by
  have sub : setIncl W.r w v := by
    apply graphSub H h.1
    intro i hi y vy
    obtain ⟨_,_,a,b⟩ := h.2 i hi
    obtain ⟨_,_,c,d⟩ := k.2 i hi
    rwa [vals h.1 vy b,(pairEq.mp (vals gq a c)).2]
  exact cutEq H k.1 ⟨h.1,sub⟩ ⟨k.1,fun _ => id⟩

theorem secondsCode (H : modelsZF W.r) {Q V : M → M}
    (cq : Coded W P.ω Q) (gq : ∀ i, W.r i P.ω → graphOn W.r (Q i) i)
    (hv : ∀ i, W.r i P.ω → Seconds W (Q i) i (V i)) : Coded W P.ω V := by
  obtain ⟨g,hg,vg⟩ := cq
  apply Coded.build H (R := fun i v => ∃ q, graphValue W.r g i q ∧ Seconds W q i v)
  · intro α i v
    unfold Seconds
    have d {β : Type} (f j x y : β) :
        D W.r (fun s => graphValue W.r (s f) (s j) (W.pair (s x) (s y))) := by
      apply dTermValue f j
      intro γ σ z
      exact dpair H (σ x) (σ y) z
    repeat' first | refine dGraph _ _ | refine dgraph _ _ _ | refine d _ _ _ _
                  | refine graphD _ _ _ _ | refine D.mem _ _ _
                  | apply D.ex | apply D.all | apply D.and | apply D.imp
  · exact fun i hi => ⟨_,vg i hi,hv i hi⟩
  · rintro i hi v ⟨q,vq,h⟩
    rw [vals hg vq (vg i hi)] at h
    exact secondsUnique H (gq i hi) h (hv i hi)

theorem evenFix (H : modelsZF W.r) (pr : Prefix W P T L R Γ n s c a q G)
    (hw : Seconds W q n w) {i y} (vy : graphValue W.r w i y) :
    ∃ e, Map W.r P.ω c e a y y := by
  have hi := (hw.1.1.1 i).mpr ⟨_,vy⟩
  obtain ⟨_,o,e,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,oe,_,_,_,vq,_,_,_,_,_,_,
    ⟨_,⟨p,_,_,vp,_⟩,_⟩,_,_,fix⟩ := pr.2.2.2.2.2.2.2.2 i hi
  obtain ⟨_,_,v,u⟩ := hw.2 i hi
  rw [vals hw.1 vy u,(pairEq.mp (vals pr.2.2.2.2.2.1 v vq)).2]
  have fin := pr.2.2.2.1
  have oa := (fin.2.2.1.1.1 o).mpr ⟨p,vp⟩
  exact ⟨e,fix n a pr.1 pr.2.2.1 (InternalFixation.nodeOfLe H fin (.inr rfl))
    (InternalFixation.nextBound H fin.2.1 fin.1 oa oe)⟩

omit [Nonempty M] in
theorem mapTarget {i k r y : M} (m : Map W.r P.ω c i k r y) :
    y ∈ At W P c k := by
  obtain ⟨_,_,_,_,_,_,v,h,_⟩ := m
  exact h k y v

theorem secondsMember {L₁ : M} (ha : assumptions W P A)
    {K : {C // Hierarchy W C}} (hl : indiscernibles W P K L L₁)
    (fam : Family W P T L R Γ F N j) (hJ : Joined W P T F x t B N j)
    (cx : cut W.r x n s) (e : Entry W F s n c a q G) (hw : Seconds W q n w) :
    w ∈ At W P t a := by
  have pr := fam.valid _ _ _ _ _ _ e
  have nd := InternalFixation.nodeOfLe (zf ha) pr.2.2.2.1 (.inr rfl)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,dom,_⟩ := hl
  apply (((hJ.prefixes _ _ _ _ _ _ cx e).2.1 a (.inr rfl)).1 _).mp
  apply (fam.stages _ _ _ _ _ _ e).closed _ nd _ (wordLength ha pr.1 dom) _ hw.1
  intro i y v
  exact mapTarget (evenFix (zf ha) pr hw v).choose_spec
end EvenData

section EvenSection
open FirstOrder FirstOrder.Language Absolute InternalOddRound D01_09c2
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
variable {M : Type u} [Nonempty M] {W : World M} {P : Data M}
  {T L R Γ F x t B A n s c a q G w D : M} {N : M → Set M} {j : M → M → M → M}

private def alphabetForm : TupleForm 2 :=
  Core.ball 0 (Core.univ (Core.univ
    ((Core.eval (some (some none)) (some none) none).imp
      (Core.univ (Core.univ ((Core.pair (some none) none (some (some none))).imp
        (Core.mem none (some (some (some (some (some 1))))))))))))

private theorem alphabetReal {E : M → M → Prop} (s : Fin 2 → M) :
    Core.satisfies E alphabetForm s ↔
    ∀ q, E q (s 0) → ∀ i z, graphValue E q i z →
      ∀ x y, kuratowski E x y z → E y (s 1) := by
  let _ := Core.interpret E
  simp only [Core.satisfies,alphabetForm,Core.ball,univClause,Formula.realize_imp,
    realEval,pairReal,memReal,Option.elim]

variable (ha : assumptions W P A) (fam : Family W P T L R Γ F N j)
  (hJ : Joined W P T F x t B N j)

include ha fam hJ in
theorem movedLetter {U d i y v} (tr : tree W.r P.ω P.X D R)
    (mr : ImageAt W P t a R U) (md : ImageAt W P t a D d)
    (hq : W.r q U) (val : graphValue W.r q i (W.pair v y)) : W.r y d := by
  have H := zf ha
  have hi := mr.1.2.1.1
  let S := At W P t a
  have down : Down W.r S := (joinedModel H fam hJ hi).2.1
  let _ : Nonempty S := ⟨⟨U,mapTarget mr⟩⟩
  obtain ⟨e,el,rep⟩ := fromRoot H fam hJ mr.1
  have alph : Core.satisfies W.r alphabetForm ![R,D] := by
    apply (alphabetReal _).mpr
    intro p hp i z vz x y xy
    obtain ⟨_,_,_,h⟩ := tr.1 p hp
    obtain ⟨_,_,_,hd,pair⟩ := h _ _ vz
    obtain ⟨_,rfl⟩ := (pairEquality W.r H _ _ _ _ _ _ xy pair).mp rfl
    exact hd
  have moved := (alphabetReal _).mp ((el alphabetForm ![R,D]).mp alph)
  have m : W.r q (e R).val := by rwa [rootUnique ha fam hJ (rep R) mr]
  let Q : S := ⟨q,down q _ m (e R).property⟩
  have pair := W.pairs v y
  obtain ⟨mi,mp⟩ := valueMem down (f := Q) val
  obtain ⟨mv,my⟩ := components down mp pair
  let I : S := ⟨i,mi⟩
  let Z : S := ⟨_,mp⟩
  let V : S := ⟨v,mv⟩
  let Y : S := ⟨y,my⟩
  rw [← rootUnique ha fam hJ (rep D) md]
  exact moved Q m I Z ((valueIff down Q I Z).mpr val) V Y (pairDown down pair)

include ha fam hJ in
theorem evenWitness {o d U u} (tr : tree W.r P.ω P.X D R)
    (hx : Omega.finiteSeq W.r P.X P.ω x) (cx : cut W.r x n s)
    (e : Entry W F s n c a q G) (hw : Seconds W q n w)
    (mo : ImageAt W P t a P.ω o) (md : ImageAt W P t a D d)
    (mr : ImageAt W P t a R U) (mu : ImageAt W P t a x u) :
    Witness W.r o d U u w := by
  have pr := fam.valid _ _ _ _ _ _ e
  have fix := inputFixed ha fam hJ (y := x) pr.2.2.2.1.1 hx (.inl rfl)
  obtain ⟨_,mY,mem⟩ := pr.2.2.2.2.2.2.2.1
  have m := stableMap (hJ.prefixes _ _ _ _ _ _ cx e).2 (.inr rfl) mY
  rw [rootUnique ha fam hJ mo fix.1,rootUnique ha fam hJ mu fix.2,
    rootUnique ha fam hJ mr m]
  refine ⟨n,s,pr.1,⟨hw.1,?_⟩,cx,q,mem,pr.2.2.2.2.2.1,?_⟩
  · intro i y v
    obtain ⟨_,_,vq,vy⟩ := hw.2 i ((hw.1.1.1 i).mpr ⟨_,v⟩)
    rw [vals hw.1 v vy]
    exact movedLetter ha fam hJ tr m md mem vq
  · intro i hi
    obtain ⟨_,_,_,_,_,_,_,r,y,_,_,_,_,_,_,_,_,_,_,_,_,vs,vq,_⟩ := pr.2.2.2.2.2.2.2.2 i hi
    obtain ⟨_,_,vp,vy⟩ := hw.2 i hi
    rw [← (pairEq.mp (vals pr.2.2.2.2.2.1 vq vp)).2] at vy
    exact ⟨r,y,_,vs,vy,vq,W.pairs _ _⟩
end EvenSection

section EvenPath
open Absolute InternalOddRound D01_09c2
variable {M : Type u} [Nonempty M] {W : World M} {P : Data M}
  {T L L₁ R Γ F x t B A D : M} {N : M → Set M} {j : M → M → M → M}
  {K : {C // Hierarchy W C}}
  (ha : assumptions W P A) (hl : indiscernibles W P K L L₁)
  (fam : Family W P T L R Γ F N j) (hJ : Joined W P T F x t B N j)
  (hx : Omega.finiteSeq W.r P.X P.ω x)

include ha fam hJ in
theorem fixedBetween {a b e y} (ab : Ancestor W.r P.ω t a b)
    (ea : Map W.r P.ω t e a y y) (eb : Map W.r P.ω t e b y y) :
    Map W.r P.ω t a b y y := by
  have ev := joinedEvaluation (zf ha) fam hJ ab.2.1.1
  obtain ⟨z,v,w⟩ := (ev.compose _ _ _ (.inr rfl) ea.1 ab _ _).mp eb
  obtain ⟨_,_,_,_,_,src,_,dom,_⟩ := id (show Map W.r P.ω t e a y y from ea)
  obtain rfl := (ev.total e a ab.2.2.1 ea.1 _ (dom _ _ src)).unique ea v
  exact w

include ha fam hJ in
theorem fixedWord {a b i w} (ab : Ancestor W.r P.ω t a b)
    (hi : W.r i P.ω) (mw : w ∈ At W P t a) (gw : graphOn W.r w i)
    (values : ∀ k y, graphValue W.r w k y → Map W.r P.ω t a b y y) :
    Map W.r P.ω t a b w w := by
  have H := zf ha
  have bo := InternalOddImages.omegaSmall ha
  have bd : bounds W P := ha.2.2.2.2.2.2.2.2.2
  have fixed (k) (hk : W.r k P.ω) : Map W.r P.ω t a b k k := by
    have small := ordinalInV H bd.2.2.1 ((ord bd.2.2.1).1 _ bo _ hk)
    exact fixedBetween ha fam hJ ab (lowMap ha fam hJ ab.1.1 small)
      (lowMap ha fam hJ ab.2.1.1 small)
  let S := At W P t a
  let U := At W P t b
  obtain ⟨s,u,e,rep,el⟩ := joinedElementary H fam hJ ab
  let _ : Nonempty S := ⟨⟨_,s.choose_spec⟩⟩
  let _ : Nonempty U := ⟨⟨_,u.choose_spec⟩⟩
  have ds : Down W.r S := (joinedModel H fam hJ ab.1.1).2.1
  have du : Down W.r U := (joinedModel H fam hJ ab.2.1.1).2.1
  have eq (z : S) (h : Map W.r P.ω t a b z.val z.val) : (e z).val = z.val :=
    congrArg Subtype.val ((rep z ⟨_,mapTarget h⟩).mp h)
  let V : S := ⟨_,mw⟩
  let I : S := ⟨i,domainIn H ds (forgetChoice (joinedModel H fam hJ ab.1.1).2.2) V gw⟩
  have moved : graphOn W.r (e V).val i := by
    have g := (graphIff du _ _).mp (moveGraph el ((graphIff ds V I).mpr gw))
    rw [eq I (fixed i hi)] at g
    exact g
  have subw : setIncl W.r w (e V).val := by
    apply graphSub H gw
    intro k hk y v
    obtain ⟨mk,my⟩ := valueMem ds (f := V) v
    let K : S := ⟨k,mk⟩
    let Y : S := ⟨y,my⟩
    have r := (valueIff du _ _ _).mp (moveValue el ((valueIff ds V K Y).mpr v))
    rw [eq K (fixed k ((omegaOrder W.r H _ (D01_09e1.omega ha)).1 _ hi _ hk)),
      eq Y (values k y v)] at r
    exact r
  have same : (e V).val = w := cutEq H moved ⟨moved,fun _ => id⟩ ⟨gw,subw⟩
  have map := (rep V (e V)).mpr rfl
  rw [same] at map
  exact map

include ha hl fam hJ hx in
theorem evenStep {i k s c a q G w s' c' b q' G' w' : M}
    (cx : cut W.r x i s) (e : Entry W F s i c a q G) (hw : Seconds W q i w)
    (cx' : cut W.r x k s') (e' : Entry W F s' k c' b q' G') (hw' : Seconds W q' k w')
    (ik : Next W.r i k) :
    ∃ v, Map W.r P.ω t a b w v ∧ Longer W.r w' v := by
  have H := zf ha
  have ho := D01_09e1.omega ha
  have pr := fam.valid _ _ _ _ _ _ e
  have pk := fam.valid _ _ _ _ _ _ e'
  have lt := (ik i).mpr (.inr rfl)
  have ss := nestedWords H hx.1 ho pk.1 cx cx' (.inl lt)
  obtain ⟨_,le,_,cq,_,_⟩ := fam.agree _ _ _ _ _ _ _ _ _ _ _ _ e e' ss
  have st := (hJ.prefixes _ _ _ _ _ _ cx' e').2
  have anc := (fam.maps _ _ _ _ _ _ _ _ _ _ _ _ e e' ss).1
  have ab := (((st.1 b (.inr rfl)).2.2 a le).1).mp anc
  have gg := pk.2.2.2.2.2.1
  have subw : setIncl W.r w w' := by
    apply graphSub H hw.1
    intro r ri y v
    obtain ⟨_,_,vq,vy⟩ := hw.2 r ri
    obtain ⟨_,_,vq',vy'⟩ := hw'.2 r ((ik r).mpr (.inl ri))
    rwa [vals hw.1 v vy,(pairEq.mp (vals gg (gvSub cq.2 vq) vq')).2]
  refine ⟨w,fixedWord ha fam hJ ab pr.1 (secondsMember ha hl fam hJ cx e hw) hw.1 ?_,
    i,k,hw.1,hw'.1,lt,subw⟩
  intro r y v
  have ri := (hw.1.1.1 r).mpr ⟨_,v⟩
  obtain ⟨d₀,o,l,_,_,_,_,_,_,_,_,_,_,_,_,_,tw₀,do₀,ol,_,_,_,vq,_,_,_,_,_,_,
    ⟨_,⟨p,_,_,vp,_⟩,_⟩,_,_,fix⟩ := pr.2.2.2.2.2.2.2.2 r ri
  obtain ⟨_,_,vv,vy⟩ := hw.2 r ri
  rw [vals hw.1 v vy,(pairEq.mp (vals pr.2.2.2.2.2.1 vv vq)).2]
  have fin := pr.2.2.2.1
  have oa := (fin.2.2.1.1.1 o).mpr ⟨p,vp⟩
  have la := InternalFixation.nextBound H ho fin.1 oa ol
  have lb : Le W.r l b := by
    rcases le with h|rfl
    · exact .inl (la.elim (fun h' => ((omegaOrder W.r H _ ho).2 b pk.2.2.2.1.1).1 _ h _ h')
        (fun eq => eq.symm ▸ h))
    exact la
  have ma := fix i a pr.1 pr.2.2.1 (InternalFixation.nodeOfLe H fin (.inr rfl)) la
  -- The longer prefix carries the same record at r.
  obtain ⟨d',o',l',_,_,_,_,_,_,_,_,_,_,_,_,_,tw',do',ol',_,_,_,vq',_,_,_,_,_,_,_,_,_,fix'⟩ :=
    pk.2.2.2.2.2.2.2.2 r ((ik r).mpr (.inl ri))
  have same := (pairEq.mp (vals gg (gvSub cq.2 vq) vq')).2
  have mb := fix' k b pk.1 pk.2.2.1 (InternalFixation.nodeOfLe H pk.2.2.2.1 (.inr rfl))
  have rn := (omegaOrder W.r H _ ho).1 i pr.1 r ri
  -- Identify the starting time using uniqueness of the doubling recursion.
  have eqd := (doubleAgree H ho rn rn tw₀ tw' (.inr rfl)).1 rfl
  subst d'
  have eqo := succEq H do₀ do'
  subst o'
  have eql := succEq H ol ol'
  subst l'
  exact fixedBetween ha fam hJ ab
    (stableMap (hJ.prefixes _ _ _ _ _ _ cx e).2 (.inr rfl) ma)
    (stableMap st (.inr rfl) (by rw [same]; exact mb lb))

include ha hl fam hJ hx in
theorem evenTrack (tr : tree W.r P.ω P.X D R) :
    Nonempty (Track W.r P.ω D R x t B) := by
  classical
  have H := zf ha
  have ho := D01_09e1.omega ha
  choose! s c a q G data using fun i (hi : W.r i P.ω) => prefixAt H ho fam hx hi
  have pr (i) (hi : W.r i P.ω) := fam.valid _ _ _ _ _ _ (data i hi).2
  choose! w hw using fun i (hi : W.r i P.ω) => secondsExist H (pr i hi)
  have ident : Coded W P.ω id :=
    Coded.build H (R := Eq) (fun i k => deq _ i k) (fun _ _ => rfl) (fun _ _ _ e => e.symm)
  obtain ⟨cs,ca,cq,_⟩ := entryCodes H fam hx ident (s := s) (c := c) (a := a) (q := q)
    (G := G) data
  have cw := secondsCode (P := P) H cq (fun i hi => (pr i hi).2.2.2.2.2.1) hw
  apply assemble H fam hJ hx.1
  refine ⟨a,s,w,ca,cs,cw,?_,?_,?_,?_,?_,?_⟩
  · exact fun i hi => ⟨_,_,_,_,_,(data i hi).1,(data i hi).2,.inr rfl⟩
  · exact fun i hi => (hJ.even _).mpr (.inr ⟨i,hi,(pr i hi).2.2.1⟩)
  · intro i hi
    obtain ⟨_,m,_⟩ := (pr i hi).2.2.2.2.2.2.2.1
    exact (stableMap (hJ.prefixes _ _ _ _ _ _ (data i hi).1 (data i hi).2).2 (.inr rfl) m).1
  · exact fun i hi => secondsMember ha hl fam hJ (data i hi).1 (data i hi).2 (hw i hi)
  · exact fun i hi _ _ _ _ => evenWitness ha fam hJ tr hx (data i hi).1 (data i hi).2 (hw i hi)
  · exact fun i k hi hk => evenStep ha hl fam hJ hx (data i hi).1 (data i hi).2 (hw i hi)
      (data k hk).1 (data k hk).2 (hw k hk)
end EvenPath

theorem internalDichotomy_conditional : Expected.internalDichotomy.{u} := by
  intro M _ W P A H T L L₁ R Γ ha _ ls hl hr F N j fam D hD x hx t B hJ
  have treeR : tree W.r P.ω P.X D R := by
    obtain ⟨V,v,tr,_⟩ := hr
    have eq : V = D := D01_09c2.setExt (zf ha) fun i => (v i).trans (hD i).symm
    exact eq ▸ tr
  exact outcomeOfTracks ha hr hD hx hJ (evenTrack ha hl fam hJ hx treeR)
    (fun _ _ _ _ line _ sz => oddTrack ha ls fam hJ line sz)

theorem internalEven_conditional (join : InternalJoin.Expected.join.{u})
    (branch : InternalBranch.Expected.cofinal.{u}) : Expected.internalEven.{u} :=
  evenOfDichotomy join branch internalDichotomy_conditional

section StandardBridge
open InternalEvaluation
variable {W : World ZFSet.{u}} {o t : ZFSet.{u}} {U : Iteration.OmegaTree.{u+1}}

theorem numLt (hw : W.r = D01_09b1.V.{u}.r) (i j : ℕ) :
    W.r (W.num i) (W.num j) ↔ i < j := by
  induction j with
  | zero => exact iff_of_false (W.zero _) (Nat.not_lt_zero i)
  | succ j ih =>
    rw [W.succ, ih, (numInjective hw).eq_iff]
    omega

theorem numLe (hw : W.r = D01_09b1.V.{u}.r) (i j : ℕ) :
    Le W.r (W.num i) (W.num j) ↔ i ≤ j := by
  rw [Le,numLt hw,(numInjective hw).eq_iff]
  omega

structure Bridge (W : World ZFSet.{u}) (o t : ZFSet.{u}) (U : Iteration.OmegaTree.{u+1}) where
  parent : ∀ n, Parent W.r t (W.num n) (W.num (U.parent n))
  coord : ∀ n, (U.M n).X ≃ {x // InternalIteration.Domain W.r o t (W.num n) x}
  rel : ∀ n x y, (U.M n).r x y ↔ W.r (coord n x).val (coord n y).val
  step : ∀ n x, Map W.r o t (W.num (U.parent n)) (W.num (n+1))
    (coord (U.parent n) x).val (coord (n+1) ((U.step n trivial).map x)).val

variable (hw : W.r = D01_09b1.V.{u}.r) (hz : modelsZF W.r)
  (ho : Omega.leastInductive W.r o) (ev : ∀ n, Evaluated W.r o t (W.num n))
  (D : Bridge W o t U)

include D in
theorem Bridge.linkMap {i j} {f} (l : U.Link i j f) (x) :
    Map W.r o t (W.num i) (W.num j) (D.coord i x).val (D.coord j (f x)).val := by
  cases l with
  | step n _ => exact D.step n x

include hw ho ev D in
theorem Bridge.last (n : ℕ) :
    Last W.r o t (W.num n) (W.num (n+1)) (W.num (U.parent n)) := by
  exact ⟨ho,ev n,(ev (n+1)).prefixOK,W.succ n,D.parent n,
    (numLe hw _ _).mpr (PadCompression.bound (U.step n trivial))⟩

include D ev in
theorem Bridge.moves (p : Iteration.Branch U) {i j} (h : i ≤ j) (x : (p.stage i).X) :
    Map W.r o t (W.num (p.b i)) (W.num (p.b j)) (D.coord _ x).val
      (D.coord _ (p.move h x)).val := by
  induction h with
  | refl =>
    rw [p.move_self]
    exact ((ev _).identity _ (.inr rfl) _ _).mpr ⟨(D.coord _ x).property,rfl⟩
  | @step j h ih =>
    rw [p.move_next h]
    have g := D.linkMap (p.link j) (p.move h x)
    exact ((ev _).compose _ _ _ (.inr rfl) ih.1 g.1 _ _).mpr ⟨_,ih,g⟩

include hw hz ho ev D in
theorem Bridge.codes (p : Iteration.Branch U) :
    ∃ C, (∀ z, W.r z C ↔ ∃ n, z = W.num (p.b n)) ∧ Cofinal W.r o t C ∧
      (WellFounded (PadCompression.diagram p (PadCompression.laws p)).edge ↔
        ¬ Bad W.r o t C) := by
  let C := ZFSet.range fun n => W.num (p.b n)
  have mem (z) : W.r z C ↔ ∃ n, z = W.num (p.b n) := by
    rw [hw]
    exact ZFSet.mem_range.trans (exists_congr fun _ => eq_comm)
  have anc {i j} (h : i ≤ j) : Ancestor W.r o t (W.num (p.b i)) (W.num (p.b j)) :=
    (D.moves ev p h (Classical.arbitrary _)).1
  refine ⟨C,mem,⟨?_,⟨_,W.zero,(mem _).mpr ⟨0,by rw [p.root]⟩⟩,?_,?_,?_⟩,?_⟩
  · intro z hz'
    obtain ⟨n,rfl⟩ := (mem z).mp hz'
    exact (standardOmega hw ho _).mpr ⟨_,rfl⟩
  · intro z hz'
    obtain ⟨n,rfl⟩ := (standardOmega hw ho _).mp hz'
    obtain ⟨k,hk⟩ := p.cofinal (n+1)
    exact ⟨_,(mem _).mpr ⟨k,rfl⟩,(numLt hw _ _).mpr hk⟩
  · intro a b ha hb
    obtain ⟨i,rfl⟩ := (mem _).mp ha
    obtain ⟨j,rfl⟩ := (mem _).mp hb
    exact (le_total i j).imp anc anc
  · intro a b hb
    obtain ⟨j,rfl⟩ := (mem _).mp hb
    clear hb
    induction j with
    | zero =>
      rw [p.root]
      intro h
      exact (mem _).mpr ⟨0,by rw [p.root]; exact h.2.2.1.resolve_left (W.zero _)⟩
    | succ j ih =>
      have split {k l f} (e : U.Link k l f) (h : Ancestor W.r o t a (W.num l)) :
          a = W.num l ∨ Ancestor W.r o t a (W.num k) := by
        cases e with
        | step n _ => exact ((D.last hw ho ev n).ancestor hz a).mp h
      intro h
      exact (split (p.link j) h).elim (fun e => (mem _).mpr ⟨_,e⟩) ih
  · apply compareLimit hw hz ho
    refine ⟨fun n => W.num (p.b n),mem,fun i => D.coord (p.b i),fun i => D.rel (p.b i),?_⟩
    intro i j x y
    constructor
    · intro m
      have le := p.inc.le_iff_le.mp ((numLe hw _ _).mp m.1.2.2.1)
      exact ⟨le,((ev _).total _ _ (.inr rfl) m.1 _ (D.coord _ x).property).unique m
        (D.moves ev p le x)⟩
    · rintro ⟨le,rfl⟩
      exact D.moves ev p le x

include hw hz ho ev D in
theorem Bridge.enumerate {B} (co : Cofinal W.r o t B) :
    ∃ p : Iteration.Branch U, ∀ z, W.r z B ↔ ∃ n, z = W.num (p.b n) := by
  let s : Set ℕ := {n | W.r (W.num n) B}
  have inf : s.Infinite := by
    apply Set.infinite_of_not_bddAbove
    rintro ⟨n,hn⟩
    obtain ⟨z,hz',lt⟩ := co.2.2.1 _ ((standardOmega hw ho _).mpr ⟨n,rfl⟩)
    obtain ⟨m,rfl⟩ := (standardOmega hw ho _).mp (co.1 _ hz')
    exact (not_lt_of_ge (hn (show m ∈ s from hz'))) ((numLt hw _ _).mp lt)
  let : Infinite s := inf.to_subtype
  let e := Nat.Subtype.orderIsoOfNat s
  let b (n) := (e n).val
  have inc : StrictMono b := fun _ _ h => e.strictMono h
  have sur {m} (hm : W.r (W.num m) B) : ∃ i, b i = m := by
    obtain ⟨i,hi⟩ := e.surjective ⟨m,hm⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  have mem (i) : W.r (W.num (b i)) B := (e i).property
  have root : b 0 = 0 := by
    obtain ⟨z,hz',m⟩ := co.2.1
    have eq : z = W.num 0 := ambientExt hw fun a => iff_of_false (hz' a) (W.zero a)
    subst z
    obtain ⟨i,hi⟩ := sur m
    exact Nat.eq_zero_of_le_zero ((inc.monotone (Nat.zero_le i)).trans hi.le)
  have next (i) : ∃ f, U.Link (b i) (b (i+1)) f := by
    have lt := inc (Nat.lt_succ_self i)
    obtain ⟨m,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show b (i+1) ≠ 0 from (Nat.zero_le _ |>.trans_lt lt).ne')
    have a := co.2.2.2.1 _ _ (mem i) (mem (i+1))
    have anc := a.resolve_right fun r => lt.not_ge ((numLe hw _ _).mp r.2.2.1)
    have last := D.last hw ho ev m
    rw [eq] at anc
    have below := ((last.ancestor hz _).mp anc).resolve_left fun h => lt.ne
      ((numInjective hw h).trans eq.symm)
    have par := (last.ancestor hz _).mpr (.inr (ancestorRefl below.2.1))
    have endmem := mem (i+1)
    rw [eq] at endmem
    obtain ⟨k,hk⟩ := sur (co.2.2.2.2 _ _ endmem par)
    have low := (numLe hw _ _).mp below.2.2.1
    have high := (numLt hw _ _).mp last.lt
    have ik : i ≤ k := inc.le_iff_le.mp (by rwa [hk])
    have ki : k < i+1 := inc.lt_iff_lt.mp (by rwa [hk,eq])
    have pi : b i = U.parent m := by rwa [show i = k by omega]
    rw [pi,eq]
    exact ⟨_,.step m trivial⟩
  choose f links using next
  let p : Iteration.Branch U := ⟨b,root,inc,fun i => ⟨i,inc.id_le i⟩,f,links⟩
  refine ⟨p,fun z => ⟨fun h => ?_,?_⟩⟩
  · obtain ⟨m,rfl⟩ := (standardOmega hw ho _).mp (co.1 _ h)
    obtain ⟨i,rfl⟩ := sur h
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact mem i

end StandardBridge

def PresentationExists : Prop :=
  ∀ (W : World ZFSet.{u}), W.r = D01_09b1.V.{u}.r →
    ∀ (P : Data ZFSet.{u}) (A : ZFSet.{u}) (T L R Γ F : ZFSet.{u}) N j,
    assumptions W P A → Family W P T L R Γ F N j →
    ∀ x t B, Joined W P T F x t B N j →
      ∃ U : Iteration.OmegaTree.{u+1}, U.Nice ∧ U.Marked ∧ U.M 0 = D01_09b1.V.{u} ∧
        Nonempty (Bridge W P.ω t U)

theorem standardOfPresentation (present : PresentationExists.{u}) : Expected.standard.{u} := by
  intro W hw P A H T L L₁ R Γ ha hd ls hl hr F N j fam D hD x hx t B hJ
  have hz := zf ha
  have ho := hJ.nice.1
  have ev (n) := joinedEvaluation hz fam hJ ((standardOmega hw ho _).mpr ⟨n,rfl⟩)
  obtain ⟨U,nice,marked,root,⟨d⟩⟩ := present W hw P A T L R Γ F N j ha fam x t B hJ
  refine ⟨standardOmega hw ho,standardGraphs hw hz ho,U,nice,marked,root,d.parent,
    d.enumerate hw hz ho ev hJ.cofinal,D01_09b4.wellFoundedBranch U nice marked root,?_⟩
  intro p
  obtain ⟨C,times,co,wf⟩ := d.codes hw hz ho ev p
  exact ⟨_,C,times,co,wf,fun good => internalDichotomy_conditional W P A H T L L₁ R Γ
    ha hd ls hl hr F N j fam D hD x hx t B hJ C co (wf.mp good)⟩

section OrdinaryTree
open InternalEvaluation
variable {W : World ZFSet.{u}} {o t : ZFSet.{u}}

structure Frame (W : World ZFSet.{u}) (o t : ZFSet.{u}) where
  M : ℕ → Iteration.Stage.{u+1}
  root : M 0 = D01_09b1.V.{u}
  coord : ∀ n, (M n).X ≃ {x // InternalIteration.Domain W.r o t (W.num n) x}
  rel : ∀ n x y, (M n).r x y ↔ W.r (coord n x).val (coord n y).val

namespace Frame
variable (D : Frame W o t)

def v (n) (x : (D.M n).X) := (D.coord n x).val

theorem below (ev : ∀ n, Evaluated W.r o t (W.num n)) (n) (x : (D.M n).X) :
    ∃ e : PreExtender.Below (D.M n).r x ≃ PreExtender.Below W.r (D.v n x),
      ∀ y, (e y).val = D.v n y.val := by
  let f : PreExtender.Below (D.M n).r x → PreExtender.Below W.r (D.v n x) :=
    fun y => ⟨D.v n y.val,(D.rel _ _ _).mp y.property⟩
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩,fun _ => rfl⟩
  · intro a b h
    have eq := congrArg Subtype.val h
    exact Subtype.ext ((D.coord n).injective (Subtype.ext eq))
  · intro y
    have mem := (ev n).trans _ (.inr rfl) _ (D.coord n x).property _ y.property
    obtain ⟨z,hz⟩ := (D.coord n).surjective ⟨y.val,mem⟩
    have r := (D.rel n z x).mpr (by rw [hz]; exact y.property)
    have eq := congrArg Subtype.val hz
    exact ⟨⟨z,r⟩,Subtype.ext eq⟩

theorem smaller (ev : ∀ n, Evaluated W.r o t (W.num n)) {i j}
    {x : (D.M i).X} {y : (D.M j).X} (h : W.r (D.v i x) (D.v j y)) :
    Iteration.Smaller (S := D.M i) (T := D.M j) x y := by
  obtain ⟨e,he⟩ := D.below ev j y
  obtain ⟨z,hz⟩ := e.surjective ⟨_,h⟩
  have eq : D.v j z.val = D.v i x := (he z).symm.trans (congrArg Subtype.val hz)
  obtain ⟨f,hf⟩ := D.below ev i x
  have aux : ∃ g : PreExtender.Below (D.M j).r z.val ≃ PreExtender.Below W.r (D.v i x),
      ∀ a, (g a).val = D.v j a.val := by
    rw [← eq]
    exact D.below ev j z.val
  obtain ⟨g,hg⟩ := aux
  let a := f.trans g.symm
  have same (w) : (D.coord j (a w).val).val = (D.coord i w.val).val :=
    (hg (a w)).symm.trans ((congrArg Subtype.val (g.apply_symm_apply (f w))).trans (hf w))
  exact ⟨z.val,z.property,a,fun u v => by rw [D.rel,D.rel,same,same]⟩

structure Choice (n : ℕ) where
  b : ℕ
  par : Parent W.r t (W.num n) (W.num b)
  step : Iteration.Step n b (D.M n) (D.M b) (D.M (n+1))
  map : ∀ x, Map W.r o t (W.num b) (W.num (n+1)) (D.v b x) (D.v _ (step.map x))
  pad : step.data = none → Pad W.r t (W.num n)
  used : ∀ a, step.data = some a → a.Nice ∧ ∃ g,
    Active W.r t (W.num n) (W.num b) (D.v n a.B.κ) (D.v n a.B.support) g

variable (c : ∀ n, D.Choice n)
def treeOf : Iteration.OmegaTree.{u+1} where
  M := D.M
  parent n := (c n).b
  step n _ := (c n).step

def bridge : Bridge W o t (D.treeOf c) :=
  ⟨fun n => (c n).par,D.coord,D.rel,fun n => (c n).map⟩

theorem valid (hw : W.r = D01_09b1.V.{u}.r) (hz : modelsZF W.r)
    (nice : OmegaTree W.r o t) (ev : ∀ n, Evaluated W.r o t (W.num n)) :
    (D.treeOf c).Nice ∧ (D.treeOf c).Marked := by
  have num (n) := (standardOmega hw nice.1 _).mpr ⟨n,rfl⟩
  have entry (i) (a : (D.treeOf c).Act i) (ha : (D.treeOf c).At i a) :
      a.Nice ∧ ∃ g, Active W.r t (W.num i) (W.num (D.treeOf c |>.parent i))
        (D.v i a.B.κ) (D.v i a.B.support) g :=
    (c i).used a ha.choose_spec
  refine ⟨⟨fun i a h => (entry i a h).1,?_⟩,?_⟩
  · intro i j lt a b ha hb
    obtain ⟨g,ga⟩ := (entry i a ha).2
    obtain ⟨h,gb⟩ := (entry j b hb).2
    exact D.smaller ev ((InternalStages.activeData nice (num j) gb).2.2.2
      _ _ _ _ _ ((numLt hw _ _).mpr lt) ga)
  · intro j b hb lt
    obtain ⟨h,gb⟩ := (entry j b hb).2
    obtain ⟨m,p,k,r,g,low,high,act,kr,pads⟩ :=
      (InternalStages.activeData nice (num j) gb).2.2.1 ((numLt hw _ _).mpr lt)
    obtain ⟨i,rfl⟩ := (standardOmega hw nice.1 _).mp
      ((omegaOrder W.r hz o nice.1).1 _ (num j) _ high)
    have used : ∃ a, (D.treeOf c).At i a := by
      cases eq : (c i).step.data with
      | none => exact (disjointEntries (nice.2.1.1.2 _ (num i)) ((c i).pad eq) act).elim
      | some a => exact ⟨a,trivial,eq⟩
    obtain ⟨a,ha⟩ := used
    obtain ⟨g',ga⟩ := (entry i a ha).2
    have eq := (activeUnique hz (nice.2.1.1.2 _ (num i)) act ga).2.2.1
    rw [eq] at kr
    refine ⟨i,(numLe hw _ _).mp low,(numLt hw _ _).mp high,a,ha,?_,D.smaller ev kr⟩
    intro l lo hi d hd
    obtain ⟨_,gd⟩ := (entry l d hd).2
    exact disjointEntries (nice.2.1.1.2 _ (num l))
      (pads _ ((numLe hw _ _).mpr lo) ((numLt hw _ _).mpr hi)) gd

end Frame
end OrdinaryTree

section BuildFrame
open InternalEvaluation
variable {W : World ZFSet.{u}} {o t : ZFSet.{u}}

structure View (W : World ZFSet.{u}) (S : Set ZFSet.{u}) where
  M : Iteration.Stage.{u+1}
  coord : M.X ≃ S
  rel : ∀ x y, M.r x y ↔ W.r (coord x).val (coord y).val

noncomputable def view (hw : W.r = D01_09b1.V.{u}.r)
    (S : Set ZFSet.{u}) (ne : S.Nonempty) : View W S := by
  classical
  exact if h : ∀ x, x ∈ S then
    ⟨D01_09b1.V,⟨fun x => ⟨x,h x⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩,
      fun x y => by rw [hw]; rfl⟩
  else ⟨stage W.r S ne,Equiv.refl _,fun _ _ => Iff.rfl⟩

theorem padView (hw : W.r = D01_09b1.V.{u}.r)
    (S T : Set ZFSet.{u}) (s : S.Nonempty) (q : T.Nonempty) (e : S = T) (n : ℕ) :
    ∃ a : Iteration.Step n n (view hw S s).M (view hw S s).M (view hw T q).M,
      a.data = none ∧ ∀ x, ((view hw S s).coord x).val =
        ((view hw T q).coord (a.map x)).val := by
  subst T
  exact ⟨.pad _,rfl,fun _ => rfl⟩

/-- Transport of an active edge to the chosen coordinates. -/
def ChangeView : Prop :=
  ∀ (W : World ZFSet.{u}) (hw : W.r = D01_09b1.V.{u}.r)
    (S P T : Set ZFSet.{u}) (s : S.Nonempty) (p : P.Nonempty) (q : T.Nonempty)
    (a : Iteration.Active (stage W.r S s) (stage W.r P p) (stage W.r T q)), a.Nice →
    ∃ b : Iteration.Active (view hw S s).M (view hw P p).M (view hw T q).M,
      b.Nice ∧ (view hw S s).coord b.B.κ = a.B.κ ∧
      (view hw S s).coord b.B.support = a.B.support ∧
      ∀ x, (view hw T q).coord (b.map x) = a.map ((view hw P p).coord x)

theorem presentationOfChange (change : ChangeView.{u}) : PresentationExists.{u} := by
  intro W hw P A T L R Γ F N j ha fam x t B hJ
  have hz := zf ha
  have nice := hJ.nice
  have ho := nice.1
  have num (n) := (standardOmega hw ho _).mpr ⟨n,rfl⟩
  have res := InternalStages.stages W.r (zfc ha) P.ω ho t P.ω (.inr rfl) nice
  let S (n) := At W P t (W.num n)
  have ne (n) : (S n).Nonempty := (joinedModel hz fam hJ (num n)).1
  have root : (view hw (S 0) (ne 0)).M = D01_09b1.V.{u} := by
    rw [view,dite_eq_left (show ∀ z, z ∈ S 0 from joinedRoot hz fam hJ)]
  let D : Frame W P.ω t :=
    ⟨fun n => (view hw (S n) (ne n)).M,root,
      fun n => (view hw (S n) (ne n)).coord,fun n => (view hw (S n) (ne n)).rel⟩
  have choices (n) : Nonempty (D.Choice n) := by
    rcases nice.2.2 _ (num n) with pad | ⟨b,k,r,g,act,le,_⟩
    · obtain ⟨_,same,mp⟩ := res.pads _ _ (num n) (W.succ n) pad
      have eq : S n = S (n+1) := Set.ext fun z => (same z).symm
      obtain ⟨a,h,e⟩ := padView hw _ _ (ne n) (ne (n+1)) eq n
      exact ⟨⟨n,.inl ⟨pad,rfl⟩,a,fun z => (mp _ _).mpr ⟨(D.coord n z).property,e z⟩,
        fun _ => pad,fun _ he => (by rw [h] at he; contradiction)⟩⟩
    · have hb : W.r b P.ω := le.elim ((omegaOrder W.r hz _ ho).1 _ (num n) _)
        (fun e => e.symm ▸ num n)
      obtain ⟨m,rfl⟩ := (standardOmega hw ho _).mp hb
      obtain ⟨s,p,q,a,na,hk,_,hr,_,_,_,mp,_⟩ :=
        (res.active _ _ _ _ _ _ (num n) (W.succ n) act).presentation
      obtain ⟨a',na',ek,er,em⟩ := change W hw (S n) (S m) (S (n+1)) s p q a na
      refine ⟨⟨m,.inr ⟨_,_,_,act⟩,.use ((numLe hw m n).mp le) a',
        fun y => (mp _ _).mpr (em y).symm,fun h => (by cases h),?_⟩⟩
      intro d hd
      change some a' = some d at hd
      cases Option.some.inj hd
      refine ⟨na',g,?_⟩
      have ek' : D.v n a'.B.κ = k := (congrArg Subtype.val ek).trans hk
      have er' : D.v n a'.B.support = r := (congrArg Subtype.val er).trans hr
      rwa [ek',er']
  let c := fun n => Classical.choice (choices n)
  obtain ⟨hn,hm⟩ := D.valid c hw hz nice (fun n => joinedEvaluation hz fam hJ (num n))
  exact ⟨D.treeOf c,hn,hm,D.root,⟨D.bridge c⟩⟩

end BuildFrame
end PC2D1.FND06.TwoBranches

noncomputable section
namespace PC2D1.FND06.TwoBranches.Rebase
open PreExtender ChangeBase ExtenderTruth DescentDiagram.Transport
universe u

structure Iso {X Y : Type u} (r : X → X → Prop) (s : Y → Y → Prop) where
  e : X ≃ Y
  mem : ∀ x y, r x y ↔ s (e x) (e y)

namespace Iso
variable {X Y : Type u} {r : X → X → Prop} {s : Y → Y → Prop} (d : Iso r s)
def rev : Iso s r := ⟨d.e.symm,fun x y => by rw [d.mem]; simp⟩

theorem diagram : DomainCopy.Diagram r s (fun x y => d.e x = y) := by
  refine ⟨?_,?_,fun _ a _ => ⟨_,rfl⟩,fun _ b _ => d.e.surjective b⟩
  · rintro a _ b _ rfl rfl
    exact d.e.injective.eq_iff.symm
  · rintro a _ b _ rfl rfl
    exact d.mem _ _

theorem graph (x y) : graphOn s (d.e x) (d.e y) ↔ graphOn r x y :=
  ⟨d.diagram.rev.graph (show d.e x = d.e x from rfl) (show d.e y = d.e y from rfl),
    d.diagram.graph rfl rfl⟩
theorem val (x y z) : graphValue s (d.e x) (d.e y) (d.e z) ↔ graphValue r x y z := by
  constructor
  · intro h
    obtain ⟨a,b,ha,hb,v⟩ := d.diagram.rev.val (show d.e x = d.e x from rfl) h
    rwa [d.e.injective ha,d.e.injective hb] at v
  · intro h
    obtain ⟨a,b,rfl,rfl,v⟩ := d.diagram.val rfl h
    exact v
theorem pair (x y z) : kuratowski s (d.e x) (d.e y) (d.e z) ↔ kuratowski r x y z := by
  constructor
  · intro h
    obtain ⟨a,b,ha,hb,v⟩ := d.diagram.rev.pair (show d.e z = d.e z from rfl) h
    rwa [d.e.injective ha,d.e.injective hb] at v
  · intro h
    obtain ⟨a,b,rfl,rfl,v⟩ := d.diagram.pair rfl h
    exact v

open FirstOrder FirstOrder.Language in
theorem truth {α : Type} (p : Form α) (v : α → X) :
    Core.truth r p v ↔ Core.truth s p (d.e ∘ v) := by
  let _ := Core.interpret r
  let _ := Core.interpret s
  let i : X ≃[L] Y := ⟨d.e,(by intro n g; cases g),(by intro n g x; exact (d.mem _ _).symm)⟩
  exact (i.toElementaryEmbedding.map_formula p v).symm

def below {x y} (h : d.e x = y) : Below r x ≃ Below s y where
  toFun a := ⟨d.e a.val,h ▸ (d.mem _ _).mp a.property⟩
  invFun b := ⟨d.e.symm b.val,(d.mem _ _).mpr (by rw [h,Equiv.apply_symm_apply]; exact b.property)⟩
  left_inv _ := Subtype.ext (d.e.symm_apply_apply _)
  right_inv _ := Subtype.ext (d.e.apply_symm_apply _)

variable {x y} (h : d.e x = y)
def coding (C : Coding s y) : Coding r x where
  ord := (d.truth (Core.ordinal ()) (fun _ => x)).mpr (by
    change Core.truth s _ (fun _ => d.e x)
    rw [h]
    exact C.ord)
  pair a b := (d.below h).symm (C.pair (d.below h a) (d.below h b))
  onto z := by
    obtain ⟨a,b,e⟩ := C.onto (d.below h z)
    exact ⟨(d.below h).symm a,(d.below h).symm b,by simp [e]⟩
  inj a b c f e := by
    obtain ⟨u,v⟩ := C.inj _ _ _ _ ((d.below h).symm.injective e)
    exact ⟨(d.below h).injective u,(d.below h).injective v⟩
  order a b c f := by
    have eq (v w : Below r x) :
        d.e ((d.below h).symm (C.pair (d.below h v) (d.below h w))).val =
          (C.pair (d.below h v) (d.below h w)).val := d.e.apply_symm_apply _
    rw [d.mem,eq,eq,C.order]
    change PairBefore s (d.e _) (d.e _) (d.e _) (d.e _) ↔ _
    simp only [PairBefore,Maximum,← d.e.exists_congr_right,← d.mem,d.e.injective.eq_iff]

theorem cp (C : Coding s y) (a b) :
    d.below h ((d.coding h C).pair a b) = C.pair (d.below h a) (d.below h b) :=
  (d.below h).apply_symm_apply _

theorem coded (C : Coding s y) (hc : C.coded) : (d.coding h C).coded := by
  obtain ⟨g,hg⟩ := hc
  obtain ⟨f,rfl⟩ := d.e.surjective g
  refine ⟨f,fun p z => ?_⟩
  rw [← d.val,hg]
  refine (d.below h).exists_congr_right.symm.trans (exists_congr fun a =>
    (d.below h).exists_congr_right.symm.trans (exists_congr fun b => ?_))
  rw [← d.cp h C]
  exact and_congr (d.pair _ _ _) d.e.injective.eq_iff
end Iso

variable {X Y P Q : Type u} {B : Base Y Q}
  {r : X → X → Prop} {s : P → P → Prop}
  (d : Iso r B.r) (f : Iso s B.s)

def pull : Base X P where
  r := r
  s := s
  κ := d.e.symm B.κ
  cut := f.e.symm B.cut
  support := d.e.symm B.support
  lt := (d.mem _ _).mpr (by simp [B.lt])
  small := d.coding (d.e.apply_symm_apply _) B.small
  large := d.coding (d.e.apply_symm_apply _) B.large
  ground := f.coding (f.e.apply_symm_apply _) B.ground
  ambientCode := d.coded (d.e.apply_symm_apply _) _ B.ambientCode
  incl x h := (d.mem _ _).mpr (by
    rw [Equiv.apply_symm_apply]
    apply B.incl
    simpa using (d.mem _ _).mp h)
  identify := (d.below (d.e.apply_symm_apply _)).trans
    (B.identify.trans (f.below (f.e.apply_symm_apply _)).symm)
  sameOrder x y := by
    let i := d.below (d.e.apply_symm_apply B.κ)
    change s (f.e.symm (B.identify (i x)).val) (f.e.symm (B.identify (i y)).val) ↔ _
    rw [f.mem,Equiv.apply_symm_apply,Equiv.apply_symm_apply,B.sameOrder]
    exact (d.mem _ _).symm
  samePair x y := by
    let i := d.below (d.e.apply_symm_apply B.κ)
    let j := f.below (f.e.apply_symm_apply B.cut)
    apply j.injective
    rw [f.cp]
    simp only [Equiv.trans_apply,Equiv.apply_symm_apply,d.cp,B.samePair,j]
  restrictPair x y := by
    apply d.e.injective
    rw [show ∀ a (C : Coding B.r a) v w,
        d.e ((d.coding (d.e.apply_symm_apply a) C).pair v w).val =
          (C.pair (d.below (d.e.apply_symm_apply _) v) (d.below (d.e.apply_symm_apply _) w)).val
        from fun _ _ _ _ => d.e.apply_symm_apply _,B.restrictPair]
    exact (d.e.apply_symm_apply _).symm

theorem reprIff {A : Base X P} (i : A.K ≃ B.K) (g : Iso A.s B.s)
    (cut : g.e A.cut = B.cut) (coord : ∀ x, g.e (ground x) = ground (i x)) (U) :
    A.represented U ↔ B.represented (i.symm ⁻¹' U) := by
  unfold Base.represented
  rw [← g.e.exists_congr_right]
  apply exists_congr
  intro a
  rw [← g.e.forall_congr_right,← i.forall_congr_right]
  simp only [← cut,← g.mem,Set.mem_preimage,Equiv.symm_apply_apply]
  refine and_congr_right fun _ => forall_congr' fun x => ?_
  change (_ ↔ A.s (ground x) a) ↔ (_ ↔ B.s (ground (i x)) (g.e a))
  rw [← coord,← g.mem]

def coords : Coordinates (pull d f) B where
  i := d.below (d.e.apply_symm_apply _)
  j := d.below (d.e.apply_symm_apply _)
  small := d.cp _ _
  large := d.cp _ _
  lift _ := rfl
  order _ _ := d.mem _ _
  sets := reprIff _ f (f.e.apply_symm_apply _) (fun _ => f.e.apply_symm_apply _)

def supplyCoords : Coordinates (supplier (pull d f)) (supplier B) where
  i := (coords d f).i
  j := (coords d f).j
  small := (coords d f).small
  large := (coords d f).large
  lift _ := rfl
  order _ _ := d.mem _ _
  sets := reprIff _ d (d.e.apply_symm_apply _) (fun _ => rfl)

theorem agree (a : Agree B) : Agree (pull d f) :=
  fun U => ((coords d f).sets U).trans ((a _).trans ((supplyCoords d f).sets U).symm)


structure Move (A : Base X P) (B : Base Y Q) extends Coordinates A B where
  f : Iso A.s B.s
  cut : f.e A.cut = B.cut
  coord : ∀ x, f.e (ground x) = ground (i x)

def parent : Move (pull d f) B :=
  ⟨coords d f,f,f.e.apply_symm_apply _,fun _ => f.e.apply_symm_apply _⟩
def supply : Move (supplier (pull d f)) (supplier B) :=
  ⟨supplyCoords d f,d,d.e.apply_symm_apply _,fun _ => rfl⟩

namespace Move
variable {A : Base X P} (m : Move A B)
def fn : Fn A ≃ Fn B where
  toFun a := ⟨m.f.e a.val,by rw [← m.cut,m.f.graph]; exact a.property⟩
  invFun a := ⟨m.f.e.symm a.val,by rw [← m.f.graph,Equiv.apply_symm_apply,m.cut]; exact a.property⟩
  left_inv _ := Subtype.ext (m.f.e.symm_apply_apply _)
  right_inv _ := Subtype.ext (m.f.e.apply_symm_apply _)

theorem eval (a : Fn A) (x : A.K) :
    m.f.e (value a x) = value (m.fn a) (m.i x) := by
  apply ((m.fn a).property.1.2 _ (B.identify (m.i x)).property).unique _ (readVal _ _)
  change graphValue B.s (m.f.e a.val) (ground (m.i x)) _
  rw [← m.coord,m.f.val]
  exact readVal _ _

theorem tupleCoord {n} (v : Fin (n+1) → A.K) :
    m.f.e (ground (PreExtender.tuple A.small.pair n v)) =
      ground (PreExtender.tuple B.small.pair n (m.i ∘ v)) := by
  rw [m.coord,tuples m.small]

include m in
theorem fragment (H : Fragment B) : Fragment A := by
  constructor
  · intro n α _ p a
    obtain ⟨z,sub,e⟩ := H.separate p (m.f.e ∘ a)
    obtain ⟨w,rfl⟩ := m.f.e.surjective z
    refine ⟨w,fun y hy => (m.f.mem _ _).mpr (by rw [m.cut]; exact sub _ ((m.f.mem _ _).mp hy)),?_⟩
    intro t
    rw [m.f.mem,m.tupleCoord,e,m.f.truth]
    have eq : m.f.e ∘ Sum.elim (ground ∘ t) a =
        Sum.elim (ground ∘ (m.i ∘ t)) (m.f.e ∘ a) := by
      funext x
      cases x with
      | inl i => exact m.coord _
      | inr => rfl
    rw [eq]
  · intro n α _ p a _ h
    have rel (t : Fin (n+1) → A.K) (y) :
        Core.truth A.s p (fun j => j.elim y (Sum.elim (ground ∘ t) a)) ↔
        Core.truth B.s p (fun j => j.elim (m.f.e y)
          (Sum.elim (ground ∘ (m.i ∘ t)) (m.f.e ∘ a))) := by
      rw [m.f.truth]
      apply iff_of_eq; congr 1
      funext j
      rcases j with _|(_|_)
      · rfl
      · exact m.coord _
      · rfl
    obtain ⟨z,g,hg,e⟩ := H.select p (m.f.e ∘ a) (by
      intro t
      let v := m.i.symm ∘ t
      have eq : m.i ∘ v = t := by funext i; exact m.i.apply_symm_apply _
      obtain ⟨y,hy⟩ := h v
      exact ⟨_,by simpa only [eq] using (rel v y).mp hy⟩)
    obtain ⟨w,rfl⟩ := m.f.e.surjective z
    obtain ⟨l,rfl⟩ := m.f.e.surjective g
    rw [← m.cut,m.f.graph] at hg
    refine ⟨w,l,hg,fun t => ?_⟩
    obtain ⟨y,u,v,q⟩ := e (m.i ∘ t)
    obtain ⟨b,rfl⟩ := m.f.e.surjective y
    rw [← m.tupleCoord,m.f.val] at v
    exact ⟨b,(m.f.mem _ _).mpr u,v,(rel t b).mpr q⟩

variable (E : Short B)
abbrev shortEdge := short m.toCoordinates E

theorem equalAtom (a b : Fn A) (i j : A.Lg) :
    atom (m.shortEdge E) Eq (a,i) (b,j) ↔ atom E Eq (m.fn a,m.j i) (m.fn b,m.j j) :=
  atomRel m.toCoordinates E (R := fun x y => m.f.e x = y)
    (by rintro x _ y _ rfl rfl; exact m.f.e.injective.eq_iff.symm)
    (m.eval a) (m.eval b) i j

theorem memAtom (a b : Fn A) (i j : A.Lg) :
    atom (m.shortEdge E) A.s (a,i) (b,j) ↔ atom E B.s (m.fn a,m.j i) (m.fn b,m.j j) :=
  atomRel m.toCoordinates E (R := fun x y => m.f.e x = y)
    (by rintro x _ y _ rfl rfl; exact m.f.mem _ _)
    (m.eval a) (m.eval b) i j


def rep : Rep A ≃ Rep B := m.fn.prodCongr m.j

theorem ult (H : Fragment B) (ρ : Rep B → Ordinal.{u}) :
    ∃ e : Ult (m.shortEdge E) (fun _ => (0 : Ordinal.{u})) ≃ Ult E ρ,
      (∀ x, e (name _ _ x) = name E ρ (m.rep x)) ∧
      ∀ x y, edge (m.shortEdge E) _ x y ↔ edge E ρ (e x) (e y) := by
  let z := fun _ : Rep A => (0 : Ordinal.{u})
  let L := laws (m.fragment H) (m.shortEdge E) z
  let K := laws H E ρ
  let N := name (m.shortEdge E) z
  have onto : Function.Surjective N := by
    rintro ⟨_,a,rfl⟩
    exact ⟨a,rfl⟩
  have eq (x y) : N x = N y ↔ name E ρ (m.rep x) = name E ρ (m.rep y) :=
    (L.equal x y).trans ((m.equalAtom E x.1 y.1 x.2 y.2).trans (K.equal _ _).symm)
  let g := Function.surjInv onto
  let j := fun a => name E ρ (m.rep (g a))
  have inv (a) : N (g a) = a := Function.surjInv_eq onto a
  have jn (x) : j (N x) = name E ρ (m.rep x) := (eq _ _).mp (inv _)
  have bij : Function.Bijective j := by
    constructor
    · intro a b h
      exact (inv a).symm.trans (((eq _ _).mpr h).trans (inv b))
    · rintro ⟨_,b,rfl⟩
      obtain ⟨x,rfl⟩ := m.rep.surjective b
      exact ⟨_,jn x⟩
  refine ⟨Equiv.ofBijective j bij,jn,?_⟩
  intro x y
  obtain ⟨a,rfl⟩ := onto x
  obtain ⟨b,rfl⟩ := onto y
  change edge _ _ (N a) (N b) ↔ edge E ρ (j (N a)) (j (N b))
  rw [jn,jn,K.member,L.member]
  exact m.memAtom E _ _ _ _

end Move

theorem missing (E : Short (supplier B)) (x : X) :
    Iteration.Missing ((supply d f).shortEdge E) x ↔ Iteration.Missing E (d.e x) := by
  let m := supply d f
  have present (y : X) : Iteration.Present (m.shortEdge E) y ↔ Iteration.Present E (d.e y) := by
    unfold Iteration.Present
    refine m.fn.exists_congr fun I => m.rep.exists_congr fun a => and_congr ?_ ?_
    · rw [← m.i.forall_congr_right]
      exact forall_congr' fun i => by rw [← m.eval,← m.coord,m.f.e.injective.eq_iff]
    · rw [← m.rep.forall_congr_right]
      refine forall_congr' fun z => iff_congr (m.memAtom E z.1 a.1 z.2 a.2) ?_
      rw [← m.j.exists_congr_right]
      exact exists_congr fun b => and_congr (d.mem b.val y) (m.equalAtom E _ _ _ _)
  unfold Iteration.Missing
  rw [← d.e.exists_congr_right]
  exact exists_congr fun y => and_congr
    (by rw [← d.e.forall_congr_right]; exact forall_congr' fun z =>
      imp_congr (d.mem z y) (d.mem z x)) (not_congr (present y))


namespace Iso
variable {R : X → X → Prop} {T : Y → Y → Prop} (k : Iso R T)
    {a : X} {b : Y} (h : k.e a = b)

theorem names {U : Set (Below R a)} {V : Set (Below T b)}
    (same : ∀ i, i ∈ U ↔ k.below h i ∈ V) (x) :
    Names x U ↔ Names (k.e x) V := by
  unfold Names
  refine and_congr (k.e.forall_congr fun z => ?_) ((k.below h).forall_congr fun i => ?_)
  · rw [← h,← k.mem,← k.mem]
  · exact iff_congr (k.mem _ _) (same i)

theorem branch (C : Coding T b) (w : X)
    {test : X → Below R a → Prop} {test' : Y → Below T b → Prop}
    (same : ∀ i y, test i y ↔ test' (k.e i) (k.below h y)) :
    PreExtender.Branch (k.coding h C) w test ↔ PreExtender.Branch C (k.e w) test' := by
  unfold PreExtender.Branch
  refine k.e.exists_congr fun g => k.e.exists_congr fun l =>
    and_congr (k.graph _ _).symm (and_congr (k.graph _ _).symm
      (k.e.forall_congr fun i => imp_congr (k.mem _ _) ((k.below h).exists_congr fun x =>
        (k.below h).exists_congr fun y => ?_)))
  refine and_congr (k.val _ _ _).symm (and_congr (k.val _ _ _).symm
    (and_congr (same i y) (and_congr ?_ ?_)))
  · exact imp_congr (k.e.forall_congr fun j => not_congr (k.mem _ _))
      (k.below h).injective.eq_iff.symm
  · refine k.e.forall_congr fun j => imp_congr (k.e.forall_congr fun z =>
      iff_congr (k.mem _ _) (or_congr (k.mem _ _) k.e.injective.eq_iff.symm))
        ((k.below h).exists_congr fun p => and_congr (k.val _ _ _).symm ?_)
    rw [← k.cp h C,(k.below h).injective.eq_iff]
end Iso

abbrev SC := (supply d f).toCoordinates
abbrev SE (E : Short (supplier B)) := short (SC d f) E

theorem named (U : (supplier (pull d f)).Input) (x) :
    Names x U.val ↔ Names (d.e x) (input (SC d f) U).val :=
  d.names (d.e.apply_symm_apply B.κ) (fun i => by
    change i ∈ U.val ↔ (SC d f).i.symm ((SC d f).i i) ∈ U.val
    exact iff_of_eq (congrArg U.val ((SC d f).i.symm_apply_apply i).symm)) x
theorem namedImage (E : Short (supplier B)) (U : (supplier (pull d f)).Input) (x) :
    Names x ((SE d f E).image U) ↔ Names (d.e x) (E.image (input (SC d f) U)) :=
  d.names (d.e.apply_symm_apply B.support) (fun _ => Iff.rfl) x

theorem graphPull (E : Extender (supplier B)) :
    Graph (SE d f E.toShort) (d.e.symm E.graph) := by
  constructor
  · intro U
    obtain ⟨a,b,h,k,v⟩ := E.codes.1 (input (SC d f) U)
    obtain ⟨a,rfl⟩ := d.e.surjective a
    obtain ⟨b,rfl⟩ := d.e.surjective b
    refine ⟨a,b,(named d f U a).mpr h,(namedImage d f E.toShort U b).mpr k,?_⟩
    change graphValue r _ _ _
    rwa [← d.val,Equiv.apply_symm_apply]
  · intro z hz
    have h := (d.mem _ _).mp hz
    rw [Equiv.apply_symm_apply] at h
    obtain ⟨U,a,b,ha,hb,p⟩ := E.codes.2 _ h
    obtain ⟨V,rfl⟩ := inputs (SC d f) U
    obtain ⟨a,rfl⟩ := d.e.surjective a
    obtain ⟨b,rfl⟩ := d.e.surjective b
    exact ⟨V,a,b,(named d f V a).mpr ha,(namedImage d f E.toShort V b).mpr hb,
      (d.pair _ _ _).mp p⟩


theorem completePull (E : Extender (supplier B)) :
    InternalComplete (SE d f E.toShort) := by
  obtain ⟨w,hw,h⟩ := E.complete
  obtain ⟨w,rfl⟩ := d.e.surjective w
  refine ⟨w,(d.truth (Core.Choice.leastInductive ()) (fun _ => w)).mpr hw,?_⟩
  intro A ga tot large
  have old (i) (hi : B.r i (d.e w)) :
      ∃ a, graphValue B.r (d.e A) i a ∧ ∃ U : (supplier B).Input, Names a U.val := by
    obtain ⟨i,rfl⟩ := d.e.surjective i
    obtain ⟨a,va,U,n⟩ := tot i ((d.mem _ _).mpr hi)
    exact ⟨_,(d.val _ _ _).mpr va,_,(named d f U a).mp n⟩
  have large' : PreExtender.Branch B.large (d.e w) (fun i y =>
      ∃ a, graphValue B.r (d.e A) i a ∧ ∃ U : (supplier B).Input,
        Names a U.val ∧ y ∈ E.image U) := by
    refine (d.branch (d.e.apply_symm_apply B.support) B.large w ?_).mp large
    intro i y
    refine d.e.exists_congr fun a => and_congr (d.val _ _ _).symm ?_
    constructor
    · rintro ⟨U,n,m⟩
      exact ⟨_,(named d f U a).mp n,m⟩
    · rintro ⟨V,n,m⟩
      obtain ⟨U,rfl⟩ := inputs (SC d f) V
      exact ⟨_,(named d f U a).mpr n,m⟩
  have small := h _ ((d.graph _ _).mpr ga) old large'
  refine (d.branch (d.e.apply_symm_apply B.κ) B.small w ?_).mpr small
  exact fun i y => d.e.exists_congr fun a => and_congr (d.val _ _ _).symm (d.mem _ _)

def ext (E : Extender (supplier B)) : Extender (supplier (pull d f)) :=
  ⟨SE d f E.toShort,d.e.symm E.graph,graphPull d f E,completePull d f E⟩

theorem uses {E : Extender (supplier B)} {F : Short B} (h : Uses E.toShort F) :
    Uses (ext d f E).toShort ((parent d f).shortEdge F) := by
  intro U V e
  have eq := h (input (coords d f) U) (input (SC d f) V)
    (congrArg (fun A => (coords d f).i.symm ⁻¹' A) e)
  exact congrArg (fun A => (coords d f).j ⁻¹' A) eq

open private aboveReal boundReal strongReal from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.DescentDiagram

theorem inacc {S T : Iteration.Stage.{u}} (i : Iso S.r T.r) (a) :
    Iteration.Inaccessible S a ↔ Iteration.Inaccessible T (i.e a) := by
  have move (p : Form Unit) : Core.truth S.r p (fun _ => a) ↔
      Core.truth T.r p (fun _ => i.e a) := i.truth p _
  exact and_congr (move (Core.ordinal ()))
    (and_congr ((aboveReal S a).symm.trans ((move _).trans (aboveReal T _)))
      (and_congr ((boundReal S a).symm.trans ((move _).trans (boundReal T _)))
        ((strongReal S a).symm.trans ((move _).trans (strongReal T _)))))


set_option maxHeartbeats 1500000 in
theorem active {S P T S' P' T' : Iteration.Stage.{u}}
    (i : Iso S'.r S.r) (j : Iso P'.r P.r) (k : Iso T'.r T.r)
    (a : Iteration.Active S P T) (na : a.Nice) :
    ∃ b : Iteration.Active S' P' T', b.Nice ∧ i.e b.B.κ = a.B.κ ∧
      i.e b.B.support = a.B.support ∧ ∀ x, k.e (b.map x) = a.map (j.e x) := by
  let d : Iso S'.r a.B.r := ⟨i.e,by rw [a.supply]; exact i.mem⟩
  let f : Iso P'.r a.B.s := ⟨j.e,by rw [a.parent]; exact j.mem⟩
  let m := parent d f
  let A := pull d f
  let F := m.shortEdge a.F
  let ρ := fun _ : Rep A => (0 : Ordinal.{u})
  obtain ⟨e,hn,he⟩ := m.ult a.F a.fragment a.rank
  let R : Ult F ρ ≃ T'.X := (e.trans a.repr).trans k.e.symm
  let c (x : P'.X) := m.fn.symm (a.const (j.e x))
  have hc (x y) : value (c x) y = x := by
    apply m.f.e.injective
    rw [m.eval,show m.fn (c x) = a.const (j.e x) from m.fn.apply_symm_apply _,a.constant]
    rfl
  have truthR {n} (p : TupleForm n) (v : Fin n → Ult F ρ) :
      Core.truth (edge F ρ) p v ↔ Core.truth T'.r p (R ∘ v) := by
    have rel (x y) : edge F ρ x y ↔ T'.r (R x) (R y) := by
      rw [he,k.mem]
      simp only [R,Equiv.trans_apply,Equiv.apply_symm_apply]
      exact a.iso (Core.mem (0 : Fin 2) 1) ![e x,e y]
    exact (Iso.mk R rel).truth p v
  let b : Iteration.Active S' P' T' := ⟨A,rfl,rfl,agree d f a.agree,ext d f a.E,F,
    uses d f a.uses,m.fragment a.fragment,ρ,R,truthR,c,hc⟩
  have κ : i.e b.B.κ = a.B.κ := i.e.apply_symm_apply _
  have σ : i.e b.B.support = a.B.support := i.e.apply_symm_apply _
  refine ⟨b,⟨(inacc i _).mpr (by rw [σ]; exact na.1),?_,?_⟩,κ,σ,?_⟩
  · apply (missing d f a.E.toShort b.B.support).mpr
    change Iteration.Missing a.E.toShort (i.e b.B.support)
    rw [σ]
    exact na.2.1
  · intro z hz hm
    exact na.2.2 (i.e z) (by rw [← σ]; exact (i.mem _ _).mp hz)
      ((missing d f a.E.toShort z).mp hm)
  · intro x
    change k.e (k.e.symm (a.repr (e (name F ρ (c x,⟨A.κ,A.lt⟩))))) =
      a.repr (name a.F a.rank (a.const (j.e x),⟨a.B.κ,a.B.lt⟩))
    rw [Equiv.apply_symm_apply,hn]
    exact congrArg a.repr (congrArg (name a.F a.rank)
      (Prod.ext (m.fn.apply_symm_apply _) (Subtype.ext κ)))

theorem changeView : ChangeView.{u} := by
  intro W hw S P T s p q a na
  exact active (S' := (view hw S s).M) (P' := (view hw P p).M) (T' := (view hw T q).M)
    ⟨(view hw S s).coord,(view hw S s).rel⟩
    ⟨(view hw P p).coord,(view hw P p).rel⟩
    ⟨(view hw T q).coord,(view hw T q).rel⟩ a na

end PC2D1.FND06.TwoBranches.Rebase
end

namespace PC2D1.FND06.TwoBranches
universe u
theorem standard_conditional : Expected.standard.{u} :=
  standardOfPresentation (presentationOfChange Rebase.changeView)
end PC2D1.FND06.TwoBranches

universe v8_closure_596aedccbe772b89_u0
theorem _root_.«PC2D1».«FND06».«TwoBranches».«internalDichotomy» : _root_.«PC2D1».«FND06».«TwoBranches».«Expected».«internalDichotomy».{v8_closure_596aedccbe772b89_u0} :=
  @_root_.«PC2D1».«FND06».«TwoBranches».«internalDichotomy_conditional».{v8_closure_596aedccbe772b89_u0}
theorem _root_.«PC2D1».«FND06».«TwoBranches».«internalEven» : _root_.«PC2D1».«FND06».«TwoBranches».«Expected».«internalEven».{v8_closure_596aedccbe772b89_u0} :=
  @_root_.«PC2D1».«FND06».«TwoBranches».«internalEven_conditional».{v8_closure_596aedccbe772b89_u0} (@_root_.«PC2D1».«FND06».«InternalJoin».«join».{v8_closure_596aedccbe772b89_u0}) (@_root_.«PC2D1».«FND06».«InternalBranch».«cofinal».{v8_closure_596aedccbe772b89_u0})
theorem _root_.«PC2D1».«FND06».«TwoBranches».«standard» : _root_.«PC2D1».«FND06».«TwoBranches».«Expected».«standard».{v8_closure_596aedccbe772b89_u0} :=
  @_root_.«PC2D1».«FND06».«TwoBranches».«standard_conditional».{v8_closure_596aedccbe772b89_u0}
