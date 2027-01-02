import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.AnnotatedGame
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C06_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalTrees
import Batteries.Tactic.OpenPrivate

universe u
namespace PC2D1.FND06.Erasure
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega Core.Recursion
open InternalPlays.Meaning InternalTrees Recode
open private satAll satEx satImp satIff satAnd satNot satMem satEq satEmpty satSucc satGraph satVal satPair satRestr from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalPlays
open private cut restrOn valSub restrOfSub voidEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
variable {M : Type u} [Nonempty M] {E : M → M → Prop}
  {w a t b k p q D V A T r x y i j n m f z : M}
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

private def Legal (E : M → M → Prop) (w a t k p r : M) :=
  ∃ n s, E s t ∧ word E w a n s ∧ graphOn E r n ∧ ∀ i z, graphValue E r i z →
    ∃ x y, graphValue E s i x ∧ kuratowski E x y z ∧
      (E i p → ∃ m, E m w ∧ nextSet E i m ∧ finiteSeq E k m y) ∧
      (¬ E i p → voidSet E y)

private def First (E : M → M → Prop) (r i x : M) :=
  ∃ z y, graphValue E r i z ∧ kuratowski E x y z

private def Label (E : M → M → Prop) (p r j c : M) :=
  ∃ i z x y, E i p ∧ graphValue E r i z ∧ kuratowski E x y z ∧ graphValue E y j c

private def FirstF {α : Type} (r i x : α) : Form α :=
  (Core.exist (Core.exist ((Core.eval (some (some r)) (some (some i)) (some none)) ⊓ (Core.pair (some (some x)) none (some none)))))
private theorem FirstReal {α : Type} (ρ : α → M) (r i x : α) :
    Core.satisfies E (FirstF r i x) ρ ↔ First E (ρ r) (ρ i) (ρ x) := by
  simp only [FirstF, First, satEx, satAnd, satVal, satPair, Option.elim]

private def LabelF {α : Type} (p r j c : α) : Form α :=
  (Core.exist (Core.exist (Core.exist (Core.exist ((Core.mem (some (some (some none))) (some (some (some (some p))))) ⊓ ((Core.eval (some (some (some (some r)))) (some (some (some none))) (some (some none))) ⊓ ((Core.pair (some none) none (some (some none))) ⊓ (Core.eval none (some (some (some (some j)))) (some (some (some (some c))))))))))))
private theorem LabelReal {α : Type} (ρ : α → M) (p r j c : α) :
    Core.satisfies E (LabelF p r j c) ρ ↔ Label E (ρ p) (ρ r) (ρ j) (ρ c) := by
  simp only [LabelF, Label, satEx, satAnd, satVal, satPair, satMem, Option.elim]

private def LegalF {α : Type} (w a t k p r : α) : Form α :=
  (Core.exist (Core.exist ((Core.mem none (some (some t))) ⊓ ((InternalPlays.word (some (some w)) (some (some a)) (some none) none) ⊓ ((Core.functionGraph (some (some r)) (some none)) ⊓ (Core.univ (Core.univ ((Core.eval (some (some (some (some r)))) (some none) none).imp (Core.exist (Core.exist ((Core.eval (some (some (some (some none)))) (some (some (some none))) (some none)) ⊓ ((Core.pair (some none) none (some (some none))) ⊓ (((Core.mem (some (some (some none))) (some (some (some (some (some (some p))))))).imp (Core.exist ((Core.mem none (some (some (some (some (some (some (some w)))))))) ⊓ ((Core.successor (some (some (some (some none)))) none) ⊓ (InternalPlays.seqOn (some (some (some (some (some (some (some k))))))) none (some none)))))) ⊓ (((Core.mem (some (some (some none))) (some (some (some (some (some (some p))))))).not).imp (Core.empty none)))))))))))))))
private theorem LegalReal {α : Type} (ρ : α → M) (w a t k p r : α) :
    Core.satisfies E (LegalF w a t k p r) ρ ↔ Legal E (ρ w) (ρ a) (ρ t) (ρ k) (ρ p) (ρ r) := by
  simp only [LegalF, Legal, satAll, satEx, satAnd, satVal, satPair, satImp, satNot, satMem, satSucc, satGraph, satEmpty, InternalPlays.wordReal, InternalPlays.seqOnReal, Option.elim]
  rfl

private def TestF {α : Type} (w k p D V r : α) : Form α :=
  (Core.exist (Core.exist (Core.exist ((Core.mem (some (some none)) (some (some (some D)))) ⊓ ((Core.eval (some (some (some V))) (some (some none)) (some none)) ⊓ (((InternalPlays.seqOn (some (some (some k))) (some (some (some w))) none) ⊓ (Core.univ (Core.univ (Core.univ (Core.univ ((Core.eval (some (some (some (some none)))) (some (some (some none))) (some none)).imp ((Core.eval (some (some (some (some none)))) (some (some none)) none).imp ((Core.eval (some (some (some (some (some none))))) (some (some (some none))) (some (some none))).iff (Core.mem (some none) none))))))))) ⊓ ((Core.functionGraph (some (some (some r))) (some (some (some w)))) ⊓ (Core.univ (Core.univ ((Core.eval (some (some (some (some (some r))))) (some none) none).imp (Core.exist (Core.exist ((Core.eval (some (some (some (some (some (some none)))))) (some (some (some none))) (some none)) ⊓ ((Core.pair (some none) none (some (some none))) ⊓ (((Core.mem (some (some (some none))) (some (some (some (some (some (some (some p)))))))).imp (Core.exist ((Core.mem none (some (some (some (some (some (some (some (some w))))))))) ⊓ ((Core.successor (some (some (some (some none)))) none) ⊓ (Core.restriction (some (some (some (some (some none))))) none (some none)))))) ⊓ (((Core.mem (some (some (some none))) (some (some (some (some (some (some (some p)))))))).not).imp (Core.empty none)))))))))))))))))
private theorem TestReal {α : Type} (ρ : α → M) (w k p D V r : α) :
    Core.satisfies E (TestF w k p D V r) ρ ↔ Test E (ρ w) (ρ k) (ρ p) (ρ D) (ρ V) (ρ r) := by
  simp only [TestF, Test, Embeds, Lift, satAll, satEx, satAnd, satVal, satPair, satImp, satNot, satMem, satSucc, satGraph, satEmpty, satRestr, satIff, InternalPlays.seqOnReal, Option.elim]
  rfl

private theorem decorate (H : modelsZF E) (hw : leastInductive E w)
    (ht : treeCode E w a t) (hk : ∃ u, E u k) (p : M) :
    ∃ A T, Decorated E w a t k p A T := by
  classical
  obtain ⟨u,hu⟩ := hk
  obtain ⟨B,hB,_⟩ := (finiteSequences E H w hw k).1
  obtain ⟨A,hA,_⟩ := existsProduct E H a B
  obtain ⟨L,hL,_⟩ := (finiteSequences E H w hw A).1
  obtain ⟨T,hT⟩ := cut H L (Legal E w a t k p)
    (LegalF (some 0) (some 1) (some 2) (some 3) (some 4) none)
    (![w,a,t,k,p] : Fin 5 → M) (fun _ => LegalReal _ _ _ _ _ _ _)
  obtain ⟨o,ho,h0⟩ := hw.1.1
  have emptySeq : seqOn E k o o :=
    ⟨emptyGraph h0,by rintro _ _ ⟨l,hl,_⟩; exact (h0 _ hl).elim⟩
  have spec (r) : E r T ↔ Legal E w a t k p r := by
    refine (hT r).trans ⟨And.right,fun h => ⟨(hL r).mpr ?_,h⟩⟩
    obtain ⟨n,s,_,hs,gr,h⟩ := h
    refine ⟨n,hs.1,gr,?_⟩
    intro i z v
    obtain ⟨x,y,vx,xy,l,d⟩ := h i z v
    refine (hA z).mpr ⟨x,hs.2.2 _ _ vx,y,(hB y).mpr ?_,xy⟩
    by_cases ip : E i p
    · obtain ⟨m,hm,_,gy⟩ := l ip
      exact ⟨m,hm,gy⟩
    · rw [voidEq H (d ip) h0]
      exact ⟨o,ho,emptySeq⟩
  have ord := omegaOrder E H w hw
  refine ⟨A,T,⟨?_,?_⟩,spec⟩
  · obtain ⟨l,hl,hz⟩ := ht.1
    have e := voidEq H hz h0
    subst l
    exact ⟨o,(spec o).mpr ⟨o,o,hl,(ht.atLength H hl (emptyGraph h0)).1,emptyGraph h0,
      by rintro _ _ ⟨v,hv,_⟩; exact (h0 _ hv).elim⟩,h0⟩
  intro r hr
  obtain ⟨n,s,hs,gs,gr,h⟩ := (spec r).mp hr
  obtain ⟨l,hl,gl⟩ := (hL r).mp ((hT r).mp hr).1
  have e := domEq H gl.1 gr
  subst l
  have facts := ((finiteSequences E H w hw A).2 n hl).2 r gl
  obtain ⟨_,pre,v,hv,m,hm,nm,gv,rv⟩ := ht.atLength H hs gs.2.1
  refine ⟨n,⟨hl,gl⟩,?_,?_⟩
  · intro i hi
    have iw := ord.1 n hl i hi
    have le := (ord.2 n hl).1 i hi
    obtain ⟨r',⟨rr,gg⟩,_⟩ := facts.2.1 i le iw
    obtain ⟨s',hs',rs⟩ := pre i hi
    refine ⟨r',(spec r').mpr ⟨i,s',hs',⟨iw,restrictSeq H gs.2 le rs⟩,gg.1,?_⟩,rr⟩
    intro j z vz
    obtain ⟨x,y,vx,hxy⟩ := h j z (valSub (subRestr rr) vz)
    exact ⟨x,y,atRestr rs ((gg.1.1.1 j).mpr ⟨z,vz⟩) vx,hxy⟩
  obtain ⟨x,vx,_⟩ := gv.1.2 n ((nm n).mpr (.inr rfl))
  obtain ⟨y,hy,ly,dy⟩ : ∃ y, E y B ∧ (E n p → finiteSeq E k m y) ∧
      (¬ E n p → voidSet E y) := by
    by_cases ip : E n p
    · obtain ⟨y,gy,ey⟩ := graphOfFormula H m (fun _ d => d = u)
        (Core.eq none (some (some 0))) (fun _ : Fin 1 => u)
        (fun _ _ => Iff.rfl) (fun _ _ => ⟨u,rfl,fun _ e => e⟩)
      have sy : finiteSeq E k m y := ⟨gy,fun j d vd => ((ey j d).mp vd).2.symm ▸ hu⟩
      exact ⟨y,(hB y).mpr ⟨m,hm,sy⟩,fun _ => sy,fun h => (h ip).elim⟩
    exact ⟨o,(hB o).mpr ⟨o,ho,emptySeq⟩,fun h => (ip h).elim,fun _ => h0⟩
  obtain ⟨z,hz,_⟩ := pairExists E H x y
  have za := (hA z).mpr ⟨x,(ht.atLength H hv gv).1.2.2 _ _ vx,y,hy,hz⟩
  obtain ⟨r',⟨app,gg⟩,_⟩ := facts.2.2 z za m nm
  refine ⟨r',(spec r').mpr ⟨m,v,hv,(ht.atLength H hv gv).1,gg.1,?_⟩,
    m,hm,nm,gg.1,restrOfSub H gg.1 gr (fun d hd => (app d).mpr (.inl hd))⟩
  rintro j d ⟨l,hl',kl⟩
  rcases (app l).mp hl' with old|new
  · obtain ⟨c,b',vc,hcb⟩ := h j d ⟨l,old,kl⟩
    exact ⟨c,b',valSub (subRestr rv) vc,hcb⟩
  obtain ⟨rfl,rfl⟩ := (pairEquality E H j d n z l l kl new).mp rfl
  exact ⟨x,y,vx,hz,fun ip => ⟨m,hm,nm,ly ip⟩,dy⟩

private theorem boundTwo (H : modelsZF E) (hw : leastInductive E w)
    (hi : E i w) (hj : E j w) : ∃ n, E n w ∧ E i n ∧ E j n := by
  obtain ⟨m,hm,im⟩ := hw.1.2 i hi
  obtain ⟨l,hl,jl⟩ := hw.1.2 j hj
  rcases ((omegaOrder E H w hw).2 j hj).2.2.2.1 i hi with h|rfl|h
  · exact ⟨l,hl,(jl _).mpr (.inl h),(jl _).mpr (.inr rfl)⟩
  · exact ⟨m,hm,(im _).mpr (.inr rfl),(im _).mpr (.inr rfl)⟩
  exact ⟨m,hm,(im _).mpr (.inr rfl),(im _).mpr (.inl h)⟩

omit [Nonempty M] in
private theorem cofinalTurn (hw : leastInductive E w) (ap : alternates E w p)
    (hn : E n w) : ∃ i m, E i p ∧ E m w ∧ nextSet E i m ∧ E n m := by
  classical
  obtain ⟨j,hj,nj⟩ := hw.1.2 n hn
  by_cases h : E n p
  · exact ⟨n,j,h,hj,nj,(nj _).mpr (.inr rfl)⟩
  obtain ⟨m,hm,jm⟩ := hw.1.2 j hj
  exact ⟨j,m,not_not.mp (mt (ap.2 n j ⟨hn,hj,nj⟩).mpr h),hm,jm,
    (jm _).mpr (.inl ((nj _).mpr (.inr rfl)))⟩

private theorem readLabel (H : modelsZF E) {r' c : M}
    (L : Lift E w p w x f r') (ip : E i p) (v : graphValue E r' i z)
    (pair : kuratowski E a y z) (val : graphValue E y j c) : graphValue E f j c := by
  obtain ⟨a',y',_,pair',ann,_⟩ := L.2 _ _ v
  have e := ((pairEquality E H a y a' y' z z pair pair').mp rfl).2
  subst y'
  obtain ⟨_,_,_,res⟩ := ann ip
  exact valSub (subRestr res) val

private theorem limitTest (H : modelsZF E) (hw : leastInductive E w)
    (ap : alternates E w p) (P : Presentation E w a t b p D V)
    (gr : graphOn E r w)
    (dense : ∀ n, E n w → ∃ r', Agree E r r' n ∧ Test E w k p D V r') :
    Test E w k p D V r := by
  have ord := omegaOrder E H w hw
  obtain ⟨e,F,U,_,_,ass⟩ := P.2.1
  have digit (i) (hi : E i w) : ∃ u, First E r i u ∧ E u a := by
    obtain ⟨n,hn,sn⟩ := hw.1.2 i hi
    obtain ⟨r',ag,x,R,f,hx,_,_,L⟩ := dense n hn
    obtain ⟨z,vz,_⟩ := gr.1.2 i hi
    obtain ⟨u,y,vu,ku,_⟩ := L.2 i z ((ag i ((sn _).mpr (.inr rfl)) z).mp vz)
    exact ⟨u,⟨z,y,vz,ku⟩,((P.1 x).mp hx).1.2 _ _ vu⟩
  have uniqueFirst (i) (hi : E i w) : ∃! u, First E r i u := by
    obtain ⟨u,hu,_⟩ := digit i hi
    refine ⟨u,hu,?_⟩
    obtain ⟨z,y,vz,kz⟩ := hu
    rintro v ⟨d,l,vd,kd⟩
    exact ((pairEquality E H v l u y d z kd kz).mp (single gr vd vz)).1
  obtain ⟨x,gx,fx⟩ := graphOfFormula H w (First E r)
    (FirstF (some (some 0)) (some none) none) (fun _ : Fin 1 => r)
    (fun _ _ => FirstReal _ _ _ _) uniqueFirst
  have sx : seqOn E a w x := by
    refine ⟨gx,?_⟩
    intro i u v
    obtain ⟨hi,h⟩ := (fx i u).mp v
    obtain ⟨d,hd,da⟩ := digit i hi
    rwa [(uniqueFirst i hi).unique h hd]
  have agreeX {r' x' f' n} (hn : E n w) (ag : Agree E r r' n)
      (L : Lift E w p w x' f' r') (dx : E x' D) : Agree E x x' n := by
    intro i hi u
    have iw := ord.1 n hn i hi
    obtain ⟨z,vz,_⟩ := gr.1.2 i iw
    obtain ⟨d,y,vd,kd,_⟩ := L.2 i z ((ag i hi z).mp vz)
    have v := (fx i d).mpr ⟨iw,z,y,vz,kd⟩
    exact ⟨fun h => single gx v h ▸ vd,
      fun h => single ((P.1 x').mp dx).1.1 vd h ▸ v⟩
  have dx : E x D := by
    refine (P.1 x).mpr ⟨sx,?_⟩
    intro n hn
    obtain ⟨r',ag,x',R',f',d',_,_,L⟩ := dense n hn
    have br := (P.1 x').mp d'
    obtain ⟨s,hs,rs⟩ := br.2 n hn
    have gs := restrOn H br.1.1 (ord.1 n hn) rs
    refine ⟨s,hs,restrOfSub H gx gs (graphIncl H gs ?_)⟩
    intro i u v
    exact (agreeX hn ag L d' i ((gs.1.1 i).mpr ⟨u,v⟩) u).mpr (valSub (subRestr rs) v)
  obtain ⟨R,vR,_⟩ := ass.2.1.1.2 x dx
  have label (j) (hj : E j w) : ∃ c, Label E p r j c ∧ E c k := by
    obtain ⟨i,m,ip,hm,im,jm⟩ := cofinalTurn hw ap hj
    obtain ⟨r',ag,x',R',f',_,_,emb,L⟩ := dense m hm
    obtain ⟨z,vz,_⟩ := gr.1.2 i (ap.1 i ip)
    obtain ⟨u,y,_,ky,ann,_⟩ := L.2 i z ((ag i ((im _).mpr (.inr rfl)) z).mp vz)
    obtain ⟨l,_,il,ry⟩ := ann ip
    obtain ⟨c,vc,_⟩ := emb.1.1.1.2 j hj
    exact ⟨c,⟨i,z,u,y,ip,vz,ky,atRestr ry ((il j).mpr ((im j).mp jm)) vc⟩,emb.1.2 _ _ vc⟩
  have uniqueLabel (j) (hj : E j w) : ∃! c, Label E p r j c := by
    obtain ⟨c,hc,_⟩ := label j hj
    refine ⟨c,hc,?_⟩
    obtain ⟨i,z,u,y,ip,vz,ky,vc⟩ := hc
    rintro d ⟨l,v,h,g,lp,vv,kg,vd⟩
    obtain ⟨m,hm,im,lm⟩ := boundTwo H hw (ap.1 i ip) (ap.1 l lp)
    obtain ⟨r',ag,x',R',f',_,_,emb,L⟩ := dense m hm
    exact single emb.1.1 (readLabel H L lp ((ag l lm v).mp vv) kg vd)
      (readLabel H L ip ((ag i im z).mp vz) ky vc)
  obtain ⟨f,gf,ff⟩ := graphOfFormula H w (Label E p r)
    (LabelF (some (some 0)) (some (some 1)) (some none) none) (![p,r] : Fin 2 → M)
    (fun _ _ => LabelReal _ _ _ _ _) uniqueLabel
  have sf : finiteSeq E k w f := by
    refine ⟨gf,?_⟩
    intro j c v
    obtain ⟨hj,h⟩ := (ff j c).mp v
    obtain ⟨d,hd,dk⟩ := label j hj
    rwa [(uniqueLabel j hj).unique h hd]
  refine ⟨x,R,f,dx,vR,⟨sf,?_⟩,gr,?_⟩
  · intro i j c d vc vd
    have iw := (gf.1.1 i).mpr ⟨c,vc⟩
    have jw := (gf.1.1 j).mpr ⟨d,vd⟩
    obtain ⟨n,hn,ine,jn⟩ := boundTwo H hw iw jw
    obtain ⟨l,m,lp,hm,lm,nm⟩ := cofinalTurn hw ap hn
    obtain ⟨r',ag,x',R',f',dx',vR',emb,L⟩ := dense m hm
    obtain ⟨z,vz,_⟩ := gr.1.2 l (ap.1 l lp)
    obtain ⟨u,y,_,ky,ann,_⟩ := L.2 l z ((ag l ((lm _).mpr (.inr rfl)) z).mp vz)
    obtain ⟨o,_,lo,ry⟩ := ann lp
    have sub := (ord.2 m hm).1 n nm
    have matchF (h v) (hh : E h m) (vh : graphValue E f h v) : graphValue E f' h v := by
      have hw' := ord.1 m hm h hh
      obtain ⟨d',vd',_⟩ := emb.1.1.1.2 h hw'
      have val := (ff h d').mpr ⟨hw',l,z,u,y,lp,vz,ky,
        atRestr ry ((lo _).mpr ((lm _).mp hh)) vd'⟩
      rwa [single gf vh val]
    exact (ass.2.2.2 x x' R R' vR vR' m hm (agreeX hm ag L dx') i (sub i ine)
      j (sub j jn)).trans (emb.2 i j c d (matchF i c (sub i ine) vc) (matchF j d (sub j jn) vd))
  intro i z vz
  obtain ⟨m,hm,im⟩ := hw.1.2 i ((gr.1.1 i).mpr ⟨z,vz⟩)
  obtain ⟨r',ag,x',R',f',_,_,emb,L⟩ := dense m hm
  obtain ⟨u,y,_,ky,ann,dum⟩ := L.2 i z ((ag i ((im _).mpr (.inr rfl)) z).mp vz)
  refine ⟨u,y,(fx i u).mpr ⟨(gr.1.1 i).mpr ⟨z,vz⟩,z,y,vz,ky⟩,ky,?_,dum⟩
  intro ip
  obtain ⟨l,hl,il,ry⟩ := ann ip
  have gy := restrOn H emb.1.1 (ord.1 l hl) ry
  refine ⟨l,hl,il,restrOfSub H gf gy (graphIncl H gy ?_)⟩
  intro j c v
  exact (ff j c).mpr ⟨ord.1 l hl j ((gy.1.1 j).mpr ⟨c,v⟩),i,z,u,y,ip,vz,ky,v⟩

private theorem faultCylinder (H : modelsZF E) (hw : leastInductive E w)
    (ap : alternates E w p) (P : Presentation E w a t b p D V)
    (hr : branch E w A T r) (bad : ¬ Test E w k p D V r) :
    ∃ s, E s T ∧ cyl E w A r s ∧ ∀ y, cyl E w A y s → ¬ Test E w k p D V y := by
  classical
  by_contra no
  apply bad
  apply limitTest H hw ap P hr.1.1
  intro n hn
  obtain ⟨s,hs,rs⟩ := hr.2 n hn
  have gs := restrictSeq H hr.1 ((omegaOrder E H w hw).1 n hn) rs
  by_contra noneFound
  apply no
  refine ⟨s,hs,⟨n,⟨hn,gs⟩,rs⟩,?_⟩
  rintro y ⟨m,gm,ry⟩ test
  rw [domEq H gm.2.1 gs.1] at ry
  apply noneFound
  exact ⟨y,fun i hi v => ⟨fun h => valSub (subRestr ry) (atRestr rs hi h),
    fun h => valSub (subRestr rs) (atRestr ry hi h)⟩,test⟩

private theorem makePay (H : modelsZF E) (w A T k p D V : M) :
    ∃ B, ∀ r, E r B ↔ branch E w A T r ∧ (Test E w k p D V r ↔ starts E p) := by
  obtain ⟨L,hL,_⟩ := existsMaps E H w A
  obtain ⟨B,hB⟩ := cut H L (fun r => branch E w A T r ∧ (Test E w k p D V r ↔ starts E p))
    (InternalPlays.branch (some 0) (some 1) (some 2) none ⊓
      (TestF (some 0) (some 3) (some 4) (some 5) (some 6) none).iff
        (InternalPlays.starts (some 4)))
    (![w,A,T,k,p,D,V] : Fin 7 → M) (by
      intro r
      simp only [satAnd,InternalPlays.branchReal,satIff,TestReal,InternalPlays.startsReal,Option.elim]
      rfl)
  refine ⟨B,fun r => (hB r).trans ⟨And.right,fun h => ⟨(hL r).mpr ⟨h.1.1.1,?_⟩,h⟩⟩⟩
  intro z hz
  obtain ⟨i,hi,y,hy⟩ := h.1.1.1.2 z hz
  exact ⟨i,hi,y,h.1.1.2 i y ⟨z,hz,hy⟩,hy⟩

theorem auxiliary : Expected.auxiliary.{u} := by
  classical
  intro M _ E Z k w a t b p q D V hk G ap aq op P
  have H : modelsZF E := fun σ h => Z σ ((memZFC σ).mpr (.inr h))
  have hw : leastInductive E w := G.1
  obtain ⟨o,_,ok⟩ := hk.1.2
  obtain ⟨A,T,dec⟩ := decorate H hw G.2.1 (k := k) ⟨o,ok⟩ p
  refine ⟨A,T,dec,?_⟩
  obtain ⟨B,hB⟩ := makePay H w A T k p D V
  have gameB : game E w A T B := ⟨G.1,dec.1,fun r h => ((hB r).mp h).1⟩
  have top : openRel E w A T B ∨ closedRel E w A T B := by
    by_cases sp : starts E p
    · right
      rintro r ⟨hr,h⟩
      have bad : ¬ Test E w k p D V r := fun u => h ((hB r).mpr ⟨hr,iff_of_true u sp⟩)
      obtain ⟨s,hs,cs,fault⟩ := faultCylinder H hw ap P hr bad
      exact ⟨s,hs,cs,fun y hy v => fault y hy.2 (((hB y).mp v).2.mpr sp)⟩
    left
    rintro r ⟨hr,h⟩
    have bad := mt ((hB r).mp h).2.mp sp
    obtain ⟨s,hs,cs,fault⟩ := faultCylinder H hw ap P hr bad
    exact ⟨s,hs,cs,fun y hy => (hB y).mpr ⟨hy.1,iff_of_false (fault y hy.2) sp⟩⟩
  obtain ⟨h,S,st,win⟩ := (OpenGame.internal E H w A T B gameB
    (.inr (Z _ ((memZFC _).mpr (.inl rfl))))).1 top
  obtain ⟨z,hz,zero⟩ := hw.1.1
  have same (r) (hr : branch E w A S r) :
      starts E h ↔ (Test E w k p D V r ↔ starts E p) :=
    (win r hr).symm.trans ((hB r).trans (and_iff_right (Opening.branchSub st.1.2.2.1 hr)))
  by_cases e : E z h ↔ E z p
  · have eq := samePlayer H hw st.1.1 ap zero e
    subst h
    left
    refine ⟨S,st,fun r hr => iff_of_true ?_ rfl⟩
    by_cases sp : starts E p
    · exact ((same r hr).mp sp).mpr sp
    by_contra bad
    exact sp ((same r hr).mpr (iff_of_false bad sp))
  have eq := samePlayer H hw st.1.1 aq zero (by
    have l := op z hz
    by_cases hp : E z p
    · exact iff_of_false (fun hh => e (iff_of_true hh hp)) (l.mp hp)
    exact iff_of_true (by by_contra hh; exact e (iff_of_false hh hp)) (not_not.mp (mt l.mpr hp)))
  subst h
  right
  refine ⟨S,st,fun r hr => iff_of_false ?_ (fun eq => e (eq ▸ Iff.rfl))⟩
  intro good
  have l := OpenGame.startOpp H hw op
  by_cases sq : starts E q
  · exact l.mp (((same r hr).mp sq).mp good) sq
  exact sq ((same r hr).mpr (iff_of_true good (l.mpr sq)))

end PC2D1.FND06.Erasure
