import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.WeakStageTests
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakLimits
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.WeakStageTests
open JointFoundations.FND02 FirstOrder.Language WeakRanks WeakOpen WeakBounds WeakCodes WeakLimits
open JointFoundations.FND02.Core (graphOn graphValue setIncl)
open private satAnd satAll satEx satBall satBex satExact satMem satEval satImp satNeg
  satIff from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakRanks
variable {α M : Type} [Nonempty M] {E : M → M → Prop}
local notation "Sat" => Core.satisfies
local notation "G" => graphValue
local notation "Weak" => fun R => SetTheory.models R WeakTheory.base
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "u1" x:max => some x
local notation "u2" x:max => some (some x)
local notation "u3" x:max => some (some (some x))

theorem satProject (s p x y : α) (e : α → M) :
    Sat E (projectForm s p x y) e ↔ Projects E (e s) (e p) (e x) (e y) := by
  simp only [projectForm,Projects,satBall,satImp,satSub,satEx,satAnd,satEval,Option.elim]

theorem satCorrect (pos : Bool) (w a t D C L b s p i u : α) (e : α → M) :
    Sat E (correctForm pos w a t D C L b s p i u) e ↔
    Correct E pos (e w) (e a) (e t) (e D) (e C) (e L) (e b) (e s) (e p) (e i) (e u) := by
  cases pos <;> simp only [correctForm,Correct,Branch,satAll,satImp,satPlay,satProject,
    satTrace,truth,satAnd,satSub,satBall,satIff,satMem,WeakGrafting.satTest,satHits,
    satNeg,Option.elim,id,Bool.false_eq_true,ite_false,ite_true]

variable {w a t b s p m f g u v x y : M}

def Pull (E : M → M → Prop) (s p u v : M) :=
  ∀ z, E z v ↔ E z s ∧ ∃ q, E q u ∧ G E p z q

theorem makePull (H : Weak E) (s p u : M) : ∃ v, Pull E s p u v :=
  subsetWeak H (Core.bex (u1 (0 : Fin 2)) (Core.eval (u2 1) v1 v0)) ![u,p] s
    (fun z => ∃ q, E q u ∧ G E p z q)
    (by intro z; simp only [satBex,satEval,Option.elim]; rfl)

theorem pullHits {a₀ : M} (H : Weak E) (hw : Omega E w) (tr : Tree E w a t)
    (cv : Cover E w a₀ t b s p m f g) (ut : setIncl E u t) (pv : Pull E s p u v)
    (bx : Branch E w b s x) (by' : Branch E w a t y) (pr : Projects E s p x y) :
    Hits E v x ↔ Hits E u y := by
  rw [hitIff,hitIff]
  constructor
  · rintro ⟨z,zv,zx⟩
    obtain ⟨zs,q,qu,zq⟩ := (pv z).mp zv
    obtain ⟨q',zq',qy⟩ := pr z zs zx
    obtain rfl := (cv.2.2.1.1.2 z zs).unique zq zq'
    exact ⟨q,qu,qy⟩
  rintro ⟨q,qu,qy⟩
  obtain ⟨n,nw,fq,_⟩ := tr q (ut q qu)
  obtain ⟨z,zs,fz,zx⟩ := prefixAt (arenaOf H hw cv.1) bx nw
  obtain ⟨q',zq',qy'⟩ := pr z zs zx
  obtain ⟨qt,_,dom,_⟩ := cv.2.2.2.1 z q' zq'
  obtain ⟨k,_,fk,_⟩ := tr q' qt
  have dn : Dom E q' n := (satDom q' n id).mp ((dom n).mp ((satDom z n id).mpr (seqDom fz)))
  obtain rfl := Token.domEq H dn (seqDom fk)
  obtain rfl := seqEq H fq fk ((satPlay w a t y id).mp by').1 qy qy'
  exact ⟨z,(pv z).mpr ⟨zs,q,qu,zq'⟩,zx⟩

def inRow (P U j z : α) : Form α :=
  Core.exist (Core.exist ((Core.eval (u2 P) (u2 j) v1 ⊓ Core.eval (u2 U) (u2 j) v0) ⊓
    Core.bex v0 (Core.eval v2 (u3 z) v0)))

def InRow (E : M → M → Prop) (P U j z : M) :=
  ∃ p u, (G E P j p ∧ G E U j u) ∧ ∃ q, E q u ∧ G E p z q

theorem satInRow (P U j z : α) (e : α → M) :
    Sat E (inRow P U j z) e ↔ InRow E (e P) (e U) (e j) (e z) := by
  simp only [inRow,InRow,satEx,satAnd,satEval,satBex,Option.elim]

theorem pullbacks : Expected.pullbacks := by
  intro M ne E H w b s J T P U d r hw B sd jd _ gp gu covers
  obtain ⟨e,L,Be⟩ := advance H B
  let R := fun j v => ∀ z, E z v ↔ E z s ∧ InRow E P U j z
  have make (j) (_ : E j J) : ∃! v, E v e ∧ R j v := by
    obtain ⟨v,hv⟩ := subsetWeak H (inRow (u1 (0 : Fin 3)) (u1 1) (u1 2) v0)
      ![P,U,j] s (InRow E P U j) (fun _ => satInRow ..)
    exact ⟨v,⟨L.pow (fun z hz => sd z ((hv z).mp hz).1),hv⟩,
      fun _ hu => extWeak H fun z => (hu.2 z).trans (hv z).symm⟩
  obtain ⟨V,gr,sel⟩ := graphWeak H (n := 3)
    (Core.exactSet (Core.mem v0 (u3 0) ⊓ inRow (u3 1) (u3 2) v2 v0) v0)
    ![s,P,U] J e R
    (by intro j v; simp only [satExact,satAnd,satMem,satInRow,Option.elim,R]; rfl) make
  have data {j v} (jv : G E V j v) : E v e ∧ R j v := by
    have hj := (gr.1.1 j).mpr ⟨v,jv⟩
    obtain ⟨u,ue,ju,ru⟩ := sel j hj
    obtain rfl := (gr.1.2 j hj).unique ju jv
    exact ⟨ue,ru⟩
  have small : E V r := by
    apply smallRel Be (subTrans jd L.up) (subRefl e)
    intro z hz
    obtain ⟨j,hj,v,pair⟩ := gr.2 z hz
    exact ⟨j,hj,v,(data ⟨z,hz,pair⟩).1,pair⟩
  refine ⟨V,⟨gr,small,fun _ _ jv => baseIncl Be _ (data jv).1⟩,?_⟩
  intro j t p u v jt jp ju jv
  obtain ⟨ut,a₀,m,f,g,_,cv⟩ := covers j t p u jt jp ju
  have hj := (gr.1.1 j).mpr ⟨v,jv⟩
  have pv : Pull E s p u v := by
    intro z
    rw [(data jv).2 z]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨p',u',⟨jp',ju'⟩,q⟩
      obtain rfl := (gp.1.2 j hj).unique jp jp'
      obtain rfl := (gu.1.2 j hj).unique ju ju'
      exact q
    · exact fun q => ⟨p,u,⟨jp,ju⟩,q⟩
  refine ⟨fun z hz => ((pv z).mp hz).1,?_⟩
  intro a x y tr bx by' pr
  exact pullHits H ((satOmega w id).mp hw) ((satTree w a t id).mp tr) cv ut pv bx by' pr

theorem truthAt {D C L i h : M} (hi : E i D)
    (ev : Sat E (truth D C L v h) id) : E i h ↔ WeakGrafting.Test E D C L v h i := by
  simp only [truth,satAnd,satBall,satIff,satMem,WeakGrafting.satTest,Option.elim,id] at ev
  exact ev.2 i hi

theorem stage : Expected.stage := by
  intro M ne E H w a t D C L i b s p m f g J Y N hw ht hc hi cv kids yes no
  have nat : Omega E w := (satOmega w id).mp hw
  have children (j) : E j J ↔ E j D ∧ Step E i j :=
    (kids j).trans (and_congr_right fun _ => satStep i j id)
  by_cases mark : E i C
  · obtain ⟨j,jd,ij,only⟩ := ((WeakGrafting.satCode w t D C L id).mp hc).1.2 i mark
    obtain ⟨u,ju⟩ := (no.1.1.2 j ((children j).mpr ⟨jd,ij⟩)).exists
    obtain ⟨us,neg⟩ := no.2 j u ju
    refine ⟨u,us,?_⟩
    intro x y v h bx by' pr tv ev
    apply (neg x y v h bx by' pr tv ev).trans
    change (¬ E j h) ↔ E i h
    rw [truthAt hi ev]
    refine ⟨fun n => .inl ⟨mark,j,jd,ij,n⟩,?_⟩
    rintro (⟨_,k,kd,ik,n⟩|⟨nm,_⟩)
    · exact only k kd ik ▸ n
    · exact (nm mark).elim
  by_cases inner : ∃ j, E j D ∧ Step E i j
  · obtain ⟨u,hu⟩ := subsetWeak H
      (Core.bex (u1 (0 : Fin 2)) (Core.exist
        (Core.eval (u3 1) v1 v0 ⊓ Core.mem v2 v0))) ![J,Y] s
      (fun z => ∃ j, E j J ∧ ∃ q, G E Y j q ∧ E z q)
      (by intro z; simp only [satBex,satEx,satAnd,satEval,satMem,Option.elim]; rfl)
    refine ⟨u,fun z hz => ((hu z).mp hz).1,?_⟩
    intro x y v h bx by' pr tv ev
    change Hits E u x ↔ E i h
    rw [truthAt hi ev,hitIff]
    constructor
    · rintro ⟨z,zu,zx⟩
      obtain ⟨_,j,jJ,q,jq,zq⟩ := (hu z).mp zu
      obtain ⟨jd,ij⟩ := (children j).mp jJ
      have ok := (yes.2 j q jq).2 x y v h bx by' pr tv ev
      exact .inr ⟨mark,.inl ⟨j,jd,ij,ok.mp (hitIff.mpr ⟨z,zq,zx⟩)⟩⟩
    · rintro (⟨ic,_⟩|⟨_,(⟨j,jd,ij,jh⟩|⟨leaf,_⟩)⟩)
      · exact (mark ic).elim
      · have jJ := (children j).mpr ⟨jd,ij⟩
        obtain ⟨q,jq⟩ := (yes.1.1.2 j jJ).exists
        obtain ⟨qs,ok⟩ := yes.2 j q jq
        obtain ⟨z,zq,zx⟩ := hitIff.mp ((ok x y v h bx by' pr tv ev).mpr jh)
        exact ⟨z,(hu z).mpr ⟨qs z zq,j,jJ,q,jq,zq⟩,zx⟩
      · exact (leaf inner).elim
  obtain ⟨q,hq⟩ := subsetWeak H (Core.eval (u1 (0 : Fin 2)) (u1 1) v0)
    ![L,i] t (G E L i) (fun _ => satEval ..)
  obtain ⟨u,pu⟩ := makePull H s p q
  refine ⟨u,fun z hz => ((pu z).mp hz).1,?_⟩
  intro x y v h bx by' pr tv ev
  have tr : Trace E t y v := (satTrace t y v id).mp tv
  have qt : setIncl E q t := fun z hz => ((hq z).mp hz).1
  apply (pullHits H nat (arenaOf H nat ht).tree cv qt pu bx by' pr).trans
  change Hits E q y ↔ E i h
  rw [truthAt hi ev,hitIff]
  constructor
  · rintro ⟨z,zq,zy⟩
    obtain ⟨zt,iz⟩ := (hq z).mp zq
    exact .inr ⟨mark,.inr ⟨inner,z,(tr z).mpr ⟨zt,zy⟩,iz⟩⟩
  · rintro (⟨ic,_⟩|⟨_,(⟨j,jd,ij,_⟩|⟨_,z,zv,iz⟩)⟩)
    · exact (mark ic).elim
    · exact (inner ⟨j,jd,ij⟩).elim
    · obtain ⟨zt,zy⟩ := (tr z).mp zv
      exact ⟨z,(hq z).mpr ⟨zt,iz⟩,zy⟩

end PC2D1.FND06.WeakStageTests
