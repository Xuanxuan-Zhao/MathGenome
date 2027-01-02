import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.WeakComposites
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakLimits
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.WeakComposites
open JointFoundations.FND02 FirstOrder.Language WeakRanks WeakOpen WeakBounds WeakLimits
open JointFoundations.FND02.Core (graphOn graphValue setIncl)
open private satAnd satAll satEx satBall satBex satMem satEval satGraph
  satImp satNeg satIff satEq from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WeakRanks
set_option linter.unusedSectionVars false
variable {α M : Type} [Nonempty M] {E : M → M → Prop}
local notation "Sat" => Core.satisfies
local notation "Weak" => fun R => SetTheory.models R WeakTheory.base
local notation "G" => graphValue
local notation "v0" => none
local notation "v1" => some none
local notation "u2" x:max => some (some x)
local notation "u3" x:max => some (some (some x))

theorem satCommutes (u v f : α) (l : α → M) :
    Sat E (commutesForm u v f) l ↔ Commutes E (l u) (l v) (l f) := by
  simp only [commutesForm,Commutes,satAll,satImp,satEval,Option.elim]

theorem satChain (u v x z : α) (l : α → M) :
    Sat E (chainForm u v x z) l ↔ ∃ y, G E (l u) (l x) y ∧ G E (l v) y (l z) := by
  simp only [chainForm,satEx,satAnd,satEval,Option.elim]

theorem satComposite (u v f : α) (l : α → M) :
    Sat E (compositeForm u v f) l ↔ Composite E (l u) (l v) (l f) := by
  simp only [compositeForm,Composite,satCommutes,satChain,satGraph,satEx,satAnd,
    satAll,satIff,satMem,satEval,satImp,Option.elim,and_assoc]

theorem satProjects (s p x y : α) (l : α → M) :
    Sat E (WeakComposites.projectsForm s p x y) l ↔ Projects E (l s) (l p) (l x) (l y) := by
  simp only [WeakComposites.projectsForm,Projects,satBall,satSub,satImp,satEx,
    satAnd,satEval,Option.elim]

theorem satFixed : Expected.satFixed := by
  intro α M ne E m s t p f g l
  simp only [fixedForm,preservedForm,Fixed,agreeForm,depthForm,Depth,Agree,satAll,satAnd,
    satEx,satIff,satImp,satMem,satDom,satSub,satEval,satEq,Option.elim,id,and_assoc]

theorem satTransfer (P : GameRules.Player) (w a t b s p d f : α) (l : α → M) :
    Sat E (transferForm P w a t b s p d f) l ↔
      Transfer E P (l w) (l a) (l t) (l b) (l s) (l p) (l d) (l f) := by
  simp only [transferForm,Transfer,agreeForm,depthForm,Depth,Agree,Branch,satStrat,
    satProjects,satGraph,satPlay,satBall,satAll,satAnd,satEx,satIff,satImp,satMem,
    satDom,satSub,satEval,Option.elim,id,and_assoc]

theorem satCover : Expected.satCover := by
  intro α M ne E w a t b s p d f g l
  simp only [coverForm,Cover,agreeForm,depthForm,Depth,Agree,satTransfer,
    WeakTheory.pruned,satTree,satBex,Core.empty,satNeg,satChild,satBall,satGraph,
    satAll,satAnd,satEx,satIff,satImp,satMem,satDom,satSub,satEval,satEq,
    Option.elim,id,and_assoc]

variable {w a t b s c u p i f g q j h k z x y v d r : M}

theorem buildGraph (H : Weak E) (gu : graphOn E u d) (gv : graphOn E v r)
    (ran : ∀ x y, G E u x y → E y r) :
    ∃ f, Composite E u v f ∧ graphOn E f d := by
  have un := (unionSemantics E).mp (H _ (by simp [WeakTheory.base,SetTheory.weakTheory]))
  obtain ⟨a,ha⟩ := un v
  obtain ⟨b,hb⟩ := un a
  have bound {y z} (yz : G E v y z) : E z b := by
    obtain ⟨e,ev,_,_,l,hl,he⟩ := yz
    exact (hb z).mpr ⟨l,(ha l).mpr ⟨e,ev,(he l).mpr (.inr rfl)⟩,(hl z).mpr (.inr rfl)⟩
  let R := fun x z => ∃ y, G E u x y ∧ G E v y z
  have uniq {x z z'} (hz : R x z) (hz' : R x z') : z = z' := by
    obtain ⟨y,xy,yz⟩ := hz
    obtain ⟨y',xy',yz'⟩ := hz'
    obtain rfl := same gu xy xy'
    exact same gv yz yz'
  obtain ⟨f,gf,sel⟩ := graphWeak H (chainForm (u2 (0 : Fin 2)) (u2 1) v1 v0)
    ![u,v] d b R (by intro x z; rw [satChain]; rfl) (by
      intro x xd
      obtain ⟨y,xy⟩ := (gu.1.1 x).mp xd
      obtain ⟨z,yz⟩ := (gv.1.1 y).mp (ran x y xy)
      exact ⟨z,⟨bound yz,y,xy,yz⟩,fun _ h' => uniq h'.2 ⟨y,xy,yz⟩⟩)
  refine ⟨f,⟨⟨d,gf,gu.1.1⟩,?_,?_⟩,gf⟩
  · intro x y z xy yz
    obtain ⟨l,_,xl,rl⟩ := sel x ((gu.1.1 x).mpr ⟨y,xy⟩)
    exact uniq rl (show R x z from ⟨y,xy,yz⟩) ▸ xl
  intro x z xz
  obtain ⟨l,_,xl,rl⟩ := sel x ((gf.1.1 x).mpr ⟨z,xz⟩)
  exact same gf xl xz ▸ rl

theorem compositeSub (H : Weak E) (cf : Composite E u v f) (cg : Composite E u v g) :
    setIncl E f g := by
  obtain ⟨d,gr,_⟩ := cf.1
  intro e ef
  obtain ⟨x,_,z,xz⟩ := gr.2 e ef
  obtain ⟨y,xy,yz⟩ := cf.2.2 x z ⟨e,ef,xz⟩
  obtain ⟨l,lg,xzl⟩ := cg.2.1 x y z xy yz
  exact (pairWeak H x z).unique xzl xz ▸ lg

theorem family : Expected.family := by
  intro M ne E H d r h u V B hd gr ex
  let R := fun i f => ∃ v, G E V i v ∧ Composite E u v f
  obtain ⟨F,gF,sel⟩ := graphWeak H
    (Core.exist (Core.eval (u3 (0 : Fin 2)) (some v1) v0 ⊓ compositeForm (u3 1) v0 v1))
    ![V,u] h d R (by
      intro i f
      simp only [satEx,satAnd,satEval,satComposite,Option.elim]
      rfl) (by
      intro i ih
      obtain ⟨v,iv⟩ := (gr.1.1 i).mp ih
      obtain ⟨f,fd,cf⟩ := ex i v iv
      refine ⟨f,⟨fd,v,iv,cf⟩,?_⟩
      rintro g ⟨_,v',iv',cg⟩
      obtain rfl := same gr iv iv'
      exact subEq H (compositeSub H cg cf) (compositeSub H cf cg))
  have val {i f} (if' : G E F i f) : E f d ∧ R i f := by
    obtain ⟨g,gd,ig,rg⟩ := sel i ((gF.1.1 i).mpr ⟨f,if'⟩)
    obtain rfl := same gF if' ig
    exact ⟨gd,rg⟩
  refine ⟨F,⟨gF,smallRel B hd (subRefl d) ?_,fun _ _ e => baseIncl B _ (val e).1⟩,?_⟩
  · intro z hz
    obtain ⟨i,ih,f,pair⟩ := gF.2 z hz
    exact ⟨i,ih,f,(val ⟨z,hz,pair⟩).1,pair⟩
  intro i v f iv e
  obtain ⟨fd,v',iv',cf⟩ := val e
  obtain rfl := same gr iv iv'
  exact ⟨fd,cf⟩

theorem projectedSub (A : Arena E w a t) (S : Arena E w b s)
    (C : Cover E w a t b s p d f g) (bx : Branch E w b s x)
    (by' : Branch E w a t y) (py : Projects E s p x y) (pz : Projects E s p x z) :
    setIncl E y z := by
  have fy := ((satPlay w a t y id).mp by').1
  intro e ey
  obtain ⟨i,iw,l,la,il⟩ := fy.1 e ey
  obtain ⟨m,mw,sm⟩ := A.nat.1.2 i iw
  obtain ⟨u,us,fu,ux⟩ := prefixAt S bx mw
  obtain ⟨v,uv,vy⟩ := py u us ux
  obtain ⟨v',uv',vz⟩ := pz u us ux
  obtain rfl := same C.2.2.1 uv uv'
  obtain ⟨vt,_,dom,_⟩ := C.2.2.2.1 u v uv
  obtain ⟨n,_,fv,_⟩ := A.tree v vt
  have dv : Dom E v m := (satDom _ _ id).mp ((dom m).mp ((satDom _ _ id).mpr (seqDom fu)))
  obtain rfl := Token.domEq A.model (seqDom fv) dv
  obtain ⟨l',la',e',ev,il'⟩ := (fv.2 i ((sm i).mpr (.inr rfl))).exists
  obtain rfl := (fy.2 i iw).unique ⟨la,e,ey,il⟩ ⟨la',e',vy e' ev,il'⟩
  exact (pairWeak A.model i l).unique il' il ▸ vz e' ev

theorem project : Expected.project := by
  intro M ne E H w a t b s p d f g hw pr C x bx
  have om : Omega E w := (satOmega w id).mp hw
  have A := arenaOf H om pr
  have S := arenaOf H om C.1
  obtain ⟨y,by',py⟩ := Token.projectGeneral A S (p := p) (by
    intro u us
    obtain ⟨v,uv⟩ := (C.2.2.1.1.1 u).mp us
    obtain ⟨vt,_,dom,_⟩ := C.2.2.2.1 u v uv
    exact ⟨v,vt,uv,fun i di => (satDom _ _ id).mp ((dom i).mp ((satDom _ _ id).mpr di))⟩)
    (fun u v r z uv rz => C.2.2.2.1 r z rz |>.2.2.2 u v uv) bx
  exact ⟨y,⟨by',py⟩,fun _ hz => subEq H (projectedSub A S C bx hz.1 hz.2 py)
    (projectedSub A S C bx by' py hz.2)⟩

variable {P F U m : M}

theorem projectsTrans (C : Cover E w b s c u p i f g) (cp : Commutes E p q P)
    (px : Projects E u p x v) (pv : Projects E s q v y) : Projects E u P x y := by
  intro e eu ex
  obtain ⟨l,el,lv⟩ := px e eu ex
  obtain ⟨n,ln,ny⟩ := pv l (C.2.2.2.1 e l el).1 lv
  exact ⟨n,cp e l n el ln,ny⟩

theorem zeroSub (ez : ∀ x, ¬ E x z) (i : M) : setIncl E z i :=
  fun x hx => (ez x hx).elim

theorem combineTransfer {B : GameRules.Player} {X Y : M}
    (H : Weak E) (C : Cover E w b s c u p i f g) (cp : Commutes E p q P)
    (ez : ∀ x, ¬ E x z) (L : Transfer E B w b s c u p i X)
    (R : Transfer E B w a t b s q j Y) :
    ∃ F, Composite E X Y F ∧ Transfer E B w a t c u P z F := by
  obtain ⟨l,gl,dl⟩ := L.1
  obtain ⟨r,gr,dr⟩ := R.1
  obtain ⟨F,cf,gF⟩ := buildGraph H gl gr (fun x y xy => (dr y).mpr (L.2.1 x y xy).1)
  refine ⟨F,cf,⟨l,gF,dl⟩,?_,?_⟩
  · intro x y xy
    obtain ⟨v,xv,vy⟩ := cf.2.2 x y xy
    obtain ⟨_,ax,liftX⟩ := L.2.1 x v xv
    obtain ⟨sy,av,liftY⟩ := R.2.1 v y vy
    refine ⟨sy,agreeTrans (agreeDown ax (zeroSub ez i)) (agreeDown av (zeroSub ez j)),?_⟩
    intro n bn
    obtain ⟨l,bl,pl⟩ := liftY n bn
    obtain ⟨e,be,pe⟩ := liftX l bl
    exact ⟨e,be,projectsTrans C cp pe pl⟩
  intro m mw x y x' y' xy xy' ag
  obtain ⟨v,xv,vy⟩ := cf.2.2 x y xy
  obtain ⟨v',xv',vy'⟩ := cf.2.2 x' y' xy'
  exact R.2.2 m mw v y v' y' vy vy' (L.2.2 m mw x v x' v' xv xv' ag)

theorem fixedTrans (cp : Composite E p q P) (cf : Composite E f h F)
    (cg : Composite E g k U) (L : Fixed E m u s p f g) (R : Fixed E m s t q h k) :
    Fixed E m u t P F U := by
  refine ⟨agreeTrans L.1 R.1,?_,?_,?_⟩
  · intro x y xy dx
    obtain ⟨v,xv,vy⟩ := cp.2.2 x y xy
    obtain rfl := L.2.1 x v xv dx
    exact R.2.1 x y vy dx
  · intro x y xy
    obtain ⟨v,xv,vy⟩ := cf.2.2 x y xy
    exact agreeTrans (L.2.2.1 x v xv) (R.2.2.1 v y vy)
  intro x y xy
  obtain ⟨v,xv,vy⟩ := cg.2.2 x y xy
  exact agreeTrans (L.2.2.2 x v xv) (R.2.2.2 v y vy)

theorem compose : Expected.compose := by
  intro M ne E H w a t b s c u p i f g q j h k z L R ez
  obtain ⟨P,cp,gP⟩ := buildGraph H L.2.2.1 R.2.2.1 (fun x y xy => (L.2.2.2.1 x y xy).1)
  obtain ⟨F,cf,tF⟩ := combineTransfer H L cp.2.1 ez L.2.2.2.2.1 R.2.2.2.2.1
  obtain ⟨U,cg,tU⟩ := combineTransfer H L cp.2.1 ez L.2.2.2.2.2 R.2.2.2.2.2
  have C : Cover E w a t c u P z F U := by
    refine ⟨L.1,agreeTrans (agreeDown L.2.1 (zeroSub ez i)) (agreeDown R.2.1 (zeroSub ez j)),
      gP,?_,tF,tU⟩
    intro x y xy
    obtain ⟨v,xv,vy⟩ := cp.2.2 x y xy
    obtain ⟨_,fixL,domL,monL⟩ := L.2.2.2.1 x v xv
    obtain ⟨yt,fixR,domR,monR⟩ := R.2.2.2.1 v y vy
    refine ⟨yt,?_,fun n => (domL n).trans (domR n),?_⟩
    · intro dx
      have e := fixL (Simulation.lower dx (zeroSub ez i))
      exact e.trans (fixR (Simulation.lower (e ▸ dx) (zeroSub ez j)))
    intro r l rl rx
    obtain ⟨a',ra,al⟩ := cp.2.2 r l rl
    exact monR a' l al (monL r a' ra rx)
  refine ⟨P,F,U,cp,cf,cg,C,fun _ _ => fixedTrans cp cf cg,?_,?_⟩
  · intro hw pr x y bx by'
    constructor
    · intro py
      obtain ⟨v,bv,pv⟩ := (project M E H w b s c u p i f g hw R.1 L x bx).exists
      obtain ⟨l,bl,pl⟩ := (project M E H w a t b s q j h k hw pr R v bv).exists
      have e := (project M E H w a t c u P z F U hw pr C x bx).unique
        ⟨by',py⟩ ⟨bl,projectsTrans L cp.2.1 pv pl⟩
      exact ⟨v,bv,pv,e.symm ▸ pl⟩
    rintro ⟨v,_,pv,py⟩
    exact projectsTrans L cp.2.1 pv py
  intro d r B ud _ td
  refine ⟨smallRel B ud td ?_,transferBound H B td ud tF,transferBound H B td ud tU⟩
  intro e ep
  obtain ⟨x,xu,y,xy⟩ := gP.2 e ep
  exact ⟨x,xu,y,(C.2.2.2.1 x y ⟨e,ep,xy⟩).1,xy⟩

end PC2D1.FND06.WeakComposites
