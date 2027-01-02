import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalFixation
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FixedDelta

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalStages
open JointFoundations.FND02 JointFoundations.FND02.Core
universe u
namespace PC2D1.FND06.InternalFixation
open InternalIteration InternalEvaluation InternalStages FixedDelta
open Reflection ExtenderTruth ExtenderTruth.Codes
variable {M : Type u} [Nonempty M] {E : M → M → Prop}
  {o t h i j b k r g δ : M}

def universeStage (E : M → M → Prop) : Iteration.Stage := ⟨M,inferInstance,E⟩

theorem inclusion {S : Set M} (s : S.Nonempty) (tr : Core.transitiveClass E S) :
    View (universeStage E) (stage E S s) Subtype.val :=
  ⟨Subtype.val_injective, fun x z =>
    ⟨fun m => ⟨⟨z,tr z x.val m x.property⟩,m,rfl⟩, by rintro ⟨y,m,rfl⟩; exact m⟩⟩

theorem graphUp {V P : Iteration.Stage.{u}} {p : P.X → V.X}
    (v : View V P p) {f a} (hf : graphOn P.r f a) : graphOn V.r (p f) (p a) := by
  refine ⟨⟨fun x => ?_,fun x hx => ?_⟩,fun z hz => ?_⟩
  · constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := (v.members _ _).mp hx
      obtain ⟨y,hy⟩ := (hf.1.1 i).mp hi
      exact ⟨_,v.graph hy⟩
    rintro ⟨y,hy⟩
    obtain ⟨i,l,rfl,rfl,hl⟩ := v.pull hy
    exact v.mem.mpr ((hf.1.1 _).mpr ⟨_,hl⟩)
  · obtain ⟨i,hi,rfl⟩ := (v.members _ _).mp hx
    obtain ⟨y,hy,uy⟩ := hf.1.2 i hi
    refine ⟨_,v.graph hy,fun w hw => ?_⟩
    obtain ⟨l,z,el,rfl,hz⟩ := v.pull hw
    rw [v.inj el] at hz
    exact congrArg p (uy z hz)
  obtain ⟨l,hl,rfl⟩ := (v.members _ _).mp hz
  obtain ⟨x,hx,y,hy⟩ := hf.2 l hl
  exact ⟨_,v.mem.mpr hx,_,v.pair hy⟩

private theorem pairLeftD {α : Type} (a : M) (x y : α) :
    D E (fun s => kuratowski E a (s x) (s y)) :=
  (pairD E (0 : Fin 3) 1 2).sub ![.inr a,.inl x,.inl y]

/-- Restrict an arbitrary ancestor embedding by collecting its tagged requests,
then composing the request graph with the table on its range. -/
theorem restrictMap (Z : SetTheory.models E Core.ZFC) (ho : Omega.leastInductive E o)
    (tab : Table E o t h) (jh : Le E j h)
    {S T : Set M} (s : S.Nonempty) (_w : T.Nonempty) (tr : Core.transitiveClass E S)
    (f : S → T) (maps : ∀ x : S, Map E o t i j x.val (f x).val) :
    Restrictions (universeStage E) (stage E S s) Subtype.val (Subtype.val ∘ f) := by
  have H : modelsZF E := fun φ m => Z φ (.inr m)
  obtain ⟨z,hz,ez⟩ := ho.1.1
  obtain ⟨l,hl,nl⟩ := ho.1.2 _ hz
  obtain ⟨c,_,nc⟩ := ho.1.2 _ hl
  intro a
  let tag := fun x y => ∃ u v, kuratowski E c u y ∧ kuratowski E i v u ∧ kuratowski E j x v
  obtain ⟨F,gF,hF⟩ := D01_09b1.Internal.selectGraph Z a.val tag (by
    intro α x y
    unfold tag
    repeat' first | apply pairLeftD | apply D.and | apply D.ex) (by
      intro x _
      obtain ⟨v,hv⟩ := (pairExists E H j x).exists
      obtain ⟨u,hu⟩ := (pairExists E H i v).exists
      obtain ⟨y,hy⟩ := (pairExists E H c u).exists
      exact ⟨y,u,v,hy,hu,hv⟩)
  obtain ⟨A,hA⟩ := (existsRange E H F).exists
  obtain ⟨d,G,gG,hG⟩ := tab A
  let R := fun x y => ∃ p, graphValue E F x p ∧ graphValue E G p y
  have total (x : S) (hx : E x.val a.val) : R x.val (f x).val := by
    obtain ⟨p,hp,u,v,cp,iu,jv⟩ := hF x.val hx
    exact ⟨p,hp,(hG _ _).mpr ⟨(hA _).mpr ⟨_,hp⟩,z,l,c,u,ez,nl,nc,
      .inr (.inr ⟨cp,i,j,x.val,v,jh,iu,jv,maps x⟩)⟩⟩
  obtain ⟨K,gK,hK⟩ := D01_09b1.Internal.selectGraph Z a.val R (by
    intro α x y
    unfold R
    repeat' first | apply graphC | apply D.and | apply D.ex)
    (fun x hx => ⟨_,total ⟨x,tr _ _ hx a.property⟩ hx⟩)
  refine ⟨K,gK,fun x hx => ?_⟩
  obtain ⟨y,hy,p,hp,py⟩ := hK x.val hx
  obtain ⟨q,hq,qy⟩ := total x hx
  rw [(gF.1.2 _ hx).unique hp hq] at py
  rw [(gG.1.2 q ((gG.1.1 _).mpr ⟨_,py⟩)).unique py qy] at hy
  exact hy

theorem nextBound (H : modelsZF E) (ho : Omega.leastInductive E o) (hh : E h o)
    (ih : E i h) (ij : Next E i j) : Le E j h := by
  have ord := omegaOrder E H o ho
  obtain ⟨s,_,ns,hs⟩ := (ord.2 i (ord.1 _ hh _ ih)).2.2.2.2
  have eq := (extensionalitySemantics E).mp (H _ ((memZF _).mpr (by simp)))
    j s (fun x => (ij x).trans (ns x).symm)
  rw [eq]
  exact ((hs h hh).mp ih).symm

theorem realPresentation (Z : SetTheory.models E Core.ZFC) (fin : InternalIteration.Finite E o t h)
    (st : InternalStages.Result E o t h) (ih : E i h) (ij : Next E i j)
    (act : Active E t i b k r g) :
    let S : Set M := Domain E o t i
    let P : Set M := Domain E o t b
    let T : Set M := Domain E o t j
    ∃ (s : S.Nonempty) (p : P.Nonempty) (w : T.Nonempty)
      (A : Iteration.Active (stage E S s) (stage E P p) (stage E T w)),
      RealStep (V := universeStage E) A Subtype.val Subtype.val Subtype.val ∧
      A.B.cut.val = k ∧ A.B.support.val = r ∧
      (∀ x y, Map E o t b j x.val y.val ↔ A.map x = y) ∧
      SetTheory.elementary (stage E P p).r (stage E T w).r A.map := by
  intro S P T
  have a := st.active i j b k r g ih ij act
  obtain ⟨s,p,w,A,_,hk,hc,hr,_,hid,nm,mp,el⟩ := a.presentation
  have trS := (st.models i s.choose_spec.1).2.1
  have trP := (st.models b p.choose_spec.1).2.1
  have trT := (st.models j w.choose_spec.1).2.1
  have vp := inclusion p trP
  have jh := nextBound (fun φ m => Z φ (.inr m)) fin.2.1 fin.1 ih ij
  refine ⟨s,p,w,A,⟨inclusion s trS,vp,inclusion w trT,hc.trans hk.symm,hid,?_,
    restrictMap Z fin.2.1 st.table jh p w trP A.map (fun x => (mp x _).mpr rfl)⟩,hc,hr,mp,el⟩
  intro I hi y
  have gI : graphOn E I.val.val k := hc ▸ graphUp vp (parentGraph A I)
  have ev (x) (hx : E x k) : graphValue E I.val.val x x := by
    have m : E x A.B.cut.val := hc.symm ▸ hx
    obtain ⟨l,e⟩ := coord A ⟨x,trP _ _ m A.B.cut.property⟩ m
    have v := parentVal A I l
    rw [hi,e] at v
    exact vp.graph v
  have yr : E y.val.val r := by
    rw [← hr]
    exact (congrArg (fun R => R y.val A.B.support) A.supply).mp y.property
  exact a.realizes.extended.1.functional i ((ij i).mpr (.inr rfl)) _ _ _ _ (nm I y)
    (a.seeds _ I.val.property gI ev _ yr)

theorem deltaStep (Z : SetTheory.models E Core.ZFC) (fin : InternalIteration.Finite E o t h)
    (st : InternalStages.Result E o t h) (ih : E i h) (ij : Next E i j)
    (act : Active E t i b k r g) (W : Woodin.IsWoodin E δ)
    (Wp : WoodinAt E o t b δ) (rd : E r δ) : Map E o t b j δ δ := by
  obtain ⟨s,p,w,A,real,_,hr,mp,_⟩ := realPresentation Z fin st ih ij act
  obtain ⟨m,wd⟩ := Wp
  let d : (stage E (Domain E o t b) p).X := ⟨δ,m⟩
  have Zp : SetTheory.models (stage E (Domain E o t b) p).r Core.ZFC :=
    (st.models b m.1).2.2
  have lt : E A.B.support.val δ := hr.symm ▸ rd
  exact (mp d ⟨δ,st.ordinals _ w.choose_spec.1 δ W.1.1⟩).mpr
    (Subtype.ext (ambientDelta real Z Zp (d := d) W wd lt))

section
variable {V P T : Iteration.Stage.{u}} {p : P.X → V.X} {q : T.X → V.X}
  {R : V.X → V.X → Prop} {U L : P.X → P.X → Prop}

/-- Compare stage ranks with ambient ranks using a set of labels on a
transitive level containing the input. Only ambient ordinals are minimized. -/
theorem rankDown (H : modelsZF V.r) (Hp : modelsZF P.r) (v : View V P p)
    (rk : Rank.ranks V.r R) (dr : Def₂ V.r R)
    (hh : hierarchy P.r U L) (du : Def₂ P.r U)
    {x i a k} (ok : isOrdSet V.r k) (rx : R (p x) i) (ik : V.r i k)
    (ux : U x a) : V.r (p a) k := by
  obtain ⟨_,_,lev,hx⟩ := hh.2.2.2.2 x
  obtain ⟨f,gf,ef,_⟩ := Factor.labelLevel Hp hh du lev
  have tr := (hh.2.2.2.1 _ _ lev).1
  let bad := fun j => ∃ y l, R y j ∧ graphValue V.r (p f) y l ∧ ¬ setIncl V.r l j
  obtain ⟨D,hD⟩ := Factor.Tree.subset H k bad (by
    unfold bad setIncl
    repeat' first | apply dr | apply graphC | apply D.mem | apply D.neg | apply D.imp |
      apply D.all | apply D.and | apply D.ex)
  have down {l j b} (ob : isOrdSet V.r b) (jb : V.r j b)
      (ol : isOrdSet V.r l) (sub : setIncl V.r l j) : V.r l b := by
    rcases (ordinalComparison _ H _ _ ol (ordMember ob jb)).2.2.2.1.mp sub with m|e
    · exact ob.1 _ jb _ m
    exact e.symm ▸ jb
  apply down ok ik (v.ord H (hh.1.2 _ _ ux).1)
  by_contra no
  obtain ⟨j,hj,mn⟩ := ok.2.1 D (fun z hz => ((hD z).mp hz).1)
    ⟨i,(hD _).mpr ⟨ik,_,_,rx,v.graph ((ef _ _).mpr ⟨hx,ux⟩),no⟩⟩
  obtain ⟨jk,y,l,ry,gl,ns⟩ := (hD j).mp hj
  obtain ⟨u,b,rfl,rfl,gu⟩ := v.pull gl
  obtain ⟨hu,ub⟩ := (ef _ _).mp gu
  have oj := ordMember ok jk
  apply ns
  intro z hz
  obtain ⟨c,cb,rfl⟩ := (v.members _ _).mp hz
  obtain ⟨d,du',e,de,ce⟩ := ((hh.1.2 _ _ ub).2.1 c).mp cb
  obtain ⟨w,rw,_⟩ := rk.1 (p d)
  have wj := ((rk.2 _ _ ry).2.1 w).mpr ⟨_,v.mem.mpr du',_,rw,.inr rfl⟩
  have ej : V.r (p e) j := by
    apply down oj wj (v.ord H (hh.1.2 _ _ de).1)
    by_contra ne
    exact mn w ((hD _).mpr ⟨ok.1 _ jk _ wj,_,_,rw,
      v.graph ((ef _ _).mpr ⟨tr _ hu _ du',de⟩),ne⟩) wj
  exact ce.elim (fun m => oj.1 _ ej _ (v.mem.mpr m)) (fun eq => eq.symm ▸ ej)

/-- Minimize the stage rank of a moved point using two set restrictions.
For a putative extra member, the image of the descending label graph gives
an ambient bound, so agreement puts the member back in the predecessor. -/
theorem lowInView (H : modelsZF V.r) (Hp : modelsZF P.r)
    (v : View V P p) (w : View V T q) {f : P.X → T.X}
    (el : SetTheory.elementary P.r T.r f) (codes : Restrictions V P p (q ∘ f))
    {k} (ok : isOrdSet P.r k) (fix : ∀ a, P.r a k → q (f a) = p a)
    (rk : Rank.ranks V.r R) (dr : Def₂ V.r R)
    (back : ∀ y a, R (q y) a → V.r a (p k) → ∃ x, p x = q y)
    {x i} (rx : R (p x) i) (ik : V.r i (p k)) : q (f x) = p x := by
  obtain ⟨U,L,hh,du⟩ := hierarchyExists Hp
  obtain ⟨A,hA,_⟩ := hh.2.2.1 k ok
  have level := (hh.2.2.2.1 _ _ hA).2.2.2.2.2
  obtain ⟨g,gg,eg,dg⟩ := Factor.labelLevel Hp hh du hA
  obtain ⟨c,gc,ec⟩ := codes A
  let bad := fun a => ∃ z y, graphValue V.r (p g) z a ∧ graphValue V.r c z y ∧ ¬ y = z
  obtain ⟨D,hD⟩ := Factor.Tree.subset H (p k) bad (by
    unfold bad
    repeat' first | apply graphC | apply D01_09a1.equalD | apply D.neg | apply D.and | apply D.ex)
  have moved {z l} (u : U z l) (lk : P.r l k) (ne : q (f z) ≠ p z) : V.r (p l) D := by
    have za := (level _ _ u).mpr lk
    exact (hD _).mpr ⟨v.mem.mpr lk,_,_,v.graph ((eg _ _).mpr ⟨za,u⟩),ec z za,ne⟩
  obtain ⟨l,ul,_⟩ := hh.1.1 x
  have pk := v.ord H ok
  have lk := v.mem.mp (rankDown H Hp v rk dr hh du pk rx ik ul)
  by_contra ne
  obtain ⟨a,ha,mn⟩ := pk.2.1 D (fun z hz => ((hD z).mp hz).1) ⟨_,moved ul lk ne⟩
  obtain ⟨ak,z,y,gz,cy,ny⟩ := (hD _).mp ha
  obtain ⟨u,b,rfl,rfl,gu⟩ := v.pull gz
  obtain ⟨ua,ub⟩ := (eg _ _).mp gu
  have bk := v.mem.mp ak
  have ih (t m) (ut : U t m) (mb : P.r m b) : q (f t) = p t := by
    by_contra n
    exact mn _ (moved ut (ok.1 _ bk _ mb) n) (v.mem.mpr mb)
  apply ny
  refine ((gc.1.2 _ (v.mem.mpr ua)).unique cy (ec _ ua)).trans ?_
  change q (f u) = p u
  have mem (t) : V.r (q (f t)) (q (f u)) ↔ V.r (p t) (p u) :=
    w.mem.trans ((el (Core.mem (0 : Fin 2) 1) ![t,u]).symm.trans v.mem.symm)
  apply (extensionalitySemantics V.r).mp (H _ ((memZF _).mpr (by simp)))
  intro z
  constructor
  · intro m
    obtain ⟨t,mt,rfl⟩ := (w.members _ _).mp m
    have d := (descReal T (f g)).mp ((el (Factor.descF (0 : Fin 1)) (fun _ => g)).mp
      ((descReal P g).mpr dg))
    have gv : graphValue T.r (f g) (f u) (f b) :=
      (evalReal T.r (0 : Fin 3) 1 2 (f ∘ ![g,u,b])).mp
        ((el (Core.eval (0 : Fin 3) 1 2) ![g,u,b]).mp
          ((evalReal P.r (0 : Fin 3) 1 2 ![g,u,b]).mpr gu))
    obtain ⟨j',jb,vt⟩ := d _ _ gv _ mt
    have lt := w.mem.mpr jb
    rw [fix _ bk] at lt
    obtain ⟨a,ra,_⟩ := rk.1 (q t)
    have ob := ordMember pk ak
    have ab := Factor.rankUpper H rk dr ob (w.desc d) lt (w.graph vt) ra
    obtain ⟨s,es⟩ := back t a ra (pk.1 _ ak _ ab)
    rw [← es] at ra ⊢
    obtain ⟨n,un,_⟩ := hh.1.1 s
    have e := ih s n un (v.mem.mp (rankDown H Hp v rk dr hh du ob ra ab un))
    apply (mem s).mp
    rw [e,es]
    exact w.mem.mpr mt
  intro m
  obtain ⟨t,mt,rfl⟩ := (v.members _ _).mp m
  obtain ⟨n,un,_⟩ := hh.1.1 t
  have nb := ((hh.1.2 _ _ ub).2.1 n).mpr ⟨t,mt,n,un,.inr rfl⟩
  have hm := (mem t).mpr (v.mem.mpr mt)
  rwa [ih _ _ un nb] at hm
end

theorem edgeLow (Z : SetTheory.models E Core.ZFC) (fin : InternalIteration.Finite E o t h)
    (st : InternalStages.Result E o t h) (ih : E i h) (ij : Next E i j)
    (act : Active E t i b k r g) (x : M) (hx : Domain E o t b x)
    (a : M) (ra : AtRank E x a) (ak : E a k) : Map E o t b j x x := by
  obtain ⟨s,p,w,A,real,hc,_,mp,el⟩ := realPresentation Z fin st ih ij act
  have step := st.active i j b k r g ih ij act
  obtain ⟨l,ol,kl,_,agree⟩ := step.small
  have kr := step.usable.1.2.2.2.2.1
  have ord := step.usable.1.2.2.2.2.2.2.1.1
  have Zp : SetTheory.models (stage E (Domain E o t b) p).r Core.ZFC :=
    (st.models b hx.1).2.2
  have ok : isOrdSet (stage E (Domain E o t b) p).r A.B.cut := by
    apply (ordinalRealize _ (fun _ : Unit => A.B.cut) ()).2.1.mp
    rw [← A.parent]
    exact A.B.ground.ord
  obtain ⟨R,rk,dr,rx⟩ := ra
  have fixed : (A.map ⟨x,hx⟩).val = x := by
    refine lowInView (fun φ m => Z φ (.inr m)) (fun φ m => Zp φ (.inr m))
      real.parent real.target el real.codes ok (evaluate real).1 rk dr ?_
      (x := ⟨x,hx⟩) (i := a) rx (show E a A.B.cut.val from hc.symm ▸ ak)
    intro y u ry uk
    change E u A.B.cut.val at uk
    rw [hc] at uk
    exact ⟨⟨y.val,(agree R rk dr _ _ ry (ol.1 _ kl _ uk)).mp
      ((step.agreement R rk dr _ _ ry (ord.1 _ kr _ uk)).mpr y.property)⟩,rfl⟩
  have m := (mp ⟨x,hx⟩ _).mpr rfl
  rw [fixed] at m
  exact m

open private minimalMember from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

section
variable (H : modelsZF E) (fin : InternalIteration.Finite E o t h)
include H fin

theorem nodeBound (nj : Node E o t j) : Le E j h := by
  rcases nj.2 with e|⟨l,y,n,m⟩
  · rcases ((omegaOrder E H o fin.2.1).2 h fin.1).2.2.2.1 j nj.1 with m|m|m
    · exact .inl m
    · exact .inr m
    exact (e _ m).elim
  exact nextBound H fin.2.1 fin.1 ((fin.2.2.1.1.1 l).mpr ⟨y,m⟩) n

theorem nodeOfLe (jh : Le E j h) : Node E o t j := by
  have ord := omegaOrder E H o fin.2.1
  have jo : E j o := jh.elim (fun m => ord.1 _ fin.1 _ m) (fun e => e.symm ▸ fin.1)
  refine ⟨jo,?_⟩
  rcases (ord.2 j jo).2.2.1 with e|⟨l,_,n⟩
  · exact .inl e
  have lj := (n l).mpr (.inr rfl)
  have lh := jh.elim (fun m => (ord.2 _ fin.1).1 _ m _ lj) (fun e => e ▸ lj)
  obtain ⟨y,m⟩ := (fin.2.2.1.1.1 l).mp lh
  exact .inr ⟨l,y,n,m⟩

variable (st : InternalStages.Result E o t h)
include st

omit H [Nonempty M] in
theorem previous (nj : Node E o t j) (nz : ¬ Zero E j) :
    ∃ b, E b j ∧ Link E t b j ∧ Ancestor E o t b j ∧
      ((∀ x, Domain E o t b x → Map E o t b j x x) ∨
        ∃ i k r g, E i h ∧ Next E i j ∧ Active E t i b k r g) := by
  obtain ⟨i,y,n,gy⟩ := nj.2.resolve_left nz
  have ih := (fin.2.2.1.1.1 i).mpr ⟨_,gy⟩
  rcases fin.2.2.2 _ ih with pad|⟨b,k,r,g,a,le,_⟩
  · have padStep := st.pads _ _ ih n pad
    exact ⟨i,(n i).mpr (.inr rfl),⟨i,n,.inl ⟨pad,rfl⟩⟩,padStep.1.2.1,
      .inl fun x hx => (padStep.2.2 x x).mpr ⟨hx,rfl⟩⟩
  exact ⟨b,(n b).mpr le,⟨i,n,.inr ⟨k,r,g,a⟩⟩,
    (st.active _ _ _ _ _ _ ih n a).realizes.extended.2.1,.inr ⟨i,k,r,g,ih,n,a⟩⟩

theorem fromZero {z} (ez : Zero E z) (nj : Node E o t j) : Ancestor E o t z j := by
  have zo : E z o := (st.root z ez z).1.1
  have ord := omegaOrder E H o fin.2.1
  have tr := (ord.2 j nj.1).1
  have zj : Le E z j := by
    rcases (ord.2 j nj.1).2.2.2.1 z zo with m|m|m
    · exact .inl m
    · exact .inr m
    exact (ez _ m).elim
  refine ⟨⟨zo,.inl ez⟩,nj,zj,fun A m closed => ?_⟩
  obtain ⟨s,_,ns⟩ := fin.2.1.1.2 _ nj.1
  obtain ⟨D,hD⟩ := Factor.Tree.subset H s (fun n => E n A) (memC E () A)
  obtain ⟨n,hn,mn⟩ := minimalMember H D ⟨j,(hD j).mpr ⟨(ns _).mpr (.inr rfl),m⟩⟩
  obtain ⟨sn,an⟩ := (hD n).mp hn
  have le : Le E n j := (ns n).mp sn
  have en : Zero E n := by
    by_contra ne
    have nh : Le E n h := by
      rcases nodeBound H fin nj with jh|eq
      · exact .inl (le.elim (fun e => (ord.2 h fin.1).1 _ jh _ e) (fun e => e.symm ▸ jh))
      exact eq ▸ le
    obtain ⟨b,bn,link,_⟩ := previous fin st (nodeOfLe H fin nh) ne
    have bj : E b j := le.elim (fun e => tr _ e _ bn) (fun e => e ▸ bn)
    exact mn b ((hD b).mpr ⟨(ns _).mpr (.inl bj),closed _ _ an le link⟩) bn
  have eq : z = n := extSet H fun x => iff_of_false (ez x) (en x)
  rwa [eq]
end

section
variable (Z : SetTheory.models E Core.ZFC) (fin : InternalIteration.Finite E o t h)
  (st : InternalStages.Result E o t h) {z : M} (ez : Zero E z)
include Z fin st ez

/-- The invariant uses the root image of one fixed parameter at variable
internal time. Its failure set is separated using two graphs in V. -/
theorem propagate (x : M)
    (step : ∀ i j b k r g, E i h → Next E i j → Active E t i b k r g →
      Map E o t z b x x → Map E o t b j x x) :
    ∀ j, Node E o t j → Map E o t z j x x := by
  have H : modelsZF E := fun φ m => Z φ (.inr m)
  obtain ⟨a,ha,ea⟩ := fin.2.1.1.1
  obtain ⟨l,hl,nl⟩ := fin.2.1.1.2 _ ha
  obtain ⟨c,_,nc⟩ := fin.2.1.1.2 _ hl
  obtain ⟨s,_,ns⟩ := fin.2.1.1.2 _ fin.1
  let tag := fun n y => ∃ u v, kuratowski E c u y ∧ kuratowski E z v u ∧ kuratowski E n x v
  obtain ⟨F,gF,hF⟩ := D01_09b1.Internal.selectGraph Z s tag (by
    intro α n y
    unfold tag
    apply D.ex
    apply D.ex
    apply D.and
    · apply pairLeftD
    apply D.and
    · apply pairLeftD
    exact (pairD E (0 : Fin 3) 1 2).sub ![.inl (some (some n)),.inr x,.inl none]) (by
      intro n _
      obtain ⟨v,hv⟩ := (pairExists E H n x).exists
      obtain ⟨u,hu⟩ := (pairExists E H z v).exists
      obtain ⟨y,hy⟩ := (pairExists E H c u).exists
      exact ⟨y,u,v,hy,hu,hv⟩)
  obtain ⟨A,hA⟩ := (existsRange E H F).exists
  obtain ⟨d,G,gG,hG⟩ := st.table A
  let good := fun n => ∃ p, graphValue E F n p ∧ graphValue E G p x
  have iffGood (n) (hn : E n s) : good n ↔ Map E o t z n x x := by
    obtain ⟨p,hp,u,v,cp,zu,nv⟩ := hF n hn
    have nh : Le E n h := (ns _).mp hn
    have val (y) (m : Map E o t z n x y) : graphValue E G p y :=
      (hG _ _).mpr ⟨(hA _).mpr ⟨_,hp⟩,a,l,c,u,ea,nl,nc,
        .inr (.inr ⟨cp,z,n,x,v,nh,zu,nv,m⟩)⟩
    refine ⟨?_,fun m => ⟨_,hp,val x m⟩⟩
    rintro ⟨q,hq,hx⟩
    rw [(gF.1.2 _ hn).unique hq hp] at hx
    have node := nodeOfLe H fin nh
    obtain ⟨y,my,_⟩ := (st.evaluated _ node).total z n (.inr rfl)
      (fromZero H fin st ez node) x (st.root z ez x)
    rwa [(gG.1.2 _ ((gG.1.1 _).mpr ⟨_,hx⟩)).unique (val y my) hx] at my
  obtain ⟨D,hD⟩ := Factor.Tree.subset H s (fun n => ¬ good n) (by
    unfold good
    apply D.neg
    apply D.ex
    apply D.and
    · apply graphC
    exact (graphC E G (0 : Fin 2) 1).sub ![.inl none,.inr x])
  intro j nj
  by_contra fail
  have js := (ns j).mpr (nodeBound H fin nj)
  obtain ⟨n,hn,mn⟩ := minimalMember H D ⟨j,(hD _).mpr ⟨js,mt (iffGood j js).mp fail⟩⟩
  obtain ⟨sn,ng⟩ := (hD n).mp hn
  apply ng
  apply (iffGood n sn).mpr
  have nn := nodeOfLe H fin ((ns _).mp sn)
  have ev := st.evaluated _ nn
  by_cases en : Zero E n
  · have eq : z = n := extSet H fun u => iff_of_false (ez u) (en u)
    subst n
    exact (ev.identity _ (.inr rfl) _ _).mpr ⟨st.root z ez x,rfl⟩
  obtain ⟨b,bn,_,anc,edge⟩ := previous fin st nn en
  have bs := (ns b).mpr (nodeBound H fin anc.1)
  have m : Map E o t z b x x := by
    apply (iffGood _ bs).mp
    by_contra bad
    exact mn b ((hD b).mpr ⟨bs,bad⟩) bn
  refine (ev.compose _ _ _ (.inr rfl) m.1 anc _ _).mpr ⟨x,m,?_⟩
  rcases edge with pad|⟨i,k,r,g,ih,ij,act⟩
  · obtain ⟨_,_,_,_,_,hx,dom,_⟩ := m.2
    exact pad x (dom _ _ hx)
  exact step i n b k r g ih ij act m

theorem between {x} (all : ∀ j, Node E o t j → Map E o t z j x x)
    (anc : Ancestor E o t i j) : Map E o t i j x x := by
  have H : modelsZF E := fun φ m => Z φ (.inr m)
  have ev := st.evaluated _ anc.2.1
  have zi := fromZero H fin st ez anc.1
  obtain ⟨y,m,n⟩ := (ev.compose _ _ _ (.inr rfl) zi anc _ _).mp (all _ anc.2.1)
  rwa [(ev.total _ _ anc.2.2.1 zi x (st.root _ ez x)).unique m (all _ anc.1)] at n
end

theorem rootElementary (st : InternalStages.Result E o t h) {z} (ez : Zero E z)
    (anc : Ancestor E o t z j) :
    let T : Set M := Domain E o t j
    ∃ (w : T.Nonempty) (f : M → T), SetTheory.elementary E (stage E T w).r f ∧
      ∀ x y, Map E o t z j x y.val ↔ f x = y := by
  intro T
  obtain ⟨s,w,g,mg,el⟩ := st.elementary _ _ anc
  let S : Set M := Domain E o t z
  let e : M ≃ S := ⟨fun x => ⟨x,st.root z ez x⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  refine ⟨w,g ∘ e,?_,fun x y => mg (e x) y⟩
  let _ := Core.interpret E
  let _ := Core.interpret (stage E S s).r
  let iso : FirstOrder.Language.Equiv L M (stage E S s).X :=
    { toEquiv := e
      map_fun' := fun f => nomatch f
      map_rel' := fun _ _ => Iff.rfl }
  intro n φ v
  exact (FirstOrder.Language.StrongHomClass.realize_formula iso φ (v := v)).symm.trans
    (el φ (e ∘ v))

theorem assemble
    (transfer : ∀ {V : Type u} [Nonempty V] (r : V → V → Prop),
      SetTheory.models r Core.ZFC → ∀ (T : Iteration.Stage.{u}),
      SetTheory.models T.r Core.ZFC → ∀ f, SetTheory.elementary r T.r f →
      ∀ d, Woodin.IsWoodin r d → Woodin.IsWoodin T.r (f d))
    (stages : InternalStages.Expected.stages.{u}) : Expected.fixed.{u} := by
  intro V _ E Z o ho t h fin δ θ W _ _ bounds
  have H : modelsZF E := fun φ m => Z φ (.inr m)
  have st := stages E Z o ho t h (.inl fin.1) fin.2
  obtain ⟨z,_,ez⟩ := ho.1.1
  have wood (j) (m : Map E o t z j δ δ) : WoodinAt E o t j δ := by
    obtain ⟨w,f,el,mp⟩ := rootElementary st ez m.1
    have nj := m.1.2.1
    have md := st.ordinals j nj δ W.1.1
    have wd := transfer E Z (stage E (Domain E o t j) w) (st.models j nj).2.2 f el δ W
    rw [(mp δ ⟨δ,md⟩).mp m] at wd
    exact ⟨md,wd⟩
  have deltaRoot := propagate Z fin st ez δ (fun i j b k r g ih ij act m =>
    deltaStep Z fin st ih ij act W (wood b m) (bounds _ _ _ _ _ ih act).2)
  have lowRoot (u) (eu : Zero E u) (x a) (rx : AtRank E x a) (le : Le E a θ) :=
    propagate Z fin st eu x (by
      intro i j b k r g ih ij act m
      obtain ⟨_,_,_,_,_,vx,dom,_⟩ := m.2
      have tk := (bounds _ _ _ _ _ ih act).1
      obtain ⟨l,ol,kl,_⟩ := (st.active _ _ _ _ _ _ ih ij act).small
      have ak := le.elim (fun e => (ordMember ol kl).1 _ tk _ e) (fun e => e.symm ▸ tk)
      exact edgeLow Z fin st ih ij act x (dom _ _ vx) a rx ak)
  exact ⟨fun i ni => wood i (deltaRoot i ni),
    fun _ _ => between Z fin st ez deltaRoot,
    fun _ _ anc x _ a rx le => between Z fin st ez (lowRoot z ez x a rx le) anc,
    fun u eu j nj x a rx le => lowRoot u eu x a rx le j nj,
    fun _ _ _ _ _ _ ih ij act => edgeLow Z fin st ih ij act⟩

namespace WitnessCode
open PreExtender
variable {B : Base M M} {F : Extender B} {p : M}

def Pairing (B : Base M M) (p : M) :=
  ∀ x y z, join B.r p x y z ↔
    ∃ a b : B.Lg, a.val = x ∧ b.val = y ∧ (B.large.pair a b).val = z

theorem atomReal (H : modelsZF B.r) (U : UniverseBase B) (hp : Pairing B p)
    (R : M → M → Prop) (x y : ExtenderTruth.Rep B) :
    Atom B.r p B.κ F.graph R x.1.val x.2.val y.1.val y.2.val ↔
      atom F.toShort R x y := by
  have hitPair (i j : B.Lg) z :
      Pair B.r p i.val j.val z ↔ (B.large.pair i j).val = z := by
    refine ⟨fun h => ?_,fun e => (hp _ _ _).mpr ⟨i,j,rfl,rfl,e⟩⟩
    obtain ⟨a,b,ea,eb,hz⟩ := (hp _ _ _).mp h
    rwa [show a = i from Subtype.ext ea,show b = j from Subtype.ext eb] at hz
  have test (X : B.Input) (u) (hu : Names u X.val) :
      Binary B.r p B.κ u (fun i j => ∃ a b, graphValue B.r x.1.val i a ∧
        graphValue B.r y.1.val j b ∧ R a b) ↔
      ∀ t : Fin 2 → B.K, R (value x.1 (t 0)) (value y.1 (t 1)) ↔
        PreExtender.tuple B.small.pair 1 t ∈ X.val := by
    have ev (i j : B.K) : (∃ a b, graphValue B.r x.1.val i.val a ∧
        graphValue B.r y.1.val j.val b ∧ R a b) ↔ R (value x.1 i) (value y.1 j) := by
      simp [valReal U]
    constructor
    · intro d t
      exact (ev _ _).symm.trans ((d _ _ _ (t 0).property (t 1).property
        ((hitPair (B.lift (t 0)) (B.lift (t 1)) _).mpr (B.restrictPair _ _).symm)).symm.trans
        (hu.2 _))
    intro d i j z hi hj hz
    let a : B.K := ⟨i,hi⟩
    let b : B.K := ⟨j,hj⟩
    have e := (B.restrictPair a b).trans ((hitPair (B.lift a) (B.lift b) _).mp hz)
    rw [← e]
    exact (hu.2 _).trans ((d ![a,b]).symm.trans (ev a b).symm)
  constructor
  · rintro ⟨u,v,z,⟨l,m,kl⟩,hz,mz,d⟩
    obtain ⟨X,a,b,ha,hb,kb⟩ := F.codes.2 l m
    obtain ⟨rfl,rfl⟩ := (pairEquality _ H _ _ _ _ _ _ kl kb).mp rfl
    rw [← (hitPair _ _ _).mp hz] at mz
    exact ⟨_,⟨X,(test X _ ha).mp d,fun _ => Iff.rfl⟩,(hb.2 _).mp mz⟩
  rintro ⟨D,⟨X,m,n⟩,e⟩
  obtain ⟨a,b,ha,hb,ab⟩ := F.codes.1 X
  exact ⟨a,b,_,ab,(hitPair _ _ _).mpr rfl,(hb.2 _).mpr ((n _).mp e),(test X _ ha).mpr m⟩

def ValidCode (E : M → M → Prop) (k r x : M) :=
  ∃ f a, graphOn E f k ∧ E a r ∧ kuratowski E f a x

def Rel (E : M → M → Prop) (p k g : M) (R : M → M → Prop) (x y : M) :=
  ∃ f a l c, kuratowski E f a x ∧ kuratowski E l c y ∧ Atom E p k g R f a l c

def Image (E : M → M → Prop) (p k r g x q : M) :=
  ∀ f, graphOn E f k → (∀ i, E i k → graphValue E f i q) →
    ∀ a, E a r → ∀ y, kuratowski E f a y → Rel E p k g E x y

def Members (E : M → M → Prop) (p k r g α e x A : M) :=
  ∀ y, ValidCode E k r y → (Rel E p k g E y x ↔
    ∃ i z, E i α ∧ E i A ∧ graphValue E e i z ∧ Rel E p k g Eq y z)

def TestCode (E : M → M → Prop) (p k r g H α : M) :=
  ∃ D e, (∀ x, E x D ↔ E x H ∧ E x k) ∧ graphOn E e α ∧
    (∀ i, E i α → ∃ x, graphValue E e i x ∧ ValidCode E k r x ∧
      Members E p k r g α e x i ∧ Image E p k r g x k ∧ (Image E p k r g x D ↔ E i H)) ∧
    ∀ ξ, E ξ α → ∀ X, setIncl E X ξ → ∃ x, ValidCode E k r x ∧ Members E p k r g α e x X

omit [Nonempty M] in
theorem validReal (U : UniverseBase B) (x : M) :
    ValidCode B.r B.κ B.support x ↔ ∃ a : ExtenderTruth.Rep B, pairCode a x := by
  constructor
  · rintro ⟨f,a,hf,ha,kp⟩
    exact ⟨(⟨f,(fnReal U f).mp hf⟩,⟨a,ha⟩),kp⟩
  rintro ⟨a,ha⟩
  exact ⟨_,_,(fnReal U _).mpr a.1.property,a.2.property,ha⟩

theorem relReal (H : modelsZF B.r) (U : UniverseBase B) (hp : Pairing B p)
    (R : M → M → Prop) {a b : ExtenderTruth.Rep B} {x y}
    (ha : pairCode a x) (hb : pairCode b y) :
    Rel B.r p B.κ F.graph R x y ↔ atom F.toShort R a b := by
  rw [← atomReal H U hp]
  constructor
  · rintro ⟨f,i,l,c,hx,hy,m⟩
    obtain ⟨rfl,rfl⟩ := (pairEquality _ H _ _ _ _ _ _ hx ha).mp rfl
    obtain ⟨rfl,rfl⟩ := (pairEquality _ H _ _ _ _ _ _ hy hb).mp rfl
    exact m
  exact fun m => ⟨_,_,_,_,ha,hb,m⟩

theorem imageReal (H : modelsZF B.r) (U : UniverseBase B) (hp : Pairing B p)
    {a : ExtenderTruth.Rep B} {x} (ha : pairCode a x) (q : M) :
    Image B.r p B.κ B.support F.graph x q ↔ Woodin.InImage F.toShort a q := by
  unfold Woodin.InImage
  rw [U.rel]
  constructor
  · intro m f hf b
    obtain ⟨y,hy⟩ := pairTotal H (f,b)
    exact (relReal H U hp _ ha hy).mp
      (m f.val ((fnReal U _).mpr f.property)
        (fun i hi => (valReal U f ⟨i,hi⟩ _).mpr (hf _)) _ b.property y hy)
  intro m f hf cf i hi y hy
  let l : Fn B := ⟨f,(fnReal U _).mp hf⟩
  let b : B.Lg := ⟨i,hi⟩
  exact (relReal H U hp _ ha (show pairCode (l,b) y from hy)).mpr
    (m l (fun j => (valReal U l j _).mp (cf _ j.property)) b)

def Reads (B : Base M M) (α e : M) (u : Below B.r α → ExtenderTruth.Rep B) :=
  graphOn B.r e α ∧ ∀ i, ∃ z, graphValue B.r e i.val z ∧ pairCode (u i) z

theorem membersReal (H : modelsZF B.r) (U : UniverseBase B) (hp : Pairing B p)
    {α e u} (read : Reads B α e u) {a x} (ha : pairCode a x) (A : M) :
    Members B.r p B.κ B.support F.graph α e x A ↔
      ∀ b, atom F.toShort B.s b a ↔ ∃ i, B.r i.val A ∧ atom F.toShort Eq b (u i) := by
  rw [U.rel]
  have eq {b y} (hb : pairCode b y) :
      (∃ i z, B.r i α ∧ B.r i A ∧ graphValue B.r e i z ∧ Rel B.r p B.κ F.graph Eq y z) ↔
        ∃ i, B.r i.val A ∧ atom F.toShort Eq b (u i) := by
    constructor
    · rintro ⟨i,z,hi,m,gz,r⟩
      obtain ⟨w,gw,hw⟩ := read.2 ⟨i,hi⟩
      rw [(read.1.1.2 i hi).unique gz gw] at r
      exact ⟨⟨i,hi⟩,m,(relReal H U hp Eq hb hw).mp r⟩
    rintro ⟨i,m,r⟩
    obtain ⟨z,gz,hz⟩ := read.2 i
    exact ⟨_,z,i.property,m,gz,(relReal H U hp Eq hb hz).mpr r⟩
  constructor
  · intro m b
    obtain ⟨y,hy⟩ := pairTotal H b
    exact (relReal H U hp _ hy ha).symm.trans
      ((m y ((validReal U _).mpr ⟨b,hy⟩)).trans (eq hy))
  intro m y vy
  obtain ⟨b,hy⟩ := (validReal U y).mp vy
  exact (relReal H U hp _ hy ha).trans ((m b).trans (eq hy).symm)

theorem witnessReal (H : modelsZF B.r) (U : UniverseBase B) (hp : Pairing B p)
    (A α : M) : TestCode B.r p B.κ B.support F.graph A α ↔ Woodin.Witness F A α := by
  constructor
  · rintro ⟨D,e,hD,ge,rows,pow⟩
    have ex (i : Below B.r α) : ∃ b : ExtenderTruth.Rep B, ∃ x,
        graphValue B.r e i.val x ∧ pairCode b x := by
      obtain ⟨x,gx,vx,_⟩ := rows i.val i.property
      obtain ⟨b,hb⟩ := (validReal U _).mp vx
      exact ⟨b,x,gx,hb⟩
    choose u hu using ex
    have read : Reads B α e u := ⟨ge,hu⟩
    have row (i : Below B.r α) :
        (∀ b, atom F.toShort B.s b (u i) ↔ ∃ j, B.r j.val i.val ∧ atom F.toShort Eq b (u j)) ∧
        Woodin.InImage F.toShort (u i) B.κ ∧ (Woodin.InImage F.toShort (u i) D ↔ B.r i.val A) := by
      obtain ⟨x,gx,_,m,k,d⟩ := rows i.val i.property
      obtain ⟨y,gy,hy⟩ := hu i
      rw [(ge.1.2 _ i.property).unique gx gy] at m k d
      exact And.intro ((membersReal H U hp read hy _).mp m)
        (And.intro ((imageReal H U hp hy _).mp k) ((imageReal H U hp hy D).symm.trans d))
    refine ⟨D,u,hD,⟨⟨e,read⟩,fun i => (row i).1⟩,fun i => (row i).2.1,?_,
      fun i => (row i).2.2⟩
    intro ξ hξ X hX
    obtain ⟨x,vx,m⟩ := pow ξ hξ X hX
    obtain ⟨b,hb⟩ := (validReal U _).mp vx
    exact ⟨b,(membersReal H U hp read hb X).mp m⟩
  rintro ⟨D,u,hD,⟨⟨e,ge,hu⟩,seg⟩,height,pow,tr⟩
  have read : Reads B α e u := ⟨ge,hu⟩
  refine ⟨D,e,hD,ge,?_,?_⟩
  · intro i hi
    let a : Below B.r α := ⟨i,hi⟩
    obtain ⟨x,gx,hx⟩ := hu a
    exact ⟨x,gx,(validReal U x).mpr ⟨_,hx⟩,(membersReal H U hp read hx i).mpr (seg a),
      (imageReal H U hp hx _).mpr (height a),(imageReal H U hp hx D).trans (tr a)⟩
  intro ξ hξ X hX
  obtain ⟨b,hb⟩ := pow ξ hξ X hX
  obtain ⟨x,hx⟩ := pairTotal H b
  exact ⟨x,(validReal U _).mpr ⟨b,hx⟩,(membersReal H U hp read hx X).mpr hb⟩
end WitnessCode

namespace Formula
open FirstOrder.Language WitnessCode
variable {α : Type}
abbrev Predicate (α : Type) := ∀ M : Type u, (M → M → Prop) → (α → M) → Prop
def Express (P : Predicate.{u} α) : Prop :=
  ∃ φ : Form α, ∀ (M : Type u) [Nonempty M] (E : M → M → Prop) (s : α → M),
    Core.satisfies E φ s ↔ P M E s

variable {P Q : Predicate.{u} α}
theorem both (p : Express P) (q : Express Q) :
    Express fun M E s => P M E s ∧ Q M E s := by
  obtain ⟨a,ha⟩ := p
  obtain ⟨b,hb⟩ := q
  refine ⟨a ⊓ b,fun M _ E s => ?_⟩
  let _ := Core.interpret E
  exact Formula.realize_inf.trans (and_congr (ha M E s) (hb M E s))

theorem implies (p : Express P) (q : Express Q) :
    Express fun M E s => P M E s → Q M E s := by
  obtain ⟨a,ha⟩ := p
  obtain ⟨b,hb⟩ := q
  refine ⟨a.imp b,fun M _ E s => ?_⟩
  let _ := Core.interpret E
  exact Formula.realize_imp.trans (imp_congr (ha M E s) (hb M E s))

theorem negation (p : Express P) : Express fun M E s => ¬ P M E s :=
  implies p ⟨⊥,fun _ _ _ _ => Iff.rfl⟩

theorem equiv (p : Express P) (q : Express Q) :
    Express fun M E s => P M E s ↔ Q M E s := by
  obtain ⟨a,ha⟩ := both (implies p q) (implies q p)
  exact ⟨a,fun M _ E s => (ha M E s).trans iff_iff_implies_and_implies.symm⟩

variable {R : ∀ M : Type u, (M → M → Prop) → (α → M) → M → Prop}
theorem every (p : Express fun M E (s : Option α → M) => R M E (s ∘ some) (s none)) :
    Express fun M E s => ∀ x, R M E s x := by
  obtain ⟨a,ha⟩ := p
  refine ⟨Core.univ a,fun M _ E s => ?_⟩
  let _ := Core.interpret E
  exact (univClause s a).trans (forall_congr' fun x => ha M E (fun i => i.elim x s))

theorem someVar (p : Express fun M E (s : Option α → M) => R M E (s ∘ some) (s none)) :
    Express fun M E s => ∃ x, R M E s x := by
  obtain ⟨a,ha⟩ := p
  refine ⟨Core.exist a,fun M _ E s => ?_⟩
  let _ := Core.interpret E
  exact (existClause s a).trans (exists_congr fun x => ha M E (fun i => i.elim x s))

theorem mem (x y : α) : Express.{u} fun _ E s => E (s x) (s y) :=
  ⟨Core.mem x y,fun _ _ _ _ => Iff.rfl⟩
theorem equal (x y : α) : Express.{u} fun _ _ s => s x = s y :=
  ⟨Core.eq x y,fun _ _ _ _ => Iff.rfl⟩
theorem pair (x y z : α) : Express.{u} fun _ E s => kuratowski E (s x) (s y) (s z) :=
  ⟨Core.pair x y z,fun _ _ E s => (graphFormulas E s x y z).1⟩
theorem graph (x y z : α) : Express.{u} fun _ E s => graphValue E (s x) (s y) (s z) :=
  ⟨Core.eval x y z,fun _ _ E s => (graphFormulas E s x y z).2.1⟩
theorem fn (x y : α) : Express.{u} fun _ E s => graphOn E (s x) (s y) :=
  ⟨Core.functionGraph x y,fun _ _ E s => (graphFormulas E s x y x).2.2.1⟩

theorem valid (k r x : α) : Express.{u} fun _ E s => ValidCode E (s k) (s r) (s x) := by
  unfold ValidCode
  repeat' first | apply fn | apply mem | apply pair | apply both | apply someVar

theorem incl (x y : α) : Express.{u} fun _ E s => setIncl E (s x) (s y) := by
  unfold setIncl
  repeat' first | apply mem | apply implies | apply every

theorem pairing (p x y z : α) :
    Express.{u} fun _ E s => Pair E (s p) (s x) (s y) (s z) := by
  unfold Pair
  repeat' first | apply pair | apply graph | apply both | apply someVar

theorem relationMem (p k g x y : α) :
    Express.{u} fun _ E s => Rel E (s p) (s k) (s g) E (s x) (s y) := by
  unfold WitnessCode.Rel Atom Binary
  repeat' first | apply mem | apply graph | apply pair | apply pairing | apply both | apply equiv | apply implies | apply every | apply someVar

theorem relationEq (p k g x y : α) :
    Express.{u} fun _ E s => Rel E (s p) (s k) (s g) Eq (s x) (s y) := by
  unfold WitnessCode.Rel Atom Binary
  repeat' first | apply mem | apply equal | apply graph | apply pair | apply pairing | apply both | apply equiv | apply implies | apply every | apply someVar

theorem image (p k r g x q : α) :
    Express.{u} fun _ E s => Image E (s p) (s k) (s r) (s g) (s x) (s q) := by
  unfold Image
  repeat' first | apply mem | apply graph | apply pair | apply fn | apply relationMem | apply implies | apply every

theorem members (p k r g a e x A : α) :
    Express.{u} fun _ E s => Members E (s p) (s k) (s r) (s g) (s a) (s e) (s x) (s A) := by
  unfold Members
  repeat' first | apply mem | apply graph | apply valid | apply relationMem | apply relationEq | apply both | apply equiv | apply implies | apply every | apply someVar

theorem witness (p k r g H a : α) :
    Express.{u} fun _ E s => TestCode E (s p) (s k) (s r) (s g) (s H) (s a) := by
  unfold TestCode
  repeat' first | apply mem | apply graph | apply fn | apply incl | apply valid | apply members | apply image | apply both | apply equiv | apply implies | apply every | apply someVar

theorem either (p : Express P) (q : Express Q) :
    Express fun M E s => P M E s ∨ Q M E s := by
  obtain ⟨a,ha⟩ := p
  obtain ⟨b,hb⟩ := q
  refine ⟨a ⊔ b,fun M _ E s => ?_⟩
  let _ := Core.interpret E
  exact Formula.realize_sup.trans (or_congr (ha M E s) (hb M E s))

theorem omegaSet (o : α) : Express.{u} fun _ E s => Omega.leastInductive E (s o) := by
  unfold Omega.leastInductive Omega.inductiveSet Omega.voidSet Omega.nextSet Omega.incl
  repeat' first | apply mem | apply equal | apply both | apply either | apply equiv | apply negation | apply implies | apply every | apply someVar

theorem ordinal (x : α) : Express.{u} fun _ E s => isOrdSet E (s x) :=
  ⟨Core.ordinal x,fun _ _ E s => (ordinalRealize E s x).2.1⟩

theorem initial (x : α) : Express.{u} fun _ E s => isInitial E (s x) := by
  unfold isInitial sameSize isRange
  repeat' first | apply ordinal | apply graph | apply fn | apply mem | apply equal | apply both | apply equiv | apply negation | apply implies | apply every | apply someVar

abbrev Criterion := ∀ M : Type u, (M → M → Prop) → M → M → M → M → Prop
def Uniform (C : Criterion.{u}) :=
  ∀ {β : Type} (p k r g : β), Express fun M E s => C M E (s p) (s k) (s r) (s g)

def Exact (C : Criterion.{u}) :=
  ∀ (M : Type u) [Nonempty M] (E : M → M → Prop), SetTheory.models E Core.ZFC →
    ∀ p k r g, C M E p k r g ↔ ∃ B : PreExtender.Base M M,
      B.r = E ∧ UniverseBase B ∧ B.κ = k ∧ B.support = r ∧ Pairing B p ∧
      ∃ F : PreExtender.Extender B, F.graph = g

def WoodinCode (C : Criterion.{u}) (M : Type u) (E : M → M → Prop) (d : M) :=
  isInitial E d ∧ (∃ o, Omega.leastInductive E o ∧ E o d) ∧
    ∀ H, setIncl E H d → ∃ k, E k d ∧ ∀ a, E a d →
      ∃ p r g, C M E p k r g ∧ TestCode E p k r g H a

theorem woodinFormula {C : Criterion.{u}} (h : Uniform C) (x : α) :
    Express fun M E s => WoodinCode C M E (s x) := by
  unfold WoodinCode
  repeat' first | apply initial | apply omegaSet | apply mem | apply incl | apply witness | apply h | apply both | apply implies | apply every | apply someVar

theorem woodinReal {C : Criterion.{u}} (h : Exact C) (Z : SetTheory.models E Core.ZFC) (d : M) :
    WoodinCode C M E d ↔ Woodin.IsWoodin E d := by
  have H : modelsZF E := fun φ m => Z φ (.inr m)
  constructor
  · rintro ⟨init,unc,pts⟩
    refine ⟨init,unc,fun A ha => ?_⟩
    obtain ⟨k,kd,hk⟩ := pts A ha
    refine ⟨k,init,ha,kd,fun a ad => ?_⟩
    obtain ⟨p,r,g,hc,test⟩ := hk a ad
    obtain ⟨B,rfl,U,rfl,rfl,hp,F,rfl⟩ := (h M E Z p k r g).mp hc
    exact ⟨B,rfl,U,rfl,F,(witnessReal H U hp A a).mp test⟩
  rintro ⟨init,unc,pts⟩
  refine ⟨init,unc,fun A ha => ?_⟩
  obtain ⟨k,_,_,kd,hk⟩ := pts A ha
  refine ⟨k,kd,fun a ad => ?_⟩
  obtain ⟨B,rfl,U,rfl,F,test⟩ := hk a ad
  obtain ⟨p,hp⟩ := coding (B := B) H
  exact ⟨p,B.support,F.graph,(h M B.r Z _ _ _ _).mpr ⟨B,rfl,U,rfl,rfl,hp,F,rfl⟩,
    (witnessReal H U hp A a).mpr test⟩

theorem reduceToExtender {C : Criterion.{u}} (uniform : Uniform C) (exactC : Exact C)
    (stages : InternalStages.Expected.stages.{u}) : Expected.fixed.{u} := by
  obtain ⟨φ,hφ⟩ := woodinFormula uniform (0 : Fin 1)
  refine assemble ?_ stages
  intro V _ r Z T Zt f el d W
  exact (woodinReal exactC Zt _).mp ((hφ T.X T.r (f ∘ fun _ => d)).mp
    ((el φ (fun _ => d)).mp ((hφ V r (fun _ => d)).mpr ((woodinReal exactC Z d).mpr W))))
end Formula

/- Finite operations sufficient for all standard arities. A track records
the graph of a unary map on codes. Its image need only include the
designated graph, since general extender images may be partial. -/
namespace Tracks
omit [Nonempty M]
open PreExtender
variable {B : Base M M} {J : B.Action}

def Track (J : B.Action) (f : B.K → B.K) (F : B.Lg → B.Lg) :=
  ∃ X : B.Input, (∀ i j, B.small.pair i j ∈ X.val ↔ f i = j) ∧
    ∀ a, B.large.pair a (F a) ∈ J X

structure FiniteLaws (B : Base M M) (J : B.Action) : Prop where
  top : B.Maps J 1 (fun _ => True) (fun _ => True)
  fixed : ∀ a : B.K, B.Maps J 1 (fun t => B.r (t 0).val a.val)
    (fun t => B.r (t 0).val a.val)
  membership : ∀ X : B.Input, ∀ a, B.lift a ∈ J X ↔ a ∈ X.val
  neg : ∀ X : B.Input, ∃ Y : B.Input, (∀ i, i ∈ Y.val ↔ i ∉ X.val) ∧
    ∀ a, a ∈ J Y ↔ a ∉ J X
  inter : ∀ X Y : B.Input, ∃ Z : B.Input, (∀ i, i ∈ Z.val ↔ i ∈ X.val ∧ i ∈ Y.val) ∧
    ∀ a, a ∈ J Z ↔ a ∈ J X ∧ a ∈ J Y
  equality : B.Maps J 2 (fun t => t 0 = t 1) (fun t => t 0 = t 1)
  order : B.Maps J 2 (fun t => B.r (t 0).val (t 1).val)
    (fun t => B.r (t 0).val (t 1).val)
  split : ∀ f F, Track J f F → ∃ g h G H, Track J g G ∧ Track J h H ∧
    (∀ i, B.small.pair (g i) (h i) = f i) ∧ ∀ a, B.large.pair (G a) (H a) = F a
  combine : ∀ f F g G, Track J f F → Track J g G →
    Track J (fun i => B.small.pair (f i) (g i)) (fun a => B.large.pair (F a) (G a))
  pull : ∀ f F, Track J f F → ∀ X : B.Input, ∃ Y : B.Input,
    (∀ i, i ∈ Y.val ↔ f i ∈ X.val) ∧ ∀ a, a ∈ J Y ↔ F a ∈ J X
  project : ∀ f F, Track J f F → ∀ X : B.Input, ∃ Y : B.Input,
    (∀ i, i ∈ Y.val ↔ ∃ j : B.K, B.r j.val (f i).val ∧ B.small.pair i j ∈ X.val) ∧
    ∀ a, a ∈ J Y ↔ ∃ b : B.Lg, B.r b.val (F a).val ∧ B.large.pair a b ∈ J X

variable (d : FiniteLaws B J)
include d

theorem identity : Track J id id := by
  obtain ⟨X,hx,hy⟩ := d.equality
  exact ⟨X,fun i j => (hx ![i,j]).symm,fun a => (hy ![a,a]).mp rfl⟩

theorem decode (n : ℕ) (l : Fin (n+1)) {f F} (tr : Track J f F) :
    ∃ g G, Track J g G ∧
      (∀ i t, tuple B.small.pair n t = f i → g i = t l) ∧
      ∀ a t, tuple B.large.pair n t = F a → G a = t l := by
  induction n generalizing f F with
  | zero =>
    have e : l = 0 := Fin.ext (by omega)
    subst l
    exact ⟨f,F,tr,fun _ _ h => h.symm,fun _ _ h => h.symm⟩
  | succ n ih =>
    obtain ⟨g,h,G,H,tg,th,pg,pG⟩ := d.split _ _ tr
    cases l using Fin.lastCases with
    | last =>
      exact ⟨h,H,th,fun i _ e => (B.small.inj _ _ _ _ ((pg i).trans e.symm)).2,
        fun a _ e => (B.large.inj _ _ _ _ ((pG a).trans e.symm)).2⟩
    | cast l =>
      obtain ⟨u,U,tu,eu,eU⟩ := ih l tg
      exact ⟨u,U,tu,fun i t e => eu i (fun j => t j.castSucc)
          (B.small.inj _ _ _ _ (e.trans (pg i).symm)).1,
        fun a t e => eU a (fun j => t j.castSucc)
          (B.large.inj _ _ _ _ (e.trans (pG a).symm)).1⟩

theorem rearrange {m} (n : ℕ) (σ : Fin (n+1) → Fin (m+1)) :
    ∃ g G, Track J g G ∧
      (∀ t, g (tuple B.small.pair m t) = tuple B.small.pair n (t ∘ σ)) ∧
      ∀ t, G (tuple B.large.pair m t) = tuple B.large.pair n (t ∘ σ) := by
  induction n with
  | zero =>
    obtain ⟨g,G,h,l,r⟩ := decode d m (σ 0) (identity d)
    exact ⟨g,G,h,fun t => l _ t rfl,fun t => r _ t rfl⟩
  | succ n ih =>
    obtain ⟨f,F,h,l,r⟩ := ih (σ ∘ Fin.castSucc)
    obtain ⟨g,G,k,u,v⟩ := decode d m (σ (Fin.last _)) (identity d)
    exact ⟨_,_,d.combine _ _ _ _ h k,
      fun t => congrArg₂ B.small.pair (l t) (u _ t rfl),
      fun t => congrArg₂ B.large.pair (r t) (v _ t rfl)⟩

theorem allTop (n : ℕ) : B.Maps J n (fun _ => True) (fun _ => True) := by
  cases n with
  | zero => exact Iff.rfl
  | succ n =>
    obtain ⟨X,l,r⟩ := d.top
    exact ⟨X,fun t => l (fun _ => tuple B.small.pair n t),
      fun t => r (fun _ => tuple B.large.pair n t)⟩

theorem allNeg {n A D} (m : B.Maps J n A D) :
    B.Maps J n (fun t => ¬ A t) (fun t => ¬ D t) := by
  cases n with
  | zero => exact not_congr m
  | succ n =>
    obtain ⟨X,l,r⟩ := m
    obtain ⟨Y,g,h⟩ := d.neg X
    exact ⟨Y,fun t => (not_congr (l t)).trans (g _).symm,
      fun t => (not_congr (r t)).trans (h _).symm⟩

theorem allSubst {n m A D} (h : B.Maps J n A D) (σ : Fin n → Fin m) :
    B.Maps J m (fun t => A (t ∘ σ)) (fun t => D (t ∘ σ)) := by
  cases n with
  | zero =>
    have c : A Fin.elim0 ↔ D Fin.elim0 := h
    have l (t : Fin m → B.K) : t ∘ σ = Fin.elim0 := funext fun i => Fin.elim0 i
    have r (t : Fin m → B.Lg) : t ∘ σ = Fin.elim0 := funext fun i => Fin.elim0 i
    simp only [l,r,← c]
    by_cases a : A Fin.elim0
    · simpa only [a] using allTop d m
    simpa only [a,not_true_eq_false] using allNeg d (allTop d m)
  | succ n =>
    cases m with
    | zero => exact Fin.elim0 (σ 0)
    | succ m =>
      obtain ⟨X,l,r⟩ := h
      obtain ⟨f,F,t,u,v⟩ := rearrange d n σ
      obtain ⟨Y,p,q⟩ := d.pull _ _ t X
      refine ⟨Y,fun a => ?_,fun a => ?_⟩
      · simp only [p,u,l]
      simp only [q,v,r]

theorem sufficient : PreExtender.Preserves B J := by
  refine ⟨allTop d,d.fixed,d.membership,allNeg d,?_,allSubst d,d.equality,d.order,?_,?_⟩
  · intro n A D C F h k
    cases n with
    | zero => exact and_congr h k
    | succ n =>
      obtain ⟨X,l,r⟩ := h
      obtain ⟨Y,u,v⟩ := k
      obtain ⟨Z,p,q⟩ := d.inter X Y
      exact ⟨Z,fun t => (and_congr (l t) (u t)).trans (p _).symm,
        fun t => (and_congr (r t) (v t)).trans (q _).symm⟩
  · intro n
    obtain ⟨X,l,r⟩ := d.equality
    exact ⟨X,fun t => l ![tuple B.small.pair n (fun i => t i.castSucc),t (Fin.last _)],
      fun t => r ![tuple B.large.pair n (fun i => t i.castSucc),t (Fin.last _)]⟩
  intro n A D m i
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨X,l,r⟩ := m
    obtain ⟨f,F,t,u,v⟩ := decode d n i (identity d)
    obtain ⟨Y,p,q⟩ := d.project _ _ t X
    refine ⟨Y,fun a => ?_,fun a => ?_⟩
    · rw [p,u _ a rfl]
      unfold PreExtender.project
      simp only [l,PreExtender.tuple,Fin.snoc_castSucc,Fin.snoc_last]
    rw [q,v _ a rfl]
    unfold PreExtender.project
    simp only [r,PreExtender.tuple,Fin.snoc_castSucc,Fin.snoc_last]
end Tracks

namespace Tests
open WitnessCode
variable (E : M → M → Prop)

def BaseCode (p k r : M) :=
  E k r ∧ InternalIteration.Coding E p k ∧ InternalIteration.Coding E p r ∧
  ∀ x y z, Pair E p x y z → E x r ∧ E y r

def GraphCode (k r g : M) :=
  (∀ X, setIncl E X k → ∃! Y, graphValue E g X Y) ∧
  ∀ z, E z g → ∃ X Y, kuratowski E X Y z ∧ setIncl E X k ∧ setIncl E Y r

def Basic (p k r g : M) :=
  graphValue E g k r ∧
  (∀ i, E i k → graphValue E g i i) ∧
  (∀ X Y, graphValue E g X Y → ∀ i, E i k → (E i Y ↔ E i X)) ∧
  (∀ X Y, graphValue E g X Y → ∃ A B, graphValue E g A B ∧
    (∀ i, E i k → (E i A ↔ ¬ E i X)) ∧ (∀ a, E a r → (E a B ↔ ¬ E a Y))) ∧
  (∀ X Y U V, graphValue E g X Y → graphValue E g U V → ∃ A B, graphValue E g A B ∧
    (∀ i, E i k → (E i A ↔ E i X ∧ E i U)) ∧ (∀ a, E a r → (E a B ↔ E a Y ∧ E a V))) ∧
  (∃ X Y, graphValue E g X Y ∧ Binary E p k X Eq ∧ Binary E p r Y Eq) ∧
  (∃ X Y, graphValue E g X Y ∧ Binary E p k X E ∧ Binary E p r Y E)

def FunctionCode (p k X : M) :=
  ∀ i, E i k → ∃! j, E j k ∧ hit E p i j X

def Splits (p a X U V : M) :=
  ∀ i j b c, E i a → E j a → E b a → E c a → hit E p i j X → Pair E p b c j →
    hit E p i b U ∧ hit E p i c V

def Combines (p a X U V : M) :=
  ∀ i j b c, E i a → E j a → E b a → E c a → hit E p i b U → hit E p i c V →
    Pair E p b c j → hit E p i j X

def Pulls (p a X U V : M) :=
  ∀ i j, E i a → E j a → hit E p i j X → (E i V ↔ E j U)

def Projects (p a X U V : M) :=
  ∀ i j, E i a → E j a → hit E p i j X → (E i V ↔ ∃ b, E b a ∧ E b j ∧ hit E p i b U)

def Operations (p k r g : M) :=
  ∀ X Y, graphValue E g X Y → FunctionCode E p k X →
    (∃ A B C D, graphValue E g A B ∧ graphValue E g C D ∧
      FunctionCode E p k A ∧ FunctionCode E p k C ∧
      Splits E p k X A C ∧ Splits E p r Y B D) ∧
    ∀ U V, graphValue E g U V →
      (FunctionCode E p k U → ∃ A B, graphValue E g A B ∧ FunctionCode E p k A ∧
        Combines E p k A X U ∧ Combines E p r B Y V) ∧
      (∃ A B, graphValue E g A B ∧ Pulls E p k X U A ∧ Pulls E p r Y V B) ∧
      ∃ A B, graphValue E g A B ∧ Projects E p k X U A ∧ Projects E p r Y V B

def criterion (_M : Type u) (R : _M → _M → Prop) (p k r g : _M) :=
  BaseCode R p k r ∧ GraphCode R k r g ∧ Basic R p k r g ∧ Operations R p k r g ∧
  ∃ o, Omega.leastInductive R o ∧ Complete R (fun _ => True) o p k r g
end Tests

namespace Formula
open Tests
variable {α : Type}
theorem uniqueVar {R : ∀ M : Type u, (M → M → Prop) → (α → M) → M → Prop}
    (p : Express fun M E (s : Option α → M) => R M E (s ∘ some) (s none)) :
    Express fun M E s => ∃! x, R M E s x := by
  obtain ⟨a,ha⟩ := p
  have q : Express fun M E (s : Option (Option α) → M) =>
      R M E (fun i => s (some (some i))) (s none) := by
    refine ⟨FirstOrder.Language.Formula.relabel (Option.map some) a,fun M _ E s => ?_⟩
    let _ := Core.interpret E
    exact FirstOrder.Language.Formula.realize_relabel.trans (ha M E (s ∘ Option.map some))
  change Express fun M E s => ∃ x, R M E s x ∧ ∀ y, R M E s y → y = x
  apply someVar
  exact both ⟨a,ha⟩ (every (implies q (equal none (some none))))

theorem tautology : Express.{u} (α := α) fun _ _ _ => True :=
  ⟨⊤,fun _ _ E _ => by let _ := Core.interpret E; exact FirstOrder.Language.Formula.realize_top⟩
theorem maximum (x y z : α) : Express.{u} fun _ E s => PreExtender.Maximum E (s x) (s y) (s z) := by
  unfold PreExtender.Maximum
  repeat' first | apply mem | apply equal | apply both | apply either
theorem before (x y z t : α) : Express.{u} fun _ E s => PreExtender.PairBefore E (s x) (s y) (s z) (s t) := by
  unfold PreExtender.PairBefore
  repeat' first | apply maximum | apply mem | apply equal | apply both | apply either | apply someVar
theorem code (p k : α) : Express.{u} fun _ E s => InternalIteration.Coding E (s p) (s k) := by
  unfold InternalIteration.Coding
  repeat' first | apply before | apply uniqueVar | apply mem | apply equal | apply pairing | apply ordinal | apply both | apply equiv | apply implies | apply every | apply someVar
theorem base (p k r : α) : Express.{u} fun _ E s => BaseCode E (s p) (s k) (s r) := by
  unfold BaseCode
  repeat' first | apply code | apply mem | apply pairing | apply both | apply implies | apply every
theorem graphCode (k r g : α) : Express.{u} fun _ E s => GraphCode E (s k) (s r) (s g) := by
  unfold GraphCode
  repeat' first | apply uniqueVar | apply mem | apply graph | apply pair | apply incl | apply both | apply implies | apply every | apply someVar
theorem binEq (p k X : α) : Express.{u} fun _ E s => Binary E (s p) (s k) (s X) Eq := by
  unfold Binary
  repeat' first | apply mem | apply equal | apply pairing | apply equiv | apply implies | apply every
theorem binMem (p k X : α) : Express.{u} fun _ E s => Binary E (s p) (s k) (s X) E := by
  unfold Binary
  repeat' first | apply mem | apply pairing | apply equiv | apply implies | apply every
theorem basic (p k r g : α) : Express.{u} fun _ E s => Basic E (s p) (s k) (s r) (s g) := by
  unfold Basic
  repeat' first | apply binEq | apply binMem | apply mem | apply graph | apply both | apply equiv | apply negation | apply implies | apply every | apply someVar
theorem hits (p i j X : α) : Express.{u} fun _ E s => hit E (s p) (s i) (s j) (s X) := by
  unfold hit join
  repeat' first | apply mem | apply pairing | apply both | apply someVar
theorem functionCode (p k X : α) : Express.{u} fun _ E s => FunctionCode E (s p) (s k) (s X) := by
  unfold FunctionCode
  repeat' first | apply hits | apply uniqueVar | apply mem | apply both | apply implies | apply every
theorem splits (p k X U V : α) : Express.{u} fun _ E s => Splits E (s p) (s k) (s X) (s U) (s V) := by
  unfold Splits
  repeat' first | apply hits | apply mem | apply pairing | apply both | apply implies | apply every
theorem combines (p k X U V : α) : Express.{u} fun _ E s => Combines E (s p) (s k) (s X) (s U) (s V) := by
  unfold Combines
  repeat' first | apply hits | apply mem | apply pairing | apply implies | apply every
theorem pulls (p k X U V : α) : Express.{u} fun _ E s => Pulls E (s p) (s k) (s X) (s U) (s V) := by
  unfold Pulls
  repeat' first | apply hits | apply mem | apply equiv | apply implies | apply every
theorem projects (p k X U V : α) : Express.{u} fun _ E s => Projects E (s p) (s k) (s X) (s U) (s V) := by
  unfold Projects
  repeat' first | apply hits | apply mem | apply both | apply equiv | apply implies | apply every | apply someVar
theorem operations (p k r g : α) : Express.{u} fun _ E s => Operations E (s p) (s k) (s r) (s g) := by
  unfold Operations
  repeat' first | apply functionCode | apply splits | apply combines | apply pulls | apply projects | apply graph | apply both | apply implies | apply every | apply someVar
theorem intoC (f d a : α) : Express.{u} fun _ E s => Into E (s f) (s d) (s a) := by
  unfold Into
  repeat' first | apply mem | apply graph | apply fn | apply both | apply implies | apply every
theorem zeroC (x : α) : Express.{u} fun _ E s => Zero E (s x) := by
  unfold InternalIteration.Zero
  repeat' first | apply mem | apply negation | apply every
theorem nextC (x y : α) : Express.{u} fun _ E s => Next E (s x) (s y) := by
  unfold Next
  repeat' first | apply mem | apply equal | apply either | apply equiv | apply every
theorem foldC (p a f n c : α) : Express.{u} fun _ E s => Fold E (s p) (s a) (s f) (s n) (s c) := by
  unfold Fold
  repeat' first | apply intoC | apply zeroC | apply nextC | apply mem | apply equal | apply graph | apply pairing | apply both | apply implies | apply every | apply someVar
theorem completeC (o p k r g : α) :
    Express.{u} fun _ E s => Complete E (fun _ => True) (s o) (s p) (s k) (s r) (s g) := by
  unfold Complete Meets
  repeat' first | apply tautology | apply graph | apply fn | apply incl | apply intoC | apply foldC | apply mem | apply both | apply implies | apply every | apply someVar

theorem uniform : Uniform criterion.{u} := by
  intro β p k r g
  unfold criterion
  repeat' first | apply base | apply graphCode | apply basic | apply operations | apply omegaSet | apply completeC | apply both | apply someVar
end Formula

namespace Tests
open PreExtender WitnessCode
variable {B : Base M M} {p : M}

def Presents {k : M} (C : PreExtender.Coding E k) (p : M) :=
  ∀ i j : Below E k, ∀ z, Pair E p i.val j.val z ↔ (C.pair i j).val = z

omit [Nonempty M] in
theorem largePair (hp : Pairing B p) : Presents B.large p := by
  intro i j z
  refine ⟨fun h => ?_,fun e => (hp _ _ _).mpr ⟨i,j,rfl,rfl,e⟩⟩
  obtain ⟨a,b,ea,eb,hz⟩ := (hp _ _ _).mp h
  rwa [show a = i from Subtype.ext ea,show b = j from Subtype.ext eb] at hz

omit [Nonempty M] in
theorem smallPair (hp : Pairing B p) : Presents B.small p :=
  fun i j z => (largePair hp (B.lift i) (B.lift j) z).trans
    (by rw [B.restrictPair]; rfl)

theorem codingOf {C : PreExtender.Coding E k} (hc : Presents C p) :
    InternalIteration.Coding E p k := by
  refine ⟨(ordinalRealize E (fun _ => k) ()).2.1.mp C.ord,?_,?_,?_,?_⟩
  · intro x y hx hy
    have e := hc ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨_,(e _).mpr rfl,fun z hz => ((e z).mp hz).symm⟩
  · intro z hz
    obtain ⟨i,j,e⟩ := C.onto ⟨z,hz⟩
    exact ⟨_,_,i.property,j.property,(hc i j z).mpr (congrArg Subtype.val e)⟩
  · intro x y z hx hy h
    rw [← (hc ⟨x,hx⟩ ⟨y,hy⟩ _).mp h]
    exact (C.pair ⟨x,hx⟩ ⟨y,hy⟩).property
  intro x y z a b c hx hy ha hb h l
  let i : Below E k := ⟨x,hx⟩
  let j : Below E k := ⟨y,hy⟩
  let u : Below E k := ⟨a,ha⟩
  let v : Below E k := ⟨b,hb⟩
  rw [← (hc i j _).mp h,← (hc u v _).mp l]
  refine ⟨⟨fun e => ?_,fun e => ?_⟩,C.order i j u v⟩
  · obtain ⟨e1,e2⟩ := C.inj i j u v (Subtype.ext e)
    exact ⟨congrArg Subtype.val e1,congrArg Subtype.val e2⟩
  rw [show i = u from Subtype.ext e.1,show j = v from Subtype.ext e.2]

theorem makeCoding (hc : InternalIteration.Coding E p k) :
    ∃ C : PreExtender.Coding E k, Presents C p := by
  let pair := fun i j : Below E k =>
    let h := hc.2.1 _ _ i.property j.property
    (⟨h.choose,hc.2.2.2.1 _ _ _ i.property j.property h.choose_spec.1⟩ : Below E k)
  have e (i j : Below E k) (z) : Pair E p i.val j.val z ↔ (pair i j).val = z := by
    have h := hc.2.1 _ _ i.property j.property
    exact ⟨fun hz => (h.choose_spec.2 _ hz).symm,fun hz => hz ▸
      (show Pair E p i.val j.val (pair i j).val from h.choose_spec.1)⟩
  have cmp (i j a b : Below E k) := hc.2.2.2.2 _ _ _ _ _ _ i.property j.property
    a.property b.property ((e i j _).mpr rfl) ((e a b _).mpr rfl)
  refine ⟨⟨(ordinalRealize E (fun _ => k) ()).2.1.mpr hc.1,pair,?_,?_,
    fun i j a b => (cmp i j a b).2⟩,e⟩
  · intro z
    obtain ⟨x,y,hx,hy,m⟩ := hc.2.2.1 _ z.property
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,Subtype.ext ((e ⟨x,hx⟩ ⟨y,hy⟩ _).mp m)⟩
  intro i j a b h
  obtain ⟨l,r⟩ := (cmp i j a b).1.mp (congrArg Subtype.val h)
  exact ⟨Subtype.ext l,Subtype.ext r⟩

theorem baseReal (H : modelsZF E) :
    BaseCode E p k r ↔ ∃ B : Base M M, B.r = E ∧ UniverseBase B ∧
      B.κ = k ∧ B.support = r ∧ Pairing B p := by
  constructor
  · rintro ⟨kr,ck,cr,bd⟩
    obtain ⟨K,hK⟩ := makeCoding ck
    obtain ⟨R,hR⟩ := makeCoding cr
    have inc := cr.1.1 _ kr
    have ac : R.coded := by
      obtain ⟨d,hd⟩ := (existsProduct E H r r).exists
      let S := fun t z => ∃ x y, kuratowski E x y t ∧ Pair E p x y z
      have ds : Def₂ E S := by
        intro α t z
        unfold S
        repeat' first | apply pairD | apply joinD | apply D.and | apply D.ex
      have total (t) (ht : E t d) : ∃! z, S t z := by
        obtain ⟨x,hx,y,hy,hxy⟩ := (hd _).mp ht
        obtain ⟨z,hz,uz⟩ := cr.2.1 _ _ hx hy
        refine ⟨z,⟨x,y,hxy,hz⟩,?_⟩
        rintro w ⟨a,b,kab,hw⟩
        obtain ⟨rfl,rfl⟩ := (pairEquality _ H _ _ _ _ _ _ kab hxy).mp rfl
        exact uz w hw
      obtain ⟨q,_,hq⟩ := restriction H @ds d total
      refine ⟨q,fun t z => (hq t z).trans ?_⟩
      constructor
      · rintro ⟨_,x,y,hxy,m⟩
        obtain ⟨hx,hy⟩ := bd _ _ _ m
        exact ⟨⟨x,hx⟩,⟨y,hy⟩,hxy,(hR ⟨x,hx⟩ ⟨y,hy⟩ _).mp m⟩
      rintro ⟨i,j,hij,m⟩
      exact ⟨(hd _).mpr ⟨_,i.property,_,j.property,hij⟩,_,_,hij,(hR i j z).mpr m⟩
    have rp (i j : Below E k) := ((hR ⟨_,inc _ i.property⟩ ⟨_,inc _ j.property⟩ _).mp
      ((hK i j _).mpr rfl)).symm
    let B : Base M M := ⟨E,E,k,r,k,kr,K,R,ac,K,inc,Equiv.refl _,fun _ _ => Iff.rfl,
      fun _ _ => rfl,rp⟩
    refine ⟨B,rfl,⟨rfl,rfl,fun _ => rfl⟩,rfl,rfl,fun x y z => ?_⟩
    constructor
    · intro m
      obtain ⟨hx,hy⟩ := bd _ _ _ m
      exact ⟨⟨x,hx⟩,⟨y,hy⟩,rfl,rfl,(hR ⟨x,hx⟩ ⟨y,hy⟩ _).mp m⟩
    rintro ⟨a,b,rfl,rfl,e⟩
    exact (hR a b _).mpr e
  rintro ⟨B,rfl,_,rfl,rfl,hp⟩
  refine ⟨B.lt,codingOf (smallPair hp),codingOf (largePair hp),fun x y z h => ?_⟩
  obtain ⟨a,b,rfl,rfl,_⟩ := (hp _ _ _).mp h
  exact ⟨a.property,b.property⟩

variable {J : B.Action}
structure Chart (B : Base M M) (J : B.Action) (g : M) : Prop where
  code : GraphCode B.r B.κ B.support g
  out : ∀ X : B.Input, ∃ x y, Names x X.val ∧ Names y (J X) ∧ graphValue B.r g x y
  read : ∀ x y, graphValue B.r g x y → ∃ X : B.Input, Names x X.val ∧ Names y (J X)

omit [Nonempty M] in
theorem uniqueInput {x} {X Y : B.Input} (hx : Names x X.val) (hy : Names x Y.val) :
    X = Y := Subtype.ext (Set.ext fun i => (hx.2 i).symm.trans (hy.2 i))

theorem chartOf (H : modelsZF B.r) (U : UniverseBase B) {S : Short B}
    (c : Graph S g) : Chart B S.image g := by
  have read (x y) (v : graphValue B.r g x y) :
      ∃ X : B.Input, Names x X.val ∧ Names y (S.image X) := by
    obtain ⟨z,m,kp⟩ := v
    obtain ⟨X,a,b,ha,hb,kab⟩ := c.2 z m
    obtain ⟨rfl,rfl⟩ := (pairEquality _ H _ _ _ _ _ _ kp kab).mp rfl
    exact ⟨X,ha,hb⟩
  refine ⟨⟨?_,?_⟩,c.1,read⟩
  · intro x hx
    obtain ⟨X,nx⟩ := D01_09a1.inputOf U hx
    obtain ⟨a,y,na,ny,v⟩ := c.1 X
    have e := D01_09a1.namesUnique H na nx
    subst a
    refine ⟨y,v,fun b vb => ?_⟩
    obtain ⟨Y,n,n'⟩ := read _ _ vb
    rw [uniqueInput (B := B) n nx] at n'
    exact extSet H fun i => ⟨fun m => (ny.2 ⟨i,n'.1 _ m⟩).mpr ((n'.2 _).mp m),
      fun m => (n'.2 ⟨i,ny.1 _ m⟩).mpr ((ny.2 _).mp m)⟩
  intro z m
  obtain ⟨X,x,y,hx,hy,kp⟩ := c.2 z m
  exact ⟨x,y,kp,hx.1,hy.1⟩

theorem makeChart (H : modelsZF B.r) (U : UniverseBase B)
    (c : GraphCode B.r B.κ B.support g) : ∃ J : B.Action, Chart B J g := by
  have bd (x y) (v : graphValue B.r g x y) : setIncl B.r x B.κ ∧ setIncl B.r y B.support := by
    obtain ⟨z,m,kp⟩ := v
    obtain ⟨a,b,kab,ha,hb⟩ := c.2 z m
    obtain ⟨rfl,rfl⟩ := (pairEquality _ H _ _ _ _ _ _ kp kab).mp rfl
    exact ⟨ha,hb⟩
  choose x nx using Factor.named U
  choose y hy using fun X => (c.1 (x X) (nx X).1).exists
  let J : B.Action := fun X => {a | B.r a.val (y X)}
  have ny (X) : Names (y X) (J X) := ⟨(bd _ _ (hy X)).2,fun _ => Iff.rfl⟩
  refine ⟨J,c,fun X => ⟨_,_,nx X,ny X,hy X⟩,fun a b v => ?_⟩
  obtain ⟨X,na⟩ := D01_09a1.inputOf U (bd _ _ v).1
  have e := D01_09a1.namesUnique H na (nx X)
  subst a
  rw [(c.1 _ (nx X).1).unique v (hy X)]
  exact ⟨X,nx X,ny X⟩

omit [Nonempty M] in
theorem asGraph (c : Chart B J g) (laws : PreExtender.Preserves B J) :
    Graph (⟨J,laws⟩ : Short B) g := by
  refine ⟨c.out,fun z m => ?_⟩
  obtain ⟨x,y,hxy,_⟩ := c.code.2 z m
  obtain ⟨X,hx,hy⟩ := c.read x y ⟨z,m,hxy⟩
  exact ⟨X,x,y,hx,hy,hxy⟩

omit [Nonempty M] in
theorem binaryReal {C : PreExtender.Coding E k} (hc : Presents C p) {x}
    {X : Set (Below E k)} (nx : Names x X) (R : M → M → Prop) :
    Binary E p k x R ↔ ∀ i j, R i.val j.val ↔ C.pair i j ∈ X := by
  constructor
  · intro h i j
    exact (h _ _ _ i.property j.property ((hc i j _).mpr rfl)).symm.trans (nx.2 _)
  intro h i j z hi hj m
  rw [← (hc ⟨i,hi⟩ ⟨j,hj⟩ _).mp m]
  exact (nx.2 _).trans (h ⟨i,hi⟩ ⟨j,hj⟩).symm

omit [Nonempty M] in
theorem binaryMap (hp : Pairing B p) (c : Chart B J g) (R : M → M → Prop) :
    (∃ x y, graphValue B.r g x y ∧ Binary B.r p B.κ x R ∧ Binary B.r p B.support y R) ↔
    B.Maps J 2 (fun t => R (t 0).val (t 1).val) (fun t => R (t 0).val (t 1).val) := by
  constructor
  · rintro ⟨x,y,v,a,b⟩
    obtain ⟨X,nx,ny⟩ := c.read _ _ v
    exact ⟨X,fun t => (binaryReal (smallPair hp) nx R).mp a (t 0) (t 1),
      fun t => (binaryReal (largePair hp) ny R).mp b (t 0) (t 1)⟩
  rintro ⟨X,a,b⟩
  obtain ⟨x,y,nx,ny,v⟩ := c.out X
  exact ⟨x,y,v,(binaryReal (smallPair hp) nx R).mpr (fun i j => a ![i,j]),
    (binaryReal (largePair hp) ny R).mpr (fun i j => b ![i,j])⟩

omit [Nonempty M] in
theorem equalityMap (hp : Pairing B p) (c : Chart B J g) :
    (∃ x y, graphValue B.r g x y ∧ Binary B.r p B.κ x Eq ∧ Binary B.r p B.support y Eq) ↔
    B.Maps J 2 (fun t => t 0 = t 1) (fun t => t 0 = t 1) := by
  simpa only [Subtype.val_inj] using binaryMap hp c Eq

theorem basicOf (H : modelsZF B.r) (hp : Pairing B p) {S : Short B}
    (c : Chart B S.image g) : Basic B.r p B.κ B.support g := by
  have eq {a x} {X : Set (Below B.r a)} (nx : Names x X) {y} (sy : setIncl B.r y a)
      (h : ∀ i : Below B.r a, B.r i.val y ↔ i ∈ X) : x = y := by
    exact extSet H fun i => ⟨fun m => (h ⟨i,nx.1 _ m⟩).mpr ((nx.2 _).mp m),
      fun m => (nx.2 ⟨i,sy _ m⟩).mpr ((h _).mp m)⟩
  refine ⟨?_,?_,?_,?_,?_,(equalityMap hp c).mpr S.laws.equality,
    (binaryMap hp c B.r).mpr S.laws.order⟩
  · obtain ⟨X,l,r⟩ := S.laws.top 1
    obtain ⟨x,y,nx,ny,v⟩ := c.out X
    rw [eq nx (fun _ m => m) (y := B.κ) (fun i => iff_of_true i.property ((l (fun _ => i)).mp trivial)),
        eq ny (fun _ m => m) (y := B.support)
          (fun i => iff_of_true i.property ((r (fun _ => i)).mp trivial))] at v
    exact v
  · intro i hi
    obtain ⟨X,l,r⟩ := S.laws.fixed ⟨i,hi⟩
    obtain ⟨x,y,nx,ny,v⟩ := c.out X
    have si := SeedOrdinal.transitive B.small.ord _ hi
    rw [eq nx si (fun j => l (fun _ => j)),
      eq ny (fun z m => B.incl z (si _ m)) (y := i) (fun j => r (fun _ => j))] at v
    exact v
  · intro x y v i hi
    obtain ⟨X,nx,ny⟩ := c.read _ _ v
    exact (ny.2 (B.lift ⟨i,hi⟩)).trans ((S.laws.membership X _).trans (nx.2 _).symm)
  · intro x y v
    obtain ⟨X,nx,ny⟩ := c.read _ _ v
    obtain ⟨Y,l,r⟩ := S.laws.neg (S.maps_input X 0)
    obtain ⟨a,b,na,nb,m⟩ := c.out Y
    exact ⟨a,b,m,fun i hi => (na.2 ⟨i,hi⟩).trans
      ((l (fun _ => ⟨i,hi⟩)).symm.trans (not_congr (nx.2 _).symm)),
      fun i hi => (nb.2 ⟨i,hi⟩).trans
      ((r (fun _ => ⟨i,hi⟩)).symm.trans (not_congr (ny.2 _).symm))⟩
  intro x y u v m n
  obtain ⟨X,nx,ny⟩ := c.read _ _ m
  obtain ⟨Y,nu,nv⟩ := c.read _ _ n
  obtain ⟨Z,l,r⟩ := S.laws.inter (S.maps_input X 0) (S.maps_input Y 0)
  obtain ⟨a,b,na,nb,w⟩ := c.out Z
  exact ⟨a,b,w,fun i hi => (na.2 ⟨i,hi⟩).trans
    ((l (fun _ => ⟨i,hi⟩)).symm.trans (and_congr (nx.2 _).symm (nu.2 _).symm)),
    fun i hi => (nb.2 ⟨i,hi⟩).trans
    ((r (fun _ => ⟨i,hi⟩)).symm.trans (and_congr (ny.2 _).symm (nv.2 _).symm))⟩

section
omit [Nonempty M]
open Tracks
theorem hitEq {C : PreExtender.Coding E k} (hc : Presents C p)
    {x} {X : Set (Below E k)} (nx : Names x X) (i j : Below E k) :
    hit E p i.val j.val x ↔ C.pair i j ∈ X := by
  constructor
  · rintro ⟨z,hz,m⟩
    rw [← (hc i j _).mp hz] at m
    exact (nx.2 _).mp m
  exact fun h => ⟨_,(hc _ _ _).mpr rfl,(nx.2 _).mpr h⟩

def Describes (B : Base M M) (p x : M) (f : B.K → B.K) :=
  ∀ i j : B.K, hit B.r p i.val j.val x ↔ f i = j

theorem functionIff (B : Base M M) (p x : M) :
    FunctionCode B.r p B.κ x ↔ ∃ f, Describes B p x f := by
  constructor
  · intro h
    let f := fun i : B.K => (⟨(h _ i.property).choose,(h _ i.property).choose_spec.1.1⟩ : B.K)
    exact ⟨f,fun i j => ⟨fun m => Subtype.ext
      ((h _ i.property).choose_spec.2 _ ⟨j.property,m⟩).symm,fun e =>
        e ▸ (show hit B.r p i.val (f i).val x from (h _ i.property).choose_spec.1.2)⟩⟩
  rintro ⟨f,d⟩ i hi
  exact ⟨_,⟨(f ⟨i,hi⟩).property,(d ⟨i,hi⟩ _).mpr rfl⟩,
    fun j m => congrArg Subtype.val ((d ⟨i,hi⟩ ⟨j,m.1⟩).mp m.2).symm⟩

theorem tracksIff (hp : Pairing B p) (c : Chart B J g) (f F) :
    Track J f F ↔ ∃ x y, graphValue B.r g x y ∧ Describes B p x f ∧
      ∀ a : B.Lg, hit B.r p a.val (F a).val y := by
  constructor
  · rintro ⟨X,hx,hy⟩
    obtain ⟨x,y,nx,ny,m⟩ := c.out X
    exact ⟨x,y,m,fun i j => (hitEq (smallPair hp) nx i j).trans (hx i j),
      fun a => (hitEq (largePair hp) ny _ _).mpr (hy a)⟩
  rintro ⟨x,y,m,l,r⟩
  obtain ⟨X,nx,ny⟩ := c.read _ _ m
  exact ⟨X,fun i j => (hitEq (smallPair hp) nx i j).symm.trans (l i j),
    fun a => (hitEq (largePair hp) ny _ _).mp (r a)⟩

theorem finiteOf (hp : Pairing B p) (c : Chart B J g)
    (bas : Basic B.r p B.κ B.support g) (ops : Operations B.r p B.κ B.support g) :
    FiniteLaws B J := by
  obtain ⟨top,fix,mem,neg,inter,eq,ord⟩ := bas
  refine ⟨?_,?_,?_,?_,?_,(equalityMap hp c).mp eq,(binaryMap hp c _).mp ord,?_,?_,?_,?_⟩
  · obtain ⟨X,nx,ny⟩ := c.read _ _ top
    exact ⟨X,fun t => iff_of_true trivial ((nx.2 (t 0)).mp (t 0).property),
      fun t => iff_of_true trivial ((ny.2 (t 0)).mp (t 0).property)⟩
  · intro a
    obtain ⟨X,nx,ny⟩ := c.read _ _ (fix _ a.property)
    exact ⟨X,fun t => nx.2 (t 0),fun t => ny.2 (t 0)⟩
  · intro X i
    obtain ⟨x,y,nx,ny,m⟩ := c.out X
    exact (ny.2 (B.lift i)).symm.trans ((mem _ _ m _ i.property).trans (nx.2 i))
  · intro X
    obtain ⟨x,y,nx,ny,m⟩ := c.out X
    obtain ⟨a,b,v,l,r⟩ := neg x y m
    obtain ⟨A,na,nb⟩ := c.read _ _ v
    exact ⟨A,fun i => (na.2 i).symm.trans ((l _ i.property).trans (not_congr (nx.2 i))),
      fun i => (nb.2 i).symm.trans ((r _ i.property).trans (not_congr (ny.2 i)))⟩
  · intro X Y
    obtain ⟨x,y,nx,ny,m⟩ := c.out X
    obtain ⟨u,v,nu,nv,n⟩ := c.out Y
    obtain ⟨a,b,w,l,r⟩ := inter x y u v m n
    obtain ⟨A,na,nb⟩ := c.read _ _ w
    exact ⟨A,fun i => (na.2 i).symm.trans ((l _ i.property).trans (and_congr (nx.2 i) (nu.2 i))),
      fun i => (nb.2 i).symm.trans ((r _ i.property).trans (and_congr (ny.2 i) (nv.2 i)))⟩
  · intro f F tr
    obtain ⟨x,y,m,l,r⟩ := (tracksIff hp c _ _).mp tr
    obtain ⟨a,b,u,v,ab,uv,fa,fu,s,t⟩ := (ops x y m ((functionIff B p x).mpr ⟨f,l⟩)).1
    obtain ⟨j,dj⟩ := (functionIff B p a).mp fa
    obtain ⟨k,dk⟩ := (functionIff B p u).mp fu
    choose G W e using fun i => B.large.onto (F i)
    have w (i : B.Lg) := t _ _ _ _ i.property (F i).property (G i).property (W i).property
      (r i) ((largePair hp _ _ _).mpr (congrArg Subtype.val (e i)))
    refine ⟨j,k,G,W,(tracksIff hp c _ _).mpr ⟨a,b,ab,dj,fun i => (w i).1⟩,
      (tracksIff hp c _ _).mpr ⟨u,v,uv,dk,fun i => (w i).2⟩,fun i => ?_,e⟩
    obtain ⟨m,n,h⟩ := B.small.onto (f i)
    obtain ⟨a1,a2⟩ := s _ _ _ _ i.property (f i).property m.property n.property
      ((l _ _).mpr rfl) ((smallPair hp _ _ _).mpr (congrArg Subtype.val h))
    rwa [(dj i m).mp a1,(dk i n).mp a2]
  · intro f F h L tf th
    obtain ⟨x,y,m,l,r⟩ := (tracksIff hp c _ _).mp tf
    obtain ⟨u,v,n,d,e⟩ := (tracksIff hp c _ _).mp th
    obtain ⟨a,b,w,fa,s,t⟩ := ((ops x y m ((functionIff B p x).mpr ⟨f,l⟩)).2 u v n).1
      ((functionIff B p u).mpr ⟨h,d⟩)
    obtain ⟨j,dj⟩ := (functionIff B p a).mp fa
    refine (tracksIff hp c _ _).mpr ⟨a,b,w,?_,fun i => ?_⟩
    · intro i z
      have v := s _ _ _ _ i.property (B.small.pair (f i) (h i)).property (f i).property
        (h i).property ((l _ _).mpr rfl) ((d _ _).mpr rfl) ((smallPair hp _ _ _).mpr rfl)
      rw [dj,(dj _ _).mp v]
    exact t _ _ _ _ i.property (B.large.pair (F i) (L i)).property (F i).property
      (L i).property (r i) (e i) ((largePair hp _ _ _).mpr rfl)
  · intro f F tr X
    obtain ⟨x,y,m,l,r⟩ := (tracksIff hp c _ _).mp tr
    obtain ⟨u,v,nu,nv,n⟩ := c.out X
    obtain ⟨a,b,w,s,t⟩ := ((ops x y m ((functionIff B p x).mpr ⟨f,l⟩)).2 u v n).2.1
    obtain ⟨A,na,nb⟩ := c.read _ _ w
    exact ⟨A,fun i => (na.2 i).symm.trans ((s _ _ i.property (f i).property
      ((l _ _).mpr rfl)).trans (nu.2 _)),fun i => (nb.2 i).symm.trans
      ((t _ _ i.property (F i).property (r i)).trans (nv.2 _))⟩
  intro f F tr X
  obtain ⟨x,y,m,l,r⟩ := (tracksIff hp c _ _).mp tr
  obtain ⟨u,v,nu,nv,n⟩ := c.out X
  obtain ⟨a,b,w,s,t⟩ := ((ops x y m ((functionIff B p x).mpr ⟨f,l⟩)).2 u v n).2.2
  obtain ⟨A,na,nb⟩ := c.read _ _ w
  refine ⟨A,fun i => (na.2 i).symm.trans ((s _ _ i.property (f i).property
    ((l _ _).mpr rfl)).trans ?_),fun i => (nb.2 i).symm.trans
    ((t _ _ i.property (F i).property (r i)).trans ?_)⟩
  · exact ⟨fun ⟨z,hz,mz,h⟩ => ⟨⟨z,hz⟩,mz,(hitEq (smallPair hp) nu i ⟨z,hz⟩).mp h⟩,
      fun ⟨z,mz,h⟩ => ⟨_,z.property,mz,(hitEq (smallPair hp) nu i z).mpr h⟩⟩
  exact ⟨fun ⟨z,hz,mz,h⟩ => ⟨⟨z,hz⟩,mz,(hitEq (largePair hp) nv i ⟨z,hz⟩).mp h⟩,
    fun ⟨z,mz,h⟩ => ⟨_,z.property,mz,(hitEq (largePair hp) nv i z).mpr h⟩⟩
end

omit [Nonempty M] in
theorem branchReal {C : PreExtender.Coding E k} (hc : Presents C p)
    {A} {R : M → M → Prop} {T : M → Below E k → Prop}
    (test : ∀ i y, T i y ↔ ∃ X, graphValue E A i X ∧ R X y.val) :
    Branch C o T ↔ Meets E (fun _ => True) o p k A R := by
  constructor
  · rintro ⟨f,c,gf,gc,rows⟩
    refine ⟨f,c,trivial,trivial,⟨gf,?_⟩,⟨⟨gc,?_⟩,?_⟩,?_⟩
    · intro i x hx
      have hi := (gf.1.1 _).mpr ⟨_,hx⟩
      obtain ⟨z,_,hz,_⟩ := rows i hi
      rw [(gf.1.2 _ hi).unique hx hz]
      exact z.property
    · intro i y hy
      have hi := (gc.1.1 _).mpr ⟨_,hy⟩
      obtain ⟨_,z,_,hz,_⟩ := rows i hi
      rw [(gc.1.2 _ hi).unique hy hz]
      exact z.property
    · intro i hi
      obtain ⟨x,y,hx,hy,_,z,n⟩ := rows i hi
      refine ⟨_,_,hx,hy,fun e => congrArg Subtype.val (z e),fun j nj => ?_⟩
      obtain ⟨a,ha,ea⟩ := n j nj
      exact ⟨_,ha,(hc a x _).mpr (congrArg Subtype.val ea.symm)⟩
    intro i hi
    obtain ⟨_,y,_,hy,t,_⟩ := rows i hi
    obtain ⟨X,hX,m⟩ := (test i y).mp t
    exact ⟨X,_,hX,hy,m⟩
  rintro ⟨f,c,_,_,gf,⟨gc,fold⟩,rows⟩
  refine ⟨f,c,gf.1,gc.1,fun i hi => ?_⟩
  obtain ⟨x,y,hx,hy,z,n⟩ := fold i hi
  obtain ⟨X,b,hX,hb,m⟩ := rows i hi
  rw [(gc.1.1.2 _ hi).unique hb hy] at m
  let u : Below E k := ⟨x,gf.2 _ _ hx⟩
  let v : Below E k := ⟨y,gc.2 _ _ hy⟩
  refine ⟨u,v,hx,hy,(test i v).mpr ⟨_,hX,m⟩,fun e => Subtype.ext (z e),fun j nj => ?_⟩
  obtain ⟨a,ha,ea⟩ := n j nj
  exact ⟨⟨a,gc.2 _ _ ha⟩,ha,Subtype.ext ((hc ⟨a,gc.2 _ _ ha⟩ u y).mp ea).symm⟩

theorem completeReal (H : modelsZF B.r) (U : UniverseBase B) (hp : Pairing B p)
    {S : Short B} (c : Chart B S.image g) :
    InternalComplete S ↔ ∃ o, Omega.leastInductive B.r o ∧
      Complete B.r (fun _ => True) o p B.κ B.support g := by
  have lg (o A : M) : Branch B.large o (fun i y => ∃ a, graphValue B.r A i a ∧
        ∃ X : B.Input, Names a X.val ∧ y ∈ S.image X) ↔
      Meets B.r (fun _ => True) o p B.support A
        (fun X y => ∃ Y, graphValue B.r g X Y ∧ B.r y Y) := by
    apply branchReal (largePair hp)
    intro i y
    constructor
    · rintro ⟨a,ha,X,nx,m⟩
      obtain ⟨x,b,n,n',v⟩ := c.out X
      rw [D01_09a1.namesUnique H n nx] at v
      exact ⟨_,ha,b,v,(n'.2 y).mpr m⟩
    rintro ⟨x,hx,b,v,m⟩
    obtain ⟨X,nx,nb⟩ := c.read _ _ v
    exact ⟨x,hx,X,nx,(nb.2 y).mp m⟩
  have sm (o A : M) : Branch B.small o (fun i y => ∃ a, graphValue B.r A i a ∧ B.r y.val a) ↔
      Meets B.r (fun _ => True) o p B.κ A (fun X y => B.r y X) :=
    branchReal (smallPair hp) (fun _ _ => Iff.rfl)
  constructor
  · rintro ⟨o,ho,d⟩
    refine ⟨o,(UP.omegaReal _).mp ho,fun A _ ga dom m => (sm o A).mp
      (d A ga ?_ ((lg o A).mpr m))⟩
    intro i hi
    obtain ⟨x,hx⟩ := (ga.1.1 _).mp hi
    exact ⟨x,hx,D01_09a1.inputOf U (dom _ _ hx)⟩
  rintro ⟨o,ho,d⟩
  refine ⟨o,(UP.omegaReal _).mpr ho,fun A ga dom m => (sm o A).mpr
    (d A trivial ga ?_ ((lg o A).mp m))⟩
  intro i x hx
  have hi := (ga.1.1 i).mpr ⟨_,hx⟩
  obtain ⟨y,hy,X,ny⟩ := dom i hi
  rw [(ga.1.2 i hi).unique hx hy]
  exact ny.1

section
variable {S : Short B} (H : modelsZF B.r) (U : UniverseBase B) (hp : Pairing B p)
    (c : Chart B S.image g)

theorem hitD {α : Type} (E : M → M → Prop) (p x : M) (i j : α) :
    D E (fun s => hit E p (s i) (s j) x) := by
  unfold hit
  repeat' first | apply memC | apply joinD | apply D.and | apply D.ex

theorem smallInput (P : M → Prop) (d : D B.r (fun s : Unit → M => P (s ())))
    (h : modelsZF B.r) (u : UniverseBase B) :
    ∃ X : B.Input, ∀ i : B.K, i ∈ X.val ↔ P i.val := by
  obtain ⟨x,hx⟩ := Factor.Tree.subset h B.κ P d
  obtain ⟨X,nx⟩ := D01_09a1.inputOf u (a := x) (fun i hi => ((hx i).mp hi).1)
  exact ⟨X,fun i => (nx.2 i).symm.trans ((hx _).trans (and_iff_right i.property))⟩

include H U hp in
theorem graphInput (f : B.K → B.K) (P : M → M → Prop) (d : Def₂ B.r P)
    (spec : ∀ i j : B.K, P i.val j.val ↔ f i = j) :
    ∃ X : B.Input, ∀ i j : B.K, B.small.pair i j ∈ X.val ↔ f i = j := by
  obtain ⟨X,e⟩ := smallInput (B := B) (fun z => ∃ i j, B.r i B.κ ∧ B.r j B.κ ∧
    join B.r p i j z ∧ P i j) (by
      repeat' first | apply d | apply memC | apply joinD | apply D.and | apply D.ex) H U
  refine ⟨X,fun i j => (e _).trans ?_⟩
  constructor
  · rintro ⟨a,b,ha,hb,m,h⟩
    have eq := B.small.inj ⟨a,ha⟩ ⟨b,hb⟩ i j
      (Subtype.ext ((smallPair hp ⟨a,ha⟩ ⟨b,hb⟩ _).mp m))
    rw [← eq.1,← eq.2]
    exact (spec _ _).mp h
  exact fun h => ⟨_,_,i.property,j.property,(smallPair hp i j _).mpr rfl,(spec _ _).mpr h⟩

omit [Nonempty M] in
theorem bigOne (S : Short B) (X : B.Input) (a : B.Lg) :
    Big S (fun w => w a ∈ X.val) ↔ a ∈ S.image X :=
  SeedOrdinal.transferTest S (S.maps_input X 0) (fun _ => a)

include hp c in
omit [Nonempty M] in
theorem bigHit {x y} (m : graphValue B.r g x y) (a b : B.Lg) :
    Big S (fun w => hit B.r p (w a).val (w b).val x) ↔ hit B.r p a.val b.val y := by
  obtain ⟨X,nx,ny⟩ := c.read _ _ m
  simp only [hitEq (smallPair hp) nx,hitEq (largePair hp) ny]
  exact SeedOrdinal.transferTest S (S.maps_input X 1) ![a,b]

include hp c in
omit [Nonempty M] in
theorem bigFn {x y f} (m : graphValue B.r g x y) (e : Describes B p x f) (a b : B.Lg) :
    Big S (fun w => f (w a) = w b) ↔ hit B.r p a.val b.val y := by
  simpa only [e _ _] using bigHit hp c m a b

include c hp in
omit [Nonempty M] in
theorem giveFunction (f : B.K → B.K)
    (ex : ∃ X : B.Input, ∀ i j : B.K, B.small.pair i j ∈ X.val ↔ f i = j) :
    ∃ x y, graphValue B.r g x y ∧ FunctionCode B.r p B.κ x ∧ Describes B p x f ∧
      ∀ a b : B.Lg, Big S (fun w => f (w a) = w b) ↔ hit B.r p a.val b.val y := by
  obtain ⟨X,l⟩ := ex
  obtain ⟨x,y,nx,_,m⟩ := c.out X
  have e : Describes B p x f := fun i j => (hitEq (smallPair hp) nx i j).trans (l i j)
  exact ⟨x,y,m,(functionIff B p x).mpr ⟨_,e⟩,e,bigFn hp c m e⟩

omit [Nonempty M] in
theorem bigPair (S : Short B) (a b : B.Lg) :
    Big S (fun w => B.small.pair (w a) (w b) = w (B.large.pair a b)) :=
  coded S (n := 1) ![a,b]

include H U hp c in
theorem combineOf {x y u v f l} (m : graphValue B.r g x y) (n : graphValue B.r g u v)
    (e : Describes B p x f) (d : Describes B p u l) :
    ∃ a b, graphValue B.r g a b ∧ FunctionCode B.r p B.κ a ∧
      Combines B.r p B.κ a x u ∧ Combines B.r p B.support b y v := by
  let h := fun i => B.small.pair (f i) (l i)
  have ex := graphInput H U hp h (fun i j => ∃ s t, B.r s B.κ ∧ B.r t B.κ ∧
    hit B.r p i s x ∧ hit B.r p i t u ∧ join B.r p s t j) (by
      intro α i j
      repeat' first | apply hitD | apply memC | apply joinD | apply D.and | apply D.ex) (by
        intro i j
        constructor
        · rintro ⟨s,t,hs,ht,ms,mt,w⟩
          unfold h
          rw [(e i ⟨s,hs⟩).mp ms,(d i ⟨t,ht⟩).mp mt]
          exact Subtype.ext ((smallPair hp _ _ _).mp w)
        rintro rfl
        exact ⟨_,_,(f i).property,(l i).property,(e _ _).mpr rfl,(d _ _).mpr rfl,
          (smallPair hp (f i) (l i) _).mpr rfl⟩)
  obtain ⟨a,b,w,fa,da,db⟩ := giveFunction hp c h ex
  refine ⟨a,b,w,fa,?_,?_⟩
  · intro i j s t hi hj hs ht ms mt pair
    apply (da ⟨i,hi⟩ ⟨j,hj⟩).mpr
    unfold h
    rw [(e _ ⟨s,hs⟩).mp ms,(d _ ⟨t,ht⟩).mp mt]
    exact Subtype.ext ((smallPair hp _ _ _).mp pair)
  intro i j s t hi hj hs ht ms mt pair
  let I : B.Lg := ⟨i,hi⟩
  let A : B.Lg := ⟨s,hs⟩
  let C : B.Lg := ⟨t,ht⟩
  apply (db I ⟨j,hj⟩).mp
  rw [← show B.large.pair A C = ⟨j,hj⟩ from Subtype.ext ((largePair hp A C _).mp pair)]
  apply ((((bigFn hp c m e I A).mpr ms).meet ((bigFn hp c n d I C).mpr mt)).meet
    (bigPair S A C)).mono
  rintro w ⟨⟨r,s⟩,t⟩
  exact (congrArg₂ B.small.pair r s).trans t

include H U hp c in
theorem splitOf {x y f} (m : graphValue B.r g x y) (e : Describes B p x f) :
    ∃ a b u v, graphValue B.r g a b ∧ graphValue B.r g u v ∧
      FunctionCode B.r p B.κ a ∧ FunctionCode B.r p B.κ u ∧
      Splits B.r p B.κ x a u ∧ Splits B.r p B.support y b v := by
  choose l r h using fun i => B.small.onto (f i)
  have uniq (i j s t : B.K) (w : hit B.r p i.val j.val x) (q : Pair B.r p s.val t.val j.val) :
      l i = s ∧ r i = t := B.small.inj _ _ _ _ (((h i).trans ((e i j).mp w)).trans
        (Subtype.ext ((smallPair hp s t _).mp q)).symm)
  have exl := graphInput H U hp l (fun i s => ∃ j t, B.r j B.κ ∧ B.r t B.κ ∧
    hit B.r p i j x ∧ join B.r p s t j) (by
      intro α i s
      repeat' first | apply hitD | apply memC | apply joinD | apply D.and | apply D.ex) (by
        intro i s
        constructor
        · rintro ⟨j,t,hj,ht,w,q⟩
          exact (uniq i ⟨j,hj⟩ s ⟨t,ht⟩ w q).1
        rintro rfl
        exact ⟨_,_,(f i).property,(r i).property,(e i _).mpr rfl,
          (smallPair hp _ _ _).mpr (congrArg Subtype.val (h i))⟩)
  have exr := graphInput H U hp r (fun i t => ∃ j s, B.r j B.κ ∧ B.r s B.κ ∧
    hit B.r p i j x ∧ join B.r p s t j) (by
      intro α i t
      repeat' first | apply hitD | apply memC | apply joinD | apply D.and | apply D.ex) (by
        intro i t
        constructor
        · rintro ⟨j,s,hj,hs,w,q⟩
          exact (uniq i ⟨j,hj⟩ ⟨s,hs⟩ t w q).2
        rintro rfl
        exact ⟨_,_,(f i).property,(l i).property,(e i _).mpr rfl,
          (smallPair hp _ _ _).mpr (congrArg Subtype.val (h i))⟩)
  obtain ⟨a,b,ab,fa,da,db⟩ := giveFunction hp c l exl
  obtain ⟨u,v,uv,fu,du,dv⟩ := giveFunction hp c r exr
  refine ⟨a,b,u,v,ab,uv,fa,fu,?_,?_⟩
  · intro i j s t hi hj hs ht w q
    have z := uniq ⟨i,hi⟩ ⟨j,hj⟩ ⟨s,hs⟩ ⟨t,ht⟩ w q
    exact ⟨(da ⟨i,hi⟩ ⟨s,hs⟩).mpr z.1,(du ⟨i,hi⟩ ⟨t,ht⟩).mpr z.2⟩
  intro i j s t hi hj hs ht w q
  let I : B.Lg := ⟨i,hi⟩
  let A : B.Lg := ⟨s,hs⟩
  let C : B.Lg := ⟨t,ht⟩
  have z := (bigFn hp c m e I ⟨j,hj⟩).mpr w
  rw [← show B.large.pair A C = ⟨j,hj⟩ from Subtype.ext ((largePair hp A C _).mp q)] at z
  have both : Big S (fun w => l (w I) = w A ∧ r (w I) = w C) :=
    (z.meet (bigPair S A C)).mono fun w m =>
      B.small.inj _ _ _ _ (((h _).trans m.1).trans m.2.symm)
  exact ⟨(db I A).mp (both.mono fun _ i => i.1),(dv I C).mp (both.mono fun _ i => i.2)⟩

omit [Nonempty M] in
theorem bigCongr {S : Short B} {P Q R : World B → Prop} (z : Big S R)
    (e : ∀ w, R w → (P w ↔ Q w)) : Big S P ↔ Big S Q :=
  ⟨fun p => (z.meet p).mono fun w m => (e w m.1).mp m.2,
    fun q => (z.meet q).mono fun w m => (e w m.1).mpr m.2⟩

include H U hp c in
theorem pullOf {x y f u v} (m : graphValue B.r g x y) (e : Describes B p x f)
    (n : graphValue B.r g u v) :
    ∃ a b, graphValue B.r g a b ∧ Pulls B.r p B.κ x u a ∧ Pulls B.r p B.support y v b := by
  obtain ⟨X,nx,ny⟩ := c.read _ _ n
  obtain ⟨A,hA⟩ := smallInput (B := B)
    (fun i => ∃ j, B.r j B.κ ∧ hit B.r p i j x ∧ B.r j u) (by
      repeat' first | apply hitD | apply memC | apply D.and | apply D.ex) H U
  have test (i : B.K) : i ∈ A.val ↔ f i ∈ X.val := by
    rw [hA,← nx.2]
    constructor
    · rintro ⟨j,hj,w,t⟩
      rwa [(e i ⟨j,hj⟩).mp w]
    exact fun t => ⟨_,(f i).property,(e i _).mpr rfl,t⟩
  obtain ⟨a,b,na,nb,ab⟩ := c.out A
  refine ⟨a,b,ab,?_,?_⟩
  · intro i j hi hj q
    exact (na.2 ⟨i,hi⟩).trans ((test _).trans (by rw [(e ⟨i,hi⟩ ⟨j,hj⟩).mp q]; exact (nx.2 _).symm))
  intro i j hi hj q
  let I : B.Lg := ⟨i,hi⟩
  let L : B.Lg := ⟨j,hj⟩
  refine (nb.2 I).trans (Iff.trans ?_ (ny.2 L).symm)
  rw [← bigOne S A I,← bigOne S X L]
  apply bigCongr ((bigFn hp c m e I L).mpr q)
  intro w hw
  simp only [test,hw]

omit [Nonempty M] in
theorem bigBound (S : Short B) (X : B.Input) (a b : B.Lg) :
    Big S (fun w => ∃ j : B.K, B.r j.val (w b).val ∧ B.small.pair (w a) j ∈ X.val) ↔
    ∃ j : B.Lg, B.r j.val b.val ∧ B.large.pair a j ∈ S.image X := by
  have t := S.laws.subst (S.maps_input X 1) (![0,2] : Fin 2 → Fin 3)
  have z := SeedOrdinal.transferTest S (S.laws.bounded t 1) ![a,b]
  simpa [PreExtender.project,PreExtender.tuple,Function.comp_def,Fin.snoc] using z

omit [Nonempty M] in
theorem boundedHit {k} {C : PreExtender.Coding E k} (hc : Presents C p)
    {x} {X : Set (Below E k)} (nx : Names x X) (i j : Below E k) :
    (∃ z, E z k ∧ E z j.val ∧ hit E p i.val z x) ↔
      ∃ z : Below E k, E z.val j.val ∧ C.pair i z ∈ X :=
  ⟨fun ⟨z,hz,m,v⟩ => ⟨⟨z,hz⟩,m,(hitEq hc nx i ⟨z,hz⟩).mp v⟩,
   fun ⟨z,m,v⟩ => ⟨_,z.property,m,(hitEq hc nx i z).mpr v⟩⟩

include H U hp c in
theorem projectOf {x y f u v} (m : graphValue B.r g x y) (e : Describes B p x f)
    (n : graphValue B.r g u v) :
    ∃ a b, graphValue B.r g a b ∧ Projects B.r p B.κ x u a ∧ Projects B.r p B.support y v b := by
  obtain ⟨X,nx,ny⟩ := c.read _ _ n
  obtain ⟨A,hA⟩ := smallInput (B := B) (fun i => ∃ j, B.r j B.κ ∧ hit B.r p i j x ∧
    ∃ z, B.r z B.κ ∧ B.r z j ∧ hit B.r p i z u) (by
      repeat' first | apply hitD | apply memC | apply D.mem | apply D.and | apply D.ex) H U
  have test (i : B.K) : i ∈ A.val ↔
      ∃ z : B.K, B.r z.val (f i).val ∧ B.small.pair i z ∈ X.val := by
    rw [hA,← boundedHit (smallPair hp) nx]
    constructor
    · rintro ⟨j,hj,w,t⟩
      rwa [(e i ⟨j,hj⟩).mp w]
    exact fun t => ⟨_,(f i).property,(e i _).mpr rfl,t⟩
  obtain ⟨a,b,na,nb,ab⟩ := c.out A
  refine ⟨a,b,ab,?_,?_⟩
  · intro i j hi hj q
    refine (na.2 ⟨i,hi⟩).trans ((test _).trans ?_)
    rw [(e ⟨i,hi⟩ ⟨j,hj⟩).mp q]
    exact (boundedHit (smallPair hp) nx ⟨i,hi⟩ ⟨j,hj⟩).symm
  intro i j hi hj q
  let I : B.Lg := ⟨i,hi⟩
  let L : B.Lg := ⟨j,hj⟩
  refine (nb.2 I).trans (Iff.trans ?_ (boundedHit (largePair hp) ny I L).symm)
  rw [← bigOne S A I,← bigBound S X I L]
  apply bigCongr ((bigFn hp c m e I L).mpr q)
  intro w hw
  simp only [test,hw]

include H U hp c in
theorem operationsOf : Operations B.r p B.κ B.support g := by
  intro x y m hx
  obtain ⟨f,e⟩ := (functionIff B p x).mp hx
  refine ⟨splitOf H U hp c m e,fun u v n => ⟨?_,pullOf H U hp c m e n,projectOf H U hp c m e n⟩⟩
  intro hu
  obtain ⟨l,d⟩ := (functionIff B p u).mp hu
  exact combineOf H U hp c m n e d
end

theorem criterionExact : Formula.Exact criterion.{u} := by
  intro M _ E Z p k r g
  have H : modelsZF E := fun φ m => Z φ (.inr m)
  constructor
  · rintro ⟨base,graph,basic,ops,cm⟩
    obtain ⟨B,rfl,U,rfl,rfl,hp⟩ := (baseReal H).mp base
    obtain ⟨J,c⟩ := makeChart H U graph
    have laws := Tracks.sufficient (finiteOf hp c basic ops)
    let S : Short B := ⟨J,laws⟩
    have cs : InternalComplete S := (completeReal H U hp (S := S) c).mpr cm
    exact ⟨B,rfl,U,rfl,rfl,hp,⟨S,g,asGraph c laws,cs⟩,rfl⟩
  rintro ⟨B,rfl,U,rfl,rfl,hp,F,rfl⟩
  have c := chartOf H U F.codes
  exact ⟨(baseReal H).mpr ⟨B,rfl,U,rfl,rfl,hp⟩,c.code,basicOf H hp c,
    operationsOf H U hp c,(completeReal H U hp c).mp F.complete⟩
end Tests

theorem fixed_conditional (stages : InternalStages.Expected.stages.{u}) : Expected.fixed.{u} :=
  Formula.reduceToExtender Formula.uniform Tests.criterionExact stages

end PC2D1.FND06.InternalFixation

universe v8_closure_0d20667ff5db6aa0_u0
theorem _root_.«PC2D1».«FND06».«InternalFixation».«fixed» : _root_.«PC2D1».«FND06».«InternalFixation».«Expected».«fixed».{v8_closure_0d20667ff5db6aa0_u0} :=
  @_root_.«PC2D1».«FND06».«InternalFixation».«fixed_conditional».{v8_closure_0d20667ff5db6aa0_u0} (@_root_.«PC2D1».«FND06».«InternalStages».«stages».{v8_closure_0d20667ff5db6aa0_u0})
